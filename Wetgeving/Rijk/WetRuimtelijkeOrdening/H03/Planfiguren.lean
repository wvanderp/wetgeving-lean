import Basis.Verwijzing
import Basis.Kalender
import Wetgeving.Rijk.Omgevingswet.H02.Omgevingsplan

/-!
# Wro, art. 3.1, 3.6, 3.7, 3.26, 3.28, 3.38 en 6.12: de planfiguren

Toestand `BWBR0020449_2021-07-01_0`, de laatste vóór de intrekking per 1 januari 2024. APV 5:18
lid 3 weigert een standplaatsvergunning "wegens strijd met een geldend bestemmingsplan,
beheersverordening, exploitatieplan of voorbereidingsbesluit". De planregels hebben dezelfde vorm
als in het omgevingsplan (`Omgevingswet.Planregel`), zodat zij er zonder omrekening in opgaan
(Invoeringswet Omgevingswet art. 4.6).
-/

namespace Wetgeving.WetRuimtelijkeOrdening

open Wetgeving.Omgevingswet (Planregel)

/-- De ruimtelijke besluiten van de Wro met regels voor de burger. -/
inductive Planfiguur where
  /-- Art. 3.1 lid 1: bestemming van de grond met regels over het gebruik. -/
  | bestemmingsplan
  /-- Art. 3.6 lid 1 onder a. -/
  | wijzigingsplan
  /-- Art. 3.6 lid 1 onder b. -/
  | uitwerkingsplan
  /-- Art. 3.26 lid 1 (provincie) en 3.28 lid 1 (Rijk). -/
  | inpassingsplan
  /-- Art. 3.38 lid 1: beheer volgens het bestaande gebruik, in plaats van een bestemmingsplan. -/
  | beheersverordening
  /-- Art. 6.12 lid 1. Het plan hoort bij een bestemmings- of wijzigingsplan, of (lid 2 en 4) bij
  een omgevingsvergunning die van het plan afwijkt. -/
  | exploitatieplan (bijBestemmingsOfWijzigingsplan : Bool)
  deriving DecidableEq, Repr

/-- Een vastgesteld ruimtelijk besluit. -/
structure RuimtelijkBesluit (Locatie Activiteit : Type) where
  figuur : Planfiguur
  regels : List (Planregel Locatie Activiteit)
  inwerkingtreding : Dag

/-- Art. 3.7: voorbereidingsbesluit van de gemeenteraad. -/
@[artikel "3.7"]
structure Voorbereidingsbesluit (Locatie Activiteit : Type) where
  /-- Lid 2: het gebied waarvoor het geldt. -/
  gebied : Locatie → Bool
  /-- Lid 4: verbod om het gebruik van de aangewezen gronden te wijzigen, als het besluit dat
  bevat; `true` voor ieder gebruik dat onder het verbod valt. -/
  verbodenGebruikswijziging : Activiteit → Bool := fun _ => false
  /-- Lid 2: dag van inwerkingtreding. -/
  inwerkingtreding : Dag
  /-- Lid 5: dag waarop het ontwerp van het bestemmingsplan ter inzage is gelegd. -/
  ontwerpTerInzage : Option Dag := none
  /-- Lid 6: dag waarop het voorbereide bestemmingsplan in werking treedt. -/
  planInWerking : Option Dag := none

variable {L A : Type}

/-- Art. 3.7 lid 5: binnen een jaar na inwerkingtreding moet het ontwerp ter inzage liggen. -/
@[artikel "3.7" 5]
def art3_7_lid5_ontwerpTijdig (v : Voorbereidingsbesluit L A) : Bool :=
  v.ontwerpTerInzage.any fun d => decide (d ≤ Kalender.jarenLater v.inwerkingtreding 1)

/-- Art. 3.7 leden 2, 5 en 6: geldt het voorbereidingsbesluit op dag `nu`? -/
@[artikel "3.7"]
def art3_7_geldt (v : Voorbereidingsbesluit L A) (nu : Dag) : Bool :=
  decide (v.inwerkingtreding ≤ nu) &&
    (decide (nu ≤ Kalender.jarenLater v.inwerkingtreding 1) || art3_7_lid5_ontwerpTijdig v) &&
    !v.planInWerking.any (fun d => decide (d ≤ nu))

/-- Art. 3.7 lid 4: de planregel die het gebruikswijzigingsverbod oplevert. -/
@[artikel "3.7" 4]
def art3_7_lid4_regel (v : Voorbereidingsbesluit L A) : Planregel L A :=
  { bron := "Wro art. 3.7 lid 4", geldtOp := v.gebied, werking := .verbod v.verbodenGebruikswijziging }

/-- Strijd met een geldend plan. Koppelpunt voor APV 5:18 lid 3. -/
def strijdMetPlan (besluiten : List (RuimtelijkBesluit L A)) (nu : Dag) (l : L) (a : A) : Bool :=
  besluiten.any fun b => decide (b.inwerkingtreding ≤ nu) && b.regels.any (·.strijdig l a)

/-- Strijd met een geldend voorbereidingsbesluit. Zonder verbod als bedoeld in lid 4 kan een
standplaats er niet mee in strijd zijn. -/
def strijdMetVoorbereidingsbesluit (vs : List (Voorbereidingsbesluit L A)) (nu : Dag) (l : L)
    (a : A) : Bool :=
  vs.any fun v => art3_7_geldt v nu && (art3_7_lid4_regel v).strijdig l a

/-- APV 5:18 lid 3 in zijn geheel. -/
def strijdMetPlanOfVoorbereidingsbesluit (besluiten : List (RuimtelijkBesluit L A))
    (vs : List (Voorbereidingsbesluit L A)) (nu : Dag) (l : L) (a : A) : Bool :=
  strijdMetPlan besluiten nu l a || strijdMetVoorbereidingsbesluit vs nu l a

/-- Een kaal voorbereidingsbesluit (alleen de verklaring van lid 1) geeft nooit strijd. -/
theorem art3_7_zonder_verbod_geen_strijd (v : Voorbereidingsbesluit L A)
    (h : ∀ a, v.verbodenGebruikswijziging a = false) (nu : Dag) (l : L) (a : A) :
    strijdMetVoorbereidingsbesluit [v] nu l a = false := by
  simp [strijdMetVoorbereidingsbesluit, art3_7_lid4_regel, Planregel.strijdig, h]

/-- Lid 5: een voorbereidingsbesluit van 1 juni 2022 zonder ontwerp gold op 1 juni 2023 nog en op
2 juni 2023 niet meer; met een tijdig ontwerp loopt het door. -/
theorem art3_7_lid5_vervalt_na_een_jaar :
    let v : Voorbereidingsbesluit Unit Unit :=
      { gebied := fun _ => true, inwerkingtreding := (Datum.nr ⟨2022, 6, 1⟩) }
    art3_7_geldt v (Datum.nr ⟨2023, 6, 1⟩) = true ∧ art3_7_geldt v (Datum.nr ⟨2023, 6, 2⟩) = false ∧
      art3_7_geldt { v with ontwerpTerInzage := some (Datum.nr ⟨2023, 5, 1⟩) }
        (Datum.nr ⟨2023, 6, 2⟩) = true := by decide +kernel

end Wetgeving.WetRuimtelijkeOrdening
