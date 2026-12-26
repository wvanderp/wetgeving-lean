import Wetgeving.Rijk.WetOpDeOndernemingsraden.H04a.Advies
import Wetgeving.Rijk.WetOpDeOndernemingsraden.H04a.Instemming

/-!
# Wet op de ondernemingsraden, hoofdstuk IVC (art. 32): meer bevoegdheden dan de wet geeft

Bron: BWBR0002747, toestand van 18 februari 2023.
<https://wetten.overheid.nl/BWBR0002747/2023-02-18>
-/

namespace Wetgeving.WetOpDeOndernemingsraden

/-- Waar een extra bevoegdheid vandaan komt (art. 32 lid 1 en 2). -/
@[artikel "32" 1, artikel "32" 2]
inductive Uitbreidingsbron where
  /-- Lid 1: een cao of publiekrechtelijke regeling van arbeidsvoorwaarden. -/
  | cao
  /-- Lid 2: een overeenkomst tussen ondernemer en raad. -/
  | overeenkomst (schriftelijk afschriftNaarBedrijfscommissie : Bool)
  deriving DecidableEq, Repr

/-- Art. 32 lid 1 en 2: de bevoegdheid bestaat. Het afschrift voor de bedrijfscommissie is een plicht van de ondernemer, geen eis voor de geldigheid. -/
@[artikel "32" 1, artikel "32" 2]
def Uitbreidingsbron.geldig : Uitbreidingsbron → Bool
  | .cao => true
  | .overeenkomst schriftelijk _ => schriftelijk

/-- Een extra recht op advies of instemming (art. 32 lid 3 en 4). -/
@[artikel "32" 3, artikel "32" 4]
structure ExtraRecht where
  bron : Uitbreidingsbron
  /-- `true`: instemming, `false`: advies. -/
  instemming : Bool
  /-- Lid 3: de cao of een publiekrechtelijke regeling regelt de aangelegenheid al inhoudelijk. -/
  inhoudelijkInCao : Bool := false
  deriving DecidableEq, Repr

/-- Art. 32 lid 3: advies of instemming is nodig. -/
@[artikel "32" 1, artikel "32" 2, artikel "32" 3]
def ExtraRecht.nodig (r : ExtraRecht) : Bool := r.bron.geldig && !r.inhoudelijkInCao

/-- Naar welke rechter de raad met een extra recht kan (art. 32 lid 4). -/
@[artikel "32" 4]
inductive Rechtsgang where
  /-- Art. 26: de ondernemingskamer. -/
  | ondernemingskamer
  /-- Art. 27 lid 4–6: de kantonrechter. -/
  | kantonrechter
  /-- Alleen de algemene geschillenregeling (art. 36). -/
  | algemeen
  deriving DecidableEq, Repr

/-- Art. 32 lid 4: bij een recht uit een overeenkomst gelden art. 26 en 27 lid 4–6. De tekst zegt "in de overeenkomst" en noemt de cao van lid 1 niet. -/
@[artikel "32" 4]
def ExtraRecht.rechtsgang (r : ExtraRecht) : Rechtsgang :=
  match r.bron with
  | .overeenkomst .. => if r.instemming then .kantonrechter else .ondernemingskamer
  | .cao => .algemeen

/-- **Een recht uit een brief is sterker dan een recht uit de cao.** Naar de letter van lid 4 opent alleen de overeenkomst met de ondernemer de weg naar de
ondernemingskamer. -/
theorem cao_zonderOndernemingskamer (s a c : Bool) : (ExtraRecht.mk (.overeenkomst s a) false c).rechtsgang = .ondernemingskamer ∧
    (ExtraRecht.mk .cao false c).rechtsgang = .algemeen := ⟨rfl, rfl⟩

/-- Een toezegging op een borrel geeft de raad geen recht, en een vergeten afschrift kost hem dat recht niet. -/
theorem overeenkomst_schriftelijk (a i : Bool) : (ExtraRecht.mk (.overeenkomst false a) i false).nodig = false ∧
    (ExtraRecht.mk (.overeenkomst true false) i false).nodig = true := ⟨rfl, rfl⟩

/-- **Voor extra adviesrecht geldt de cao-uitzondering wel, voor het wettelijke adviesrecht niet.** Art. 25 kent geen regel als art. 27 lid 3. -/
theorem cao_uitzondering_verschil (b : Uitbreidingsbron) (o : Instemmingsonderwerp) : (ExtraRecht.mk b false true).nodig = false ∧
    (Regelingsbesluit.mk o true true false).instemmingNodig = false ∧ Adviesonderwerp.verplaatsing.adviesplichtig = true := by
  simp [ExtraRecht.nodig, Regelingsbesluit.instemmingNodig]; decide

end Wetgeving.WetOpDeOndernemingsraden
