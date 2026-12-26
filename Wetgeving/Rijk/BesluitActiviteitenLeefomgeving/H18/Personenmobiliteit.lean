import Basis.Kalender
import Basis.Verwijzing

/-!
# Bal, afdeling 18.1: werknemers laten reizen

Bron: BWBR0041330, toestand van 18 december 2026. De afdeling geldt sinds 1 juli 2024. Zij gaat over de uitstoot van kooldioxide door woon-werkverkeer
en zakelijke reizen. Een grote werkgever geeft elk jaar door hoe zijn werknemers reisden.

Tot 14 november 2026 lag de grens bij 100 werknemers. Stb. 2026, 381 maakte er 250 van, met terugwerkende kracht tot 1 januari 2026.
-/

namespace Wetgeving.BesluitActiviteitenLeefomgeving

/-- Een onderneming of rechtspersoon die werknemers laat reizen. -/
@[artikel "18.11"]
structure Werkgever where
  /-- Werknemers op 1 januari van het kalenderjaar waarover wordt gerapporteerd; bij een buitenlandse werkgever alleen die van de Nederlandse
  nevenvestigingen (lid 2 onder c en d). Een werknemer werkt ten minste 20 uur per maand (art. 18.1). -/
  werknemers : Nat
  /-- Lid 2 onder b: vergoeding, fiets, auto, vervoersbewijs of een andere mobiliteitsvoorziening. -/
  geeftVoorziening : Bool := true
  deriving DecidableEq, Repr

/-- Art. 18.11 lid 2 onder c en d: met minder werknemers geldt de afdeling niet. Gelezen volgens de toelichting: over 2025 rapporteren werkgevers vanaf
100 werknemers nog, over 2026 en later pas vanaf 250. Andere lezing: door de terugwerkende kracht verviel op 1 januari 2026 ook de plicht om op 30 juni
2026 over 2025 te rapporteren. -/
@[artikel "18.11" 2]
def art18_11_drempel (kalenderjaar : Nat) : Nat := if kalenderjaar < 2026 then 100 else 250

/-- Art. 18.11: is het laten reizen een aangewezen milieubelastende activiteit? De uitzonderingen voor bepaalde voertuigen en reizen (lid 2 onder a en
e–h) gaan over losse reizen en staan hier niet. -/
@[artikel "18.11" 1, artikel "18.11" 2]
def art18_11_aangewezen (w : Werkgever) (kalenderjaar : Nat) : Bool :=
  w.geeftVoorziening && decide (art18_11_drempel kalenderjaar ≤ w.werknemers)

/-- Een reismodaliteit met het aantal kilometers en de emissiefactor in gram per kilometer (art. 18.14 lid 2). De factoren staan in een ministeriële
regeling. -/
@[artikel "18.14" 2]
structure Reismodaliteit where
  kilometers : Nat
  gramPerKilometer : Nat
  deriving DecidableEq, Repr

/-- Art. 18.14 lid 2: de uitstoot in het kalenderjaar, in gram. -/
@[artikel "18.14" 2]
def art18_14_emissie (rs : List Reismodaliteit) : Nat := (rs.map fun r => r.kilometers * r.gramPerKilometer).sum

/-- Alle kilometers samen. -/
def reizigerskilometers (rs : List Reismodaliteit) : Nat := (rs.map (·.kilometers)).sum

/-- Art. 18.14 lid 1: ligt de gemiddelde uitstoot per reizigerskilometer op of onder deze grens? -/
@[artikel "18.14" 1]
def art18_14_gemiddeldHoogstens (rs : List Reismodaliteit) (gram : Nat) : Bool :=
  decide (art18_14_emissie rs ≤ gram * reizigerskilometers rs)

/-- Art. 18.12 lid 1: de grenswaarde, "met ingang van 1 januari 2050": 0 gram per reizigerskilometer. Lid 2 en 3 zijn leeg. -/
@[artikel "18.12" 1]
def art18_12_grenswaarde (jaar : Nat) : Option Nat := if 2050 ≤ jaar then some 0 else none

/-- Wat een werkgever moet doorgeven (art. 18.15). -/
@[artikel "18.15" 1]
inductive Rapportage where
  | geen
  /-- Lid 5: alleen het aantal werknemers. -/
  | alleenAantalWerknemers
  /-- Lid 1: ook hoe, waarmee en hoeveel kilometer zij reisden. -/
  | volledig
  deriving DecidableEq, Repr

/-- Art. 18.15 lid 1 en 5. `ditJaar` en `vorigJaar`: de reizen in het kalenderjaar en in het jaar daarvoor. Bij hoogstens 3 gram per reizigerskilometer
in beide jaren blijft alleen het aantal werknemers over. Woon-werkverkeer en zakelijke reizen zijn hier samengenomen. -/
@[artikel "18.15" 1, artikel "18.15" 5]
def art18_15_rapportage (w : Werkgever) (kalenderjaar : Nat) (ditJaar vorigJaar : List Reismodaliteit) : Rapportage :=
  if !art18_11_aangewezen w kalenderjaar then .geen
  else if art18_14_gemiddeldHoogstens ditJaar 3 && art18_14_gemiddeldHoogstens vorigJaar 3 then .alleenAantalWerknemers
  else .volledig

/-- Art. 18.15 lid 1: de laatste dag om te rapporteren is 30 juni van het jaar erna. -/
@[artikel "18.15" 1]
def art18_15_laatsteDag (kalenderjaar : Nat) : Datum := ⟨kalenderjaar + 1, 6, 30⟩

/-- **Een bedrijf met 100 tot 250 werknemers rapporteert voor het laatst over 2025.** -/
theorem art18_15_middenbedrijf (n : Nat) (h₁ : 100 ≤ n) (h₂ : n < 250) (d v : List Reismodaliteit) :
    art18_15_rapportage { werknemers := n } 2025 d v ≠ .geen ∧ ∀ j, 2026 ≤ j → art18_15_rapportage { werknemers := n } j d v = .geen := by
  constructor
  · simp only [art18_15_rapportage, art18_11_aangewezen, art18_11_drempel, Bool.true_and]
    simp only [show (2025 : Nat) < 2026 from by decide, ite_true, h₁, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
    split <;> simp
  · intro j hj
    simp [art18_15_rapportage, art18_11_aangewezen, art18_11_drempel, Nat.not_lt.2 hj, Nat.not_le.2 h₂]

/-- Reist iedereen zonder uitstoot, dan voldoet de werkgever al aan de grens van 2050 en hoeft hij alleen het aantal werknemers te melden. -/
theorem art18_15_zonderUitstoot (w : Werkgever) (j : Nat) (rs : List Reismodaliteit) (hw : art18_11_aangewezen w j = true)
    (h : art18_14_emissie rs = 0) :
    art18_15_rapportage w j rs rs = .alleenAantalWerknemers ∧ (art18_12_grenswaarde 2050).all (art18_14_gemiddeldHoogstens rs) = true := by
  simp [art18_15_rapportage, hw, art18_14_gemiddeldHoogstens, h, art18_12_grenswaarde]

/-- Een auto van 150 gram op 1 van de 50 kilometer geeft gemiddeld precies 3 gram: nog net de korte rapportage. Met 151 gram is het de volledige. -/
theorem art18_15_grens :
    let reizen (g : Nat) : List Reismodaliteit := [⟨49, 0⟩, ⟨1, g⟩]
    art18_15_rapportage { werknemers := 250 } 2026 (reizen 150) (reizen 150) = .alleenAantalWerknemers ∧
    art18_15_rapportage { werknemers := 250 } 2026 (reizen 151) (reizen 150) = .volledig ∧
    art18_15_laatsteDag 2026 = ⟨2027, 6, 30⟩ := by decide

end Wetgeving.BesluitActiviteitenLeefomgeving
