import Basis.Verwijzing

/-!
# Omgevingswet, hoofdstuk 2: wat zij aan het waterschap opdraagt (art. 2.5, 2.16 lid 3, 2.17 en 2.39)

Bron: BWBR0037885, toestand van 1 juli 2026.
<https://wetten.overheid.nl/BWBR0037885/2026-07-01>

Alleen wat de Waterschapswet en de waterschapsverordening nodig hebben.
-/

namespace Wetgeving.Omgevingswet

/-- Art. 2.5: voldoet de verordening? Het algemeen bestuur stelt haar vast, het waterschap heeft er één, en haar regels gaan over de fysieke leefomgeving. -/
@[artikel "2.5"]
def art2_5_waterschapsverordening (doorAlgemeenBestuur enige overFysiekeLeefomgeving : Bool) : Bool := doorAlgemeenBestuur && enige && overFysiekeLeefomgeving

theorem art2_5_elkeEis (a b c : Bool) : art2_5_waterschapsverordening a b c = true ↔ a = true ∧ b = true ∧ c = true := by simp [art2_5_waterschapsverordening, and_assoc]

/-- Hoe stedelijk afvalwater wordt afgevoerd (art. 2.16 lid 1 en 3). -/
@[artikel "2.16" 1, artikel "2.16" 3]
inductive Afvoer where
  | openbaarVuilwaterriool
  /-- Lid 3: een ander passend systeem in beheer bij gemeente, waterschap of een rechtspersoon namens hen; `zelfdeNiveau`: het beschermt het milieu even goed. -/
  | anderSysteem (zelfdeNiveau : Bool)
  deriving DecidableEq, Repr

/-- Art. 2.16 lid 3: mag het stedelijk afvalwater zo worden ingezameld? -/
@[artikel "2.16" 1, artikel "2.16" 3]
def Afvoer.toegestaan : Afvoer → Bool
  | .openbaarVuilwaterriool => true
  | .anderSysteem zelfdeNiveau => zelfdeNiveau

/-- Een taak van het waterschap voor de fysieke leefomgeving (art. 2.17 lid 1). -/
@[artikel "2.17" 1]
inductive Waterschapstaak where
  /-- a onder 1°; `toegedeeld`: bij omgevingsverordening of ministeriële regeling. -/
  | watersystemen (toegedeeld : Bool)
  /-- a onder 2°: afvalwater uit een openbaar vuilwaterriool zuiveren in een zuiveringtechnisch werk. -/
  | zuivering
  /-- b en c: de staat en werking van wegen en hun geluid; `toegedeeld`: het beheer is bij provinciale verordening toegedeeld. -/
  | wegen (toegedeeld : Bool)
  deriving DecidableEq, Repr

/-- Art. 2.17 lid 1 en 3: heeft het waterschap de taak? De zuivering kan bij gezamenlijk besluit naar de gemeente als dat doelmatiger is. -/
@[artikel "2.17" 1, artikel "2.17" 3]
def Waterschapstaak.bijWaterschap (t : Waterschapstaak) (gezamenlijkNaarGemeente doelmatiger : Bool) : Bool :=
  match t with
  | .watersystemen toegedeeld | .wegen toegedeeld => toegedeeld
  | .zuivering => !(gezamenlijkNaarGemeente && doelmatiger)

/-- **Zuiveren doet het waterschap vanzelf, water en wegen beheren alleen als het is toegedeeld.** Een gemeente kan de zuivering alleen overnemen als beide het willen en het doelmatiger is. -/
theorem waterschapstaak_toedeling (t g d z : Bool) : (Waterschapstaak.watersystemen t).bijWaterschap g d = t ∧ (Waterschapstaak.wegen t).bijWaterschap g d = t ∧ Waterschapstaak.zuivering.bijWaterschap g d = !(g && d) ∧
    Afvoer.openbaarVuilwaterriool.toegestaan = true ∧ (Afvoer.anderSysteem z).toegestaan = z := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Art. 2.39 lid 1 en 4: moet de beheerder dit waterstaatswerk in de legger omschrijven, naar ligging, vorm, afmeting en constructie? Tenzij het is vrijgesteld. -/
@[artikel "2.39" 1, artikel "2.39" 4]
def art2_39_inLegger (waterstaatswerkVanWaterschapOfRijk vrijgesteld : Bool) : Bool := waterstaatswerkVanWaterschapOfRijk && !vrijgesteld

theorem art2_39_vrijstelling (w v : Bool) : art2_39_inLegger w v = true ↔ w = true ∧ v = false := by simp [art2_39_inLegger]

end Wetgeving.Omgevingswet
