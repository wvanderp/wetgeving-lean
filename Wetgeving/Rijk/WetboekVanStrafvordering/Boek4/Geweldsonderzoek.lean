import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Uitdrukkingen

/-!
# Wetboek van Strafvordering, Boek 4, titel IIIa: onderzoek naar gebruik van geweld door ambtenaren (art. 511a–511ac)

Bron: BWBR0001903, toestand 2024-01-01_0, geldend op 9 februari 2024.
-/

namespace Wetgeving.WetboekVanStrafvordering

/-- Wie geweld gebruikte (art. 511a lid 1 en 511ac). -/
@[artikel "511a" 1, artikel "511ac"]
inductive Geweldgebruiker where
  /-- Bevoegd volgens art. 7 Politiewet 2012 of art. 6 Wet op de bijzondere opsporingsdiensten. -/
  | ambtenaarMetGeweldsbevoegdheid
  /-- Een buitenlandse ambtenaar die hier rechtmatig optreedt en geweld mag gebruiken. -/
  | buitenlandseAmbtenaar
  | ander
  deriving DecidableEq, Repr

/-- Art. 511a lid 1 en 2: kan de officier een feitenonderzoek bevelen? Het gaat om de vraag of de geweldsinstructie is gevolgd; de ambtenaar hoort van
het bevel. -/
@[artikel "511a" 1, artikel "511a" 2, artikel "511a" 3, artikel "511a" 4, artikel "511ac"]
def Geweldgebruiker.feitenonderzoek (inFunctie : Bool) (g : Geweldgebruiker) : Bool := inFunctie && g != .ander

/-- **In het feitenonderzoek is de agent geen verdachte**: de bevoegdheden van art. 511aa richten zich niet tegen hem met een uitleverings- of
verstrekkingsbevel, en hij krijgt geen verdachtenrechten uit deze titel. -/
@[artikel "511aa" 2]
def art511aa_bevelAan (betrokkenAmbtenaar : Bool) : Bool := !betrokkenAmbtenaar

/-- De inzet van een bevoegdheid in het feitenonderzoek (art. 511aa lid 3). -/
@[artikel "511aa" 3]
structure Bevoegdheidsinzet where
  letselOfDood : Bool
  redelijkeVerhouding : Bool
  minderIngrijpendMogelijk : Bool
  deriving DecidableEq, Repr

/-- Art. 511aa lid 1 en 3: mag de bevoegdheid worden gebruikt? Alleen bij letsel of dood, evenredig en als het niet minder ingrijpend kan. Beslag alleen
om de waarheid aan de dag te brengen. -/
@[artikel "511aa" 1, artikel "511aa" 3]
def Bevoegdheidsinzet.toegestaan (i : Bevoegdheidsinzet) : Bool := i.letselOfDood && i.redelijkeVerhouding && !i.minderIngrijpendMogelijk

/-- **Een schot dat mist kan wel worden onderzocht, maar zonder dwangmiddelen**, zoals camerabeelden vorderen. -/
theorem art511aa_misschot (r m : Bool) : Geweldgebruiker.ambtenaarMetGeweldsbevoegdheid.feitenonderzoek true = true ∧
    (⟨false, r, m⟩ : Bevoegdheidsinzet).toegestaan = false := by cases r <;> cases m <;> decide

/-- Art. 511ab: op basis van het onderzoek beslist de officier over het vervolg; de ambtenaar hoort het onverwijld schriftelijk. -/
@[artikel "511ab" 1, artikel "511ab" 2]
def art511ab_meegedeeld (beslist schriftelijk onverwijld : Bool) : Bool := !beslist || (schriftelijk && onverwijld)

end Wetgeving.WetboekVanStrafvordering
