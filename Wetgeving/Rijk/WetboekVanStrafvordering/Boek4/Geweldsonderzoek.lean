import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Uitdrukkingen

/-!
# Wetboek van Strafvordering, Boek 4, titel IIIa: onderzoek naar gebruik van geweld door ambtenaren (art. 511a–511ac)

Bron: BWBR0001903, toestand van 1 juli 2026.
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

/-- Art. 511aa lid 1: de bevoegdheden van de officier, of van de (hulp)officier of opsporingsambtenaar als het artikel die aanwijst. Sinds 1 juli 2025 horen
camerabeelden (126nda) en gevoelige gegevens (126nf) erbij. -/
@[artikel "511aa" 1]
def art511aa_officier : List String :=
  ["61a", "96", "96a", "96b", "96c", "97", "99", "124", "125", "125i", "126nc", "126nd", "126nda", "126nf", "150", "151"]

/-- Art. 511aa lid 1: de rechter-commissaris kan doorzoeken en brieven en stukken laten uitleveren (art. 104–110) en sinds 1 juli 2025 een deskundige benoemen
(art. 227), dat laatste ook ambtshalve of op verzoek van de verdachte. -/
@[artikel "511aa" 1]
def art511aa_rechterCommissaris (artikel : Nat) (opVordering : Bool) : Bool :=
  if artikel = 227 then true else opVordering && decide (104 ≤ artikel) && decide (artikel ≤ 110)

/-- **Alleen voor een deskundige heeft de rechter-commissaris de officier niet nodig.** -/
theorem art511aa_zonderOfficier (a : Nat) : art511aa_rechterCommissaris a false = true ↔ a = 227 := by simp [art511aa_rechterCommissaris]

/-- Art. 511aa lid 2: de bevelen en vorderingen die niet aan de betrokken ambtenaar zelf worden gericht. -/
@[artikel "511aa" 2]
def art511aa_nietAanAmbtenaar : List String := ["96a", "105", "126nc", "126nd", "126nda", "126nf"]

/-- **In het feitenonderzoek hoeft de ambtenaar niet aan zijn eigen onderzoek mee te werken**: elke vordering van gegevens uit lid 1 staat ook in lid 2. Hij
is dan geen verdachte en krijgt geen verdachtenrechten uit deze titel. -/
theorem art511aa_geenVorderingAanHem :
    (art511aa_officier.filter (·.startsWith "126n")).all art511aa_nietAanAmbtenaar.contains = true := by decide +kernel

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
