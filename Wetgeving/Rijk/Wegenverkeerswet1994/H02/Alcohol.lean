import Basis.Verwijzing

/-!
# Wegenverkeerswet 1994, art. 8: rijden na het drinken

Bron: BWBR0006622, toestand 1 september 2026. <https://wetten.overheid.nl/BWBR0006622/2026-09-01>

Uitgewerkt zijn lid 1 tot en met 4 en 6, voor alcohol. Lid 5 (drugs en combinaties) ontbreekt. Een fiets is ook een voertuig.
-/

namespace Wetgeving.Wegenverkeerswet1994

/-- De uitslag van een onderzoek (art. 8 lid 2 en 3). -/
@[artikel "8" 2]
structure Art8_Uitslag where
  /-- Microgram alcohol per liter uitgeademde lucht. -/
  adem : Option Nat := none
  /-- Honderdsten milligram alcohol per milliliter bloed: 0,5 is 50. -/
  bloed : Option Nat := none
  deriving DecidableEq, Repr

/-- Het rijbewijs, voor zover lid 3 het nodig heeft. -/
@[artikel "8" 3]
structure Art8_Rijbewijs where
  /-- De leeftijd en het aantal volle jaren sinds het eerste rijbewijs. -/
  leeftijdEerste : Nat
  jarenSindsEerste : Nat
  /-- Het eerste rijbewijs was voor categorie AM (bromfiets) of T (trekker). -/
  eersteWasAMofT : Bool := false
  /-- Hetzelfde voor het eerste rijbewijs B, als dat er is. -/
  categorieB : Option (Nat × Nat) := none
  deriving DecidableEq, Repr

/-- Art. 8 lid 3 onder 1° tot en met 3°: een beginnende bestuurder. -/
@[artikel "8" 3]
def art8_lid3_beginner (r : Art8_Rijbewijs) : Bool :=
  (r.eersteWasAMofT && decide (r.leeftijdEerste < 18) && decide (r.jarenSindsEerste < 7)) ||
    (decide (18 ≤ r.leeftijdEerste) && decide (r.jarenSindsEerste < 5)) ||
    r.categorieB.any fun (leeftijd, jaren) => decide (leeftijd < 18) && decide (jaren < 5)

/-- Een bestuurder. -/
@[artikel "8"]
structure Art8_Bestuurder where
  /-- Een motorrijtuig waarvoor een rijbewijs nodig is. Een fiets of e-bike is dat niet. -/
  rijbewijsNodig : Bool
  rijbewijs : Option Art8_Rijbewijs := none
  uitslag : Art8_Uitslag := {}
  /-- Lid 1 (open norm): zo onder invloed dat behoorlijk besturen niet meer lukt. -/
  nietInStaat : Bool := false
  deriving DecidableEq, Repr

/-- Art. 8 lid 3 en 4: de lage grens geldt voor beginners en voor wie zonder rijbewijs rijdt. -/
@[artikel "8" 3, artikel "8" 4]
def art8_lageGrens (b : Art8_Bestuurder) : Bool :=
  b.rijbewijsNodig && b.rijbewijs.all art8_lid3_beginner

/-- Art. 8 lid 2 en 3: de grens in adem en in bloed. -/
@[artikel "8" 2, artikel "8" 3]
def art8_grens (b : Art8_Bestuurder) : Nat × Nat := if art8_lageGrens b then (88, 20) else (220, 50)

/-- Art. 8 lid 1 tot en met 4: mag deze bestuurder niet rijden? -/
@[artikel "8" 1, artikel "8" 2, artikel "8" 3, artikel "8" 4]
def art8_verboden (b : Art8_Bestuurder) : Bool :=
  b.nietInStaat || b.uitslag.adem.any (fun a => decide ((art8_grens b).1 < a)) ||
    b.uitslag.bloed.any fun a => decide ((art8_grens b).2 < a)

/-- Art. 8 lid 6: iemand laten rijden van wie je weet of moet weten dat die niet mag rijden. -/
@[artikel "8" 6]
def art8_lid6_verboden (b : Art8_Bestuurder) (motorrijtuig weetOfMoetWeten : Bool) : Bool :=
  motorrijtuig && weetOfMoetWeten && art8_verboden b

/-- Je auto of scooter uitlenen aan iemand die te veel op heeft, is even verboden als zelf rijden, als je het weet of had moeten weten. Een fiets
uitlenen valt er niet onder: dat is geen motorrijtuig. -/
theorem art8_lid6_uitlenen (b : Art8_Bestuurder) (weet : Bool) :
    art8_lid6_verboden b true weet = (weet && art8_verboden b) ∧ art8_lid6_verboden b false weet = false := by
  simp [art8_lid6_verboden]

/-- **Ook op de fiets geldt een grens, maar nooit de lage.** Voor elke fietser is de grens 220 microgram in adem, ook met een vers
rijbewijs. -/
theorem art8_fiets (r : Option Art8_Rijbewijs) (a : Nat) :
    art8_verboden { rijbewijsNodig := false, rijbewijs := r, uitslag := { adem := some a } } = decide (220 < a) := by
  simp [art8_verboden, art8_grens, art8_lageGrens]

/-- Wie op zijn achttiende het eerste rijbewijs haalde, mag vijf jaar lang niet boven 88 microgram komen. Daarna is de grens 220. -/
theorem art8_beginner (jaren a : Nat) :
    art8_verboden { rijbewijsNodig := true, rijbewijs := some { leeftijdEerste := 18, jarenSindsEerste := jaren }
                    uitslag := { adem := some a } } = decide ((if jaren < 5 then 88 else 220) < a) := by
  by_cases h : jaren < 5 <;> simp [art8_verboden, art8_grens, art8_lageGrens, art8_lid3_beginner, h]

end Wetgeving.Wegenverkeerswet1994
