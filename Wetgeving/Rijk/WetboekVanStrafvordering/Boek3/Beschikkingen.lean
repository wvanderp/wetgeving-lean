import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Uitdrukkingen

/-!
# Wetboek van Strafvordering, Boek 3, titel IV: beroep van beschikkingen en bezwaarschriften (art. 445–448)

Bron: BWBR0001903, toestand 2024-01-01_0, geldend op 9 februari 2024.
-/

namespace Wetgeving.WetboekVanStrafvordering

/-- Art. 445: tegen beschikkingen staat alleen een rechtsmiddel open waar het wetboek dat bepaalt. -/
@[artikel "445"]
def art445_openstaand (inWetboekBepaald : Bool) : Bool := inWetboekBepaald

/-- Het beroep van het openbaar ministerie tegen een afgewezen vordering (art. 446). -/
@[artikel "446" 1, artikel "446" 2]
inductive BeroepOM where
  | hogerBeroep
  | cassatie
  deriving DecidableEq, Repr

/-- Art. 446 lid 1 en 2: welk beroep heeft het openbaar ministerie als een vordering is afgewezen? Hoger beroep; cassatie als de hoofdzaak geen hoger
beroep kent of al in hoogste aanleg is beslist. -/
@[artikel "446" 1, artikel "446" 2]
def art446_beroep (vorderingAfgewezen bijzondereRegeling hoofdzaakAppellabel hoogsteAanleg : Bool) : Option BeroepOM :=
  if !vorderingAfgewezen || bijzondereRegeling then none
  else if hoofdzaakAppellabel && !hoogsteAanleg then some .hogerBeroep else some .cassatie

/-- Art. 446 lid 1–3: de laatste dag: veertien dagen; er wordt zo spoedig mogelijk beslist. -/
@[artikel "446" 1, artikel "446" 2, artikel "446" 3]
def art446_beroepTot (beschikking : Dag) : Dag := uitersteDag beschikking 14

/-- **Het openbaar ministerie heeft een algemeen beroepsrecht tegen afwijzingen, de verdachte niet**: voor hem geldt de hoofdregel van art. 445 en moet
elke mogelijkheid apart in de wet staan. -/
theorem art446_eenzijdig : art446_beroep true false true false = some .hogerBeroep ∧ art445_openstaand false = false := by decide

/-- Art. 447 lid 4 en 5: de laatste dag voor de cassatieschriftuur bij een beschikking: een maand, voor beide partijen, op straffe van
niet-ontvankelijkheid. `aangezegd`: verzonden aan het openbaar ministerie of betekend aan de verdachte. -/
@[artikel "447" 1, artikel "447" 2, artikel "447" 3, artikel "447" 4, artikel "447" 5, artikel "447" 6, artikel "447" 7]
def art447_schriftuurTot (aangezegd : Dag) : Dag := uitersteDag aangezegd (art136_maand 1)

/-- Art. 448: afwijzen, of bevelen wat had moeten gebeuren; bij gegrond beroep tegen de rechter-commissaris kan een ander worden aangewezen. -/
@[artikel "448" 1, artikel "448" 2]
def art448_andereRC (tegenRC gegrond : Bool) : Bool := tegenRC && gegrond

end Wetgeving.WetboekVanStrafvordering
