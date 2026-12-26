import Basis.Verwijzing
import Wetgeving.Rijk.Scheepvaartverkeerswet.H01.Begrippen
import Wetgeving.Provincie.ZuidHolland.ZuidHollandseOmgevingsverordening.H02.Locaties

/-!
# Verordening nautisch beheer Zuid-Holland 2022

Bron: CVDR703364 versie 1, in werking op 1 januari 2024, tegelijk met de Zuid-Hollandse
Omgevingsverordening (art. 11). Voor APV 2:23 lid 2 (veiligheid op het ijs).
-/

namespace Wetgeving.VerordeningNautischBeheerZuidHolland2022

open ZuidHollandseOmgevingsverordening (Vaarwegnummer art2_4_provincialeVaarweg)

/-- Art. 3: van toepassing op provinciale en regionale vaarwegen (bijlage VII bij de
omgevingsverordening, lijst A.1 en A.2), behalve de Amstel (nummer A-11). `none`: water dat niet
op de lijst staat. -/
@[artikel "3"]
def art3_vanToepassing (v : Option Vaarwegnummer) : Bool := v.any (· != .a 11)

/-- Art. 4 lid 1: de vaarwegbeheerder is nautisch beheerder. Hier alleen uitgewerkt voor de
provinciale vaarwegen en de twee vaarwegen van waterschap Hollandse Delta (B-7 en B-8); `none`
voor de andere. Het overgangsrecht van art. 10 lid 1 (een aanwijzing uit 1992) gaat voor en is
invoer: `aanwijzing1992`. -/
@[artikel "4" 1]
def art4_nautischBeheerder (v : Vaarwegnummer)
    (aanwijzing1992 : Option Scheepvaartverkeerswet.BevoegdGezag := none) :
    Option Scheepvaartverkeerswet.BevoegdGezag :=
  if !art3_vanToepassing (some v) then none
  else if art2_4_provincialeVaarweg v then
    Scheepvaartverkeerswet.art2_bevoegdGezag .provincie {}
  else if v == .b 7 || v == .b 8 then
    Scheepvaartverkeerswet.art2_bevoegdGezag .waterschap
      { waterschapsweg := some (aanwijzing1992.getD .dagelijksBestuurWaterschap) }
  else none

/-- Gedrag op een vaarweg, voor zover van belang voor de verordening of voor APV 2:23. -/
inductive Gedrag where
  /-- Art. 6 lid 1: varen met een schip dat niet aan de toelatingsregels voldoet. -/
  | nietToegelatenSchip
  /-- Art. 7: een brug of sluis bedienen buiten de vastgestelde tijden. -/
  | bedieningBuitenTijden
  /-- APV 2:23 lid 1 onder a: een ijsvlakte beschadigen, verontreinigen of versperren. -/
  | ijsvlakte
  /-- APV 2:23 lid 1 onder b: een baken of ander veiligheidsvoorwerp op het ijs verstoren. -/
  | baken
  deriving DecidableEq, Repr

/-- **Koppelpunt APV 2:23 lid 2.** De verordening zelf voorziet in de situatie. Zij regelt schepen
op provinciale vaarwegen (art. 6) en bedieningstijden (art. 7), maar geen ijs. Regels *krachtens*
art. 4 lid 2 en 3 tellen niet mee: de APV zegt "voorzien door", niet "bij of krachtens". -/
@[artikel "6"]
def art6_art7_voorziet (v : Option Vaarwegnummer) : Gedrag → Bool
  | .nietToegelatenSchip => art3_vanToepassing v && v.any art2_4_provincialeVaarweg
  | .bedieningBuitenTijden => art3_vanToepassing v
  | .ijsvlakte | .baken => false

/-- De verwijzing in APV 2:23 lid 2 naar deze verordening heeft geen gevolg: op geen enkele
vaarweg voorziet zij in gedrag op het ijs. -/
theorem art6_art7_geen_ijs (v : Option Vaarwegnummer) :
    art6_art7_voorziet v .ijsvlakte = false ∧ art6_art7_voorziet v .baken = false := ⟨rfl, rfl⟩

/-- **De nautisch beheerder is het bevoegd gezag van de Scheepvaartverkeerswet.** Op de provinciale vaarwegen zijn dat gedeputeerde staten, op het
Voedingskanaal (B-7) en het Brielse Meer (B-8) het dagelijks bestuur van het waterschap, behoudens een aanwijzing uit 1992. Op de Amstel (A-11) wijst de
verordening niemand aan. -/
theorem art4_beheerderIsBevoegdGezag (n : Nat) (h : 1 ≤ n ∧ n ≤ 10) :
    art4_nautischBeheerder (.a n) = Scheepvaartverkeerswet.art2_bevoegdGezag .provincie {} ∧
      art4_nautischBeheerder (.b 7) = some .dagelijksBestuurWaterschap ∧ art4_nautischBeheerder (.b 8) = some .dagelijksBestuurWaterschap ∧
      art4_nautischBeheerder (.a 11) = none := by
  refine ⟨?_, by decide, by decide, by decide⟩
  have h1 : (Vaarwegnummer.a n != .a 11) = true := by simp; omega
  simp [art4_nautischBeheerder, art3_vanToepassing, h1, art2_4_provincialeVaarweg, h.1, show n ≤ 11 by omega]

end Wetgeving.VerordeningNautischBeheerZuidHolland2022
