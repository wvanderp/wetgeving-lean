import Wetgeving.Rijk.Grondwet.H03.Samenstelling
import Wetgeving.Rijk.Kieswet.HB.Kiesrecht

/-!
# Kieswet, hoofdstuk Y: wie in het Europees Parlement kan, en waar iemand stemt

Bron: BWBR0004627, toestand 1 oktober 2026 (zie `HA/Begrippen.lean`).

Art. Y 2 verklaart de regels voor de Tweede Kamer van overeenkomstige toepassing. De afwijkingen staan bij het onderwerp:
kiesrecht en registratie in `HB` en `HD`, aanduidingen in `HG`, lijsten in `HH` en `HI`, zetels en voorkeurdrempel in `HP`.
-/

namespace Wetgeving.Kieswet

/-- Wat voor het passief kiesrecht moet vaststaan. -/
structure KandidaatEuropa where
  nederlander : Bool
  onderdaanAndereLidstaat : Bool := false
  woontInEuropeesNederland : Bool := false
  achttien : Bool := false
  uitgeslotenInNederland : Bool := false
  uitgeslotenInLidstaat : Bool := false
  deriving DecidableEq, Repr

/-- Art. Y 4: wie lid van het Europees Parlement kan zijn. Voor een Nederlander gelden de vereisten van art. 56 Grondwet. -/
@[artikel "Y 4"]
def art_Y4_kanLidZijn (k : KandidaatEuropa) : Bool :=
  if k.nederlander then Grondwet.art56_kanLidZijn k.nederlander k.achttien k.uitgeslotenInNederland
  else k.onderdaanAndereLidstaat && k.woontInEuropeesNederland && k.achttien && !k.uitgeslotenInNederland &&
    !k.uitgeslotenInLidstaat

/-- Een Nederlander en een burger van een andere lidstaat moeten allebei achttien zijn en in Nederland kiesrecht hebben. Uitsluiting
in een andere lidstaat telt alleen voor de tweede. -/
theorem art_Y4_gedeeldeEisen (k : KandidaatEuropa) (h : art_Y4_kanLidZijn k = true) :
    k.achttien = true ∧ k.uitgeslotenInNederland = false := by
  revert h
  cases hn : k.nederlander <;> simp [art_Y4_kanLidZijn, Grondwet.art56_kanLidZijn, hn] <;> intros <;> simp_all

/-- Art. Y 31: een burger van een andere lidstaat stemt hier of daar, niet allebei. Doet hij beide, dan is dat strafbaar (art.
Z 8a). -/
@[artikel "Y 31"]
def art_Y31_toegestaan (stemtInNederland stemtInLidstaat : Bool) : Bool := !(stemtInNederland && stemtInLidstaat)

/-- Art. Y 38 lid 2: vijf werkdagen om een verklaring aan de andere lidstaat door te sturen. -/
@[artikel "Y 38" 2]
def art_Y38_lid2_werkdagen : Nat := 5

/-- Art. Y 26 en Y 30: aan wie de voorzitter van de Tweede Kamer meldt. -/
@[artikel "Y 26", artikel "Y 30"]
inductive OntvangerEuropa where
  | voorzitterEuropeesParlement | benoemde | voorzitterCentraalStembureau
  deriving DecidableEq, Repr

/-- Art. Y 26, Y 28 en Y 30: de kennisgevingen bij toelating, verlies van een vereiste, en ontslag of overlijden. -/
@[artikel "Y 26", artikel "Y 28", artikel "Y 30"]
def art_Y26_kennisgevingen (bijToelating verliesVereiste : Bool) : List OntvangerEuropa :=
  if bijToelating then [.voorzitterEuropeesParlement, .benoemde]
  else if verliesVereiste then [.voorzitterEuropeesParlement, .voorzitterCentraalStembureau]
  else [.voorzitterCentraalStembureau]

end Wetgeving.Kieswet
