import Wetgeving.Rijk.Kieswet.HB.Kiesrecht

/-!
# Kieswet, hoofdstuk Y: wie in het Europees Parlement kan, en waar iemand stemt

Bron: BWBR0004627, toestand 20 juni 2023 (zie `HA/Begrippen.lean`).

Art. Y 2 verklaart de regels voor de Tweede Kamer van overeenkomstige toepassing. De afwijkingen staan bij het onderwerp:
kiesrecht en registratie in `HB` en `HD`, aanduidingen in `HG`, lijsten in `HH` en `HI`, zetels en voorkeurdrempel in `HP`.
-/

namespace Wetgeving.Kieswet

/-- Wat voor het passief kiesrecht moet vaststaan. De vereisten van art. 56 Grondwet (Nederlander, achttien, niet uitgesloten)
zijn samengevat in `voldoetArt56Grondwet`. -/
structure KandidaatEuropa where
  nederlander : Bool
  voldoetArt56Grondwet : Bool := false
  onderdaanAndereLidstaat : Bool := false
  woontInEuropeesNederland : Bool := false
  achttien : Bool := false
  uitgeslotenInNederland : Bool := false
  uitgeslotenInLidstaat : Bool := false
  deriving DecidableEq, Repr

/-- Art. Y 4: wie lid van het Europees Parlement kan zijn. -/
@[artikel "Y 4"]
def art_Y4_kanLidZijn (k : KandidaatEuropa) : Bool :=
  if k.nederlander then k.voldoetArt56Grondwet
  else k.onderdaanAndereLidstaat && k.woontInEuropeesNederland && k.achttien && !k.uitgeslotenInNederland &&
    !k.uitgeslotenInLidstaat

vereist Grondwet art "56" voor art_Y4_kanLidZijn omdat "vereisten voor het lidmaatschap van de Staten-Generaal"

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
