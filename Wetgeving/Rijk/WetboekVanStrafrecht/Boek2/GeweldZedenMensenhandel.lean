import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Straffen

/-!
# Wetboek van Strafrecht, Boek 2: gewelds- en zedendelicten en mensenhandel

Bron: BWBR0001854, toestand 2024-01-01_0, geldend op 9 februari 2024 (dus vóór de Wet seksuele
misdrijven). APV 3:7 lid 1 onder c en 3:9 lid 2 onder h noemen "een gewelds- of zedendelict of
mensenhandel".

Het wetboek definieert "geweldsdelict" en "zedendelict" niet. Interpretatiekeuzes:

* zedendelict: een strafbepaling uit Titel XIV, "Misdrijven tegen de zeden";
* geweldsdelict: een misdrijf tegen het leven (art. 287–291), mishandeling (Titel XX) of een misdrijf
  waarvan de omschrijving geweld eist; noemt een artikel geweld als één van meer middelen, dan moet
  geweld of bedreiging met geweld bewezen zijn;
* mensenhandel: art. 273f, dat het feit zelf zo noemt.
-/

namespace Wetgeving.WetboekVanStrafrecht

/-- Een artikel van Boek 2: nummer en eventuele letter. -/
structure Boek2Artikel where
  nummer : Nat
  letter : Option Char := none
  deriving DecidableEq, Repr

/-- Een bewezen verklaard misdrijf uit Boek 2. -/
structure BewezenMisdrijf where
  artikel : Boek2Artikel
  /-- Geweld of bedreiging met geweld is bewezen. Art. 81: iemand bewusteloos of onmachtig maken
  staat gelijk met geweld. -/
  geweldOfBedreiging : Bool := false
  deriving DecidableEq, Repr

/-- De strafbepalingen van Titel XIV. Art. 248, 251 (verhoging, bijkomende straf) en 250a (vervallen)
stellen geen eigen feit strafbaar. -/
def titelXIV : List Boek2Artikel :=
  [⟨239, none⟩, ⟨240, none⟩, ⟨240, some 'a'⟩, ⟨240, some 'b'⟩, ⟨240, some 'c'⟩, ⟨242, none⟩, ⟨243, none⟩,
   ⟨244, none⟩, ⟨245, none⟩, ⟨246, none⟩, ⟨247, none⟩, ⟨248, some 'a'⟩, ⟨248, some 'b'⟩, ⟨248, some 'c'⟩,
   ⟨248, some 'd'⟩, ⟨248, some 'e'⟩, ⟨248, some 'f'⟩, ⟨249, none⟩, ⟨250, none⟩, ⟨252, none⟩, ⟨253, none⟩,
   ⟨254, none⟩, ⟨254, some 'a'⟩]

/-- Zedendelict: een misdrijf uit Titel XIV. -/
def BewezenMisdrijf.zedendelict (m : BewezenMisdrijf) : Bool := titelXIV.contains m.artikel

/-- Misdrijven die naar hun omschrijving altijd geweld tegen personen of goederen zijn: art. 117b, 141,
287–291, 300–303, 306, 382 en 385d. -/
def altijdGeweld : List Boek2Artikel :=
  [⟨117, some 'b'⟩, ⟨141, none⟩, ⟨287, none⟩, ⟨288, none⟩, ⟨288, some 'a'⟩, ⟨289, none⟩, ⟨290, none⟩, ⟨291, none⟩,
   ⟨300, none⟩, ⟨301, none⟩, ⟨302, none⟩, ⟨303, none⟩, ⟨306, none⟩, ⟨382, none⟩,
   ⟨385, some 'd'⟩]

/-- Misdrijven waarvan (bedreiging met) geweld een bestanddeel of een van de middelen is. Art. 95–125
beschermen vergaderingen van staatsorganen en verkiezingen. Gelegenheid geven tot geweld (art. 141a)
en opruiing daartoe (art. 131, 132, 137d en 137e) tellen niet mee: daar is het geweld van een ander. -/
def mogelijkGeweld : List Boek2Artikel :=
  [⟨95, none⟩, ⟨95, some 'a'⟩, ⟨121, none⟩, ⟨121, some 'a'⟩, ⟨123, none⟩, ⟨123, some 'a'⟩,
   ⟨124, some 'a'⟩, ⟨125, none⟩,
   ⟨143, none⟩, ⟨145, none⟩, ⟨179, none⟩, ⟨180, none⟩, ⟨242, none⟩, ⟨246, none⟩, ⟨248, some 'f'⟩,
   ⟨252, none⟩, ⟨273, some 'f'⟩, ⟨279, none⟩, ⟨281, none⟩, ⟨284, none⟩, ⟨285, none⟩, ⟨312, none⟩,
   ⟨317, none⟩, ⟨381, none⟩, ⟨385, some 'a'⟩, ⟨385, some 'b'⟩, ⟨395, none⟩]

/-- Geweldsdelict (interpretatie, zie boven). -/
def BewezenMisdrijf.geweldsdelict (m : BewezenMisdrijf) : Bool :=
  altijdGeweld.contains m.artikel || (mogelijkGeweld.contains m.artikel && m.geweldOfBedreiging)

/-- Mensenhandel: art. 273f. -/
def BewezenMisdrijf.mensenhandel (m : BewezenMisdrijf) : Bool := m.artikel == ⟨273, some 'f'⟩

/-- Koppelpunt voor APV 3:7 lid 1 onder c en 3:9 lid 2 onder h. -/
def BewezenMisdrijf.geweldZedenOfMensenhandel (m : BewezenMisdrijf) : Bool :=
  m.geweldsdelict || m.zedendelict || m.mensenhandel

/-- Mishandeling telt altijd, dwang (art. 284) alleen met geweld of bedreiging daarmee, en diefstal
(art. 310) niet. -/
example : BewezenMisdrijf.geweldZedenOfMensenhandel ⟨⟨300, none⟩, false⟩ = true ∧
    BewezenMisdrijf.geweldZedenOfMensenhandel ⟨⟨284, none⟩, false⟩ = false ∧
    BewezenMisdrijf.geweldZedenOfMensenhandel ⟨⟨284, none⟩, true⟩ = true ∧
    BewezenMisdrijf.geweldZedenOfMensenhandel ⟨⟨310, none⟩, false⟩ = false := by decide

/-- Mensenhandel zonder geweld (bijvoorbeeld door misleiding) is geen gewelds- of zedendelict. De APV
moet het dus apart noemen. -/
theorem mensenhandel_apartNodig :
    BewezenMisdrijf.geweldsdelict ⟨⟨273, some 'f'⟩, false⟩ = false ∧
    BewezenMisdrijf.zedendelict ⟨⟨273, some 'f'⟩, false⟩ = false ∧
    BewezenMisdrijf.geweldZedenOfMensenhandel ⟨⟨273, some 'f'⟩, false⟩ = true := by decide

end Wetgeving.WetboekVanStrafrecht
