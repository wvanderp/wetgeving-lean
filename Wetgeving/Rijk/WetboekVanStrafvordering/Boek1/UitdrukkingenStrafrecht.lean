import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.Strafbepaling
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Uitdrukkingen

/-!
# Wetboek van Strafvordering, art. 129, 136b en 138d: begrippen uit het Wetboek van Strafrecht

Bron: BWBR0001903, toestand 2024-01-01_0, geldend op 9 februari 2024.

Hier staat ook de verdenking: een feit met zijn plaats in het Wetboek van Strafrecht en het oogmerk van de dader, zodat volgt
of het een terroristisch misdrijf is.
-/

namespace Wetgeving.WetboekVanStrafvordering

open Wetgeving.WetboekVanStrafrecht (Artikelnr Wetsplaats Oogmerk Strafbepaling Gelijkstelling)

/-- Art. 129: "misdrijf" omvat ook medeplichtigheid, poging en voorbereiding, tenzij het tegendeel volgt: hetzelfde als art. 78
Sr. -/
@[artikel "129"]
def art129_omvat (tegendeelVolgt : Bool) (g : Gelijkstelling) : Bool := WetboekVanStrafrecht.art78_omvat tegendeelVolgt g

/-- Art. 136b lid 1: een Nederlands schip is wat art. 86 Sr daaronder verstaat. -/
@[artikel "136b" 1]
def art136b_nederlandsSchip (vaartuig alsZeeschipAangemerkt : Bool) : Bool :=
  WetboekVanStrafrecht.art86_nederlandsSchip vaartuig alsZeeschipAangemerkt

/-- Art. 138d: een terroristisch misdrijf is wat art. 83 Sr daaronder verstaat. -/
@[artikel "138d"]
def art138d_terroristischMisdrijf (p : Wetsplaats) (o : Oogmerk) : Bool := WetboekVanStrafrecht.terroristischMisdrijf p o

/-- Een artikelnummer als tekst, zoals in art. 67 lid 1 onder b. -/
def artikeltekst (a : Artikelnr) : String :=
  let letter (n : Nat) := if n == 0 then "" else String.singleton (Char.ofNat ('a'.toNat + n - 1))
  let t := a.toevoeging
  toString a.nummer ++
    if t < 1000 then letter (t / 30) ++ letter (t % 30)
    else (WetboekVanStrafrecht.Notatie.latijn[(t - 2) / 1000 - 1]?).getD "" ++
      if (t - 2) % 1000 == 0 then "" else "." ++ toString ((t - 2) % 1000)

example : [sr!"300", sr!"138ab", sr!"417bis", sr!"420quater.1"].map artikeltekst = ["300", "138ab", "417bis", "420quater.1"] := by
  decide

/-- Het feit bij een strafbepaling uit Boek 2 van het Wetboek van Strafrecht. -/
def Feit.van (b : Strafbepaling) : Feit :=
  { plaats := .strafrecht (artikeltekst b.plaats.artikel) (if b.plaats.lid == 0 then none else some b.plaats.lid), straf := b.straf }

/-- Een verdenking van een misdrijf uit het Wetboek van Strafrecht. -/
structure Verdenking where
  bepaling : Strafbepaling
  oogmerk : Oogmerk := {}
  /-- Art. 67 lid 3: uit feiten of omstandigheden blijkt van ernstige bezwaren. -/
  ernstigeBezwaren : Bool := true
  deriving DecidableEq, Repr

def Verdenking.feit (v : Verdenking) : Feit := .van v.bepaling

/-- Betreft de verdenking een terroristisch misdrijf? -/
@[artikel "138d"]
def Verdenking.terroristisch (v : Verdenking) : Bool := art138d_terroristischMisdrijf v.bepaling.plaats v.oogmerk

end Wetgeving.WetboekVanStrafvordering
