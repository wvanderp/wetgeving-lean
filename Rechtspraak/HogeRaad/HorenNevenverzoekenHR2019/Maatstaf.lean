import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H07.Bezwaar

/-!
# HR 25 oktober 2019: wanneer is aan een bezwaar volledig tegemoetgekomen?

Bron: [ECLI:NL:HR:2019:1619](https://uitspraken.rechtspraak.nl/details?id=ECLI:NL:HR:2019:1619), over een naheffingsaanslag
bpm. Art. 7:3 onder e Awb zegt niet of "het bezwaar" ook bijkomende verzoeken omvat, zoals een kostenvergoeding.
-/

namespace Rechtspraak.HorenNevenverzoekenHR2019

open Wetgeving Awb

/-- Waarover het bestuursorgaan in bezwaar beslist. -/
@[overweging "2.4"]
structure Tegemoetkoming where
  /-- Aan het bezwaar tegen het primaire besluit is volledig tegemoetgekomen. -/
  primairBesluit : Bool
  /-- Aan alle bijkomende verzoeken (kosten, immateriële schade) is volledig voldaan. -/
  nevenverzoeken : Bool
  deriving DecidableEq, Repr

/-- Rov. 2.4: bijkomende verzoeken "behoren niet tot de grondslag van het bezwaar tegen het primaire besluit". -/
@[overweging "2.4"]
def volledigAanBezwaar (t : Tegemoetkoming) : Bool := t.primairBesluit

/-- Rov. 2.4: de hoorplicht van art. 7:2 en 7:3 onder e Awb, met deze uitleg. Aangenomen is dat de andere gronden van
art. 7:3 niet spelen. -/
@[overweging "2.4"]
def moetHoren (t : Tegemoetkoming) (anderenGeschaad : Bool) : Bool :=
  art7_2_horen { volledigTegemoet := volledigAanBezwaar t, anderenGeschaad }

/-- Rov. 2.5: is het besluit vernietigd, dan hoeft er niet te worden gehoord over de bijkomende verzoeken. -/
@[overweging "2.5"]
theorem nietHoren_overNevenverzoeken (neven : Bool) : moetHoren ⟨true, neven⟩ false = false := rfl

end Rechtspraak.HorenNevenverzoekenHR2019
