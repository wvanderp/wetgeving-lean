import Basis.Verwijzing
import Wetgeving.Rijk.Winkeltijdenwet.H01.Verboden

/-!
# Verordening Winkeltijden Nissewaard 2021, art. 1: begripsbepalingen

Bron: CVDR656966 versie 1, vastgesteld door de raad op 31 maart 2021, in werking vanaf
24 april 2021 en geldend op de peildatum 9 februari 2024.
<https://lokaleregelgeving.overheid.nl/CVDR656966/1>

Aanhef: "gelet op artikel 3 van de Winkeltijdenwet en artikel 149 van de Gemeentewet".
De verordening is doorlopend genummerd (art. 1–8); alles staat in `H01`.
-/

namespace Wetgeving.WinkeltijdenNissewaard

open Wetgeving.Winkeltijdenwet (Feestdag Tijdstip)

/-- Art. 1 onder "De wet": de Winkeltijdenwet. -/
@[artikel "1"]
def art1_deWet : String := "Winkeltijdenwet"

/-- Art. 1 onder "Feestdagen": "Nieuwjaarsdag, Goede vrijdag na 19.00 uur, tweede Paasdag,
4 mei na 19.00 uur, Hemelvaartsdag, tweede Pinksterdag, 24 december na 19.00 uur en eerste en
tweede Kerstdag". Per dag de minuut vanaf wanneer het een feestdag is; eigen opsomming, los van
de wet, zodat `art1_feestdag_eq_wet` iets zegt. -/
@[artikel "1"]
def art1_feestdagVanaf : Feestdag → Nat
  | .nieuwjaarsdag => 0
  | .goedeVrijdag => 19 * 60
  | .tweedePaasdag => 0
  | .vierMei => 19 * 60
  | .hemelvaartsdag => 0
  | .tweedePinksterdag => 0
  | .vierentwintigDecember => 19 * 60
  | .eersteKerstdag => 0
  | .tweedeKerstdag => 0

/-- Art. 1: het tijdstip valt op een feestdag in de zin van de verordening. -/
@[artikel "1"]
def art1_feestdag (t : Tijdstip) : Bool :=
  t.feestdagen.any fun f => decide (art1_feestdagVanaf f ≤ t.minuut)

/-- De feestdagen van de verordening zijn precies de dagen en tijden van Wtw art. 2 lid 1
onder b. -/
theorem art1_feestdagVanaf_eq (f : Feestdag) : art1_feestdagVanaf f = f.vanaf := by
  cases f <;> rfl

theorem art1_feestdag_eq_wet (t : Tijdstip) :
    art1_feestdag t = Winkeltijdenwet.art2_lid1b t := by
  simp [art1_feestdag, Winkeltijdenwet.art2_lid1b, art1_feestdagVanaf_eq]

/-- Art. 1 onder "Werkdagen": maandag tot en met zaterdag. Het begrip wordt verder in de
verordening niet gebruikt. -/
@[artikel "1"]
def art1_werkdag (t : Tijdstip) : Bool := !t.zondag

/-- Art. 1 onder "Winkel": een winkel als bedoeld in art. 1 van de wet. -/
@[artikel "1"]
def art1_winkel (voorPubliekToegankelijk beslotenRuimte goederenAanParticulierenVerkocht : Bool) :
    Bool :=
  Winkeltijdenwet.art1_winkel voorPubliekToegankelijk beslotenRuimte
    goederenAanParticulierenVerkocht

/-- Art. 1 onder "College": het college van burgemeester en wethouders van Nissewaard. De
artikelen 3–7 zeggen steeds "burgemeester en wethouders"; dat is hetzelfde orgaan. -/
@[artikel "1"]
def art1_college : Gemeentewet.Orgaan := .college

end Wetgeving.WinkeltijdenNissewaard
