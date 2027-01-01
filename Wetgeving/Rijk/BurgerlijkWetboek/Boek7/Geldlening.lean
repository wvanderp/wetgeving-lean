import Wetgeving.Rijk.BesluitWettelijkeRente.H01.Rente
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Goederenkrediet

/-!
# Burgerlijk Wetboek Boek 7, titel 2C: geldlening (art. 7:129–7:129f)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

De omschrijving van art. 7:129 staat in `Overeenkomsten.lean`. Is de lener een consument en de uitlener een bedrijf, dan gaan titel 2A en 2B voor (art. 7:129a, `kredietVoorrang`). Bedragen in centen, percentages in honderdsten van een procent.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater)
open BesluitWettelijkeRente (art1_wettelijkeRente)

/-- Een geldlening (art. 7:129b–7:129f). -/
@[artikel "7:129b", artikel "7:129c" 1, artikel "7:129d", artikel "7:129e"]
structure Geldlening where
  uitlener : Partij
  lener : Partij
  som : Nat
  verstrekt : Option Dag
  /-- Art. 7:129b: de uitlener verbond zich schriftelijk om het geld te verstrekken. -/
  schriftelijkToegezegd : Bool := false
  /-- Art. 7:129c: er is rente bedongen, en of dat schriftelijk gebeurde. -/
  renteBedongen : Bool := false
  renteSchriftelijk : Bool := false
  /-- Art. 7:129c lid 2: uit de overeenkomst volgt dat er geen rente is verschuldigd. -/
  renteloos : Bool := false
  /-- Art. 7:129d: de afgesproken hoogte; `none`: niet bepaald. -/
  rentevoet : Option Nat := none
  /-- Art. 7:129e: het tijdstip van terugbetaling dat uit de overeenkomst volgt. -/
  terugOp : Option Dag := none
  /-- Art. 7:129f: afgesproken is dat de lener terugbetaalt "wanneer hij daartoe in staat zal zijn". -/
  wanneerInStaat : Bool := false
  deriving DecidableEq, Repr

namespace Geldlening

/-- Is het een lening tussen twee particulieren (art. 7:129c lid 1)? -/
@[artikel "7:129c" 1]
def tussenParticulieren (g : Geldlening) : Bool := g.uitlener.consument && g.lener.consument

/-- Art. 7:129b: is de uitlener op grond van de afspraak gebonden? Een particulier pas als hij het geld gaf of het schriftelijk beloofde. -/
@[artikel "7:129b"]
def uitlenerGebonden (g : Geldlening) : Bool := !g.uitlener.consument || g.verstrekt.isSome || g.schriftelijkToegezegd

/-- Art. 7:129c: is er rente verschuldigd? Tussen particulieren alleen als dat schriftelijk is bedongen, anders altijd, tenzij uit de overeenkomst iets anders volgt. -/
@[artikel "7:129c" 1, artikel "7:129c" 2]
def renteVerschuldigd (g : Geldlening) : Bool := if g.tussenParticulieren then g.renteBedongen && g.renteSchriftelijk else !g.renteloos

/-- Art. 7:129d: de rentevoet op dag `d`: de afgesproken, en anders die van de wettelijke rente. -/
@[artikel "7:129d"]
def voetOp (g : Geldlening) (d : Dag) : Nat := if g.renteVerschuldigd then g.rentevoet.getD (art1_wettelijkeRente d) else 0

/-- Art. 7:129c en 7:129d: de rente over een jaar vanaf dag `van`. -/
@[artikel "7:129c" 1, artikel "7:129c" 2, artikel "7:129d"]
def renteOverJaar (g : Geldlening) (van : Dag) : Nat := renteInJaar g.voetOp g.som van (jarenLater van 1 - van)

/-- Art. 7:129e: de laatste dag om terug te betalen: het afgesproken tijdstip, en anders zes weken nadat de uitlener meedeelde dat hij opeist (met de Algemene termijnenwet). `none`: nog niets.
Moet hij pas terugbetalen als hij het kan, dan volgt "een ander tijdstip" uit de overeenkomst en helpt opeisen niet; dat tijdstip bepaalt de rechter (art. 7:129f). -/
@[artikel "7:129e", artikel "7:129f"]
def terugUiterlijk (g : Geldlening) (opgeeist : Option Dag) : Option Dag := if g.wanneerInStaat then g.terugOp else g.terugOp.or (opgeeist.bind fun d => AlgemeneTermijnenwet.einddag d (.weken 6))

/-- De terugbetaling als verbintenis van Boek 6, met de zes weken als bepaalde termijn (art. 6:83 onder a). -/
@[artikel "7:129e"]
def terugbetaling (g : Geldlening) (opgeeist : Option Dag) : Option Tekortkoming := (g.terugUiterlijk opgeeist).map fun d => { opeisbaar := d, oorzaak := { krachtensVerkeersopvatting := true }, gronden := [.termijn d] }

end Geldlening

/-- € 5.000 van een vriend, op 2 maart 2026 gegeven, zonder verdere afspraken. -/
def voorbeeldVriendenlening : Geldlening := { uitlener := ⟨true, false⟩, lener := ⟨true, false⟩, som := 500000, verstrekt := some (Datum.nr ⟨2026, 3, 2⟩) }

/-- **Een mondelinge belofte om geld te lenen bindt een vriend niet, de bank wel.** Heeft de vriend getekend of het geld al gegeven, dan zit ook hij eraan vast. -/
theorem art7_129b_belofte : let v := { voorbeeldVriendenlening with verstrekt := none }
    v.uitlenerGebonden = false ∧ { v with schriftelijkToegezegd := true }.uitlenerGebonden = true ∧ voorbeeldVriendenlening.uitlenerGebonden = true ∧ { v with uitlener := ⟨false, true⟩ }.uitlenerGebonden = true ∧ { v with uitlener := ⟨true, true⟩ }.uitlenerGebonden = true := by decide

/-- **Tussen vrienden is er alleen rente als het op papier staat, en leent een bedrijf aan een bedrijf, dan ook zonder afspraak.** Is de hoogte vergeten, dan geldt de wettelijke rente: over € 5.000 in 2026 is dat € 200. -/
theorem art7_129c_vrienden : let v := voorbeeldVriendenlening; let d := Datum.nr ⟨2026, 1, 1⟩; let zakelijk := { v with uitlener := ⟨false, true⟩, lener := ⟨false, true⟩ }
    v.renteOverJaar d = 0 ∧ { v with renteBedongen := true, rentevoet := some 500 }.renteOverJaar d = 0 ∧ { v with renteBedongen := true, renteSchriftelijk := true, rentevoet := some 500 }.renteOverJaar d = 25000 ∧ { v with renteBedongen := true, renteSchriftelijk := true }.renteOverJaar d = 20000 ∧
    zakelijk.renteOverJaar d = 20000 ∧ { zakelijk with renteloos := true }.renteOverJaar d = 0 ∧ { v with lener := ⟨false, true⟩ }.renteVerschuldigd = true ∧ { v with uitlener := ⟨false, true⟩ }.renteVerschuldigd = true ∧ { v with renteSchriftelijk := true }.renteVerschuldigd = false := by decide +kernel

/-- **Vraagt een vriend zijn geld terug, dan heb je zes weken.** Opgeëist op maandag 2 maart 2026: uiterlijk 13 april. Op 14 april ben je in verzuim en loopt er wettelijke rente, ook als de lening zelf renteloos was (art. 6:119). -/
theorem art7_129e_zesWeken : let v := voorbeeldVriendenlening; let o := some (Datum.nr ⟨2026, 3, 2⟩); let e := Datum.nr ⟨2026, 4, 13⟩
    v.terugUiterlijk o = some e ∧ v.terugUiterlijk none = none ∧ { v with terugOp := some (Datum.nr ⟨2030, 1, 1⟩) }.terugUiterlijk o = some (Datum.nr ⟨2030, 1, 1⟩) ∧ (v.terugbetaling o).map (·.inVerzuim e) = some false ∧ (v.terugbetaling o).map (·.inVerzuim (e + 1)) = some true ∧ (v.terugbetaling o).bind (·.eersteVerzuimdag) = some (e + 1) := by decide +kernel

/-- **Een lening zonder einddatum kan na jaren nog worden opgeëist**, maar verjaart twintig jaar na de eerste mogelijkheid (art. 3:307 lid 2). Na opeisen heeft de uitlener vijf jaar. -/
theorem art7_129e_verjaring : let v := voorbeeldVriendenlening; let o := Datum.nr ⟨2030, 1, 7⟩
    (Vordering.naOnbepaaldeTijd none (Datum.nr ⟨2026, 3, 2⟩)).laatsteDag = some (Datum.nr ⟨2046, 3, 2⟩) ∧ (Vordering.naOnbepaaldeTijd (v.terugUiterlijk (some o)) (Datum.nr ⟨2026, 3, 2⟩)).laatsteDag = some (Datum.nr ⟨2035, 2, 18⟩) := by decide +kernel

/-- Art. 7:129f: wanneer is een lening opeisbaar die moet worden terugbetaald "wanneer hij daartoe in staat zal zijn"? Op het tijdstip dat de rechter bepaalt, naar de omstandigheden. `none`: hij bepaalde nog niets, en dan is zij nog niet opeisbaar.
Leeskeuze: ook als de lener al kan betalen, moet de rechter eerst het tijdstip bepalen. Andere lezing: dan is de lening vanzelf opeisbaar en stelt de rechter dat alleen vast. -/
@[artikel "7:129f"]
def Geldlening.zodraInStaat (g : Geldlening) (doorRechterBepaald : Option Dag) : Geldlening := { g with wanneerInStaat := true, terugOp := doorRechterBepaald }

/-- **"Betaal maar terug als je kunt" is geen cadeau**: de rechter kan een dag bepalen, en die gaat dan voor de zes weken. Zolang hij dat niet deed, helpt opeisen niet en komt de lener niet in verzuim. -/
theorem art7_129f_alsJeKunt (g : Geldlening) (d : Dag) (o : Option Dag) : (g.zodraInStaat (some d)).terugUiterlijk o = some d ∧ (g.zodraInStaat none).terugUiterlijk o = none ∧ (g.zodraInStaat none).terugbetaling o = none := ⟨rfl, rfl, rfl⟩

/-- **Leent de bank aan een consument, dan gelden titel 2A en 2C naast elkaar, en bij strijd gaat titel 2A voor.** Leent een vriend, dan geldt titel 2A niet. -/
theorem art7_129a_bank (d : Dag) : let bank : Krediet := { gesloten := d }; let vriend : Krediet := { gesloten := d, kredietgever := voorbeeldVriendenlening.uitlener }
    bank.regime = .volledig ∧ vriend.regime = .geen ∧ kredietVoorrang "titel 2A" "titel 2C" true = ["titel 2A"] ∧ kredietVoorrang "titel 2A" "titel 2C" false = ["titel 2A", "titel 2C"] ∧ art7_129_geldlening ⟨.geldVerstrekken true, .geld⟩ = true := ⟨rfl, rfl, rfl, rfl, rfl⟩

end Wetgeving.BurgerlijkWetboek
