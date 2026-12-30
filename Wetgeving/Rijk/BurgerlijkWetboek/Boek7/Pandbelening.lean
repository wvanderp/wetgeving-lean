import Wetgeving.Rijk.BesluitPandbeleningsvergoeding.H01.Percentage
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Kredietbescherming

/-!
# Burgerlijk Wetboek Boek 7, titel 2D: pandbelening (art. 7:130–7:140)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

De lommerd: geld tegen afgifte van een zaak, die het pandhuis mag houden als niet op tijd wordt terugbetaald. Bedragen in centen, percentages in honderdsten van een procent.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (maandenLater)
open BesluitPandbeleningsvergoeding (art1_maandpercentage)

/-- Wat over de eigendom is afgesproken (art. 7:130 lid 1). -/
@[artikel "7:130" 1]
inductive Pandhuisbeding where
  /-- a: het pandhuis wordt eigenaar als niet op tijd alles is betaald. -/ | eigenaarBijUitblijven
  /-- b: het pandhuis wordt meteen eigenaar en moet de zaak teruggeven als op tijd alles is betaald. -/ | meteenEigenaar
  deriving DecidableEq, Repr

/-- Een overeenkomst met een pandhuis. -/
@[artikel "7:130" 1, artikel "7:130" 2, artikel "7:131", artikel "7:132"]
structure Pandbelening where
  pandhuis : Partij := ⟨false, true⟩
  belener : Partij := ⟨true, false⟩
  zaak : Goed := voorbeeldFiets
  /-- De zaak is in de macht van het pandhuis gebracht. -/
  afgegeven : Bool := true
  /-- `none`: geen van beide bedingen. -/
  beding : Option Pandhuisbeding := some .eigenaarBijUitblijven
  /-- Lid 2: een andere vorm of naam met dezelfde strekking, zoals verkoop met recht van terugkoop. -/
  zelfdeStrekking : Bool := false
  som : Nat
  /-- De pandbeleningsvergoeding per maand, met alle beloningen en vergoedingen (art. 7:131 onder c). -/
  maandpercentage : Nat
  gesloten : Dag
  /-- De laatste dag van de beleentermijn, met een verlenging. -/
  einde : Dag
  deriving DecidableEq, Repr

namespace Pandbelening

/-- Art. 7:130, 7:131 onder a en 7:132: geldt de titel? Een pandhuis in bedrijf, een particulier en een gewone roerende zaak. -/
@[artikel "7:130" 1, artikel "7:130" 2, artikel "7:131", artikel "7:132"]
def geldt (p : Pandbelening) : Bool := p.pandhuis.inBeroepOfBedrijf && p.belener.consument && p.zaak.gewoneRoerendeZaak && ((p.afgegeven && p.beding.isSome) || p.zelfdeStrekking)

/-- Art. 7:135 lid 1: duurt de beleentermijn lang genoeg? Ten minste twee maanden; een maand loopt van een dag tot dezelfde dag in de volgende maand (art. 7:131 onder d). -/
@[artikel "7:131", artikel "7:135" 1]
def termijnLangGenoeg (p : Pandbelening) : Bool := decide (maandenLater p.gesloten 2 ≤ p.einde)

/-- Art. 7:137: is de vergoeding niet te hoog? Het maximum staat in het besluit: 4,5% per maand. -/
@[artikel "7:137"]
def vergoedingToegelaten (p : Pandbelening) : Bool := decide (p.maandpercentage ≤ art1_maandpercentage p.gesloten)

/-- Art. 7:131 onder c, 7:134 lid 2 onder g en 7:137: wat na `maanden` maanden moet worden betaald om de zaak terug te krijgen: de som en de vergoeding. Een te hoog percentage telt voor het maximum. -/
@[artikel "7:131", artikel "7:134" 2, artikel "7:137"]
def teBetalen (p : Pandbelening) (maanden : Nat) : Nat := p.som + p.som * min p.maandpercentage (art1_maandpercentage p.gesloten) * maanden / 10000

end Pandbelening

/-- Een ring, op 2 maart 2026 beleend voor € 400 tegen 4,5% per maand, tot en met 2 juni. -/
def voorbeeldBelening : Pandbelening := { som := 40000, maandpercentage := 450, gesloten := Datum.nr ⟨2026, 3, 2⟩, einde := Datum.nr ⟨2026, 6, 2⟩ }

/-- **Een ring belenen valt onder de titel, je huis of auto op naam van je bedrijf niet.** Een winkel die je horloge "koopt" met recht van terugkoop, valt er ook onder. -/
theorem art7_130_ring : let p := voorbeeldBelening
    p.geldt = true ∧ { p with zaak := voorbeeldGrond }.geldt = false ∧ { p with belener := ⟨true, true⟩ }.geldt = false ∧ { p with pandhuis := ⟨true, false⟩ }.geldt = false ∧ { p with beding := none }.geldt = false ∧ { p with beding := none, zelfdeStrekking := true }.geldt = true ∧ { p with afgegeven := false }.geldt = false ∧
    { p with beding := some .meteenEigenaar }.geldt = true := by decide

/-- **De lommerd mag 4,5% per maand rekenen, ruim boven de 12% per jaar van een gewone lening.** Na drie maanden kost € 400 lenen € 54. Rekent hij 6%, dan hoeft dat niet te worden betaald voor zover het boven het maximum komt. -/
theorem art7_137_lommerd : let p := voorbeeldBelening
    p.vergoedingToegelaten = true ∧ p.teBetalen 3 = 45400 ∧ { p with maandpercentage := 451 }.vergoedingToegelaten = false ∧ { p with maandpercentage := 600 }.teBetalen 3 = 45400 ∧ { p with maandpercentage := 300 }.teBetalen 3 = 43600 ∧ p.termijnLangGenoeg = true ∧ { p with einde := Datum.nr ⟨2026, 5, 2⟩ }.termijnLangGenoeg = true ∧
    { p with einde := Datum.nr ⟨2026, 5, 1⟩ }.termijnLangGenoeg = false ∧ (BesluitKredietvergoeding.Vergoedingsvorm.vast p.gesloten).maximum < 12 * p.maandpercentage := by decide +kernel

/-- **Belenen valt niet ook onder consumentenkrediet**, omdat de klant alleen met zijn ring instaat (art. 7:58 lid 2 onder i en 7:139). -/
theorem art7_130_geenConsumentenkrediet (p : Pandbelening) (v : Kredietvorm) : ({ kredietgever := p.pandhuis, nemer := p.belener, gesloten := p.gesloten, vorm := v, uitzonderingen := [.goedInBewaring true] } : Krediet).regime = .geen := by
  simp [Krediet.regime, Kredietuitzondering.geldt]

/-! ## Vooraf en op papier (art. 7:133 en 7:134) -/

/-- Hoe de overeenkomst met het pandhuis tot stand kwam (art. 7:133 en 7:134). -/
@[artikel "7:133", artikel "7:134" 1, artikel "7:134" 2]
structure Pandbeleningscontract where
  /-- Art. 7:133: vooraf kon de belener het maandpercentage (a) en de lengte van de termijn (b) kennen. -/
  percentageVooraf : Bool := true
  termijnVooraf : Bool := true
  duurzameDrager : Bool := true
  exemplaar : Bool := true
  /-- Art. 7:134 lid 2: a partijen, b zaak, c geldsom, d termijn, e beding, f percentage, g totaalbedrag, h verlenging, i recht op afgifte, j verdere voorwaarden. -/
  vermeldt : List Char := ['a', 'b', 'c', 'd', 'e', 'f', 'g', 'h', 'i', 'j']
  /-- Er zijn verdere voorwaarden. -/
  verdereVoorwaarden : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:133 en 7:134: heeft het pandhuis goed ingelicht? -/
@[artikel "7:133", artikel "7:134" 1, artikel "7:134" 2]
def Pandbeleningscontract.voldoet (c : Pandbeleningscontract) : Bool :=
  c.percentageVooraf && c.termijnVooraf && c.duurzameDrager && c.exemplaar && ['a', 'b', 'c', 'd', 'e', 'f', 'g', 'h', 'i'].all c.vermeldt.contains && (!c.verdereVoorwaarden || c.vermeldt.contains 'j')

/-- Art. 7:134 lid 1 met art. 3:39: zonder papier of duurzame drager is de overeenkomst nietig. -/
@[artikel "7:134" 1]
def Pandbeleningscontract.geldigheid (c : Pandbeleningscontract) : Geldigheid := ({ zijdigheid := .meerzijdig, gebreken := if c.duurzameDrager then [] else [.vorm none] } : Rechtshandeling).geldigheid

/-- **Een beleenbriefje zonder totaalbedrag voldoet niet, en zonder briefje is er geen geldige belening.** -/
theorem art7_134_briefje : ({} : Pandbeleningscontract).voldoet = true ∧ ['a', 'b', 'c', 'd', 'e', 'f', 'g', 'h', 'i'].all (fun x => !({ vermeldt := ['a', 'b', 'c', 'd', 'e', 'f', 'g', 'h', 'i'].erase x } : Pandbeleningscontract).voldoet) = true ∧
    ({ vermeldt := ['a', 'b', 'c', 'd', 'e', 'f', 'g', 'h', 'i'] } : Pandbeleningscontract).voldoet = true ∧ ({ vermeldt := ['a', 'b', 'c', 'd', 'e', 'f', 'g', 'h', 'i'], verdereVoorwaarden := true } : Pandbeleningscontract).voldoet = false ∧ ({ verdereVoorwaarden := true } : Pandbeleningscontract).voldoet = true ∧
    [({ percentageVooraf := false } : Pandbeleningscontract), { termijnVooraf := false }, { duurzameDrager := false }, { exemplaar := false }].any (·.voldoet) = false ∧ ({ duurzameDrager := false } : Pandbeleningscontract).geldigheid = .nietig ∧ ({} : Pandbeleningscontract).geldigheid = .geldig := by decide

/-! ## Terughalen of kwijtraken (art. 7:135 lid 2, 7:136, 7:138 en 7:139) -/

/-- Van wie de beleende zaak is. -/
@[artikel "7:130" 1, artikel "7:136"]
inductive Pandeigenaar where
  | belener | pandhuis
  deriving DecidableEq, Repr

/-- Art. 7:135 lid 2: kan de belener op dag `d` onverwijlde afgifte eisen? De hele beleentermijn lang, tegen betaling van som en vergoeding. -/
@[artikel "7:135" 2]
def Pandbelening.afgifte (p : Pandbelening) (d : Dag) (betaald verschuldigd : Nat) : Bool := decide (p.gesloten ≤ d) && decide (d ≤ p.einde) && decide (verschuldigd ≤ betaald)

/-- Art. 7:130 lid 1 en 7:136: van wie is de zaak op dag `d`? `volledigBetaaldOp`: de dag waarop som en vergoeding helemaal zijn betaald. Bij beding b keert de eigendom door betaling op tijd van rechtswege terug, alsof de overdracht onder ontbindende voorwaarde was gedaan. -/
@[artikel "7:130" 1, artikel "7:136"]
def Pandbelening.eigenaar (p : Pandbelening) (volledigBetaaldOp : Option Dag) (d : Dag) : Pandeigenaar :=
  let betaald := volledigBetaaldOp.filter (· ≤ p.einde)
  match p.beding with
  | some .eigenaarBijUitblijven => if p.einde < d && betaald.isNone then .pandhuis else .belener
  | some .meteenEigenaar => if Voorwaarde.ontbindend.werkt betaald d then .pandhuis else .belener
  | none => .belener

/-- **Wie op de laatste dag betaalt, krijgt zijn ring terug; een dag later is hij van de lommerd.** Bij beding b is de ring ondertussen van de lommerd, maar door te betalen wordt de klant vanzelf weer eigenaar. -/
theorem art7_136_laatsteDag : let a := voorbeeldBelening; let b := { a with beding := some .meteenEigenaar }; let e := a.einde
    a.afgifte e 45400 (a.teBetalen 3) = true ∧ a.afgifte (e + 1) 45400 (a.teBetalen 3) = false ∧ a.afgifte e 45399 (a.teBetalen 3) = false ∧ a.eigenaar none e = .belener ∧ a.eigenaar none (e + 1) = .pandhuis ∧ a.eigenaar (some e) (e + 1) = .belener ∧ a.eigenaar (some (e + 1)) (e + 1) = .pandhuis ∧
    b.eigenaar none (e - 5) = .pandhuis ∧ b.eigenaar (some e) e = .belener ∧ b.eigenaar (some (e + 1)) (e + 9) = .pandhuis := by decide +kernel

/-- **Wie dezelfde middag spijt krijgt, kan zijn ring meteen terughalen**, tegen de geleende som. -/
theorem art7_135_zelfdeDag : let p := voorbeeldBelening
    p.afgifte p.gesloten 40000 (p.teBetalen 0) = true ∧ p.afgifte (p.gesloten - 1) 40000 (p.teBetalen 0) = false := by decide +kernel

/-- Art. 7:138: geldt deze regel over pand op roerende zaken bij beding a? De opgesomde artikelen van Boek 3 niet; van art. 3:243 alleen lid 2 niet. -/
@[artikel "7:138"]
def pandregelBijBelening (artikel : Nat) (lid : Nat := 1) : Bool := ![233, 234, 235, 237, 241, 242, 244, 248, 249, 250, 251, 252, 253, 254, 256].contains artikel && !(artikel == 243 && lid == 2)

/-- Art. 7:130 lid 1 onder a en 7:138: het gevolg van het beding dat de pandnemer eigenaar wordt. Bij gewoon pand nietig (art. 3:235), bij het pandhuis geldig. -/
@[artikel "7:130" 1, artikel "7:138"]
def toeeigeningsbeding (p : Pandbelening) : Geldigheid := if p.geldt && !pandregelBijBelening 235 then .geldig else art3_235_toeeigeningsbeding

/-- **Het pandhuis mag houden wat een bank zou moeten verkopen.** Het moet de zaak wel als vuistpand in handen hebben (art. 3:236) en er goed voor zorgen (art. 3:243 lid 1). -/
theorem art7_138_houden : toeeigeningsbeding voorbeeldBelening = .geldig ∧ toeeigeningsbeding { voorbeeldBelening with belener := ⟨false, true⟩ } = .nietig ∧ pandregelBijBelening 236 = true ∧ (Pandvestiging.inMacht false).geldig voorbeeldBelening.zaak = true ∧ pandregelBijBelening 243 1 = true ∧ pandregelBijBelening 243 2 = false ∧
    [233, 234, 235, 237, 241, 242, 244, 248, 249, 250, 251, 252, 253, 254, 256].any (pandregelBijBelening ·) = false ∧ [227, 228, 229, 230, 231, 236, 238, 239, 240, 245, 246, 247, 255, 257, 258].all (pandregelBijBelening ·) = true := by decide

/-- Art. 7:139: hoeveel de belener na het einde van de termijn nog moet bijbetalen als de zaak minder waard is dan de schuld: niets. Het verlies is voor het pandhuis. -/
@[artikel "7:139"]
def Pandbelening.restschuld (p : Pandbelening) (verschuldigd waarde : Nat) : Nat := if p.geldt then 0 else verschuldigd - waarde

/-- Art. 7:140: het gevolg van een beding ten nadele van de belener. -/
@[artikel "7:140"]
def Pandbelening.bedingGeldigheid (p : Pandbelening) (tenNadele : Bool) : Geldigheid := if p.geldt then halfdwingend tenNadele false else .geldig

/-- **Is de ring nep, dan heeft de lommerd pech**, en hij kan niet afspreken dat de klant toch bijbetaalt. Een gewone pandhouder kan de rest wel vorderen. -/
theorem art7_139_nep : voorbeeldBelening.restschuld 45400 1000 = 0 ∧ { voorbeeldBelening with belener := ⟨false, true⟩ }.restschuld 45400 1000 = 44400 ∧ voorbeeldBelening.bedingGeldigheid true = .vernietigbaar ∧ voorbeeldBelening.bedingGeldigheid false = .geldig ∧ { voorbeeldBelening with belener := ⟨false, true⟩ }.bedingGeldigheid true = .geldig := by decide

end Wetgeving.BurgerlijkWetboek
