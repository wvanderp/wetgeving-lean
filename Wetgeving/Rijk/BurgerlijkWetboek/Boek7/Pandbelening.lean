import Wetgeving.Rijk.BesluitPandbeleningsvergoeding.H01.Percentage
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.OneerlijkeHandelspraktijken
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Kredietbescherming

/-!
# Burgerlijk Wetboek Boek 7, titel 2D: pandbelening (art. 7:130–7:140)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

De lommerd: geld tegen afgifte van een zaak, die het pandhuis mag houden als niet op tijd wordt terugbetaald. Bedragen in centen, percentages in honderdsten van een procent.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (maandenLater datumVan)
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
  /-- `none`: geen van beide bedingen. Heeft de overeenkomst alleen dezelfde strekking (lid 2), vul dan het beding in waar zij op neerkomt. -/
  beding : Option Pandhuisbeding := some .eigenaarBijUitblijven
  /-- Lid 2: een andere vorm of naam met dezelfde strekking, zoals verkoop met recht van terugkoop. -/
  zelfdeStrekking : Bool := false
  som : Nat
  /-- De pandbeleningsvergoeding per maand, met alle beloningen en vergoedingen (art. 7:131 onder c). -/
  maandpercentage : Nat
  gesloten : Dag
  /-- De laatste dag van de beleentermijn, met een verlenging. -/
  einde : Dag
  /-- Na een verlenging: de laatste dag van de termijn zoals die eerst was afgesproken. `none`: niet verlengd. -/
  eersteEinde : Option Dag := none
  deriving DecidableEq, Repr

namespace Pandbelening

/-- Art. 7:130, 7:131 onder a en 7:132: geldt de titel? Een pandhuis in bedrijf, een particulier en een gewone roerende zaak. -/
@[artikel "7:130" 1, artikel "7:130" 2, artikel "7:131", artikel "7:132"]
def geldt (p : Pandbelening) : Bool := p.pandhuis.inBeroepOfBedrijf && p.belener.consument && p.zaak.gewoneRoerendeZaak && ((p.afgegeven && p.beding.isSome) || p.zelfdeStrekking)

/-- Art. 7:135 lid 1: duurt de beleentermijn lang genoeg? Ten minste twee maanden. Een maand is een kalendermaand, of loopt van een dag tot en met dezelfde dag in de volgende maand (art. 7:131 onder d): wie op de eerste beleent, heeft dus genoeg aan twee hele kalendermaanden. Een latere verlenging telt niet mee, want lid 2 noemt de "verlengde beleentermijn" apart. Buiten de titel (art. 7:132) geldt de eis niet. -/
@[artikel "7:131", artikel "7:132", artikel "7:135" 1]
def termijnLangGenoeg (p : Pandbelening) : Bool :=
  let tweeMaanden := maandenLater p.gesloten 2
  !p.geldt || decide ((if (datumVan p.gesloten).dag = 1 then tweeMaanden - 1 else tweeMaanden) ≤ p.eersteEinde.getD p.einde)

/-- Art. 7:137: is de vergoeding niet te hoog? Het maximum staat in het besluit: 4,5% per maand. Buiten de titel (art. 7:132) is er geen maximum. -/
@[artikel "7:132", artikel "7:137"]
def vergoedingToegelaten (p : Pandbelening) : Bool := !p.geldt || decide (p.maandpercentage ≤ art1_maandpercentage p.gesloten)

/-- Art. 7:131 onder c, 7:134 lid 2 onder g en 7:137: wat na `maanden` maanden moet worden betaald om de zaak terug te krijgen: de som en de vergoeding. Een te hoog percentage telt voor het maximum, als de titel geldt (art. 7:132).
Of een begonnen maand voor een hele telt, zegt de wet niet: de vergoeding is "een maandrente" (art. 7:137) en de overeenkomst moet vermelden hoe het bedrag "bij eerdere voldoening wordt berekend" (art. 7:134 lid 2 onder g). Daarom is `maanden` invoer: het aantal maanden dat volgens de overeenkomst telt. -/
@[artikel "7:131", artikel "7:132", artikel "7:134" 2, artikel "7:137"]
def teBetalen (p : Pandbelening) (maanden : Nat) : Nat := p.som + p.som * (if p.geldt then min p.maandpercentage (art1_maandpercentage p.gesloten) else p.maandpercentage) * maanden / 10000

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

/-- **Van 1 maart tot en met 30 april is twee maanden; van 2 maart tot en met 1 mei niet.** Was eerst maar één maand afgesproken, dan maakt een latere verlenging dat niet goed. -/
theorem art7_135_tweeMaanden : let p : Pandbelening := { voorbeeldBelening with gesloten := Datum.nr ⟨2026, 3, 1⟩, einde := Datum.nr ⟨2026, 4, 30⟩ }
    p.termijnLangGenoeg = true ∧ { p with einde := p.einde - 1 }.termijnLangGenoeg = false ∧ { p with gesloten := p.gesloten + 1, einde := p.einde + 1 }.termijnLangGenoeg = false ∧ { p with gesloten := p.gesloten + 1, einde := p.einde + 2 }.termijnLangGenoeg = true ∧
    { p with eersteEinde := some (Datum.nr ⟨2026, 3, 31⟩) }.termijnLangGenoeg = false ∧ { p with einde := p.einde + 30, eersteEinde := some p.einde }.termijnLangGenoeg = true := by decide +kernel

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
  /-- Lid 1: het pandhuis gaf de belener een exemplaar, en hield er zelf ook een. -/
  exemplaar : Bool := true
  eigenExemplaar : Bool := true
  /-- Lid 2, aanhef: alles staat er "op duidelijke en beknopte wijze" in (oordeel). -/
  duidelijkEnBeknopt : Bool := true
  /-- Art. 7:134 lid 2: a partijen, b zaak, c geldsom, d termijn, e beding, f percentage, g totaalbedrag, h verlenging, i recht op afgifte, j verdere voorwaarden. -/
  vermeldt : List Char := ['a', 'b', 'c', 'd', 'e', 'f', 'g', 'h', 'i', 'j']
  /-- Er zijn verdere voorwaarden. -/
  verdereVoorwaarden : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:133 en 7:134: heeft het pandhuis goed ingelicht? -/
@[artikel "7:133", artikel "7:134" 1, artikel "7:134" 2]
def Pandbeleningscontract.voldoet (c : Pandbeleningscontract) : Bool :=
  c.percentageVooraf && c.termijnVooraf && c.duurzameDrager && c.exemplaar && c.eigenExemplaar && c.duidelijkEnBeknopt && ['a', 'b', 'c', 'd', 'e', 'f', 'g', 'h', 'i'].all c.vermeldt.contains && (!c.verdereVoorwaarden || c.vermeldt.contains 'j')

/-- Art. 7:134 lid 1 met art. 3:39: zonder papier of duurzame drager is de overeenkomst nietig. -/
@[artikel "7:134" 1]
def Pandbeleningscontract.geldigheid (c : Pandbeleningscontract) : Geldigheid := ({ zijdigheid := .meerzijdig, gebreken := if c.duurzameDrager then [] else [.vorm none] } : Rechtshandeling).geldigheid

/-- **Een beleenbriefje zonder totaalbedrag voldoet niet, en zonder briefje is er geen geldige belening.** -/
theorem art7_134_briefje : ({} : Pandbeleningscontract).voldoet = true ∧ ['a', 'b', 'c', 'd', 'e', 'f', 'g', 'h', 'i'].all (fun x => !({ vermeldt := ['a', 'b', 'c', 'd', 'e', 'f', 'g', 'h', 'i'].erase x } : Pandbeleningscontract).voldoet) = true ∧
    ({ vermeldt := ['a', 'b', 'c', 'd', 'e', 'f', 'g', 'h', 'i'] } : Pandbeleningscontract).voldoet = true ∧ ({ vermeldt := ['a', 'b', 'c', 'd', 'e', 'f', 'g', 'h', 'i'], verdereVoorwaarden := true } : Pandbeleningscontract).voldoet = false ∧ ({ verdereVoorwaarden := true } : Pandbeleningscontract).voldoet = true ∧
    [({ percentageVooraf := false } : Pandbeleningscontract), { termijnVooraf := false }, { duurzameDrager := false }, { exemplaar := false }, { eigenExemplaar := false }, { duidelijkEnBeknopt := false }].any (·.voldoet) = false ∧ ({ duurzameDrager := false } : Pandbeleningscontract).geldigheid = .nietig ∧ ({} : Pandbeleningscontract).geldigheid = .geldig := by decide

/-- Art. 7:133: lichtte het pandhuis de belener vooraf goed in? Het percentage per maand en de lengte van de termijn waren te kennen. "Onverminderd" art. 6:193c–6:193e: `mededeling`, wat het verder zei of verzweeg, mag ook geen oneerlijke handelspraktijk zijn.
Geldt de titel niet (art. 7:132), dan vervalt de eis van art. 7:133; de regels van Boek 6 beschermen een consument ook dan. -/
@[artikel "7:132", artikel "7:133"]
def Pandbelening.voorlichtingInOrde (p : Pandbelening) (c : Pandbeleningscontract) (mededeling : Option Oneerlijkheidsgrond) : Bool :=
  (!p.geldt || (c.percentageVooraf && c.termijnVooraf)) && !mededeling.any fun g => ({ van := p.pandhuis, aanConsumenten := p.belener.consument, grond := g } : Handelspraktijk).onrechtmatig

/-- **Een lommerd die percentage en termijn netjes noemt, maar liegt over wat de ring waard is, is er nog niet**: de regels over misleiding gelden ernaast. -/
theorem art7_133_misleiding (g : Option Oneerlijkheidsgrond) : let p := voorbeeldBelening
    p.voorlichtingInOrde {} none = true ∧ p.voorlichtingInOrde {} (some (.informatie ⟨true, true, true⟩)) = false ∧ p.voorlichtingInOrde {} (some (.informatie ⟨true, true, false⟩)) = true ∧
    p.voorlichtingInOrde { percentageVooraf := false } g = false ∧ p.voorlichtingInOrde { termijnVooraf := false } g = false := ⟨by decide, by decide, by decide, rfl, rfl⟩

/-- **Een juwelier die zijn voorraad beleent, hoeft het pandhuis niets vooraf te vertellen** (art. 7:132); een particulier die zijn huis als onderpand geeft, valt ook buiten de titel, maar mag niet worden misleid. -/
theorem art7_133_juwelier (g : Option Oneerlijkheidsgrond) : let c : Pandbeleningscontract := { percentageVooraf := false, termijnVooraf := false }; let juwelier : Pandbelening := { voorbeeldBelening with belener := ⟨false, true⟩ }; let huis : Pandbelening := { voorbeeldBelening with zaak := voorbeeldGrond }
    juwelier.voorlichtingInOrde c g = true ∧ huis.voorlichtingInOrde c none = true ∧ huis.voorlichtingInOrde c (some (.informatie ⟨true, true, true⟩)) = false := by
  refine ⟨?_, by decide, by decide⟩
  cases g <;> simp [Pandbelening.voorlichtingInOrde, Handelspraktijk.onrechtmatig, art6_193a_handelspraktijk, Pandbelening.geldt, Partij.consument]

/-! ## Terughalen of kwijtraken (art. 7:135 lid 2, 7:136, 7:138 en 7:139) -/

/-- Van wie de beleende zaak is. -/
@[artikel "7:130" 1, artikel "7:136"]
inductive Pandeigenaar where
  | belener | pandhuis
  deriving DecidableEq, Repr

/-- Art. 7:135 lid 2: kan de belener op dag `d` onverwijlde afgifte eisen? De hele beleentermijn lang, tegen betaling van som en vergoeding. Buiten de titel (art. 7:132) geeft dit artikel dat recht niet. -/
@[artikel "7:132", artikel "7:135" 2]
def Pandbelening.afgifte (p : Pandbelening) (d : Dag) (betaald verschuldigd : Nat) : Bool := p.geldt && decide (p.gesloten ≤ d) && decide (d ≤ p.einde) && decide (verschuldigd ≤ betaald)

/-- Art. 7:130 lid 1 en 7:136: van wie is de zaak op dag `d`? Voor de dag waarop de overeenkomst is gesloten, van de belener. `volledigBetaaldOp`: de dag waarop som en vergoeding helemaal zijn betaald. Bij beding b keert de eigendom door betaling op tijd van rechtswege terug, alsof de overdracht onder ontbindende voorwaarde was gedaan.
Geldt de titel niet (art. 7:132), dan blijft de zaak van de belener: beding a is dan nietig (art. 3:235, `toeeigeningsbeding`) en beding b is een overdracht tot zekerheid (art. 3:84 lid 3). -/
@[artikel "7:130" 1, artikel "7:132", artikel "7:136"]
def Pandbelening.eigenaar (p : Pandbelening) (volledigBetaaldOp : Option Dag) (d : Dag) : Pandeigenaar :=
  let betaald := volledigBetaaldOp.filter (· ≤ p.einde)
  if !p.geldt || decide (d < p.gesloten) then .belener else match p.beding with
  | some .eigenaarBijUitblijven => if p.einde < d && betaald.isNone then .pandhuis else .belener
  | some .meteenEigenaar => if Voorwaarde.ontbindend.werkt betaald d then .pandhuis else .belener
  | none => .belener

/-- **Wie op de laatste dag betaalt, krijgt zijn ring terug; een dag later is hij van de lommerd.** Bij beding b is de ring ondertussen van de lommerd, maar door te betalen wordt de klant vanzelf weer eigenaar. Voor het belenen was hij dat ook. -/
theorem art7_136_laatsteDag : let a := voorbeeldBelening; let b := { a with beding := some .meteenEigenaar }; let e := a.einde
    a.afgifte e 45400 (a.teBetalen 3) = true ∧ a.afgifte (e + 1) 45400 (a.teBetalen 3) = false ∧ a.afgifte e 45399 (a.teBetalen 3) = false ∧ a.eigenaar none e = .belener ∧ a.eigenaar none (e + 1) = .pandhuis ∧ a.eigenaar (some e) (e + 1) = .belener ∧ a.eigenaar (some (e + 1)) (e + 1) = .pandhuis ∧
    b.eigenaar none b.gesloten = .pandhuis ∧ b.eigenaar none (b.gesloten - 1) = .belener ∧ b.eigenaar none (e - 5) = .pandhuis ∧ b.eigenaar (some e) e = .belener ∧ b.eigenaar (some (e + 1)) (e + 9) = .pandhuis := by decide +kernel

/-- **Wie dezelfde middag spijt krijgt, kan zijn ring meteen terughalen**, tegen de geleende som als de overeenkomst voor die ene dag geen maand rekent. -/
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

/-- **Beleent een juwelier zijn voorraad, dan raakt hij die niet kwijt door te laat te betalen**: voor een bedrijf geldt de titel niet, en mag de geldgever de zaak dus niet houden. Daar staat tegenover dat hij geen recht heeft op het maximum van 4,5% en op teruggave op elk moment. -/
theorem art7_132_juwelier : let p : Pandbelening := { voorbeeldBelening with belener := ⟨false, true⟩, maandpercentage := 600 }; let e := p.einde
    p.eigenaar none (e + 1) = .belener ∧ { p with beding := some .meteenEigenaar }.eigenaar none (e + 1) = .belener ∧ toeeigeningsbeding p = .nietig ∧ voorbeeldBelening.eigenaar none (e + 1) = .pandhuis ∧
    p.teBetalen 3 = 47200 ∧ p.vergoedingToegelaten = true ∧ { p with einde := p.gesloten }.termijnLangGenoeg = true ∧ p.afgifte e 47200 (p.teBetalen 3) = false := by decide +kernel

/-- **Een overdracht "tot zekerheid" buiten de lommerd werkt niet** (art. 3:84 lid 3): daarom blijft de voorraad bij beding b van de juwelier. -/
theorem art7_130_art3_84 (o : Overdracht) (h : o.titel.totZekerheidOfZonderVermogensstrekking = true) (hh : o.handeling = .overdracht) (p : Pandbelening) (hp : p.geldt = false) (b : Option Dag) (d : Dag) (v : Bool) :
    o.geldig v = false ∧ p.eigenaar b d = .belener := ⟨(art3_84_zekerheid o h hh v).1, by simp [Pandbelening.eigenaar, hp]⟩

/-- Art. 7:139: hoeveel de belener na het einde van de termijn nog moet bijbetalen als de zaak minder waard is dan de schuld: niets. Het verlies is voor het pandhuis. -/
@[artikel "7:139"]
def Pandbelening.restschuld (p : Pandbelening) (verschuldigd waarde : Nat) : Nat := if p.geldt then 0 else verschuldigd - waarde

/-- Art. 7:140: het gevolg van een beding ten nadele van de belener. -/
@[artikel "7:140"]
def Pandbelening.bedingGeldigheid (p : Pandbelening) (tenNadele : Bool) : Geldigheid := if p.geldt then halfdwingend tenNadele false else .geldig

/-- **Is de ring nep, dan heeft de lommerd pech**, en hij kan niet afspreken dat de klant toch bijbetaalt. Een gewone pandhouder kan de rest wel vorderen. -/
theorem art7_139_nep : voorbeeldBelening.restschuld 45400 1000 = 0 ∧ { voorbeeldBelening with belener := ⟨false, true⟩ }.restschuld 45400 1000 = 44400 ∧ voorbeeldBelening.bedingGeldigheid true = .vernietigbaar ∧ voorbeeldBelening.bedingGeldigheid false = .geldig ∧ { voorbeeldBelening with belener := ⟨false, true⟩ }.bedingGeldigheid true = .geldig := by decide

end Wetgeving.BurgerlijkWetboek
