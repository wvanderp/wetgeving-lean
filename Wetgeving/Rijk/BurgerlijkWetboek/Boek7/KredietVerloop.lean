import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Consumentenkrediet

/-!
# Burgerlijk Wetboek Boek 7, titel 2A, afdeling 1: het contract, wijzigingen, opzeggen en achterstand (art. 7:61–7:65, 7:70 en 7:70a)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

De berichten over een wijziging en de respijtmaatregelen staan met dezelfde woorden in afdeling 3 van titel 2B (art. 7:125a, 7:128 en 7:128aa); die rekent met deze regels.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (maandenLater)

/-! ## Wat er in het contract staat (art. 7:61) -/

/-- Een onderdeel van de kredietovereenkomst; achter elk staan de letters van art. 7:61 lid 2, 6 en 7. -/
@[artikel "7:61" 2, artikel "7:61" 6, artikel "7:61" 7]
inductive Kredietvermelding where
  /-- 2a, 6a -/ | soort
  /-- 2b, 6b, 7b: wie de partijen en de bemiddelaar zijn, met adres. -/ | partijen
  /-- 2c, 6c -/ | duur
  /-- 2d, 6d; bij effectenkrediet alleen de voorwaarden (7d). -/ | bedragEnOpneming
  /-- 2e -/ | goedEnContantePrijs
  /-- 2f, 6e, 7e -/ | debetrente
  /-- 2g, 6f, 7f -/ | alleDebetrentes
  /-- 2h -/ | kostenpercentageEnTotaal
  /-- 2i -/ | betalingen
  /-- 2j: het recht op een gratis aflossingstabel. -/ | aflossingstabel
  /-- 2k: een overzicht als wordt betaald zonder af te lossen. -/ | betalenZonderAflossen
  /-- 2l; bij rood staan en effectenkrediet de kosten vanaf het sluiten (6i, 7h). -/ | kosten
  /-- 2m -/ | achterstandsrente
  /-- 2n, 7i -/ | waarschuwingWanbetaling
  /-- 2o -/ | notariskosten
  /-- 2p, 7j -/ | zekerheden
  /-- 2q, 6h; bij effectenkrediet dat het er niet is (7g). -/ | ontbindingsrecht
  /-- 2r -/ | gelieerdeOvereenkomsten
  /-- 2s -/ | vervroegdAflossen
  /-- 2t, 7k -/ | beeindigen
  /-- 2u, 7l -/ | klachten
  /-- 2v -/ | overigeVoorwaarden
  /-- 2w, 7m -/ | toezichthouder
  /-- 6g: dat het hele bedrag altijd kan worden teruggevraagd. -/ | altijdOpeisbaar
  /-- 7a: dat het krediet voor transacties in effecten kan worden gebruikt. -/ | voorTransacties
  /-- 7c: waar de actuele dekkingspercentages en spreidingseisen staan. -/ | dekkingspercentages
  deriving DecidableEq, Repr

/-- Wat er in dit geval speelt, voor de onderdelen die niet altijd nodig zijn (art. 7:61 lid 2–7). -/
@[artikel "7:61" 2, artikel "7:61" 5]
structure Kredietkenmerken where
  /-- 2e: uitstel van betaling voor een goed of dienst, of een gelieerd krediet. -/
  voorGoedOfDienst : Bool := false
  verschillendeRentes : Bool := false
  /-- 2j: het kapitaal wordt afgelost in een vaste looptijd. -/
  aflossingInVasteLooptijd : Bool := true
  /-- 2k: kosten en rente worden betaald zonder aflossing. -/
  betalenZonderAflossen : Bool := false
  notariskosten : Bool := false
  zekerheden : Bool := false
  overigeVoorwaarden : Bool := false
  toezichthouder : Bool := true
  altijdOpeisbaar : Bool := false
  /-- Lid 5: de betalingen lossen niet direct af maar bouwen kapitaal op, zoals bij een spaarlening. -/
  kapitaalvorming : Bool := false
  /-- Lid 5: de terugbetaling van het hele bedrag is gegarandeerd. -/
  garantie : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:61 lid 2, 6 en 7: wat moet in dit contract staan? -/
@[artikel "7:61" 2, artikel "7:61" 6, artikel "7:61" 7]
def Kredietkenmerken.vereist (k : Kredietkenmerken) (v : Kredietvorm) (kortRood : Bool) : List Kredietvermelding :=
  let als (b : Bool) (x : Kredietvermelding) : List Kredietvermelding := if b then [x] else []
  if v == .effectenkrediet then [.voorTransacties, .partijen, .dekkingspercentages, .bedragEnOpneming, .debetrente, .ontbindingsrecht, .kosten, .waarschuwingWanbetaling, .zekerheden, .beeindigen, .klachten] ++ als k.verschillendeRentes .alleDebetrentes ++ als k.toezichthouder .toezichthouder
  else if kortRood then [.soort, .partijen, .duur, .bedragEnOpneming, .debetrente, .ontbindingsrecht, .kosten] ++ als k.verschillendeRentes .alleDebetrentes ++ als k.altijdOpeisbaar .altijdOpeisbaar
  else [.soort, .partijen, .duur, .bedragEnOpneming, .debetrente, .kostenpercentageEnTotaal, .betalingen, .kosten, .achterstandsrente, .waarschuwingWanbetaling, .ontbindingsrecht, .gelieerdeOvereenkomsten, .vervroegdAflossen, .beeindigen, .klachten] ++
    als k.voorGoedOfDienst .goedEnContantePrijs ++ als k.verschillendeRentes .alleDebetrentes ++ als k.aflossingInVasteLooptijd .aflossingstabel ++ als k.betalenZonderAflossen .betalenZonderAflossen ++ als k.notariskosten .notariskosten ++ als k.zekerheden .zekerheden ++
    als k.overigeVoorwaarden .overigeVoorwaarden ++ als k.toezichthouder .toezichthouder

/-- Het contract zoals het op papier staat (art. 7:61). -/
@[artikel "7:61" 1, artikel "7:61" 5]
structure Kredietcontract where
  vorm : Kredietvorm := .gewoon
  kortRood : Bool := false
  kenmerken : Kredietkenmerken := {}
  vermeldt : List Kredietvermelding
  /-- Lid 1: op papier of een andere duurzame drager. -/
  duurzameDrager : Bool := true
  /-- Lid 1: de dag waarop de consument zijn exemplaar kreeg. -/
  exemplaarConsument : Option Dag
  /-- Lid 1: de kredietgever "behoudt zelf ook een exemplaar". -/
  exemplaarKredietgever : Bool := true
  /-- Lid 5: bij kapitaalvorming staat erin dat terugbetaling van het hele krediet niet is gegarandeerd. -/
  waarschuwtGeenGarantie : Bool := false
  deriving DecidableEq, Repr

/-- Wat er in het contract ontbreekt. -/
@[artikel "7:61" 2, artikel "7:61" 6, artikel "7:61" 7]
def Kredietcontract.ontbreekt (c : Kredietcontract) : List Kredietvermelding := (c.kenmerken.vereist c.vorm c.kortRood).filter fun v => !c.vermeldt.contains v

/-- Art. 7:61 lid 5: is de waarschuwing over de garantie nodig en ontbreekt zij? -/
@[artikel "7:61" 5]
def Kredietcontract.garantiewaarschuwingOntbreekt (c : Kredietcontract) : Bool := c.kenmerken.kapitaalvorming && !c.kenmerken.garantie && !c.waarschuwtGeenGarantie

/-- Art. 7:61: de dag waarop de consument de voorwaarden en informatie volledig had; `none`: nog niet. Dan begint de bedenktijd van art. 7:66 niet. Leeskeuze: elk ontbrekend onderdeel telt. -/
@[artikel "7:61" 1, artikel "7:61" 2, artikel "7:61" 5]
def Kredietcontract.volledigOp (c : Kredietcontract) : Option Dag := if c.duurzameDrager && c.ontbreekt.isEmpty && !c.garantiewaarschuwingOntbreekt then c.exemplaarConsument else none

/-- Art. 7:61 lid 1: is het contract op papier of een andere duurzame drager aangegaan en hebben beide partijen een exemplaar? Wat erin moet staan, beslist `ontbreekt`. -/
@[artikel "7:61" 1]
def Kredietcontract.vastgelegd (c : Kredietcontract) : Bool := c.duurzameDrager && c.exemplaarConsument.isSome && c.exemplaarKredietgever

/-- **Bewaart de bank zelf geen exemplaar, dan schendt zij art. 7:61 lid 1, maar de bedenktijd van de klant begint gewoon**: die hangt alleen af van wat hij zelf kreeg. Kreeg de klant niets, dan geldt geen van beide. -/
theorem art7_61_lid1_exemplaren (d : Dag) : let c : Kredietcontract := { vermeldt := ({} : Kredietkenmerken).vereist .gewoon false, exemplaarConsument := some d }
    c.vastgelegd = true ∧ { c with exemplaarKredietgever := false }.vastgelegd = false ∧ { c with exemplaarKredietgever := false }.volledigOp = some d ∧ { c with exemplaarConsument := none }.vastgelegd = false ∧ { c with exemplaarConsument := none }.volledigOp = none ∧
    { c with duurzameDrager := false }.vastgelegd = false := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Een contract zonder kostenpercentage is niet volledig, en bij een spaarlening hoort de waarschuwing dat de pot tegen kan vallen.** Bij effectenkrediet hoeft het percentage er niet in, maar wel dat er geen bedenktijd is. -/
theorem art7_61_volledig (d : Dag) : let alles := ({} : Kredietkenmerken).vereist .gewoon false
    ({ vermeldt := alles, exemplaarConsument := some d } : Kredietcontract).volledigOp = some d ∧ ({ vermeldt := alles.erase .kostenpercentageEnTotaal, exemplaarConsument := some d } : Kredietcontract).ontbreekt = [.kostenpercentageEnTotaal] ∧
    ({ vermeldt := alles.erase .kostenpercentageEnTotaal, exemplaarConsument := some d } : Kredietcontract).volledigOp = none ∧ ({ vermeldt := alles, exemplaarConsument := some d, duurzameDrager := false } : Kredietcontract).volledigOp = none ∧
    ({ vermeldt := alles, exemplaarConsument := some d, kenmerken := { kapitaalvorming := true } } : Kredietcontract).volledigOp = none ∧ ({ vermeldt := alles, exemplaarConsument := some d, kenmerken := { kapitaalvorming := true, garantie := true } } : Kredietcontract).volledigOp = some d ∧
    ({ vermeldt := alles, exemplaarConsument := some d, kenmerken := { kapitaalvorming := true }, waarschuwtGeenGarantie := true } : Kredietcontract).volledigOp = some d ∧ (({} : Kredietkenmerken).vereist .effectenkrediet false).contains .kostenpercentageEnTotaal = false ∧
    (({} : Kredietkenmerken).vereist .effectenkrediet false).contains .ontbindingsrecht = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Wat in elk geval nodig is: vijftien onderdelen bij een gewoon krediet, zeven bij kort rood staan en elf bij effectenkrediet. Elk kenmerk voegt precies zijn eigen onderdeel toe. -/
theorem art7_61_aantallen : let niets : Kredietkenmerken := { aflossingInVasteLooptijd := false, toezichthouder := false }; let extra (k : Kredietkenmerken) (v : Kredietvorm) (r : Bool) := (k.vereist v r).filter fun x => !(niets.vereist v r).contains x
    (niets.vereist .gewoon false).length = 15 ∧ (niets.vereist (.debetstand true) true).length = 7 ∧ (niets.vereist .effectenkrediet false).length = 11 ∧
    extra { niets with voorGoedOfDienst := true } .gewoon false = [.goedEnContantePrijs] ∧ extra { niets with aflossingInVasteLooptijd := true } .gewoon false = [.aflossingstabel] ∧ extra { niets with betalenZonderAflossen := true } .gewoon false = [.betalenZonderAflossen] ∧
    extra { niets with notariskosten := true, zekerheden := true, overigeVoorwaarden := true } .gewoon false = [.notariskosten, .zekerheden, .overigeVoorwaarden] ∧ extra { niets with altijdOpeisbaar := true } (.debetstand true) true = [.altijdOpeisbaar] ∧
    [Kredietvorm.gewoon, .debetstand true, .effectenkrediet].map (fun v => extra { niets with verschillendeRentes := true, toezichthouder := true } v (v == .debetstand true)) = [[.alleDebetrentes, .toezichthouder], [.alleDebetrentes], [.alleDebetrentes, .toezichthouder]] := by decide

/-- Een regel van de aflossingstabel (art. 7:61 lid 3). -/
@[artikel "7:61" 3]
structure Aflosregel where
  kapitaal : Nat
  rente : Nat
  bijkomend : Nat := 0
  deriving DecidableEq, Repr

/-- De betaling is de som van de onderdelen waarin zij wordt uitgesplitst. -/
@[artikel "7:61" 3]
def Aflosregel.betaling (r : Aflosregel) : Nat := r.kapitaal + r.rente + r.bijkomend

/-- Art. 7:61 lid 3: de aflossingstabel bij een vast bedrag per jaar: `rente` in honderdsten van een procent over wat nog openstaat, de rest is aflossing. -/
@[artikel "7:61" 3]
def aflossingstabel (schuld rente termijn : Nat) : Nat → List Aflosregel
  | 0 => []
  | n + 1 =>
    let r := schuld * rente / 10000
    let k := min schuld (termijn - r)
    ⟨k, r, 0⟩ :: aflossingstabel (schuld - k) rente termijn n

/-- Of een tabel mag worden gevraagd en wat er dan geldt (art. 7:61 lid 3 en 4). -/
@[artikel "7:61" 3, artikel "7:61" 4]
structure Tabelverzoek where
  /-- Lid 2 onder j: er wordt kapitaal afgelost in een vaste looptijd. -/
  aflossingInVasteLooptijd : Bool := true
  /-- De overeenkomst loopt nog. -/
  loopt : Bool := true
  /-- Lid 3: de rente of de bijkomende kosten kunnen wijzigen. -/
  kanWijzigen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:61 lid 4: moet de kredietgever de tabel gratis geven? Hoe vaak de consument het al vroeg, telt niet. -/
@[artikel "7:61" 4]
def Tabelverzoek.gratis (t : Tabelverzoek) : Bool := t.aflossingInVasteLooptijd && t.loopt

/-- Art. 7:61 lid 3: moet erin staan dat de gegevens maar tot de volgende wijziging gelden? -/
@[artikel "7:61" 3]
def Tabelverzoek.voorbehoudNodig (t : Tabelverzoek) : Bool := t.gratis && t.kanWijzigen

/-- **In het begin betaal je vooral rente.** Van € 2.000 per jaar op een schuld van € 10.000 tegen 10% is het eerste jaar de helft rente, het tweede jaar minder. -/
theorem art7_61_lid3_tabel : aflossingstabel 1000000 1000 200000 2 = [⟨100000, 100000, 0⟩, ⟨110000, 90000, 0⟩] ∧ (aflossingstabel 1000000 1000 200000 2).map (·.betaling) = [200000, 200000] ∧ (⟨1, 2, 4⟩ : Aflosregel).betaling = 7 ∧ (aflossingstabel 100000 1000 200000 1) = [⟨100000, 10000, 0⟩] ∧
    ({} : Tabelverzoek).gratis = true ∧ ({ loopt := false } : Tabelverzoek).gratis = false ∧ ({ aflossingInVasteLooptijd := false } : Tabelverzoek).gratis = false ∧ ({} : Tabelverzoek).voorbehoudNodig = false ∧ ({ kanWijzigen := true } : Tabelverzoek).voorbehoudNodig = true ∧
    ({ kanWijzigen := true, loopt := false } : Tabelverzoek).voorbehoudNodig = false := by decide

/-! ## Wijzigingen (art. 7:61a–7:64) -/

/-- Een bericht over gewijzigde voorwaarden (art. 7:61a en 7:125a). -/
@[artikel "7:61a", artikel "7:125a"]
structure Wijzigingsbericht where
  ontvangen : Option Dag
  /-- a: een duidelijke beschrijving, ook van de nodige toestemming of van wat de wet wijzigde. -/
  beschrijving : Bool := true
  /-- b -/ tijdschema : Bool := true
  /-- c -/ klachtmiddelen : Bool := true
  /-- d -/ klachttermijn : Bool := true
  /-- e: naam en adres van de bevoegde autoriteit. -/ autoriteit : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:61a en 7:125a: is de consument volledig ingelicht voordat de wijziging op `ingang` van kracht wordt? -/
@[artikel "7:61a", artikel "7:125a"]
def Wijzigingsbericht.voldoet (b : Wijzigingsbericht) (ingang : Dag) : Bool := b.ontvangen.any (· < ingang) && b.beschrijving && b.tijdschema && b.klachtmiddelen && b.klachttermijn && b.autoriteit

/-- **"Vanaf vandaag gelden nieuwe voorwaarden" is te laat.** En wie niet vertelt waar je kunt klagen, heeft niet goed ingelicht. -/
theorem art7_61a_teLaat (d : Dag) : ({ ontvangen := some d } : Wijzigingsbericht).voldoet (d + 1) = true ∧ ({ ontvangen := some d } : Wijzigingsbericht).voldoet d = false ∧ ({ ontvangen := none } : Wijzigingsbericht).voldoet d = false ∧
    [({ ontvangen := some d, beschrijving := false } : Wijzigingsbericht), { ontvangen := some d, tijdschema := false }, { ontvangen := some d, klachtmiddelen := false }, { ontvangen := some d, klachttermijn := false }, { ontvangen := some d, autoriteit := false }].map (·.voldoet (d + 1)) = [false, false, false, false, false] := by
  simp [Wijzigingsbericht.voldoet]

/-- Een afspraak om over een gewijzigde rente niet vooraf maar periodiek te berichten (art. 7:62 lid 2, 7:63 lid 3 en 7:128 lid 2). -/
@[artikel "7:62" 2, artikel "7:63" 3, artikel "7:128" 2]
structure Referentieafspraak where
  overeengekomen : Bool := true
  /-- De wijziging volgt uit die van een referentierente. -/
  volgtReferentierente : Bool := true
  /-- Het publiek kan haar via passende middelen kennen. -/
  publiekBekend : Bool := true
  /-- De informatie is ook in de gebouwen van de kredietgever te krijgen. -/
  inGebouwen : Bool := true
  deriving DecidableEq, Repr

/-- Is de afspraak geldig, zodat het bericht niet vooraf hoeft? Zij verschuift alleen het tijdstip: de informatie moet daarna wel periodiek komen (`Rentewijziging.gemeldOpTijd`). -/
@[artikel "7:62" 2, artikel "7:63" 3, artikel "7:128" 2]
def Referentieafspraak.werkt (a : Referentieafspraak) : Bool := a.overeengekomen && a.volgtReferentierente && a.publiekBekend && a.inGebouwen

/-- Een wijziging van de debetrente en wat de consument daarover hoorde (art. 7:62, 7:63 lid 2 en 7:128 lid 1). -/
@[artikel "7:62" 1, artikel "7:63" 2, artikel "7:128" 1]
structure Rentewijziging where
  ingang : Dag
  gemeld : Option Dag
  duurzameDrager : Bool := true
  /-- Het nieuwe bedrag van de betalingen staat erin. -/
  bedragVermeld : Bool := true
  /-- Het aantal of de frequentie van de betalingen verandert, en of dat erin staat. -/
  schemaWijzigt : Bool := false
  schemaVermeld : Bool := false
  afspraak : Option Referentieafspraak := none
  /-- Bij zo'n afspraak: de informatie stond in het periodieke bericht, bij kort rood staan in het rekeningafschrift. -/
  periodiekGemeld : Bool := false
  deriving DecidableEq, Repr

/-- Is vooraf bericht op papier of een andere duurzame drager? -/
@[artikel "7:62" 1, artikel "7:63" 2, artikel "7:128" 1]
def Rentewijziging.vooraf (r : Rentewijziging) : Bool := r.duurzameDrager && r.gemeld.any (· < r.ingang)

/-- Art. 7:62 lid 2, 7:63 lid 3 en 7:128 lid 2: is het bericht er vooraf, of volgens een geldige afspraak in een periodiek bericht? Leeskeuze: ook dat komt op papier of een andere duurzame drager, want de afspraak gaat over "de informatie, bedoeld in lid 1", en verandert alleen wanneer die komt. -/
@[artikel "7:62" 2, artikel "7:63" 3, artikel "7:128" 2]
def Rentewijziging.gemeldOpTijd (r : Rentewijziging) : Bool := r.vooraf || (r.afspraak.any (·.werkt) && r.periodiekGemeld && r.duurzameDrager)

/-- Art. 7:62: is de consument goed ingelicht over deze wijziging? Ook een periodiek bericht noemt de nieuwe betalingen. -/
@[artikel "7:62" 1, artikel "7:62" 2]
def Rentewijziging.goedGemeld (r : Rentewijziging) : Bool := r.gemeldOpTijd && r.bedragVermeld && (!r.schemaWijzigt || r.schemaVermeld)

/-- Art. 7:63 lid 2 en 3: bij kort rood staan hoeft alleen een verhoging van de rente of de kosten vooraf te worden gemeld. De afspraak van lid 3 geldt alleen voor de rente, en dan staat de verhoging op het rekeningafschrift. -/
@[artikel "7:63" 2, artikel "7:63" 3]
def Rentewijziging.goedGemeldRood (r : Rentewijziging) (verhoging gaatOverKosten : Bool) : Bool := !verhoging || r.vooraf || (!gaatOverKosten && r.gemeldOpTijd)

/-- **De bank mag een rente die Euribor volgt later melden, een eigen verhoging niet.** Een bericht zonder het nieuwe maandbedrag telt niet. Dat het later mag, betekent niet dat het weg mag blijven: zie `art7_62_lid2_nooitGemeld`. -/
theorem art7_62_euribor (d : Dag) : ({ ingang := d + 1, gemeld := some d } : Rentewijziging).goedGemeld = true ∧ ({ ingang := d, gemeld := some d } : Rentewijziging).goedGemeld = false ∧ ({ ingang := d, gemeld := none, afspraak := some {}, periodiekGemeld := true } : Rentewijziging).goedGemeld = true ∧
    ({ ingang := d, gemeld := none, afspraak := some { volgtReferentierente := false }, periodiekGemeld := true } : Rentewijziging).goedGemeld = false ∧ ({ ingang := d + 1, gemeld := some d, bedragVermeld := false } : Rentewijziging).goedGemeld = false ∧
    ({ ingang := d + 1, gemeld := some d, schemaWijzigt := true } : Rentewijziging).goedGemeld = false ∧ ({ ingang := d + 1, gemeld := some d, schemaWijzigt := true, schemaVermeld := true } : Rentewijziging).goedGemeld = true ∧ ({ ingang := d + 1, gemeld := some d, duurzameDrager := false } : Rentewijziging).goedGemeld = false ∧
    [({ overeengekomen := false } : Referentieafspraak), { publiekBekend := false }, { inGebouwen := false }].any (·.werkt) = false := by
  simp [Rentewijziging.goedGemeld, Rentewijziging.gemeldOpTijd, Rentewijziging.vooraf, Referentieafspraak.werkt]

/-- **Een afspraak over Euribor ontslaat de bank niet van het bericht zelf.** Hoort de klant ook later niets, dan is hij niet goed ingelicht, ook niet bij rood staan. Het periodieke bericht noemt net zo goed de nieuwe betalingen; op een rekeningafschrift is de nieuwe rente genoeg. Zonder afspraak helpt een periodiek bericht niet. -/
theorem art7_62_lid2_nooitGemeld (d : Dag) : let r : Rentewijziging := { ingang := d, gemeld := none, afspraak := some {} }
    r.goedGemeld = false ∧ r.goedGemeldRood true false = false ∧ { r with periodiekGemeld := true }.goedGemeld = true ∧ { r with periodiekGemeld := true, bedragVermeld := false }.goedGemeld = false ∧ { r with periodiekGemeld := true, bedragVermeld := false }.goedGemeldRood true false = true ∧
    { r with periodiekGemeld := true, schemaWijzigt := true }.goedGemeld = false ∧ { r with periodiekGemeld := true, duurzameDrager := false }.goedGemeld = false ∧ { r with periodiekGemeld := true, afspraak := none }.goedGemeld = false := by
  simp [Rentewijziging.goedGemeld, Rentewijziging.goedGemeldRood, Rentewijziging.gemeldOpTijd, Rentewijziging.vooraf, Referentieafspraak.werkt]

/-- **Bij rood staan hoeft de bank een verlaging niet vooraf te melden.** Hogere kosten altijd wel, wat er over de referentierente ook is afgesproken. -/
theorem art7_63_verlaging (r : Rentewijziging) (k : Bool) (d : Dag) : r.goedGemeldRood false k = true ∧ ({ ingang := d, gemeld := none, afspraak := some {}, periodiekGemeld := true } : Rentewijziging).goedGemeldRood true false = true ∧ ({ ingang := d, gemeld := none, afspraak := some {}, periodiekGemeld := true } : Rentewijziging).goedGemeldRood true true = false ∧
    ({ ingang := d, gemeld := none } : Rentewijziging).goedGemeldRood true false = false ∧ ({ ingang := d + 1, gemeld := some d } : Rentewijziging).goedGemeldRood true true = true := by
  simp [Rentewijziging.goedGemeldRood, Rentewijziging.gemeldOpTijd, Rentewijziging.vooraf, Referentieafspraak.werkt]

/-- Een rekeningafschrift bij kort rood staan (art. 7:63 lid 1); de onderdelen naar hun letter. -/
@[artikel "7:63" 1]
structure Roodafschrift where
  onderdelen : List Char
  /-- g: er zijn kosten toegepast; h: er is een minimumbedrag te betalen. -/
  kostenToegepast : Bool := false
  minimumbedrag : Bool := false
  regelmatig : Bool := true
  duurzameDrager : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:63 lid 1: voldoet het afschrift? a periode, b opnemingen, c vorig saldo, d nieuw saldo, e betalingen, f debetrente, g kosten, h minimumbedrag. -/
@[artikel "7:63" 1]
def Roodafschrift.voldoet (a : Roodafschrift) : Bool :=
  a.regelmatig && a.duurzameDrager && ['a', 'b', 'c', 'd', 'e', 'f'].all a.onderdelen.contains && (!a.kostenToegepast || a.onderdelen.contains 'g') && (!a.minimumbedrag || a.onderdelen.contains 'h')

/-- Een afschrift zonder rentepercentage voldoet niet, en kosten die zijn gerekend moeten erop staan. -/
theorem art7_63_afschrift : let zes := ['a', 'b', 'c', 'd', 'e', 'f']
    ({ onderdelen := zes } : Roodafschrift).voldoet = true ∧ zes.all (fun c => !({ onderdelen := zes.erase c } : Roodafschrift).voldoet) = true ∧ ({ onderdelen := zes, kostenToegepast := true } : Roodafschrift).voldoet = false ∧ ({ onderdelen := 'g' :: zes, kostenToegepast := true } : Roodafschrift).voldoet = true ∧
    ({ onderdelen := zes, minimumbedrag := true } : Roodafschrift).voldoet = false ∧ ({ onderdelen := 'h' :: zes, minimumbedrag := true } : Roodafschrift).voldoet = true ∧ ({ onderdelen := zes, regelmatig := false } : Roodafschrift).voldoet = false ∧ ({ onderdelen := zes, duurzameDrager := false } : Roodafschrift).voldoet = false := by decide

/-- Art. 7:64: is een nieuw dekkingspercentage of een nieuwe spreidingseis goed gemeld? Op de dag zelf dat zij ingaat, op de afgesproken manier (art. 7:61 lid 7 onder c). -/
@[artikel "7:64"]
def art7_64_gemeld (ingang gemeld : Dag) (afgesprokenWijze : Bool) : Bool := gemeld == ingang && afgesprokenWijze

/-- **Bij beleggen met geleend geld hoor je het pas op de dag zelf.** Een rentewijziging moet daarentegen vooraf worden gemeld, ook bij effectenkrediet. -/
theorem art7_64_zelfdeDag (d : Dag) : art7_64_gemeld d d true = true ∧ art7_64_gemeld d (d + 1) true = false ∧ art7_64_gemeld d d false = false ∧ ({ ingang := d, gemeld := some d } : Rentewijziging).goedGemeld = false := by
  simp [art7_64_gemeld, Rentewijziging.goedGemeld, Rentewijziging.gemeldOpTijd, Rentewijziging.vooraf]

/-! ## Opzeggen (art. 7:65) -/

/-- Art. 7:65 lid 1: de dag waarop een krediet eindigt als de consument opzegt. `none`: het heeft een bepaalde looptijd, en dan geeft dit lid geen recht om op te zeggen. Zonder afspraak meteen; een langere termijn dan een maand telt voor een maand. Leeskeuze: het beding blijft voor het toegestane deel staan. -/
@[artikel "7:65" 1]
def art7_65_lid1_einde (onbepaaldeTijd : Bool) (opgezegd : Dag) (bedongenTot : Option Dag) : Option Dag := if onbepaaldeTijd then some (bedongenTot.elim opgezegd fun t => min t (maandenLater opgezegd 1)) else none

/-- Art. 7:65 lid 1: wat de consument voor het opzeggen betaalt, als er kosten zijn bedongen. -/
@[artikel "7:65" 1]
def art7_65_lid1_kosten (_bedongen : Nat) : Nat := 0

/-- Een opzegging door de kredietgever (art. 7:65 lid 2). -/
@[artikel "7:65" 2]
structure Kredietopzegging where
  onbepaaldeTijd : Bool := true
  overeengekomen : Bool := true
  duurzameDrager : Bool := true
  ontvangen : Dag
  tegen : Dag
  deriving DecidableEq, Repr

/-- Art. 7:65 lid 2: eindigt het krediet door deze opzegging? Alleen met een afspraak, op papier en met een termijn van ten minste twee maanden. -/
@[artikel "7:65" 2]
def Kredietopzegging.werkt (o : Kredietopzegging) : Bool := o.onbepaaldeTijd && o.overeengekomen && o.duurzameDrager && decide (maandenLater o.ontvangen 2 ≤ o.tegen)

/-- **De klant kan meteen weg, de bank pas na twee maanden.** Opgezegd op 2 maart 2026: de klant is uiterlijk 2 april vrij, wat er ook is bedongen; de bank kan niet eerder dan tegen 2 mei. -/
theorem art7_65_ongelijk (k : Nat) : let d := Datum.nr ⟨2026, 3, 2⟩
    art7_65_lid1_einde true d none = some d ∧ art7_65_lid1_einde true d (some (Datum.nr ⟨2026, 6, 2⟩)) = some (Datum.nr ⟨2026, 4, 2⟩) ∧ art7_65_lid1_einde true d (some (Datum.nr ⟨2026, 3, 9⟩)) = some (Datum.nr ⟨2026, 3, 9⟩) ∧ art7_65_lid1_kosten k = 0 ∧
    ({ ontvangen := d, tegen := Datum.nr ⟨2026, 5, 2⟩ } : Kredietopzegging).werkt = true ∧ ({ ontvangen := d, tegen := Datum.nr ⟨2026, 5, 1⟩ } : Kredietopzegging).werkt = false ∧ ({ ontvangen := d, tegen := Datum.nr ⟨2027, 5, 1⟩, overeengekomen := false } : Kredietopzegging).werkt = false ∧
    ({ ontvangen := d, tegen := Datum.nr ⟨2027, 5, 1⟩, duurzameDrager := false } : Kredietopzegging).werkt = false ∧ ({ ontvangen := d, tegen := Datum.nr ⟨2027, 5, 1⟩, onbepaaldeTijd := false } : Kredietopzegging).werkt = false := by
  refine ⟨rfl, by decide +kernel, by decide +kernel, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Het bevriezen van een krediet: de consument mag niets meer opnemen (art. 7:65 lid 3). -/
@[artikel "7:65" 3]
structure Kredietbevriezing where
  /-- De kredietovereenkomst heeft een onbepaalde looptijd. Doorlopend krediet kan ook voor een vaste tijd zijn gesloten. -/
  onbepaaldeTijd : Bool := true
  overeengekomen : Bool := true
  /-- Op objectieve gronden, zoals een vermoeden van misbruik of een sterk verhoogd risico (oordeel). -/
  objectieveGronden : Bool := true
  op : Dag
  /-- De dag waarop de consument het met de gronden op een duurzame drager hoorde; `none`: niet. -/
  gemeld : Option Dag
  /-- Vooraf melden was mogelijk. -/
  voorafMogelijk : Bool := true
  /-- Andere Europese regels verbieden de melding, of zij schaadt de openbare orde of veiligheid. -/
  meldenVerboden : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:65 lid 3: mag de kredietgever nieuwe opnemingen blokkeren? Alleen bij een krediet met onbepaalde looptijd.
Leeskeuze: een beding dat hem dit bij een vaste looptijd toestaat, wijkt ten nadele van de consument af (art. 7:73 lid 1), want het lid geeft de bevoegdheid alleen bij een onbepaalde looptijd. Andere lezing: het lid regelt een vaste looptijd niet, dus is er niets om van af te wijken en mag het beding. -/
@[artikel "7:65" 3]
def Kredietbevriezing.mag (b : Kredietbevriezing) : Bool := b.onbepaaldeTijd && b.overeengekomen && b.objectieveGronden

/-- Art. 7:65 lid 3: is de consument op tijd ingelicht? Als het kan vooraf, en anders uiterlijk onmiddellijk daarna, hier op de dag zelf. -/
@[artikel "7:65" 3]
def Kredietbevriezing.opTijdGemeld (b : Kredietbevriezing) : Bool := b.meldenVerboden || b.gemeld.any fun g => decide (g < b.op) || (!b.voorafMogelijk && g == b.op)

/-- **De bank mag je krediet dichtzetten, maar moet zeggen waarom**, tenzij zij een witwasonderzoek zou verraden. -/
theorem art7_65_lid3_witwassen (d : Dag) : ({ op := d, gemeld := none } : Kredietbevriezing).mag = true ∧ ({ op := d, gemeld := none } : Kredietbevriezing).opTijdGemeld = false ∧ ({ op := d, gemeld := none, meldenVerboden := true } : Kredietbevriezing).opTijdGemeld = true ∧
    ({ op := d, gemeld := some d } : Kredietbevriezing).opTijdGemeld = false ∧ ({ op := d, gemeld := some d, voorafMogelijk := false } : Kredietbevriezing).opTijdGemeld = true ∧ ({ op := d, gemeld := some (d + 1), voorafMogelijk := false } : Kredietbevriezing).opTijdGemeld = false ∧
    ({ op := d + 1, gemeld := some d } : Kredietbevriezing).opTijdGemeld = true ∧ ({ op := d, gemeld := none, objectieveGronden := false } : Kredietbevriezing).mag = false ∧ ({ op := d, gemeld := none, overeengekomen := false } : Kredietbevriezing).mag = false := by
  simp [Kredietbevriezing.mag, Kredietbevriezing.opTijdGemeld]

/-- **Een doorlopend krediet voor vijf jaar kan de bank niet met een beroep op art. 7:65 dichtzetten of opzeggen, en de klant kan het zelf ook niet volgens dat artikel opzeggen**: alle drie de leden gaan over een onbepaalde looptijd. Een beding dat de bank die macht bij een krediet van 2026 tot 2031 toch geeft, is volgens de gekozen lezing vernietigbaar (zie `Kredietbevriezing.mag`). -/
theorem art7_65_vasteLooptijd (o t : Dag) (b : Option Dag) : ({ onbepaaldeTijd := false, op := o, gemeld := b } : Kredietbevriezing).mag = false ∧ ({ op := o, gemeld := b } : Kredietbevriezing).mag = true ∧ art7_65_lid1_einde false o b = none ∧
    ({ onbepaaldeTijd := false, ontvangen := o, tegen := t } : Kredietopzegging).werkt = false ∧ ({ gesloten := Datum.nr ⟨2026, 3, 2⟩, terugUiterlijk := some (Datum.nr ⟨2031, 3, 2⟩) } : Krediet).beding "65" 3 = .vernietigbaar := ⟨rfl, rfl, rfl, rfl, by decide +kernel⟩

/-! ## Rood staan en achterstand (art. 7:70 en 7:70a) -/

/-- Een overschrijding van het saldo of van wat was afgesproken (art. 7:70 lid 2). -/
@[artikel "7:70" 2]
structure Roodstand where
  sinds : Dag
  /-- De overschrijding is aanzienlijk (oordeel). -/
  aanzienlijk : Bool := true
  /-- Wat op een duurzame drager is gemeld: a de overschrijding, b het bedrag, c de debetrente, d boetes, kosten of achterstandsrente. -/
  gemeld : List Char := []
  /-- d: er zijn zulke boetes, kosten of rente. -/
  boetes : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:70 lid 2: moet de bank op dag `d` hebben bericht? Bij een aanzienlijke overschrijding die meer dan een maand duurt. -/
@[artikel "7:70" 2]
def Roodstand.moetMelden (r : Roodstand) (d : Dag) : Bool := r.aanzienlijk && decide (maandenLater r.sinds 1 < d)

/-- Is op dag `d` aan art. 7:70 lid 2 voldaan? -/
@[artikel "7:70" 2]
def Roodstand.voldoet (r : Roodstand) (d : Dag) : Bool := !r.moetMelden d || (['a', 'b', 'c'].all r.gemeld.contains && (!r.boetes || r.gemeld.contains 'd'))

/-- Art. 7:70 lid 1: voldoet de rekeningovereenkomst die rood staan mogelijk maakt? De informatie van art. 6 lid 1 onder e van de richtlijn (rente, voorwaarden en kosten) staat erin, en komt op een duurzame drager en op gezette tijden terug. -/
@[artikel "7:70" 1]
def art7_70_lid1_rekening (biedtOverschrijding : Bool) (vermeldt : List Char) (duurzameDrager opGezetteTijden : Bool) : Bool := !biedtOverschrijding || ((RichtlijnConsumentenkrediet.art6_lid1_onderdelen.filter (· == 'e')).all vermeldt.contains && duurzameDrager && opGezetteTijden)

/-- **Wie ruim een maand flink rood staat, moet van zijn bank horen wat dat kost.** Rood sinds 2 maart 2026: op 2 april hoeft het nog niet, op 3 april wel. -/
theorem art7_70_maandRood (a b : Bool) : let r : Roodstand := { sinds := Datum.nr ⟨2026, 3, 2⟩ }; let nu := Datum.nr ⟨2026, 4, 3⟩
    r.moetMelden (Datum.nr ⟨2026, 4, 2⟩) = false ∧ r.moetMelden nu = true ∧ r.voldoet nu = false ∧ { r with aanzienlijk := false }.voldoet nu = true ∧ { r with gemeld := ['a', 'b', 'c'] }.voldoet nu = false ∧ { r with gemeld := ['a', 'b', 'c'], boetes := false }.voldoet nu = true ∧
    { r with gemeld := ['a', 'b', 'c', 'd'] }.voldoet nu = true ∧ { r with gemeld := ['a', 'b', 'd'] }.voldoet nu = false ∧ art7_70_lid1_rekening false [] a b = true ∧ art7_70_lid1_rekening true ['e'] true true = true ∧ art7_70_lid1_rekening true [] true true = false ∧
    art7_70_lid1_rekening true ['e'] false true = false ∧ art7_70_lid1_rekening true ['e'] true false = false := by cases a <;> cases b <;> decide +kernel

/-- Wat een kredietgever kan doen voordat hij gaat invorderen (art. 7:70a lid 3 en 7:128aa lid 3). De lijst is niet uitputtend. -/
@[artikel "7:70a" 3, artikel "7:128aa" 3]
inductive Respijtmaatregel where
  /-- a: gehele of gedeeltelijke herfinanciering. -/ | herfinanciering
  /-- b 1° -/ | langereLooptijd
  /-- 2° -/ | anderSoortKrediet
  /-- 3° -/ | uitstelVanBetaling
  /-- 4° -/ | lagereRente
  /-- 5° -/ | aflossingsvrijePeriode
  /-- 6° -/ | gedeeltelijkeAflossingen
  /-- 7° -/ | valutaomrekening
  /-- 8°: gedeeltelijke kwijtschelding en schuldconsolidatie. -/ | kwijtscheldingEnConsolidatie
  /-- "onder meer": iets anders. -/ | andere
  deriving DecidableEq, Repr

/-- Art. 7:70a lid 3 onder b: wijzigt de maatregel de bestaande voorwaarden? Dan geldt ook art. 7:61a (of 7:125a). -/
@[artikel "7:70a" 3, artikel "7:128aa" 3]
def Respijtmaatregel.wijzigtVoorwaarden : Respijtmaatregel → Bool
  | .herfinanciering | .andere => false
  | _ => true

/-- Een kredietgever die wil invorderen (art. 7:70a en 7:128aa). -/
@[artikel "7:70a" 1, artikel "7:70a" 2, artikel "7:128aa" 1, artikel "7:128aa" 2]
structure Invordering where
  /-- Lid 1: een respijtmaatregel is passend (oordeel). -/
  passend : Bool := true
  /-- Lid 2: hij hield rekening met de omstandigheden van de consument. -/
  omstandighedenMeegewogen : Bool := true
  /-- Lid 1: wat hij aanbood, met het bericht over de wijziging als dat nodig was. -/
  getroffen : List (Respijtmaatregel × Option Wijzigingsbericht) := []
  op : Dag
  deriving DecidableEq, Repr

/-- Art. 7:70a en 7:128aa: mag de kredietgever op deze dag een incasso- of invorderingsprocedure beginnen, of bij woningkrediet een procedure tot executoriale verkoop (art. 7:128aa lid 1)? Alleen na een poging tot respijt, tenzij die niet passend is; wijzigt de maatregel het contract, dan met het bericht van art. 7:61a. -/
@[artikel "7:70a" 1, artikel "7:70a" 2, artikel "7:128aa" 1, artikel "7:128aa" 2]
def Invordering.magBeginnen (i : Invordering) : Bool := i.omstandighedenMeegewogen && (!i.passend || i.getroffen.any fun (m, b) => !m.wijzigtVoorwaarden || b.any (·.voldoet i.op))

/-- **Eerst een regeling, dan pas het incassobureau.** Uitstel is een wijziging van het contract en moet dus ook volgens art. 7:61a zijn uitgelegd; herfinanciering niet. Helpt niets, dan mag hij verder, maar alleen als hij naar de klant heeft gekeken. -/
theorem art7_70a_eerstRespijt (d : Dag) : ({ op := d + 1 } : Invordering).magBeginnen = false ∧ ({ op := d + 1, passend := false } : Invordering).magBeginnen = true ∧ ({ op := d + 1, passend := false, omstandighedenMeegewogen := false } : Invordering).magBeginnen = false ∧
    ({ op := d + 1, getroffen := [(.uitstelVanBetaling, none)] } : Invordering).magBeginnen = false ∧ ({ op := d + 1, getroffen := [(.uitstelVanBetaling, some { ontvangen := some d })] } : Invordering).magBeginnen = true ∧ ({ op := d + 1, getroffen := [(.herfinanciering, none)] } : Invordering).magBeginnen = true ∧
    [Respijtmaatregel.langereLooptijd, .anderSoortKrediet, .uitstelVanBetaling, .lagereRente, .aflossingsvrijePeriode, .gedeeltelijkeAflossingen, .valutaomrekening, .kwijtscheldingEnConsolidatie].all (·.wijzigtVoorwaarden) = true ∧ Respijtmaatregel.andere.wijzigtVoorwaarden = false := by
  simp [Invordering.magBeginnen, Respijtmaatregel.wijzigtVoorwaarden, Wijzigingsbericht.voldoet]

end Wetgeving.BurgerlijkWetboek
