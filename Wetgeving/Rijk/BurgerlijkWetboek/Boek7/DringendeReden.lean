import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ArbeidLoonbetaling

/-!
# Burgerlijk Wetboek Boek 7, titel 10, afdeling 9: de dringende reden (art. 7:677 lid 1, 7:678 lid 1 en 2 en 7:679 lid 1 en 2)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Hier staat wanneer een partij onverwijld mag opzeggen. Wat dat kost, welke bedingen nietig zijn en de proeftijd staan in `OntslagStaandeVoet.lean`. Een ander bestand geeft een geval als `Dringendheid`; `Dringendheid.opzegging` maakt daar de
opzegging van waar art. 7:670a, 7:671 en 7:672 mee rekenen.

**Lezingen.**
1. *De lijst (7:678 lid 2 en 7:679 lid 2).* "zullen onder andere aanwezig geacht kunnen worden": de voorbeelden binden de rechter naar geen van beide kanten. Beslissend is lid 1. Een voorbeeld is dus niet genoeg, en wat net buiten een voorbeeld valt, zoals dronkenschap zonder waarschuwing, kan
   toch een dringende reden zijn. Andere lezing: wat een voorbeeld noemt maar niet helemaal vervult, is geen dringende reden.
2. *Daden, eigenschappen of gedragingen van de werknemer (7:678 lid 1).* Iets dat niet uit de werknemer voortkomt, zoals een slecht jaar, is voor de werkgever nooit een dringende reden. Voor de werknemer vraagt art. 7:679 lid 1 alleen "omstandigheden".
3. *Ondanks waarschuwing (7:678 lid 2 onder g en h).* De waarschuwing hoort alleen bij roekeloos; opzet is ook zonder waarschuwing genoeg. Bij l staat geen waarschuwing.
4. *Gedoogt (7:679 lid 2 onder a en b).* Alleen voor wat een huisgenoot of ondergeschikte van de werkgever doet. Wat hij zelf doet, hoeft niemand te gedogen.

**Invoer.** De oordelen: of van de opzegger redelijkerwijze kan worden gevergd dat hij doorgaat, en of de opzegging en de mededeling "onverwijld" waren.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Wangedrag tegen personen (art. 7:678 lid 2 onder e en f en 7:679 lid 2 onder a en b) -/

/-- Tegen wie het wangedrag zich richt, gezien vanuit de partij die wil opzeggen. -/
@[artikel "7:678" 2, artikel "7:679" 2]
inductive Ontslagslachtoffer where
  /-- De partij die wil opzeggen. -/
  | zelf
  /-- "diens familieleden" -/
  | familielid
  /-- "of huisgenoten" -/
  | huisgenoot
  /-- Een medewerknemer van de werknemer. -/
  | medewerknemer
  /-- Iemand anders, zoals een klant. -/
  | ander
  deriving DecidableEq, Repr

/-- Art. 7:679 lid 2 onder a en b: "de werknemer, diens familieleden of huisgenoten". -/
@[artikel "7:679" 2]
def Ontslagslachtoffer.inEigenKring (s : Ontslagslachtoffer) : Bool := s == .zelf || s == .familielid || s == .huisgenoot

/-- Art. 7:678 lid 2 onder e en f: "de werkgever, diens familieleden of huisgenoten, of zijn medewerknemers". -/
@[artikel "7:678" 2]
def Ontslagslachtoffer.inKringWerkgever (s : Ontslagslachtoffer) : Bool := s.inEigenKring || s == .medewerknemer

/-- Wat iemand een ander aandoet. -/
@[artikel "7:678" 2, artikel "7:679" 2]
inductive Arbeidswangedrag where
  /-- "mishandelt" -/
  | mishandeling
  /-- "grovelijk beledigt" -/
  | belediging (grovelijk : Bool)
  /-- "of op ernstige wijze bedreigt" -/
  | bedreiging (ernstig : Bool)
  /-- Hij "verleidt of tracht te verleiden tot handelingen". `geslaagd`: het bleef niet bij proberen. De handelingen zijn in strijd met de wetten (`metWet`) of met de goede zeden (`metZeden`). -/
  | verleiding (geslaagd metWet metZeden : Bool)
  deriving DecidableEq, Repr

/-- Is het wangedrag zo erg als art. 7:678 lid 2 onder e en f en 7:679 lid 2 onder a en b vragen? -/
@[artikel "7:678" 2, artikel "7:679" 2]
def Arbeidswangedrag.ergGenoeg : Arbeidswangedrag → Bool
  | .mishandeling => true
  | .belediging g => g
  | .bedreiging e => e
  | .verleiding _ w z => w || z

/-- Is het verleiding? Zij staat in een eigen onderdeel. -/
@[artikel "7:678" 2, artikel "7:679" 2]
def Arbeidswangedrag.isVerleiding : Arbeidswangedrag → Bool
  | .verleiding .. => true
  | _ => false

/-- Van wie het wangedrag komt waarvoor de werknemer wil opzeggen. -/
@[artikel "7:679" 2]
inductive Wangedragspleger where
  | werkgever
  /-- "een van zijn huisgenoten". `gedoogd`: de werkgever laat het toe. -/
  | huisgenoot (gedoogd : Bool)
  /-- "of ondergeschikten" -/
  | ondergeschikte (gedoogd : Bool)
  /-- Een ander, zoals een klant. -/
  | ander
  deriving DecidableEq, Repr

/-- Art. 7:679 lid 2 onder a en b: doet de werkgever het zelf, of "gedoogt" hij het van een huisgenoot of ondergeschikte? -/
@[artikel "7:679" 2]
def Wangedragspleger.doorWerkgever : Wangedragspleger → Bool
  | .werkgever => true
  | .huisgenoot g | .ondergeschikte g => g
  | .ander => false

/-! ## De voorbeelden voor de werkgever (art. 7:678 lid 2) -/

/-- Hoe verwijtbaar de werknemer handelde (art. 7:678 lid 2 onder g, h en l). -/
@[artikel "7:678" 2]
inductive Werknemersschuld where
  | opzet
  | roekeloos (gewaarschuwd : Bool)
  /-- Gewone onvoorzichtigheid, of geen schuld. -/
  | minder
  deriving DecidableEq, Repr

/-- Art. 7:678 lid 2 onder g en h: "opzettelijk, of ondanks waarschuwing roekeloos". -/
@[artikel "7:678" 2]
def Werknemersschuld.ondanksWaarschuwing : Werknemersschuld → Bool
  | .opzet => true
  | .roekeloos w => w
  | .minder => false

/-- Art. 7:678 lid 2 onder l: "door opzet of roekeloosheid". -/
@[artikel "7:678" 2]
def Werknemersschuld.opzetOfRoekeloos (s : Werknemersschuld) : Bool := s != .minder

/-- De voorbeelden van een dringende reden voor de werkgever (art. 7:678 lid 2 onder a tot en met l). De velden zijn de voorwaarden die erbij staan. -/
@[artikel "7:678" 2]
inductive OntslagredenWerkgever where
  /-- a: hij toonde "valse of vervalste getuigschriften". `bijSluiten`: "bij het sluiten van de overeenkomst". `misleid`: de werkgever is erdoor misleid. -/
  | valsGetuigschrift (bijSluiten misleid : Bool)
  /-- a: hij gaf "opzettelijk valse inlichtingen … omtrent de wijze waarop zijn vorige arbeidsovereenkomst is geëindigd" (`overVorigEinde`). -/
  | valseInlichtingen (bijSluiten opzettelijk overVorigEinde : Bool)
  /-- b: hij blijkt "de bekwaamheid of geschiktheid … te missen tot de arbeid waarvoor hij zich heeft verbonden". `ernstig`: "in ernstige mate". -/
  | ongeschikt (ernstig : Bool)
  /-- c: hij geeft zich over "aan dronkenschap of ander liederlijk gedrag". `gewaarschuwd`: "ondanks waarschuwing". -/
  | liederlijk (gewaarschuwd : Bool)
  /-- d: "diefstal, verduistering, bedrog of andere misdrijven". `onwaardig`: daardoor is hij "het vertrouwen van de werkgever onwaardig". -/
  | misdrijf (onwaardig : Bool)
  /-- e en f: wangedrag tegen iemand. -/
  | wangedrag (wat : Arbeidswangedrag) (tegen : Ontslagslachtoffer)
  /-- g: "eigendom van de werkgever". `beschadigd`; `ernstigGevaar`: "of aan ernstig gevaar blootstelt". -/
  | eigendom (schuld : Werknemersschuld) (beschadigd ernstigGevaar : Bool)
  /-- h: hij stelt "zich zelf of anderen" aan gevaar bloot. -/
  | gevaar (schuld : Werknemersschuld) (ernstig : Bool)
  /-- i: hij maakt "bijzonderheden aangaande de huishouding of het bedrijf van de werkgever" bekend. `geheim`: "die hij behoorde geheim te houden". -/
  | geheimBekend (geheim : Bool)
  /-- j: hij weigert "bevelen of opdrachten". `namensWerkgever`: "door of namens de werkgever verstrekt". -/
  | weigering (hardnekkig redelijk namensWerkgever : Bool)
  /-- k: hij veronachtzaamt "op andere wijze … de plichten …, welke de arbeidsovereenkomst hem oplegt". -/
  | plichtverzuim (grovelijk : Bool)
  /-- l: hij "geraakt of blijft" buiten staat "de bedongen arbeid te verrichten". -/
  | buitenStaat (schuld : Werknemersschuld)
  deriving DecidableEq, Repr

/-- Het onderdeel van art. 7:678 lid 2 waar het voorbeeld staat. -/
@[artikel "7:678" 2]
def OntslagredenWerkgever.onderdeel : OntslagredenWerkgever → Char
  | .valsGetuigschrift .. | .valseInlichtingen .. => 'a'
  | .ongeschikt _ => 'b'
  | .liederlijk _ => 'c'
  | .misdrijf _ => 'd'
  | .wangedrag w _ => if w.isVerleiding then 'f' else 'e'
  | .eigendom .. => 'g'
  | .gevaar .. => 'h'
  | .geheimBekend _ => 'i'
  | .weigering .. => 'j'
  | .plichtverzuim _ => 'k'
  | .buitenStaat _ => 'l'

/-- Art. 7:678 lid 2 onder a tot en met l: doet het voorbeeld zich helemaal voor? -/
@[artikel "7:678" 2]
def OntslagredenWerkgever.vervuld : OntslagredenWerkgever → Bool
  | .valsGetuigschrift s m => s && m
  | .valseInlichtingen s o v => s && o && v
  | .ongeschikt e => e
  | .liederlijk w => w
  | .misdrijf o => o
  | .wangedrag w t => w.ergGenoeg && t.inKringWerkgever
  | .eigendom s b g => s.ondanksWaarschuwing && (b || g)
  | .gevaar s e => s.ondanksWaarschuwing && e
  | .geheimBekend g => g
  | .weigering h r n => h && r && n
  | .plichtverzuim g => g
  | .buitenStaat s => s.opzetOfRoekeloos

/-- **Elk voorbeeld van a tot en met l vraagt meer dan het feit alleen.** In de eerste rij is aan alles voldaan, in de tweede ontbreekt telkens één voorwaarde: het getuigschrift misleidde niemand, de leugen ging niet over het vorige ontslag, de waarschuwing ontbrak, de belediging was niet grof, het slachtoffer was een klant, het bevel was onredelijk. -/
theorem art7_678_lid2_voorwaarden : let goed : List OntslagredenWerkgever := [.valsGetuigschrift true true, .valseInlichtingen true true true, .ongeschikt true, .liederlijk true, .misdrijf true, .wangedrag .mishandeling .zelf, .wangedrag (.verleiding false true false) .zelf,
      .eigendom .opzet true false, .gevaar .opzet true, .geheimBekend true, .weigering true true true, .plichtverzuim true, .buitenStaat .opzet]
    let fout : List OntslagredenWerkgever := [.valsGetuigschrift false true, .valsGetuigschrift true false, .valseInlichtingen false true true, .valseInlichtingen true false true, .valseInlichtingen true true false, .ongeschikt false, .liederlijk false, .misdrijf false, .wangedrag (.belediging false) .zelf, .wangedrag (.bedreiging false) .zelf, .wangedrag .mishandeling .ander, .wangedrag (.verleiding true false false) .zelf, .wangedrag (.verleiding true true true) .ander, .eigendom .opzet false false,
      .gevaar .opzet false, .geheimBekend false, .weigering false true true, .weigering true false true, .weigering true true false, .plichtverzuim false, .buitenStaat .minder]
    goed.all (·.vervuld) = true ∧ goed.map (·.onderdeel) = "aabcdefghijkl".toList ∧ fout.any (·.vervuld) = false ∧ (fout.map (·.onderdeel)).eraseDups = "abcdefghijkl".toList := by decide

/-- **Roekeloos is bij schade en gevaar pas na een waarschuwing een voorbeeld, opzet meteen.** Wie zich door roekeloosheid arbeidsongeschikt maakt, hoeft niet te zijn gewaarschuwd. Ernstig gevaar voor de spullen van de werkgever is genoeg, ook als er niets stukging. -/
theorem art7_678_roekeloos (w b g : Bool) : (OntslagredenWerkgever.eigendom (.roekeloos w) true g).vervuld = w ∧ (OntslagredenWerkgever.gevaar (.roekeloos w) true).vervuld = w ∧ (OntslagredenWerkgever.buitenStaat (.roekeloos w)).vervuld = true ∧
    (OntslagredenWerkgever.eigendom .opzet b true).vervuld = true ∧ (OntslagredenWerkgever.eigendom .opzet b false).vervuld = b ∧ (OntslagredenWerkgever.eigendom .minder b g).vervuld = false ∧ (OntslagredenWerkgever.gevaar .minder g).vervuld = false := by
  cases w <;> cases b <;> cases g <;> decide

/-! ## De voorbeelden voor de werknemer (art. 7:679 lid 2) -/

/-- Loon dat niet op tijd kwam. Art. 7:679 lid 2 onder c zegt "het loon", dus niet alleen dat in geld. -/
@[artikel "7:679" 2]
inductive Loonverzuim where
  | inGeld (a : Loonachterstand)
  /-- Ander loon (art. 7:617 lid 1 onder b tot en met e), zoals het gebruik van een woning of een kerstpakket. `bepaaldOp`: "de daarvoor bepaalde tijd". `verstrektOp`: de dag waarop het helemaal was verstrekt; `none`: nog niet. -/
  | inNatura (bepaaldOp : Dag) (verstrektOp : Option Dag)
  deriving DecidableEq, Repr

/-- De voorbeelden van een dringende reden voor de werknemer (art. 7:679 lid 2 onder a tot en met j). -/
@[artikel "7:679" 2]
inductive OntslagredenWerknemer where
  /-- a en b: wangedrag van de werkgever, of van een ander dat hij gedoogt. -/
  | wangedrag (wat : Arbeidswangedrag) (tegen : Ontslagslachtoffer) (door : Wangedragspleger)
  /-- c: loon dat hij "niet op de daarvoor bepaalde tijd voldoet". `op`: de dag waarop de werknemer opzegt. -/
  | loonTeLaat (loon : Loonverzuim) (op : Dag)
  /-- d: "kost en inwoning". -/
  | kostEnInwoning (overeengekomen behoorlijk : Bool)
  /-- e: hij verschaft "geen voldoende arbeid". `resultaatloon`: het loon is "afhankelijk van de uitkomsten van de te verrichten arbeid". -/
  | teWeinigArbeid (resultaatloon : Bool)
  /-- f: hij verschaft hulp "niet of niet in behoorlijke mate". `bedongen`: "de bedongen hulp". -/
  | geenHulp (resultaatloon bedongen : Bool)
  /-- g -/
  | plichtverzuim (grovelijk : Bool)
  /-- h: hij gelast de werknemer "arbeid in het bedrijf van een andere werkgever te verrichten". `aardBrengtMee`: "de aard van de arbeidsovereenkomst" brengt dit mee. `geweigerd`: "niettegenstaande diens weigering". -/
  | bijAndereWerkgever (aardBrengtMee geweigerd : Bool)
  /-- i: gevaren "voor leven, gezondheid, zedelijkheid of goede naam" als de overeenkomst voortduurt. `duidelijk`: zij waren al duidelijk bij het sluiten van de overeenkomst. -/
  | gevaar (ernstig duidelijk : Bool)
  /-- j: hij raakt "door ziekte of andere oorzaken" buiten staat "de bedongen arbeid te verrichten". `eigenToedoen`: niet "zonder zijn toedoen". -/
  | buitenStaat (eigenToedoen : Bool)
  deriving DecidableEq, Repr

/-- Het onderdeel van art. 7:679 lid 2 waar het voorbeeld staat. -/
@[artikel "7:679" 2]
def OntslagredenWerknemer.onderdeel : OntslagredenWerknemer → Char
  | .wangedrag w .. => if w.isVerleiding then 'b' else 'a'
  | .loonTeLaat .. => 'c'
  | .kostEnInwoning .. => 'd'
  | .teWeinigArbeid _ => 'e'
  | .geenHulp .. => 'f'
  | .plichtverzuim _ => 'g'
  | .bijAndereWerkgever .. => 'h'
  | .gevaar .. => 'i'
  | .buitenStaat _ => 'j'

/-- Art. 7:679 lid 2 onder c: is het loon op dag `op` te laat? De betaaldag is voorbij en op die dag was nog niet alles betaald. -/
@[artikel "7:679" 2]
def Loonachterstand.teLaatVoldaan (a : Loonachterstand) (op : Dag) : Bool :=
  decide (a.betaaldag < op) && decide (((a.betalingen.filter (·.1 ≤ a.betaaldag)).map (·.2)).sum < a.verschuldigd)

/-- Art. 7:679 lid 2 onder c: voldeed de werkgever op dag `op` dit loon "niet op de daarvoor bepaalde tijd"? -/
@[artikel "7:679" 2]
def Loonverzuim.teLaat (op : Dag) : Loonverzuim → Bool
  | .inGeld a => a.teLaatVoldaan op
  | .inNatura bepaald verstrekt => decide (bepaald < op) && !verstrekt.any (· ≤ bepaald)

/-- Art. 7:679 lid 2 onder a tot en met j: doet het voorbeeld zich helemaal voor? -/
@[artikel "7:679" 2]
def OntslagredenWerknemer.vervuld : OntslagredenWerknemer → Bool
  | .wangedrag w t d => w.ergGenoeg && t.inEigenKring && d.doorWerkgever
  | .loonTeLaat l op => l.teLaat op
  | .kostEnInwoning o b => o && !b
  | .teWeinigArbeid r => r
  | .geenHulp r b => r && b
  | .plichtverzuim g => g
  | .bijAndereWerkgever a w => !a && w
  | .gevaar e d => e && !d
  | .buitenStaat t => !t

/-- **Ook voor de werknemer heeft elk voorbeeld zijn voorwaarden.** Te weinig werk is alleen een voorbeeld bij loon naar resultaat, en wie zelf ziek wordt door eigen toedoen of de gevaren van tevoren kende, valt er niet onder. -/
theorem art7_679_lid2_voorwaarden (loon : Loonverzuim) (op : Dag) (h : loon.teLaat op = true) :
    let goed : List OntslagredenWerknemer := [.wangedrag .mishandeling .zelf .werkgever, .wangedrag (.verleiding false false true) .zelf .werkgever, .loonTeLaat loon op, .kostEnInwoning true false, .teWeinigArbeid true, .geenHulp true true, .plichtverzuim true, .bijAndereWerkgever false true, .gevaar true false, .buitenStaat false]
    let fout : List OntslagredenWerknemer := [.wangedrag (.belediging false) .zelf .werkgever, .wangedrag .mishandeling .zelf (.ondergeschikte false), .wangedrag (.verleiding true false false) .zelf .werkgever, .loonTeLaat (.inNatura 100 (some 100)) 101, .kostEnInwoning false false, .kostEnInwoning true true, .teWeinigArbeid false, .geenHulp false true, .geenHulp true false, .plichtverzuim false, .bijAndereWerkgever true true, .bijAndereWerkgever false false, .gevaar false false, .gevaar true true, .buitenStaat true]
    goed.all (·.vervuld) = true ∧ goed.map (·.onderdeel) = "abcdefghij".toList ∧ fout.any (·.vervuld) = false ∧ (fout.map (·.onderdeel)).eraseDups = "abcdefghij".toList := by
  refine ⟨?_, by rfl, by decide, by decide⟩
  simp only [List.all_cons, List.all_nil, OntslagredenWerknemer.vervuld, h]; decide

/-- **Een dag te laat is te laat, en een deel op tijd is niet genoeg.** Op de betaaldag zelf kan de werknemer nog niet klagen. Dat alles later alsnog is betaald, neemt de reden niet weg. -/
theorem art7_679_lid2_c_grens : let a (betalingen : List (Dag × Nat)) : Loonachterstand := { betaaldag := 100, loon := 300000, betalingen := betalingen }
    (a []).teLaatVoldaan 100 = false ∧ (a []).teLaatVoldaan 101 = true ∧ (a [(100, 300000)]).teLaatVoldaan 101 = false ∧ (a [(100, 299999)]).teLaatVoldaan 101 = true ∧ (a [(101, 300000)]).teLaatVoldaan 102 = true := by decide

/-- **Ook loon in natura moet op tijd komen.** Krijgt de werknemer het beloofde kerstpakket of de bedongen woning een dag te laat of helemaal niet, dan is dat een voorbeeld van een dringende reden, net als te laat betaald geld. -/
theorem art7_679_lid2_c_natura (a : Loonachterstand) (op : Dag) : let v (l : Loonverzuim) (op : Dag) := (OntslagredenWerknemer.loonTeLaat l op).vervuld
    v (.inNatura 100 none) 101 = true ∧ v (.inNatura 100 none) 100 = false ∧ v (.inNatura 100 (some 101)) 102 = true ∧ v (.inNatura 100 (some 100)) 102 = false ∧ v (.inGeld a) op = a.teLaatVoldaan op := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Een collega slaan is voor de werkgever een voorbeeld van een dringende reden, een geslagen collega voor de werknemer niet.** Art. 7:679 noemt alleen hemzelf, zijn familieleden en zijn huisgenoten. Een klant noemen beide lijsten niet. -/
theorem art7_678_en_7_679_slachtoffer (s : Ontslagslachtoffer) : ((OntslagredenWerkgever.wangedrag .mishandeling s).vervuld = false ↔ s = .ander) ∧
    ((OntslagredenWerknemer.wangedrag .mishandeling s .werkgever).vervuld = false ↔ s = .medewerknemer ∨ s = .ander) := by cases s <;> decide

/-- **Kijkt de werkgever weg als een chef iemand slaat of bedreigt, dan telt dat als zijn eigen wangedrag.** Wist hij van niets, dan niet, en wat een klant doet evenmin. Een gewone ruzie is niet genoeg. Aanzetten tot iets dat niet mag, telt ook als het bij proberen blijft. -/
theorem art7_679_lid2_gedoogt (g erg geslaagd wet zeden : Bool) : let v (w : Arbeidswangedrag) (d : Wangedragspleger) := (OntslagredenWerknemer.wangedrag w .zelf d).vervuld
    v .mishandeling (.ondergeschikte g) = g ∧ v .mishandeling (.huisgenoot g) = g ∧ v .mishandeling .werkgever = true ∧ v .mishandeling .ander = false ∧ v (.belediging erg) .werkgever = erg ∧ v (.bedreiging erg) .werkgever = erg ∧
    v (.verleiding geslaagd wet zeden) .werkgever = (wet || zeden) ∧ v (.verleiding geslaagd true zeden) (.ondergeschikte g) = g := by
  cases g <;> cases erg <;> cases geslaagd <;> cases wet <;> cases zeden <;> decide

/-! ## Wanneer de reden dringend is (art. 7:678 lid 1 en 7:679 lid 1) -/

/-- Waarom de werkgever wil opzeggen. -/
@[artikel "7:678" 1, artikel "7:678" 2]
inductive Werkgeversaanleiding where
  /-- Iets uit de lijst van art. 7:678 lid 2, al dan niet helemaal vervuld. -/
  | genoemd (r : OntslagredenWerkgever)
  /-- Andere "daden, eigenschappen of gedragingen van de werknemer". -/
  | andersVanWerknemer
  /-- Iets dat niet uit de werknemer voortkomt. -/
  | buitenWerknemer
  deriving DecidableEq, Repr

/-- Een mogelijke dringende reden. `nietTeVergen`: zij heeft ten gevolge dat van de opzegger "redelijkerwijze niet kan gevergd worden de arbeidsovereenkomst te laten voortduren" (oordeel). -/
@[artikel "7:677" 1, artikel "7:678" 1, artikel "7:679" 1]
inductive Dringendheid where
  | voorWerkgever (a : Werkgeversaanleiding) (nietTeVergen : Bool)
  /-- `genoemd`: een voorbeeld uit art. 7:679 lid 2; `none`: andere "omstandigheden". -/
  | voorWerknemer (genoemd : Option OntslagredenWerknemer) (nietTeVergen : Bool)
  deriving DecidableEq, Repr

/-- Welke partij om deze reden kan opzeggen. -/
@[artikel "7:677" 1, artikel "7:678" 1, artikel "7:679" 1]
def Dringendheid.voor : Dringendheid → Arbeidspartij
  | .voorWerkgever .. => .werkgever
  | .voorWerknemer .. => .werknemer

/-- **Art. 7:678 lid 1 en 7:679 lid 1**: is er een dringende reden? -/
@[artikel "7:678" 1, artikel "7:679" 1]
def Dringendheid.aanwezig : Dringendheid → Bool
  | .voorWerkgever a n => n && a != .buitenWerknemer
  | .voorWerknemer _ n => n

/-- Art. 7:678 lid 2 en 7:679 lid 2: doet een voorbeeld uit de wet zich helemaal voor? Dan zal een dringende reden "aanwezig geacht kunnen worden". -/
@[artikel "7:678" 2, artikel "7:679" 2]
def Dringendheid.volgensVoorbeeld : Dringendheid → Bool
  | .voorWerkgever (.genoemd r) _ => r.vervuld
  | .voorWerkgever _ _ => false
  | .voorWerknemer r _ => r.any (·.vervuld)

/-- Een opzegging om een dringende reden. -/
@[artikel "7:677" 1]
structure OpzeggingOpStaandeVoet where
  /-- Er is een dringende reden voor de partij die opzegt: de uitkomst van `Dringendheid.aanwezig`. -/
  dringendeReden : Bool
  /-- "onverwijld op te zeggen" (oordeel) -/
  onverwijldOpgezegd : Bool
  /-- "onder onverwijlde mededeling van die reden aan de wederpartij" (oordeel) -/
  redenOnverwijldGemeld : Bool
  deriving DecidableEq, Repr

/-- **Art. 7:677 lid 1**: mocht de partij onverwijld opzeggen? -/
@[artikel "7:677" 1]
def OpzeggingOpStaandeVoet.terecht (o : OpzeggingOpStaandeVoet) : Bool := o.dringendeReden && o.onverwijldOpgezegd && o.redenOnverwijldGemeld

/-- De opzegging om deze reden door partij `door`. Een reden van de ander geeft haar niets. -/
@[artikel "7:677" 1, artikel "7:678" 1, artikel "7:679" 1]
def Dringendheid.opzegging (r : Dringendheid) (door : Arbeidspartij) (onverwijldOpgezegd redenOnverwijldGemeld : Bool) : OpzeggingOpStaandeVoet :=
  ⟨r.voor == door && r.aanwezig, onverwijldOpgezegd, redenOnverwijldGemeld⟩

/-- **Diefstal is niet altijd genoeg, en de lijst is niet alles.** Kan van de werkgever worden gevergd dat hij doorgaat, dan is er geen dringende reden, ook al staat het voorbeeld in de wet. Kan dat niet, dan is ook dronkenschap zonder waarschuwing of iets buiten de lijst een dringende reden.
Maar een slecht jaar is dat nooit. -/
theorem art7_678_lid1_beslist (r : OntslagredenWerkgever) (n : Bool) : (Dringendheid.voorWerkgever (.genoemd r) n).aanwezig = n ∧ (Dringendheid.voorWerkgever .andersVanWerknemer n).aanwezig = n ∧ (Dringendheid.voorWerkgever .buitenWerknemer n).aanwezig = false ∧
    (Dringendheid.voorWerkgever (.genoemd (.misdrijf true)) false).volgensVoorbeeld = true ∧ (Dringendheid.voorWerkgever (.genoemd (.liederlijk false)) true).volgensVoorbeeld = false ∧ (Dringendheid.voorWerkgever .andersVanWerknemer n).volgensVoorbeeld = false := by
  have h : (Werkgeversaanleiding.genoemd r != .buitenWerknemer) = true := rfl
  cases n <;> simp [Dringendheid.aanwezig, Dringendheid.volgensVoorbeeld, OntslagredenWerkgever.vervuld, h]

/-- **Voor de werknemer telt ook een omstandigheid waar de werkgever niets aan kan doen**, zoals zijn eigen ziekte. Voor de werkgever moet de reden uit de werknemer voortkomen. -/
theorem art7_679_lid1_beslist (r : Option OntslagredenWerknemer) (n : Bool) : (Dringendheid.voorWerknemer r n).aanwezig = n ∧ (Dringendheid.voorWerknemer (some (.buitenStaat false)) false).volgensVoorbeeld = true ∧ (Dringendheid.voorWerknemer none n).volgensVoorbeeld = false ∧
    (Dringendheid.voorWerkgever .buitenWerknemer true).aanwezig = false := ⟨rfl, rfl, rfl, rfl⟩

/-- **Wie niet onverwijld opzegt, is te laat, hoe erg de reden ook was.** Hij moet de reden ook onverwijld noemen. Hoeveel dagen dat zijn, is een oordeel. Ieder kan alleen opzeggen om een reden die voor hemzelf dringend is. -/
theorem art7_677_lid1 (r : Dringendheid) (p : Arbeidspartij) (v m : Bool) : (r.opzegging p false m).terecht = false ∧ (r.opzegging p v false).terecht = false ∧ (r.opzegging r.voor true true).terecht = r.aanwezig ∧ (p ≠ r.voor → (r.opzegging p v m).terecht = false) := by
  refine ⟨by simp [Dringendheid.opzegging, OpzeggingOpStaandeVoet.terecht], by simp [Dringendheid.opzegging, OpzeggingOpStaandeVoet.terecht], by simp [Dringendheid.opzegging, OpzeggingOpStaandeVoet.terecht], fun h => ?_⟩
  have k : (r.voor == p) = false := by simp [Ne.symm h]
  simp [Dringendheid.opzegging, OpzeggingOpStaandeVoet.terecht, k]

end Wetgeving.BurgerlijkWetboek
