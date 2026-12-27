import Basis.VerkeerdeVerwijzing
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Artikelnummer
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Deelneming

/-!
# Wetboek van Strafrecht, Boek 1, titel IX: betekenis van uitdrukkingen (art. 78–90novies)

Bron: BWBR0001854, toestand 17 december 2026.
<https://wetten.overheid.nl/BWBR0001854/2026-12-17>

Art. 86b staat in `Boek1/Rechtsmacht.lean`, art. 88 in `Boek1/Straffen.lean`.
-/

namespace Wetgeving.WetboekVanStrafrecht

/-! ## Art. 78–80: misdrijf, veroordeling, aanslag en samenspanning -/

/-- Wat een verwijzing naar een misdrijf mede omvat (art. 78). -/
@[artikel "78"]
inductive Gelijkstelling where
  | voltooid
  | medeplichtigheid
  | poging
  | voorbereiding
  deriving DecidableEq, Repr

/-- Art. 78: "misdrijf" omvat ook medeplichtigheid, poging en voorbereiding, tenzij het tegendeel volgt. -/
@[artikel "78"]
def art78_omvat (tegendeelVolgt : Bool) : Gelijkstelling → Bool
  | .voltooid => true
  | _ => !tegendeelVolgt

/-- Videohoren (art. 78a). -/
@[artikel "78a"]
structure Videoverhoor where
  /-- Lid 1: het geval is bij algemene maatregel van bestuur uitgezonderd. -/
  uitgezonderd : Bool
  /-- Lid 1: directe beeld- én geluidsverbinding. -/
  beeldEnGeluid : Bool
  /-- Lid 2: de persoon of raadsman, en zo nodig de officier, konden zich erover uitspreken. -/
  meningGevraagd : Bool
  /-- Lid 2: wie leiding geeft aan het verhoor, besliste met oog voor het onderzoek. -/
  beslissingLeider : Bool
  /-- Lid 4: de techniek voldoet aan de eisen. -/
  techniekVoldoet : Bool
  deriving DecidableEq, Repr

/-- Art. 78a: geldt een videogesprek als horen? Tegen de keuze voor video staat geen afzonderlijk rechtsmiddel open
(lid 3). -/
@[artikel "78a" 1, artikel "78a" 2, artikel "78a" 3, artikel "78a" 4]
def Videoverhoor.geldtAlsHoren (v : Videoverhoor) : Bool :=
  !v.uitgezonderd && v.beeldEnGeluid && v.meningGevraagd && v.beslissingLeider && v.techniekVoldoet

/-- Wat als (eerdere) veroordeling kan tellen (art. 78b en 78c). -/
@[artikel "78b", artikel "78c"]
inductive Veroordeling where
  | nederlandseRechter
  /-- Art. 78b: een strafbeschikking. -/
  | strafbeschikking
  /-- Art. 78c: de strafrechter van een andere lidstaat van de Europese Unie, onherroepelijk en voor soortgelijke feiten. -/
  | rechterEU (onherroepelijk soortgelijk : Bool)
  | rechterBuitenEU
  deriving DecidableEq, Repr

/-- Art. 78b en 78c: telt dit als veroordeling? Een buitenlandse alleen waar de wet van een vroegere of voorafgegane
veroordeling spreekt. -/
@[artikel "78b", artikel "78c"]
def Veroordeling.telt (tegendeelVolgt vroegereVeroordeling : Bool) : Veroordeling → Bool
  | .nederlandseRechter => true
  | .strafbeschikking => !tegendeelVolgt
  | .rechterEU o s => vroegereVeroordeling && o && s
  | .rechterBuitenEU => false

/-- Art. 79: een aanslag bestaat vanaf het begin van uitvoering. Daardoor is een aanslag (art. 92–94, 108, 115, 117) al
voltooid waar een ander misdrijf nog poging is. -/
@[artikel "79"]
def art79_aanslag (p : Pogingsfeiten) : Bool := p.beginVanUitvoering

/-- **Bij een aanslag vervalt de strafvermindering voor poging.** Een poging tot moord geeft hoogstens twintig jaar; een
aanslag op de Koning, die even ver kwam, levenslang. -/
theorem art79_volleStraf :
    (art45_maxima levenslangOfBoete).levenslang = false ∧ (levenslangOfBoete.maxima .misdrijf).levenslang = true := by decide

/-- Art. 80: samenspanning bestaat zodra twee of meer personen zijn overeengekomen het misdrijf te plegen. -/
@[artikel "80"]
def art80_samenspanning (personen : Nat) (overeengekomenMisdrijf : Bool) : Bool :=
  decide (2 ≤ personen) && overeengekomenMisdrijf

/-- Art. 80bis: omwenteling: de grondwettige regeringsvorm of de orde van troonopvolging vernietigen of onwettig
veranderen. -/
@[artikel "80bis"]
def art80bis_omwenteling (regeringsvormOfTroonopvolging vernietigen onwettigVeranderen : Bool) : Bool :=
  regeringsvormOfTroonopvolging && (vernietigen || onwettigVeranderen)

/-- Art. 80ter: een verboden plaats is aangewezen krachtens de Wet bescherming staatsgeheimen. -/
@[artikel "80ter"]
def art80ter_verbodenPlaats (aangewezen : Bool) : Bool := aangewezen

/-- Art. 80quater: een geheim gegeven in het belang van de staat; ook gegevens waarvoor geheimhouding geldt krachtens
art. 68 Kernenergiewet. -/
@[artikel "80quater"]
def art80quater_staatsgeheim (belangStaatGebiedt art68Kernenergiewet : Bool) : Bool := belangStaatGebiedt || art68Kernenergiewet

/-! ## Art. 80quinquies–80septies: gegevens, computers en betaalmiddelen -/

/-- Art. 80quinquies: gegevens: een weergave van feiten, begrippen of instructies, op een overeengekomen wijze, geschikt voor
overdracht, interpretatie of verwerking. Dat hoeft niet digitaal te zijn. -/
@[artikel "80quinquies"]
def art80quinquies_gegevens (weergave overeengekomenWijze geschikt : Bool) : Bool :=
  weergave && overeengekomenWijze && geschikt

/-- Art. 80sexies: geautomatiseerd werk: een apparaat of groep verbonden of samenhangende apparaten, waarvan er minstens een
met een programma automatisch computergegevens verwerkt. -/
@[artikel "80sexies"]
def art80sexies_geautomatiseerdWerk (apparaten : List Bool) (verbondenOfSamenhangend : Bool) : Bool :=
  apparaten.any id && (apparaten.length == 1 || verbondenOfSamenhangend)

/-- Een apparaat dat zelf niets verwerkt, hoort bij het geautomatiseerd werk als het aan een computer is gekoppeld. -/
example : art80sexies_geautomatiseerdWerk [false] false = false ∧ art80sexies_geautomatiseerdWerk [true, false] true = true := by
  decide

/-- Een middel om mee te betalen (art. 80septies). -/
@[artikel "80septies"]
inductive Betaalmiddel where
  | muntOfBankbiljet
  | beveiligdVoorwerp
  /-- Een beveiligde registratie of afgeschermde gegevens. -/
  | registratieOfGegevens
  deriving DecidableEq, Repr

/-- Art. 80septies: een niet-contant betaalinstrument is geschikt om een betaalopdracht te geven, ook in virtuele valuta
(lid 2). -/
@[artikel "80septies" 1, artikel "80septies" 2]
def art80septies_betaalinstrument (m : Betaalmiddel) (geschiktVoorBetaalopdracht : Bool) : Bool :=
  m != .muntOfBankbiljet && geschiktVoorBetaalopdracht

/-! ## Art. 81–82a: geweld en letsel -/

/-- Art. 81: iemand bewusteloos of onmachtig maken geldt als geweld. -/
@[artikel "81"]
def art81_geweld (geweld bewusteloosOfOnmachtigGemaakt : Bool) : Bool := geweld || bewusteloosOfOnmachtigGemaakt

/-- Letsel dat art. 82 noemt, en ander letsel. -/
@[artikel "82" 1, artikel "82" 2]
inductive Letsel where
  | zonderUitzichtOpHerstel
  /-- Voortdurend ongeschikt voor ambt of beroep. -/
  | voortdurendOngeschikt
  | afdrijvingOfDoodVrucht
  /-- Lid 2: storing van de verstandelijke vermogens, in dagen. -/
  | verstandelijkeStoring (dagen : Nat)
  /-- Ander letsel; de rechter kan ook dat zwaar noemen, want art. 82 zegt "worden begrepen". -/
  | anders (rechterVindtZwaar : Bool)
  deriving DecidableEq, Repr

/-- Art. 82: is het letsel zwaar? Een storing pas als zij langer dan vier weken duurt. -/
@[artikel "82" 1, artikel "82" 2]
def Letsel.zwaar : Letsel → Bool
  | .verstandelijkeStoring d => decide (28 < d)
  | .anders r => r
  | _ => true

/-- Art. 82a: van het leven beroven omvat ook het doden van een vrucht die naar verwachting buiten het lichaam van de moeder
kan leven. -/
@[artikel "82a"]
def art82a_levenBerooft (mensGedood vruchtGedood levensvatbaar : Bool) : Bool := mensGedood || (vruchtGedood && levensvatbaar)

/-! ## Art. 83–83b: terroristische misdrijven -/

/-- Een plaats in de wet waar een misdrijf staat, voor art. 83 en 83b. -/
structure Wetsplaats where
  artikel : Artikelnr
  /-- 0: het artikel heeft geen leden, of het lid is niet bekend. -/
  lid : Nat := 0
  /-- Het onderdeel, zoals 3 voor "onderdeel 3°"; 0 als dat er niet is. -/
  onderdeel : Nat := 0
  deriving DecidableEq, Repr

/-- Welk misdrijf buiten het wetboek art. 83 noemt. -/
@[artikel "83"]
inductive TerroristischBuitenWetboek where
  /-- Art. 79 Kernenergiewet. -/ | kernenergiewet79
  /-- Art. 80 lid 2 Kernenergiewet; alleen met terroristisch oogmerk. -/ | kernenergiewet80lid2
  /-- Art. 80 lid 3 Kernenergiewet. -/ | kernenergiewet80lid3
  /-- Art. 55 lid 5 Wet wapens en munitie. -/ | wetWapensEnMunitie55lid5
  /-- Art. 6 lid 4 Wet op de economische delicten. -/ | wetEconomischeDelicten6lid4
  /-- Art. 33b Wet explosieven voor civiel gebruik. -/ | wetExplosieven33b
  deriving DecidableEq, Repr

/-- Art. 83a: het terroristisch oogmerk: een van drie doelen. -/
@[artikel "83a"]
structure Oogmerk where
  /-- De bevolking of een deel daarvan ernstige vrees aanjagen. -/
  vreesAanjagen : Bool := false
  /-- Een overheid of internationale organisatie wederrechtelijk dwingen iets te doen, niet te doen of te dulden. -/
  overheidDwingen : Bool := false
  /-- De fundamentele politieke, constitutionele, economische of sociale structuren ernstig ontwrichten of vernietigen. -/
  structurenOntwrichten : Bool := false
  deriving DecidableEq, Repr

/-- Art. 83a: is het oogmerk terroristisch? -/
@[artikel "83a"]
def Oogmerk.terroristisch (o : Oogmerk) : Bool := o.vreesAanjagen || o.overheidDwingen || o.structurenOntwrichten

/-- Art. 83 onder 1°: misdrijven die terroristisch zijn als zij met een terroristisch oogmerk zijn begaan. -/
@[artikel "83"]
def art83_1 (p : Wetsplaats) : Bool :=
  srs!"92 t/m 96, 121, 122, 289".bevat p.artikel ||
    (srs!"108, 115, 117, 164, 174".bevat p.artikel && p.lid == 2) ||
    (srs!"157, 166, 170".bevat p.artikel && p.onderdeel == 3) ||
    (srs!"161quater, 168".bevat p.artikel && p.onderdeel == 2)

/-- Art. 83 onder 2°: bepalingen die de straf wegens een terroristisch oogmerk verhogen, of samenspanning strafbaar stellen. Zoals het er staat: van
art. 138b nog lid 5, hoewel het terroristisch oogmerk sinds 15 mei 2025 in lid 6 staat (`art83_138bVerschoven`). -/
@[artikel "83"]
def art83_2 (p : Wetsplaats) : Bool :=
  srs!"114a, 114b, 120a, 120b, 130a, 176a, 176b, 282c, 289a, 304a, 304b, 415a, 415b".bevat p.artikel ||
    (p.artikel == sr!"138b" && p.lid == 5) || (p.artikel == sr!"354a" && p.lid == 2)

/-- Art. 83 onder 3°: misdrijven die uit zichzelf terroristisch zijn. -/
@[artikel "83"]
def art83_3 (p : Wetsplaats) : Bool :=
  srs!"140a, 282b, 288a".bevat p.artikel || (p.artikel == sr!"285" && p.lid == 3)

/-- Art. 83: is het misdrijf terroristisch? -/
@[artikel "83"]
def terroristischMisdrijf (p : Wetsplaats) (o : Oogmerk) : Bool :=
  (art83_1 p && o.terroristisch) || art83_2 p || art83_3 p

/-- Art. 83, voor misdrijven uit andere wetten. -/
@[artikel "83"]
def TerroristischBuitenWetboek.terroristisch (o : Oogmerk) : TerroristischBuitenWetboek → Bool
  | .kernenergiewet80lid2 => o.terroristisch
  | _ => true

/-- Art. 83b: misdrijven ter voorbereiding of vergemakkelijking van een terroristisch misdrijf. Bij art. 311 en 312 is de
onderdeelaanduiding het nummer in het lid; art. 317 lid 3 verwijst door naar art. 312 lid 2 onder 5°. -/
@[artikel "83b"]
def art83b_voorbereidend (p : Wetsplaats) : Bool :=
  srs!"134a, 322a, 354a, 421".bevat p.artikel ||
    (srs!"131, 318, 326".bevat p.artikel && p.lid == 2) ||
    (srs!"132, 205, 225, 317".bevat p.artikel && p.lid == 3) ||
    (srs!"138b, 285".bevat p.artikel && p.lid == 4) ||
    (p.artikel == sr!"197a" && p.lid == 7) ||
    (p.artikel == sr!"311" && p.lid == 1 && p.onderdeel == 6) ||
    (p.artikel == sr!"312" && p.lid == 2 && p.onderdeel == 5)

/-- **Een terroristische aanval op een computernetwerk telt niet meer als terroristisch misdrijf.** Op 15 mei 2025 kwam er in art. 138b een nieuw
lid 4 bij over buitenlandse mogendheden; de oude leden 4 en 5 schoven op. Art. 83 en 83b schoven niet mee. Naar de letter is nu het
voorbereiden (lid 5) het terroristische misdrijf, een aanval voor een vreemde staat (lid 4) de voorbereiding daarvan, en valt de aanval met
terroristisch oogmerk zelf (lid 6) overal buiten. Bedoeld is dat vermoedelijk niet. -/
@[verkeerdeVerwijzing in "83", staat "138b" lid 5, bedoeld "138b" lid 6,
  verkeerdeVerwijzing in "83b", staat "138b" lid 4, bedoeld "138b" lid 5]
theorem art83_138bVerschoven (o : Oogmerk) :
    terroristischMisdrijf { artikel := sr!"138b", lid := 6 } o = false ∧ art83b_voorbereidend { artikel := sr!"138b", lid := 6 } = false ∧
    terroristischMisdrijf { artikel := sr!"138b", lid := 5 } o = true ∧ art83b_voorbereidend { artikel := sr!"138b", lid := 4 } = true := by
  have h1 : art83_1 { artikel := sr!"138b", lid := 6 } = false := by decide
  have h2 : art83_2 { artikel := sr!"138b", lid := 6 } = false := by decide
  have h3 : art83_3 { artikel := sr!"138b", lid := 6 } = false := by decide
  have h4 : art83_2 { artikel := sr!"138b", lid := 5 } = true := by decide
  refine ⟨?_, by decide, ?_, by decide⟩ <;> simp [terroristischMisdrijf, h1, h2, h3, h4]

/-- **Eén bepaling is beide.** Art. 354a lid 2 is een terroristisch misdrijf (art. 83 onder 2°), en art. 83b noemt heel
art. 354a als voorbereidend misdrijf. -/
theorem art354a_beide (o : Oogmerk) : terroristischMisdrijf { artikel := sr!"354a", lid := 2 } o = true ∧
    art83b_voorbereidend { artikel := sr!"354a", lid := 2 } = true := by
  constructor
  · simp [terroristischMisdrijf, show art83_2 { artikel := sr!"354a", lid := 2 } = true by decide]
  · decide

/-- Moord is alleen met terroristisch oogmerk een terroristisch misdrijf; doodslag met dat oogmerk staat apart in
art. 288a. -/
example : terroristischMisdrijf { artikel := sr!"289" } {} = false ∧
    terroristischMisdrijf { artikel := sr!"289" } { vreesAanjagen := true } = true ∧
    terroristischMisdrijf { artikel := sr!"287" } { vreesAanjagen := true } = false ∧
    terroristischMisdrijf { artikel := sr!"288a" } {} = true := by decide

/-! ## Art. 84–87b: personen, schepen en staten -/

/-- Iemand die als ambtenaar of rechter kan tellen (art. 84). -/
@[artikel "84"]
inductive Functionaris where
  /-- Ambtenaar in de gewone betekenis. -/
  | ambtenaar
  /-- Lid van een algemeen vertegenwoordigend orgaan. -/
  | volksvertegenwoordiger
  | scheidsrechter
  | rechter
  /-- Wie administratieve rechtsmacht uitoefent. -/
  | bestuursrechter
  | militair
  | anders
  deriving DecidableEq, Repr

/-- Art. 84: telt hij als ambtenaar? Bestuursrechters noemt het artikel alleen als rechter; wie door het openbaar gezag is
benoemd, is ook in gewone zin ambtenaar. -/
@[artikel "84" 1, artikel "84" 2, artikel "84" 3]
def Functionaris.isAmbtenaar : Functionaris → Bool
  | .anders => false
  | _ => true

/-- Art. 84 lid 2: telt hij als rechter? -/
@[artikel "84" 2]
def Functionaris.isRechter : Functionaris → Bool
  | .rechter | .scheidsrechter | .bestuursrechter => true
  | _ => false

/-- Art. 84bis: koopman is ieder die een bedrijf uitoefent. -/
@[artikel "84bis"]
def art84bis_koopman (oefentBedrijfUit : Bool) : Bool := oefentBedrijfUit

/-- Wie aan boord is (art. 85). -/
@[artikel "85"]
inductive Boordrol where
  /-- Lid 1: de gezagvoerder of zijn vervanger. -/
  | schipper
  | scheepsofficier
  | scheepsgezel
  | passagier
  deriving DecidableEq, Repr

/-- Art. 85 lid 2: opvarenden: allen aan boord behalve de schipper. -/
@[artikel "85" 1, artikel "85" 2]
def Boordrol.opvarende (r : Boordrol) : Bool := r != .schipper

/-- Art. 85 lid 3: schepelingen: officieren en gezellen. -/
@[artikel "85" 3]
def Boordrol.schepeling : Boordrol → Bool
  | .scheepsofficier | .scheepsgezel => true
  | _ => false

/-- De schipper is geen opvarende, maar valt wel onder art. 8a, dat beide noemt. Elke schepeling is opvarende. -/
theorem Boordrol.schepelingIsOpvarende (r : Boordrol) (h : r.schepeling = true) : r.opvarende = true := by
  cases r <;> simp_all [Boordrol.schepeling, Boordrol.opvarende]

/-- Art. 85 lid 4: een vaartuig of schip in aanbouw is nog geen vaartuig of schip. -/
@[artikel "85" 4]
def art85_lid4_vaartuig (vaartuig inAanbouw : Bool) : Bool := vaartuig && !inAanbouw

/-- Art. 86: een Nederlands schip: een vaartuig dat volgens voor Nederland geldende rechtsregels de vlag van het Koninkrijk mag voeren. Sinds
1 juli 2025 hoeft het geen zeeschip meer te zijn. -/
@[artikel "86"]
def art86_nederlandsSchip (vaartuig magVlagKoninkrijkVoeren : Bool) : Bool := vaartuig && magVlagKoninkrijkVoeren

/-- Art. 86a lid 1: een Nederlands luchtvaartuig: hier geregistreerd, of zonder bemanning verhuurd aan een huurder met zijn
hoofdzetel, of anders zijn vaste verblijfplaats, in Nederland. -/
@[artikel "86a" 1]
def art86a_lid1_nederlands (ingeschreven zonderBemanningVerhuurd huurderInNederland : Bool) : Bool :=
  ingeschreven || (zonderBemanningVerhuurd && huurderInNederland)

/-- Een vlucht, in minuten (art. 86a lid 2 en 3). -/
@[artikel "86a" 2, artikel "86a" 3]
structure Vlucht where
  /-- Begin van het gereedmaken voor deze vlucht. -/
  gereedmaken : Nat
  deurenDicht : Nat
  landing : Nat
  /-- De eerste deur gaat open, of bij een noodlanding: de autoriteiten nemen de verantwoordelijkheid over. -/
  deurOpenOfOvergenomen : Nat
  deriving DecidableEq, Repr

/-- Art. 86a lid 2: in vlucht vanaf het sluiten van alle buitendeuren tot een deur opengaat. -/
@[artikel "86a" 2]
def Vlucht.inVlucht (v : Vlucht) (t : Nat) : Bool := decide (v.deurenDicht ≤ t) && decide (t < v.deurOpenOfOvergenomen)

/-- Art. 86a lid 3: in bedrijf vanaf het gereedmaken tot vierentwintig uur na de landing, en in elk geval zolang het in
vlucht is. -/
@[artikel "86a" 3]
def Vlucht.inBedrijf (v : Vlucht) (t : Nat) : Bool :=
  (decide (v.gereedmaken ≤ t) && decide (t < v.landing + 24 * 60)) || v.inVlucht t

/-- Wat in vlucht is, is in bedrijf. -/
theorem Vlucht.inVlucht_inBedrijf (v : Vlucht) (t : Nat) (h : v.inVlucht t = true) : v.inBedrijf t = true := by
  simp [Vlucht.inBedrijf, h]

/-- Art. 87 lid 1 en 2: vijand omvat opstandelingen, oorlog omvat burgeroorlog. -/
@[artikel "87" 1, artikel "87" 2]
inductive Tegenstander where
  | vreemdeMogendheid
  | opstandelingen
  deriving DecidableEq, Repr

/-- Art. 87 lid 3: tijd van oorlog: oorlog of burgeroorlog, dreigende oorlog, en zolang dienstplichtigen buitengewoon in
werkelijke dienst zijn. -/
@[artikel "87" 2, artikel "87" 3]
def art87_tijdVanOorlog (oorlog burgeroorlog dreigend dienstplichtigenOpgeroepen : Bool) : Bool :=
  oorlog || burgeroorlog || dreigend || dienstplichtigenOpgeroepen

/-- Art. 87a: een bevriende staat is een buitenlandse mogendheid waarmee Nederland niet in gewapend conflict is. -/
@[artikel "87a"]
def art87a_bevriend (buitenlandseMogendheid gewapendConflict : Bool) : Bool := buitenlandseMogendheid && !gewapendConflict

/-- **Bevriend is bijna iedereen.** Zonder gewapend conflict is elke andere staat bevriend, ook bij verbroken
betrekkingen. -/
theorem art87a_zonderConflict (s : Bool) : art87a_bevriend s false = s := by simp [art87a_bevriend]

/-- Art. 87b lid 1 en 2: een internationaal beschermd persoon valt onder het verdrag van 1973 (diplomaten) of dat van 1994
met het protocol van 2005 (VN-personeel). -/
@[artikel "87b" 1, artikel "87b" 2]
def art87b_persoon (verdrag1973 verdrag1994 : Bool) : Bool := verdrag1973 || verdrag1994

/-- Art. 87b lid 3: beschermde goederen volgen dezelfde twee verdragen. -/
@[artikel "87b" 3]
def art87b_lid3_goederen (verdrag1973 verdrag1994 : Bool) : Bool := verdrag1973 || verdrag1994

/-! ## Art. 89–90novies: overige begrippen -/

/-- Art. 89: inklimming omvat ondergraving en het overschrijden van sloten of grachten die iets afsluiten. -/
@[artikel "89"]
def art89_inklimming (klimt ondergraaft overschrijdtAfsluitendeGracht : Bool) : Bool :=
  klimt || ondergraaft || overschrijdtAfsluitendeGracht

/-- Art. 90: een valse sleutel is elk werktuig dat niet bestemd is om dat slot te openen. -/
@[artikel "90"]
def art90_valseSleutel (bestemdVoorDitSlot : Bool) : Bool := !bestemdVoorDitSlot

/-- Art. 90bis: een opkoper maakt van opkopen, of wat daarmee kennelijk hetzelfde beoogt, een beroep of gewoonte. -/
@[artikel "90bis" 1, artikel "90bis" 2]
def art90bis_opkoper (opkopenOfVergelijkbaar beroep gewoonte : Bool) : Bool := opkopenOfVergelijkbaar && (beroep || gewoonte)

/-- Art. 90ter: elektriciteitswerken: voortbrenging, geleiding, transformatie of levering, met beveiliging en ondersteuning;
geen telegraaf- of telefoonwerken. -/
@[artikel "90ter" 1, artikel "90ter" 2]
def art90ter_elektriciteitswerk (stroomwerkOfToebehoren telegraafOfTelefoon : Bool) : Bool :=
  stroomwerkOfToebehoren && !telegraafOfTelefoon

/-- Art. 90quater: discriminatie: onderscheid, uitsluiting, beperking of voorkeur die gelijke mensenrechten tenietdoet of
aantast, als doel of als mogelijk gevolg. -/
@[artikel "90quater" 1]
def art90quater_discriminatie (onderscheid tenDoel kanTenGevolgeHebben : Bool) : Bool :=
  onderscheid && (tenDoel || kanTenGevolgeHebben)

/-- De gronden van discriminatie. Sinds 1 juli 2025 staat er "seksuele gerichtheid" en "handicap", zonder verdere omschrijving. -/
@[artikel "90quater" 2, artikel "44bis", artikel "137c", artikel "137d", artikel "137e", artikel "137f", artikel "137g"]
inductive Discriminatiegrond where
  | ras | godsdienstOfLevensovertuiging | geslacht | seksueleGerichtheid | handicap
  deriving DecidableEq, Repr

/-- Art. 90quater lid 2: discriminatoir oogmerk: het oogmerk haat tegen of discriminatie van een groep op een van de vijf gronden uit te drukken.
`none`: een andere grond. -/
@[artikel "90quater" 2]
def art90quater_lid2_oogmerk (g : Option Discriminatiegrond) (oogmerkHaatOfDiscriminatie : Bool) : Bool := g.isSome && oogmerkHaatOfDiscriminatie

/-- Art. 90quinquies: een instelling voor verpleging van ter beschikking gestelden is een instelling als bedoeld in art. 1.1
onder g Wet forensische zorg. -/
@[artikel "90quinquies"]
def art90quinquies_instelling (art1_1gWetForensischeZorg : Bool) : Bool := art1_1gWetForensischeZorg

/-- Art. 90sexies: een psychiatrisch ziekenhuis: een accommodatie volgens de Wet verplichte ggz of de Wet zorg en dwang. -/
@[artikel "90sexies"]
def art90sexies_ziekenhuis (accommodatieWvggz accommodatieWzd : Bool) : Bool := accommodatieWvggz || accommodatieWzd

/-- Art. 90septies: een psychiater is een arts die de titel psychiater of zenuwarts mag voeren. -/
@[artikel "90septies"]
def art90septies_psychiater (arts magTitelVoeren : Bool) : Bool := arts && magTitelVoeren

/-- Art. 90octies: huwelijk omvat geregistreerd partnerschap, behalve in art. 449. -/
@[artikel "90octies"]
def art90octies_gelijk (artikel : Artikelnr) (huwelijk geregistreerdPartnerschap : Bool) : Bool :=
  huwelijk || (geregistreerdPartnerschap && artikel != sr!"449")

/-- Art. 90novies: waar de geweldsinstructie staat: in Nederlandse voorschriften (lid 1), in die van het land waar de
ambtenaar optreedt (lid 2), of in die voor een buitenlandse ambtenaar in Nederland (lid 3). -/
@[artikel "90novies" 1, artikel "90novies" 2, artikel "90novies" 3]
inductive Geweldsinstructie where
  /-- Bij of krachtens de Politiewet 2012 en de Wet op de bijzondere opsporingsdiensten. -/
  | nederlands
  | landVanOptreden
  | vreemdeStaatInNederland
  deriving DecidableEq, Repr

/-- Welke instructie geldt. -/
@[artikel "90novies" 1, artikel "90novies" 2, artikel "90novies" 3]
def geldendeInstructie (vreemdeAmbtenaar inNederland : Bool) : Geweldsinstructie :=
  if vreemdeAmbtenaar then .vreemdeStaatInNederland else if inNederland then .nederlands else .landVanOptreden

vereist Politiewet2012 art "9" voor geldendeInstructie omdat "de regels voor geweld door de politie"

end Wetgeving.WetboekVanStrafrecht
