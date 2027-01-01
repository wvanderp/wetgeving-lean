import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Vernietiging
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Overeenkomst

/-!
# Burgerlijk Wetboek Boek 6: aanbod en aanvaarding, vorm, dwaling

Bron: BWBR0005289, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005289/2026-12-09>
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 6:213 lid 2 en 6:216: bij een meerpartijenovereenkomst of een andere
meerzijdige vermogensrechtelijke handeling kan de strekking van de regeling,
in verband met de aard van de handeling, aan toepassing in de weg staan. Om welke
bepalingen het bij art. 6:216 gaat, staat bij `art6_216_naarDeLetter`. -/
@[artikel "6:213" 2, artikel "6:216"]
def art6_213_en_216_regels (r : Rechtshandeling) (aantalPartijen : Nat)
    (verbintenisAangegaan vermogensrechtelijk strekkingVerzetZich : Bool) : Bool :=
  if art6_213_overeenkomst r verbintenisAangegaan then aantalPartijen ≤ 2 || !strekkingVerzetZich
  else r.zijdigheid == .meerzijdig && vermogensrechtelijk && !strekkingVerzetZich

/-- **Tussen twee partijen gelden de regels over overeenkomsten altijd, tussen drie zolang hun strekking zich niet verzet** (art. 6:213 lid 2). Een meerzijdige handeling waaruit geen verbintenis volgt, zoals een levering,
volgt ze alleen als zij vermogensrechtelijk is (art. 6:216), en een eenzijdige nooit. -/
theorem art6_213_en_216_bereik (a : Nat) (v : Bool) :
    let r : Rechtshandeling := { zijdigheid := .meerzijdig }; let opzegging : Rechtshandeling := { zijdigheid := .eenzijdigGericht }
    art6_213_en_216_regels r 2 true v true = true ∧ art6_213_en_216_regels r 3 true v false = true ∧ art6_213_en_216_regels r 3 true v true = false ∧
    art6_213_en_216_regels r a false true false = true ∧ art6_213_en_216_regels r a false true true = false ∧ art6_213_en_216_regels r a false false v = false ∧
    art6_213_en_216_regels opzegging a true true false = false := by
  cases v <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

/-- De afdelingen van titel 5 (art. 6:213–6:279), op volgorde. -/
@[artikel "6:216"]
inductive AfdelingTitel5 where
  /-- 6:213–6:216 -/ | afd1
  /-- 6:217–6:230: totstandkoming. -/ | afd2
  /-- 6:230a e.v.: dienstverrichters. -/ | afd2a
  /-- Toegankelijkheid van e-handelsdiensten. -/ | afd2ab
  /-- 6:230g e.v.: handelaren en consumenten. -/ | afd2b
  /-- 6:231–6:247: algemene voorwaarden. -/ | afd3
  /-- 6:248 e.v.: rechtsgevolgen. -/ | afd4
  /-- 6:261–6:279: wederkerige overeenkomsten. -/ | afd5
  deriving DecidableEq, Repr

/-- Art. 6:216, naar de letter: "deze en de volgende vijf afdelingen", geteld zoals titel 5 nu is ingedeeld. Leeskeuze: bedoeld is de hele titel, tot en met afdeling 5; `art6_213_en_216_regels` geldt dus voor elke bepaling daaruit. Andere lezing: deze telling. -/
@[artikel "6:216"]
def art6_216_naarDeLetter : List AfdelingTitel5 := [AfdelingTitel5.afd1, .afd2, .afd2a, .afd2ab, .afd2b, .afd3, .afd4, .afd5].take (1 + 5)

/-- **Wie de "volgende vijf afdelingen" natelt, komt niet verder dan de algemene voorwaarden.** De rechtsgevolgen (afdeling 4) en de wederkerige overeenkomsten (afdeling 5) vallen er dan buiten, doordat er afdelingen met een letter tussen staan. Zonder de afdelingen 2ab en
2b komt de telling precies uit bij afdeling 5. -/
theorem art6_216_telling : AfdelingTitel5.afd3 ∈ art6_216_naarDeLetter ∧ AfdelingTitel5.afd4 ∉ art6_216_naarDeLetter ∧ AfdelingTitel5.afd5 ∉ art6_216_naarDeLetter ∧
    ([AfdelingTitel5.afd1, .afd2, .afd2a, .afd2ab, .afd2b, .afd3, .afd4, .afd5].filter fun a => a != .afd2ab && a != .afd2b).length = 1 + 5 := by decide

/-- Art. 6:214 lid 1–3: een standaardregeling bindt een toepasselijke
beroeps- of bedrijfsovereenkomst na aanwijzing bij AMvB, vaststelling door de
benoemde commissie, koninklijke goedkeuring en bekendmaking met het besluit. -/
@[artikel "6:214" 1, artikel "6:214" 2, artikel "6:214" 3]
def art6_214_geldt (bedrijfOfBeroep soortEnSectorAangewezen commissieBenoemdEnBesluit
    goedgekeurd afgekondigdMetGoedkeuring : Bool) : Bool :=
  bedrijfOfBeroep && soortEnSectorAangewezen && commissieBenoemdEnBesluit && goedgekeurd && afgekondigdMetGoedkeuring

/-- Een besluit om een standaardregeling vast te stellen, te wijzigen of in te trekken (art. 6:214 lid 2 en 3). Lid 2 laat de samenstelling en werkwijze van de commissie aan een andere wet over; naar die wet is niet gezocht. -/
@[artikel "6:214" 2, artikel "6:214" 3]
structure Standaardregelingsbesluit where
  /-- Lid 2: genomen door de commissie die de minister daartoe benoemde. -/
  doorCommissie : Bool
  /-- Lid 3: goedgekeurd bij koninklijk besluit. -/
  goedgekeurd : Bool
  /-- Lid 3: met het goedkeuringsbesluit in de Staatscourant afgekondigd. -/
  afgekondigd : Bool
  deriving DecidableEq, Repr

/-- Art. 6:214 lid 2 en 3: is het besluit van kracht? Voor een wijziging of intrekking geldt hetzelfde als voor de vaststelling. -/
@[artikel "6:214" 2, artikel "6:214" 3]
def Standaardregelingsbesluit.vanKracht (b : Standaardregelingsbesluit) : Bool := b.doorCommissie && b.goedgekeurd && b.afgekondigd

/-- Art. 6:214 lid 2 en 3: de standaardregeling die nu geldt, na deze besluiten op volgorde. `some t`: vastgesteld of gewijzigd in `t`; `none`: ingetrokken. -/
@[artikel "6:214" 2, artikel "6:214" 3]
def art6_214_regeling {α : Type} (besluiten : List (Standaardregelingsbesluit × Option α)) : Option α :=
  (besluiten.filter (·.1.vanKracht)).getLast?.bind (·.2)

/-- **Een standaardregeling verdwijnt pas als ook de intrekking is goedgekeurd en in de Staatscourant staat.** Tot dan geldt de oude tekst, ook bij een wijziging. Voor de vaststelling zijn dit dezelfde eisen als in `art6_214_geldt`. -/
theorem art6_214_intrekking {α : Type} (oud nieuw : α) (c g a : Bool) : let goed : Standaardregelingsbesluit := ⟨true, true, true⟩
    art6_214_regeling [(goed, some oud), (⟨true, true, false⟩, none)] = some oud ∧ art6_214_regeling [(goed, some oud), (⟨true, false, true⟩, some nieuw)] = some oud ∧
    art6_214_regeling [(goed, some oud), (goed, some nieuw)] = some nieuw ∧ art6_214_regeling [(goed, some oud), (goed, none)] = none ∧
    (art6_214_regeling [(⟨c, g, a⟩, some oud)]).isSome = art6_214_geldt true true c g a := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩; cases c <;> cases g <;> cases a <;> rfl

/-- Art. 6:214 lid 4 en 5: mag de standaardregeling van de wet afwijken, en mogen
partijen in deze vorm van de standaardregeling afwijken? Het eerste mag waar dat bij
overeenkomst kan, tenzij uit de wet iets anders voortvloeit. Het tweede mag altijd, maar
als de regeling een vorm voorschrijft (`voorgeschreven`) alleen zo. -/
@[artikel "6:214" 4, artikel "6:214" 5]
def art6_214_afwijkingen (wetLaatContractueleAfwijkingToe specifiekeWettelijkeRegel : Bool)
    (wettelijkAfwijkendOordeel : Bool) (voorgeschreven : Vormeis) (vorm : Verklaringsvorm) : Bool × Bool :=
  (if specifiekeWettelijkeRegel then wettelijkAfwijkendOordeel else wetLaatContractueleAfwijkingToe,
    vorm.voldoetAan voorgeschreven)

/-- Art. 6:215: regels voor meer dan één bijzondere soort overeenkomst werken
naast elkaar, behalve voor zover onverenigbaar of ongeschikt naar strekking. -/
@[artikel "6:215"]
def art6_215_toepasselijk (aanBeideOmschrijvingenVoldaan onverenigbaar strekkingVerzetZich : Bool) : Bool :=
  aanBeideOmschrijvingenVoldaan && !onverenigbaar && !strekkingVerzetZich

/-- Bekendmaking is een zelfstandige eis. Schrijft de standaardregeling geen vorm voor,
dan kunnen partijen er ook mondeling van afwijken; schrijft zij een akte voor, dan niet. Samenloop van twee soorten
overeenkomst is mogelijk zolang de betrokken regels zich verdragen. -/
theorem art6_213_tot_216_samenloop :
    let r : Rechtshandeling := { zijdigheid := .meerzijdig, gebreken := [] }
    art6_213_en_216_regels r 3 true true true = false ∧
    art6_213_en_216_regels r 2 false true false = true ∧
    art6_214_geldt true true true true false = false ∧
    art6_214_geldt true true true true true = true ∧
    art6_214_afwijkingen true true false .geen .mondeling = (false, true) ∧
    art6_214_afwijkingen true false false (.alleen .notarieleAkte) .schriftelijk = (true, false) ∧
    art6_214_afwijkingen false true true (.schriftelijk false) .schriftelijk = (true, true) ∧
    art6_215_toepasselijk true false false = true ∧ art6_215_toepasselijk true true false = false := by decide

/-- Art. 6:218: voor de geldigheid van een aanbod gelden de regels voor
meerzijdige rechtshandelingen. -/
@[artikel "6:218"]
def art6_218_geldigheid (gebreken : List Gebrek) : Geldigheid :=
  ({ zijdigheid := .meerzijdig, gebreken := gebreken } : Rechtshandeling).geldigheid

/-- Art. 6:217 lid 1 en 6:224: een werkende aanvaarding van een bestaand aanbod
doet de overeenkomst ontstaan. Voor een voor risico van de aanbieder vertraagde
aanvaarding volgt de datum uit art. 3:37 lid 3 en 5. -/
@[artikel "6:217" 1, artikel "6:224"]
def art6_217_totstandgekomen (aanbodNogOpen : Bool) (aanvaarding : Bezorging) : Option Dag :=
  if aanbodNogOpen then aanvaarding.werktOp else none

/-- Art. 6:217 lid 2: de regels van art. 6:219–225 gelden, behoudens een
afwijkende rechtshandeling, een afwijkend aanbod of een gewoonte. -/
@[artikel "6:217" 2]
def art6_217_standaardregel (art219_tot_225 : Bool) (afwijkendeRegel : Option Bool) : Bool :=
  afwijkendeRegel.getD art219_tot_225

/-- Art. 6:219 lid 1 en 3: een aanvaardingstermijn, een uit het aanbod blijkende
onherroepelijkheid of een optiebeding verhindert herroeping. -/
@[artikel "6:219" 1, artikel "6:219" 3]
def art6_219_onherroepelijk (termijn onherroepelijkUitAanbod optiebeding : Bool) : Bool :=
  termijn || onherroepelijkUitAanbod || optiebeding

/-- Art. 6:219 lid 2: elders al aanvaard of verzonden is te laat voor gewone
herroeping. Een uitdrukkelijk vrijblijvend aanbod kan "nog" onverwijld na de
aanvaarding worden herroepen, en dus ook terwijl die onderweg is. Het tijdstip van verzending wordt afzonderlijk vastgesteld. -/
@[artikel "6:219" 2]
def art6_219_magHerroepen (onherroepelijk alAanvaard aanvaardingVerzonden vrijblijvend
    onverwijldNaAanvaarding : Bool) : Bool :=
  !onherroepelijk && ((!alAanvaard && !aanvaardingVerzonden) ||
    (vrijblijvend && (!alAanvaard || onverwijldNaAanvaarding)))

/-- Een aanbod is bij bedrog vernietigbaar. Een optiebeding verhindert
herroeping en bij een gewoon aanbod is verzending van de aanvaarding genoeg
om herroeping te blokkeren. -/
theorem art6_218_en_219_aanbod :
    art6_218_geldigheid [.bedrog] = .vernietigbaar ∧
    art6_219_magHerroepen (art6_219_onherroepelijk false false true) false false false false = false ∧
    art6_219_magHerroepen false false true false false = false ∧
    art6_219_magHerroepen false true true true true = true ∧
    art6_217_standaardregel true (some false) = false := by decide

/-- **"Vrijblijvend" geeft de aanbieder extra tijd, zonder gat.** Is de aanvaarding verzonden maar nog niet aangekomen, dan kan hij een vrijblijvend aanbod herroepen en een gewoon aanbod niet.
Na aankomst kan het alleen nog onverwijld. Vóór de verzending maakt het woord geen verschil. -/
theorem art6_219_vrijblijvend (o v : Bool) :
    art6_219_magHerroepen false false true true o = true ∧ art6_219_magHerroepen false false true false o = false ∧
    art6_219_magHerroepen false true true true o = o ∧ art6_219_magHerroepen false true true false o = false ∧
    art6_219_magHerroepen false false false v o = true ∧ art6_219_magHerroepen true false false v o = false := by
  cases o <;> cases v <;> decide

/-- Art. 6:220: mag de uitloving worden herroepen of gewijzigd, en wat krijgt wie al was begonnen?
Het antwoord volgt uit art. 6:219. Lid 1 maakt daarop één uitzondering: een aanbod voor een bepaalde tijd,
dat volgens art. 6:219 lid 1 onherroepelijk is, kan om gewichtige redenen toch worden herroepen. Dat het niet meer
kan als het is aanvaard of de aanvaarding is verzonden (art. 6:219 lid 2), geldt ook dan: lid 1 wijkt daar niet
van af. `andersOnherroepelijk`: dat volgt op een andere manier uit het aanbod. Lid 2 geldt voor elke uitloving: wie op grond daarvan al begon, kan een door de
rechter bepaalde billijke schadeloosstelling krijgen. Mocht zij niet worden herroepen, dan blijft het aanbod
staan en is er geen schadeloosstelling. -/
@[artikel "6:220" 1, artikel "6:220" 2]
def art6_220_uitloving (bepaaldeDuur gewichtigeRedenen gewijzigdOfHerroepen begonnenDoorUitloving : Bool)
    (rechterKentToe : Option Nat) (andersOnherroepelijk alAanvaard aanvaardingVerzonden vrijblijvend onverwijldNaAanvaarding : Bool := false) : Bool × Nat :=
  let onherroepelijk := !(bepaaldeDuur && gewichtigeRedenen) && art6_219_onherroepelijk bepaaldeDuur andersOnherroepelijk false
  let mag := art6_219_magHerroepen onherroepelijk alAanvaard aanvaardingVerzonden vrijblijvend onverwijldNaAanvaarding
  (mag, if mag && gewijzigdOfHerroepen && begonnenDoorUitloving then rechterKentToe.getD 0 else 0)

/-- **Ook wie zonder einddatum € 500 uitlooft voor het vinden van zijn hond, kan de zoeker een vergoeding schuldig zijn als hij de uitloving intrekt** (lid 2). Gewichtige redenen
zijn dan niet nodig. Wie nog niet was begonnen, krijgt niets, en zonder herroeping of wijziging is er ook niets te vergoeden. -/
theorem art6_220_zonderEinddatum (g : Bool) (b : Nat) :
    art6_220_uitloving false g true true (some b) = (true, b) ∧ art6_220_uitloving false g true true (some b) true = (false, 0) ∧
    art6_220_uitloving false g true false (some b) = (true, 0) ∧ art6_220_uitloving false g false true (some b) = (true, 0) ∧ art6_220_uitloving false g true true none = (true, 0) := by
  simp [art6_220_uitloving, art6_219_magHerroepen, art6_219_onherroepelijk]

/-- **Is de hond al teruggebracht, dan kan de uitlover niet meer terug, hoe gewichtig zijn redenen ook zijn**, en blijft hij de hele beloning schuldig. Dat geldt met en zonder einddatum, en al vanaf het moment dat de aanvaarding is verzonden.
Was de uitloving vrijblijvend, dan kan het na de aanvaarding alleen nog onverwijld. -/
theorem art6_220_alAanvaard (t v : Bool) (b : Nat) :
    art6_220_uitloving t true true true (some b) false true v = (false, 0) ∧ art6_220_uitloving t true true true (some b) false false true = (false, 0) ∧
    art6_220_uitloving t true true true (some b) false false false = (true, b) ∧
    (art6_220_uitloving t true true true (some b) false true v true true).1 = true ∧ (art6_220_uitloving t true true true (some b) false true v true false).1 = false := by
  cases t <;> cases v <;> simp [art6_220_uitloving, art6_219_magHerroepen, art6_219_onherroepelijk]

/-- Art. 6:221 en 6:222: het aanbod vervalt door verwerping, bij mondeling aanbod
door uitblijven van directe aanvaarding en bij schriftelijk aanbod na redelijke
tijd. Overlijden, onbekwaamheid of verlies van bevoegdheid door bewind zijn geen
zelfstandige vervalgronden. -/
@[artikel "6:221" 1, artikel "6:221" 2, artikel "6:222"]
def art6_221_aanbodVervallen (verworpen schriftelijk onmiddellijk redelijkeTijd
    _overleden _onbekwaam _onderBewind : Bool) : Bool :=
  verworpen || !(if schriftelijk then redelijkeTijd else onmiddellijk)

/-- Art. 6:223 lid 1 en 2: de aanbieder kan de te late aanvaarding onverwijld
accepteren. Als de wederpartij de te late ontvangst kennelijk niet hoefde te
begrijpen, geldt omgekeerd aanvaarding tenzij de aanbieder onverwijld protesteert. -/
@[artikel "6:223" 1, artikel "6:223" 2]
def art6_223_geldtAlsTijdig (tijdig onverwijldGeaccepteerd wistOfMoestBegrijpenOnduidelijkheid
    onverwijldVervalGemeld : Bool) : Bool :=
  tijdig || onverwijldGeaccepteerd || (wistOfMoestBegrijpenOnduidelijkheid && !onverwijldVervalGemeld)

/-- Het overlijden veroorzaakt geen verval van een schriftelijk aanbod dat nog
binnen redelijke tijd ligt. Bij een te late maar kennelijk verschoonbare aanvaarding
moet de aanbieder direct laten weten dat hij het aanbod als vervallen beschouwt. -/
theorem art6_220_tot_223_herroepingEnTijd :
    art6_220_uitloving true true true true (some 500) = (true, 500) ∧
    art6_220_uitloving true false true true (some 500) = (false, 0) ∧
    art6_221_aanbodVervallen false true false true true true true = false ∧
    art6_221_aanbodVervallen false false false true false false false = true ∧
    art6_223_geldtAlsTijdig false false true false = true ∧
    art6_223_geldtAlsTijdig false false true true = false := by decide

/-- **Een aanvaarding op tijd telt vanzelf, een te late als de aanbieder dat onverwijld laat weten** (art. 6:223 lid 1). Zegt hij niets en had hij ook niets hoeven begrijpen, dan is er geen aanvaarding. -/
theorem art6_223_teLaat (w v : Bool) : art6_223_geldtAlsTijdig true false w v = true ∧ art6_223_geldtAlsTijdig false true w v = true ∧ art6_223_geldtAlsTijdig false false false v = false := by
  cases w <;> cases v <;> decide

/-- De aanvaarding die voor risico van de aanbieder onderweg vertraagde,
bindt op de dag waarop die hem zonder vertraging had bereikt. -/
theorem art6_224_vertraagd (d : Dag) :
    art6_217_totstandgekomen true ⟨some (d + 1), d, true, none⟩ = some d ∧
    art6_217_totstandgekomen true ⟨some (d + 1), d, false, none⟩ = some (d + 1) ∧
    art6_217_totstandgekomen false ⟨some (d + 1), d, true, none⟩ = none := by
  simp [art6_217_totstandgekomen, Bezorging.werktOp, Nat.min_eq_left (Nat.le_succ d)]

/-- Wat een antwoord op het aanbod doet (art. 6:225). -/
@[artikel "6:225" 1, artikel "6:225" 2, artikel "6:225" 3]
structure Antwoordgevolg where
  geldtAlsAanvaarding : Bool
  /-- Lid 1: het "geldt als een nieuw aanbod en als een verwerping van het oorspronkelijke". -/
  nieuwAanbodEnVerwerping : Bool
  /-- Lid 3: de tweede verwijzing naar algemene voorwaarden heeft werking. -/
  tweedeVerwijzingWerkt : Bool
  deriving DecidableEq, Repr

/-- Art. 6:225 lid 1–3: afwijking op een wezenlijk punt is een tegenaanbod.
Bij een ondergeschikt punt geldt de aanvaarding behoudens onverwijld bezwaar.
Een enkele tweede verwijzing naar algemene voorwaarden blijft zonder gevolg. -/
@[artikel "6:225" 1, artikel "6:225" 2, artikel "6:225" 3]
def art6_225_aanvaarding (wijktAf ondergeschikt onverwijldBezwaar tweedeVerwijzing
    eersteUitdrukkelijkAfgewezen : Bool) : Antwoordgevolg :=
  let aanvaard := !wijktAf || (ondergeschikt && !onverwijldBezwaar)
  { geldtAlsAanvaarding := aanvaard, nieuwAanbodEnVerwerping := !aanvaard
    tweedeVerwijzingWerkt := tweedeVerwijzing && eersteUitdrukkelijkAfgewezen }

/-- Een stilzwijgende tweede verwijzing werkt niet. Een aanvaarding met een
klein verschil kan werken, tenzij de aanbieder onverwijld bezwaar maakt. -/
theorem art6_225_afwijkend :
    art6_225_aanvaarding false false false true false = ⟨true, false, false⟩ ∧
    art6_225_aanvaarding true true false true true = ⟨true, false, true⟩ ∧
    art6_225_aanvaarding true true true false false = ⟨false, true, false⟩ ∧
    art6_225_aanvaarding true false false false false = ⟨false, true, false⟩ := by decide

/-- **Wie "ja, maar voor € 100 minder" antwoordt, kan daarna niet alsnog het oude aanbod aannemen** (art. 6:225 lid 1 met 6:221 lid 2): het is verworpen, ook al was de redelijke tijd nog niet om.
Na een aanvaarding zonder verschil komt de overeenkomst wel tot stand. -/
theorem art6_225_oudeAanbodWeg (d : Dag) :
    let vervallen (wijktAf : Bool) := art6_221_aanbodVervallen (art6_225_aanvaarding wijktAf false false false false).nieuwAanbodEnVerwerping true false true false false false
    art6_217_totstandgekomen (!vervallen true) ⟨some d, d, false, none⟩ = none ∧ art6_217_totstandgekomen (!vervallen false) ⟨some d, d, false, none⟩ = some d := ⟨rfl, rfl⟩

/-- Art. 6:226 en 6:227: de prestaties moeten bepaalbaar zijn. Een wettelijk vormvereiste
(`vormeis`: schriftelijk, of een andere vorm zoals een notariële akte) geldt ook bij de verplichting om
het contract te sluiten, als de beschermde partij zich daartoe verbindt, behoudens afwijkende strekking. -/
@[artikel "6:226", artikel "6:227"]
def art6_226_en_227_vereisten (bepaalbaar : Bool) (vormeis : Vormeis) (voorovereenkomst
    beschermdePartijVerbindtZich strekkingAnders : Bool) (vorm : Verklaringsvorm) : Bool :=
  let vormGeldt := !voorovereenkomst || (beschermdePartijVerbindtZich && !strekkingAnders)
  bepaalbaar && vorm.voldoetAan (if vormGeldt then vormeis else .geen)

/-- De wettelijk beschermde partij kan zich ook in een voorovereenkomst niet
mondeling binden, en eist de wet een notariële akte, dan ook niet onderhands. Een
schriftelijke overeenkomst herstelt onbepaalbare prestaties niet. -/
theorem art6_226_en_227_voorovereenkomst :
    let schriftelijk : Vormeis := .schriftelijk false; let akte : Vormeis := .alleen .notarieleAkte
    art6_226_en_227_vereisten true schriftelijk true true false .mondeling = false ∧
    art6_226_en_227_vereisten true schriftelijk true false false .mondeling = true ∧
    art6_226_en_227_vereisten true schriftelijk true true true .mondeling = true ∧
    art6_226_en_227_vereisten true schriftelijk false false false .mondeling = false ∧
    art6_226_en_227_vereisten true akte true true false .schriftelijk = false ∧
    art6_226_en_227_vereisten true akte true true false .notarieleAkte = true ∧
    art6_226_en_227_vereisten true .geen false true false .mondeling = true ∧
    art6_226_en_227_vereisten false schriftelijk false true false .schriftelijk = false := by decide

/-- Art. 6:228 lid 1: verkeerde inlichting, geschonden mededelingsplicht of
een gedeelde dwaling. De feiten rond wetenschap en verwachting zijn invoer. -/
@[artikel "6:228" 1]
inductive OorzaakDwaling where
  | inlichting (mochtZelfdeUitkomstVerwachten : Bool)
  | verzwegen (hadMoetenInlichten : Bool)
  | wederzijds (moestBelangJuisteVoorstellingBegrijpen : Bool)

/-- Art. 6:228 lid 1 en 2: vernietigbaarheid wegens dwaling vereist dat bij
juiste voorstelling niet zou zijn gesloten, een wettelijke grond, en geen
uitsluitend toekomstige omstandigheid of risico voor de dwalende. -/
@[artikel "6:228" 1, artikel "6:228" 2]
def OorzaakDwaling.gevolg (o : OorzaakDwaling) (nietGeslotenBijJuisteVoorstelling
    uitsluitendToekomst voorRekeningDwalende : Bool) : Geldigheid :=
  let grond := match o with
    | .inlichting verwachting => !verwachting
    | .verzwegen inlichtplicht => inlichtplicht
    | .wederzijds belang => belang
  if nietGeslotenBijJuisteVoorstelling && !uitsluitendToekomst && !voorRekeningDwalende && grond then .vernietigbaar
  else .geldig

/-- Art. 6:228 lid 1 en 2: de dwaling als gebrek van de rechtshandeling, zoals Boek 3 (art. 3:49 en 3:52 lid 1 onder c) en art. 7:908 lid 5 het gebruiken. Leeg: er is geen beroep op dwaling. -/
@[artikel "6:228" 1, artikel "6:228" 2]
def OorzaakDwaling.gebreken (o : OorzaakDwaling) (nietGeslotenBijJuisteVoorstelling uitsluitendToekomst voorRekeningDwalende : Bool) : List Gebrek :=
  if o.gevolg nietGeslotenBijJuisteVoorstelling uitsluitendToekomst voorRekeningDwalende == .vernietigbaar then [.dwaling] else []

/-- **Dwaling werkt als elk ander gebrek uit Boek 3**: de overeenkomst is vernietigbaar precies als aan art. 6:228 is voldaan, en de vordering tot vernietiging verjaart drie jaar na de ontdekking (art. 3:52 lid 1 onder c). Zolang de dwaling niet is ontdekt, is er geen laatste dag. -/
theorem art6_228_inBoek3 (o : OorzaakDwaling) (n t r : Bool) (ontdekt : Option Dag) :
    ({ zijdigheid := .meerzijdig, gebreken := o.gebreken n t r } : Rechtshandeling).geldigheid = o.gevolg n t r ∧
    Gebrek.dwaling.vernietigingsgrond .meerzijdig ontdekt false none = some (.bedrogDwalingOfBenadeling ontdekt) ∧
    (Gebrek.dwaling.vernietigingsgrond .meerzijdig ontdekt false none).bind (·.laatsteDag) = ontdekt.map (termijnEinde · 3) := by
  refine ⟨?_, rfl, rfl⟩
  cases o <;> rename_i x <;> cases x <;> cases n <;> cases t <;> cases r <;> decide

/-- **De drie gronden, elk met haar uitzondering**: wie mocht denken dat de ander ook zonder zijn inlichting had getekend, wie niets hoefde te zeggen en wie het belang niet hoefde te begrijpen, is veilig.
Wat voor rekening van de dwalende blijft, of niets uitmaakte, telt niet. -/
theorem art6_228_gronden :
    [OorzaakDwaling.inlichting false, .inlichting true, .verzwegen true, .verzwegen false, .wederzijds true, .wederzijds false].map (·.gevolg true false false) =
      [.vernietigbaar, .geldig, .vernietigbaar, .geldig, .vernietigbaar, .geldig] ∧
    (OorzaakDwaling.verzwegen true).gevolg true false true = .geldig ∧ (OorzaakDwaling.verzwegen true).gevolg false false false = .geldig := by decide

/-- Art. 6:229: een overeenkomst die op een ontbrekende rechtsverhouding
voortbouwt is vernietigbaar, tenzij het ontbreken voor rekening komt van de
partij die dat inroept. -/
@[artikel "6:229"]
def art6_229_gevolg (bouwtVoort rechtsverhoudingOntbreekt voorEigenRekening : Bool) : Geldigheid :=
  if bouwtVoort && rechtsverhoudingOntbreekt && !voorEigenRekening then .vernietigbaar else .geldig

/-- Hoe het met de overeenkomst afloopt na een beroep op dwaling of art. 6:229 (art. 6:230). -/
@[artikel "6:230" 1, artikel "6:230" 2]
inductive Dwalingsafloop where
  /-- Er was geen grond om te vernietigen. -/
  | geenGrond
  | vernietigbaar
  /-- Lid 1: het voorstel van de wederpartij heft het nadeel op; vernietigen kan niet meer. -/
  | vervallenDoorVoorstel
  /-- Lid 2: de rechter wijzigt de gevolgen "in plaats van de vernietiging uit te spreken". -/
  | gewijzigdDoorRechter
  deriving DecidableEq, Repr

/-- Art. 6:230: een tijdig voorstel dat het nadeel afdoende opheft, laat de bevoegdheid tot
vernietiging vervallen. Is die er nog, dan kan de rechter op verlangen van een partij de
gevolgen wijzigen om het nadeel op te heffen. Het voorstel is hetzelfde als bij misbruik van
omstandigheden (art. 3:54 lid 1). -/
@[artikel "6:230" 1, artikel "6:230" 2]
def art6_230_gevolgen (gebrekVolgens228Of229 : Geldigheid) (voorstel : Option Nadeelopheffing)
    (partijVerlangtWijziging rechterWijzigtAfdoende : Bool) : Dwalingsafloop :=
  if gebrekVolgens228Of229 != .vernietigbaar then .geenGrond
  else if voorstel.any (·.heftOp) then .vervallenDoorVoorstel
  else if partijVerlangtWijziging && rechterWijzigtAfdoende then .gewijzigdDoorRechter
  else .vernietigbaar

/-- Bij een causale dwaling door een onjuiste inlichting vervalt vernietigbaarheid
na afdoend tijdig herstel. Bij een ontbrekende onderliggende rechtsverhouding kan
de rechter de gevolgen wijzigen op verlangen van één partij. -/
theorem art6_228_tot_230_dwalingEnHerstel :
    let dwaling := (OorzaakDwaling.inlichting false).gevolg true false false
    dwaling = .vernietigbaar ∧
    (OorzaakDwaling.inlichting false).gevolg true true false = .geldig ∧
    art6_230_gevolgen dwaling (some ⟨true, true⟩) false false = .vervallenDoorVoorstel ∧
    art6_230_gevolgen dwaling (some ⟨false, true⟩) false false = .vernietigbaar ∧
    art6_230_gevolgen dwaling none false false = .vernietigbaar ∧
    art6_230_gevolgen dwaling none false true = .vernietigbaar ∧
    art6_230_gevolgen (art6_229_gevolg true true false) none true true = .gewijzigdDoorRechter ∧
    art6_230_gevolgen (art6_229_gevolg true true true) none true true = .geenGrond ∧
    art6_229_gevolg true false false = .geldig ∧ art6_229_gevolg false true false = .geldig := by decide

end Wetgeving.BurgerlijkWetboek
