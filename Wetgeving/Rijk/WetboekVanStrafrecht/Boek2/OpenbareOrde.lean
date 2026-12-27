import Basis.VerkeerdeVerwijzing
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.Drank
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.Staat

/-!
# Wetboek van Strafrecht, Boek 2, titel V: openbare orde (art. 131–152)

Bron: BWBR0001854, toestand 17 december 2026.
<https://wetten.overheid.nl/BWBR0001854/2026-12-17>

Art. 147 en 147a zijn vervallen, evenals titel VI (tweegevecht). Art. 139h verhuisde op 1 juli 2024 naar art. 254ba (`Zeden.lean`); art. 240 en
240a kwamen toen hierheen als art. 151d en 151e, en art. 252 als art. 151f (`Drank.lean`).
-/

namespace Wetgeving.WetboekVanStrafrecht

/-! ## Art. 131–134a: opruiing en hulp bij misdrijven -/

/-- Hoe iemand een uiting verspreidt (art. 132 en 134). -/
@[artikel "132" 1, artikel "132" 2, artikel "134" 1, artikel "134" 2]
inductive Verspreiding where
  /-- Lid 1: verspreiden, openlijk tentoonstellen of aanslaan. -/
  | verspreidenOfTonen
  /-- Lid 1: in voorraad hebben om te verspreiden, tonen of aanslaan. -/
  | inVoorraadOmTeVerspreiden
  /-- Lid 2: de inhoud openlijk ten gehore brengen. Dit geldt alleen voor een geschrift. -/
  | tenGehoreBrengen
  deriving DecidableEq, Repr

/-- Art. 131 lid 1: opruiing in het openbaar. -/
@[artikel "131" 1]
def art131_lid1 : Strafbepaling := strafbaar sr!"131" 1 (gevangenisOfBoete (jaar 5) .vierde)

/-- Art. 131 lid 2: opruiing tot een terroristisch of voorbereidend misdrijf: een derde hoger. -/
@[artikel "131" 2]
def art131_lid2 : Strafbepaling := strafbaar sr!"131" 2 art131_lid1.straf.terroristischVoorbereidend

/-- Waartoe iemand opruit (art. 131 en 132). -/
@[artikel "131"]
inductive Opruiingsdoel where
  | strafbaarFeit (plaats : Wetsplaats) (oogmerk : Oogmerk := {})
  | geweldTegenGezag
  deriving DecidableEq, Repr

/-- Is het feit een terroristisch of voorbereidend misdrijf? -/
def Opruiingsdoel.terroristisch : Opruiingsdoel → Bool
  | .strafbaarFeit p o => p.terroristischOfVoorbereidend o
  | .geweldTegenGezag => false

/-- Art. 131: welk lid geldt? -/
@[artikel "131" 1, artikel "131" 2]
def art131_toepasselijk (openbaar mondelingOfGeschriftOfAfbeelding : Bool) (doel : Option Opruiingsdoel) :
    Option Strafbepaling :=
  doel.bind fun d => (if d.terroristisch then art131_lid2 else art131_lid1).als (openbaar && mondelingOfGeschriftOfAfbeelding)

/-- Art. 132 lid 1: opruiende geschriften of afbeeldingen verspreiden. -/
@[artikel "132" 1]
def art132_lid1 : Strafbepaling := strafbaar sr!"132" 1 (gevangenisOfBoete (jaar 3) .vijfde)

/-- Art. 132 lid 2: opruiende geschriften ten gehore brengen: dezelfde straf. -/
@[artikel "132" 2]
def art132_lid2 : Strafbepaling := strafbaar sr!"132" 2 art132_lid1.straf

/-- Art. 132 lid 3: bij een terroristisch of voorbereidend misdrijf een derde hoger. -/
@[artikel "132" 3]
def art132_lid3 : Strafbepaling := strafbaar sr!"132" 3 art132_lid1.straf.terroristischVoorbereidend

/-- Art. 132: welk lid geldt? Lid 3 verhoogt alleen de straf op "het in het eerste lid omschreven feit"; ten gehore brengen
(lid 2) blijft dus op drie jaar staan. Interpretatiekeuze: de andere lezing laat "dezelfde straf" van lid 2 ook de
verhoging meenemen. -/
@[artikel "132" 1, artikel "132" 2, artikel "132" 3]
def art132_toepasselijk (weetOfErnstigVermoeden : Bool) (v : Verspreiding) (doel : Opruiingsdoel) : Option Strafbepaling :=
  (match v with
    | .tenGehoreBrengen => art132_lid2
    | _ => if doel.terroristisch then art132_lid3 else art132_lid1).als weetOfErnstigVermoeden

/-- **Een opruiend geschrift voorlezen is lichter dan het uitdelen.** Bij opruiing tot aanslagen kan verspreiden vier jaar
opleveren en voorlezen drie, zolang het voorlezen niet zelf opruien is (art. 131). -/
theorem art132_voorlezenLichter (d : Opruiingsdoel) (h : d.terroristisch = true) :
    (art132_toepasselijk true .tenGehoreBrengen d).map (·.gevangenis) = some (jaar 3) ∧
    (art132_toepasselijk true .verspreidenOfTonen d).map (·.gevangenis) = some (jaar 4) := by
  simp only [art132_toepasselijk, h]; decide

/-- Art. 133: in het openbaar hulp aanbieden bij een strafbaar feit. -/
@[artikel "133"]
def art133 : Strafbepaling := strafbaar sr!"133" 0 (gevangenisOfBoete (maand 6) .derde)

/-- Art. 133: inlichtingen, gelegenheid of middelen aanbieden om enig strafbaar feit te plegen. -/
@[artikel "133"]
def art133_vervuld (openbaar biedtHulpAan voorStrafbaarFeit : Bool) : Bool := openbaar && biedtHulpAan && voorStrafbaarFeit

/-- Art. 134 lid 1: een geschrift of afbeelding met zo'n aanbod verspreiden. -/
@[artikel "134" 1]
def art134_lid1 : Strafbepaling := strafbaar sr!"134" 1 (gevangenisOfBoete (maand 3) .tweede)

/-- Art. 134 lid 2: de inhoud ten gehore brengen: dezelfde straf. -/
@[artikel "134" 2]
def art134_lid2 : Strafbepaling := strafbaar sr!"134" 2 art134_lid1.straf

/-- Art. 134: welk lid geldt? -/
@[artikel "134" 1, artikel "134" 2]
def art134_toepasselijk (weetOfErnstigVermoeden : Bool) (v : Verspreiding) : Option Strafbepaling :=
  (if v == .tenGehoreBrengen then art134_lid2 else art134_lid1).als weetOfErnstigVermoeden

/-- Art. 134a: training en hulp voor terrorisme. -/
@[artikel "134a"]
def art134a : Strafbepaling := strafbaar sr!"134a" 0 (gevangenisOfBoete (jaar 8) .vijfde)

/-- Art. 134a: opzettelijk gelegenheid, middelen of inlichtingen (trachten te) verschaffen aan zichzelf of een ander, of
kennis of vaardigheden verwerven of bijbrengen, voor een terroristisch of voorbereidend misdrijf. -/
@[artikel "134a"]
def art134a_vervuld (opzettelijkVerschaffenOfTrachten kennisVerwervenOfBijbrengen : Bool) (doel : Wetsplaats) (o : Oogmerk) :
    Bool :=
  (opzettelijkVerschaffenOfTrachten || kennisVerwervenOfBijbrengen) && doel.terroristischOfVoorbereidend o

/-- **De voorbereiding van de voorbereiding is strafbaar, en die daarvan ook.** Art. 83b noemt art. 134a zelf als
voorbereidend misdrijf. Wie een ander helpt om art. 134a te plegen, pleegt daardoor zelf art. 134a, zonder dat de keten
ergens ophoudt. -/
theorem art134a_keten (o : Oogmerk) : art134a_vervuld true false art134a.plaats o = true := by
  simp [art134a_vervuld, Wetsplaats.terroristischOfVoorbereidend, show art83b_voorbereidend art134a.plaats = true by decide]

/-! ## Art. 135–137: misdrijven niet aangeven -/

/-- Art. 135: een bekende samenspanning niet aangeven. -/
@[artikel "135"]
def art135 : Strafbepaling := strafbaar sr!"135" 0 (gevangenisOfBoete (jaar 2) .vierde)

/-- Art. 136 lid 1: een voorgenomen zwaar misdrijf niet aangeven. -/
@[artikel "136" 1]
def art136_lid1 : Strafbepaling := strafbaar sr!"136" 1 (gevangenisOfBoete (jaar 1) .vierde)

/-- Art. 136 lid 2: een gepleegd misdrijf met levensgevaar niet aangeven, terwijl de gevolgen nog zijn af te wenden. -/
@[artikel "136" 2]
def art136_lid2 : Strafbepaling := strafbaar sr!"136" 2 art136_lid1.straf

/-- De misdrijven waarvan art. 136 een voornemen aangifteplichtig maakt. -/
@[artikel "136" 1]
inductive Aangiftemisdrijf where
  /-- Een bepaling van het wetboek, met het oogmerk van de dader. -/
  | bepaling (p : Wetsplaats) (o : Oogmerk := {})
  | desertieInOorlogstijd
  | militairVerraad
  deriving DecidableEq, Repr

/-- Art. 136 lid 1: art. 92–110, moord (289), mensenroof (278), opzetverkrachting (243), heel titel VII, terroristische misdrijven,
desertie in oorlogstijd en militair verraad. -/
@[artikel "136" 1]
def Aangiftemisdrijf.genoemd : Aangiftemisdrijf → Bool
  | .bepaling p o =>
    srs!"92 t/m 110, 243, 278, 289".bevat p.artikel || TitelBoek2.VII.artikelen.bevat p.artikel ||
      terroristischMisdrijf p o
  | _ => true

/-- De feiten bij het verzwijgen. -/
@[artikel "135", artikel "136"]
structure Verzwijging where
  opzettelijkNietTijdigGemeld : Bool
  /-- Het misdrijf (of bij lid 2: het gevolg) kon nog worden voorkomen. -/
  nogTeVoorkomen : Bool
  /-- Het misdrijf is gevolgd. -/
  gevolgd : Bool := true
  /-- Art. 136 lid 2: door het gepleegde misdrijf is levensgevaar ontstaan. -/
  levensgevaarOntstaan : Bool := false
  deriving DecidableEq, Repr

/-- Art. 135: is het zwijgen over een strafbare samenspanning strafbaar? -/
@[artikel "135"]
def art135_vervuld (kentSamenspanning : Bool) (v : Verzwijging) : Bool :=
  kentSamenspanning && v.opzettelijkNietTijdigGemeld && v.nogTeVoorkomen && v.gevolgd

/-- Art. 136: welk lid geldt voor zwijgen over een voornemen of over een gepleegd misdrijf? -/
@[artikel "136" 1, artikel "136" 2]
def art136_toepasselijk (m : Aangiftemisdrijf) (alGepleegd : Bool) (v : Verzwijging) : Option Strafbepaling :=
  if alGepleegd then
    art136_lid2.als (m.genoemd && v.levensgevaarOntstaan && v.nogTeVoorkomen && v.opzettelijkNietTijdigGemeld)
  else art136_lid1.als (m.genoemd && v.nogTeVoorkomen && v.opzettelijkNietTijdigGemeld && v.gevolgd)

/-- **Doodslag hoef je niet te melden, een aanranding van de Koning wel.** Art. 136 noemt moord maar niet doodslag, en van de seksuele misdrijven
alleen opzetverkrachting (243), niet de verkrachting van een kind (246, 248 en 250). Pas als ook vaststaat dat de dader weet dat de wil
ontbreekt, is er een plicht. De aangifteplicht na het feit (art. 160 Wetboek van Strafvordering) noemt die artikelen wel. -/
theorem art136_gaten :
    [sr!"287", sr!"246", sr!"248", sr!"250", sr!"282a", sr!"302"].all (fun a => !(Aangiftemisdrijf.bepaling { artikel := a }).genoemd) = true ∧
    (Aangiftemisdrijf.bepaling art109.plaats).genoemd = true := by decide

/-- Voor wie iemand vervolging zou riskeren door te melden (art. 137). -/
@[artikel "137"]
inductive Verwant where
  | zelf
  /-- Bloed- of aanverwant in de rechte lijn. -/
  | rechteLijn
  /-- Bloed- of aanverwant in de zijlijn, met de graad. -/
  | zijlijn (graad : Nat)
  | echtgenootOfGewezen
  /-- Iemand bij wiens vervolging hij zich wegens ambt of beroep mag verschonen. -/
  | beroepsgeheim
  | ander
  deriving DecidableEq, Repr

/-- Art. 137: wie zou door de melding niet vervolgd mogen worden? Art. 189 lid 3 hanteert dezelfde kring zonder het
beroepsgeheim. -/
@[artikel "137"]
def Verwant.vrijgesteld : Verwant → Bool
  | .zijlijn g => g == 2 || g == 3
  | .ander => false
  | _ => true

/-! ## Art. 137c–137h: groepsbelediging en discriminatie -/

/-- De gronden bij belediging (art. 137c en het eerste deel van 137e lid 1 onder 1°): geslacht ontbreekt. -/
@[artikel "137c" 1, artikel "137e" 1]
def Discriminatiegrond.bijBelediging (g : Discriminatiegrond) : Bool := g != .geslacht

/-- Pleegt iemand het feit beroepsmatig, uit gewoonte of met anderen? -/
@[artikel "137c" 3, artikel "137d" 2, artikel "137e" 2]
structure Verzwarend where
  beroep : Bool := false
  gewoonte : Bool := false
  /-- Het aantal verenigde personen. -/
  personen : Nat := 1
  deriving DecidableEq, Repr

/-- Lid 3 van art. 137c en lid 2 van art. 137d en 137e. -/
@[artikel "137c" 3, artikel "137d" 2, artikel "137e" 2]
def Verzwarend.geldt (v : Verzwarend) : Bool := v.beroep || v.gewoonte || decide (2 ≤ v.personen)

/-- Lid 2 van art. 137g: beroep staat er niet bij, want lid 1 eist al een ambt, beroep of bedrijf. -/
@[artikel "137g" 2]
def Verzwarend.geldt137g (v : Verzwarend) : Bool := v.gewoonte || decide (2 ≤ v.personen)

/-- Art. 137c lid 1: groepsbelediging. -/
@[artikel "137c" 1]
def art137c_lid1 : Strafbepaling := strafbaar sr!"137c" 1 (gevangenisOfBoete (jaar 1) .derde)
/-- Art. 137c lid 2: dezelfde straf bij het vergoelijken of ontkennen van internationale misdrijven. -/
@[artikel "137c" 2]
def art137c_lid2 : Strafbepaling := strafbaar sr!"137c" 2 art137c_lid1.straf
/-- Art. 137c lid 3: beroep, gewoonte of vereniging. -/
@[artikel "137c" 3]
def art137c_lid3 : Strafbepaling := strafbaar sr!"137c" 3 (gevangenisOfBoete (jaar 2) .vierde)

/-- Waarmee iemand een groep beledigt (art. 137c lid 1 en 2). -/
@[artikel "137c" 1, artikel "137c" 2]
inductive Beledigingswijze where
  | gewoon
  /-- Lid 2 onder a: genocide, misdrijven tegen de menselijkheid, oorlogsmisdrijven en andere genoemde feiten vergoelijken. -/
  | vergoelijken
  /-- Onder b: zulke feiten ontkennen of verregaand bagatelliseren; `vastgesteld`: onherroepelijk, door een internationaal gerecht of de Nederlandse
  rechter. -/
  | ontkennen (vastgesteld : Bool)
  deriving DecidableEq, Repr

/-- Art. 137c lid 2: valt de wijze onder dit lid? -/
@[artikel "137c" 2]
def Beledigingswijze.onderLid2 : Beledigingswijze → Bool
  | .gewoon => false
  | .vergoelijken => true
  | .ontkennen v => v

/-- Art. 137c: welk lid geldt? Ook lid 2 vraagt een opzettelijk beledigende uitlating over een groep. -/
@[artikel "137c" 1, artikel "137c" 2, artikel "137c" 3]
def art137c_toepasselijk (openbaar opzettelijkBeledigendOverGroep : Bool) (g : Discriminatiegrond) (v : Verzwarend)
    (wijze : Beledigingswijze := .gewoon) : Option Strafbepaling :=
  (if v.geldt then art137c_lid3 else if wijze.onderLid2 then art137c_lid2 else art137c_lid1).als
    (openbaar && opzettelijkBeledigendOverGroep && g.bijBelediging)

/-- **Het verbod om de Holocaust te ontkennen voegt aan de straf niets toe.** Lid 2 geldt sinds 1 juli 2025, maar eist zelf een opzettelijk
beledigende uitlating over een groep op dezelfde gronden. Dan is lid 1 ook vervuld, met dezelfde straf. Ontkenning zonder zo'n uitlating blijft
straffeloos, en een ontkende misdaad waarover nog geen rechter besliste valt terug op lid 1. -/
theorem art137c_lid2_zonderEigenStraf (o b : Bool) (g : Discriminatiegrond) (v : Verzwarend) (w : Beledigingswijze) :
    (art137c_toepasselijk o b g v w).map (·.straf) = (art137c_toepasselijk o b g v).map (·.straf) := by
  unfold art137c_toepasselijk Strafbepaling.als
  cases w with
  | gewoon => rfl
  | vergoelijken => cases o <;> cases b <;> cases g <;> cases v.geldt <;> rfl
  | ontkennen s => cases s <;> cases o <;> cases b <;> cases g <;> cases v.geldt <;> rfl

/-- Art. 137d lid 1: aanzetten tot haat, discriminatie of geweld. -/
@[artikel "137d" 1]
def art137d_lid1 : Strafbepaling := strafbaar sr!"137d" 1 (gevangenisOfBoete (jaar 2) .vierde)
/-- Art. 137d lid 2: beroep, gewoonte of vereniging. -/
@[artikel "137d" 2]
def art137d_lid2 : Strafbepaling := strafbaar sr!"137d" 2 (gevangenisOfBoete (jaar 4) .vierde)

/-- Art. 137d: welk lid geldt? Alle gronden tellen. -/
@[artikel "137d" 1, artikel "137d" 2]
def art137d_toepasselijk (openbaar aanzetten : Bool) (_g : Discriminatiegrond) (v : Verzwarend) : Option Strafbepaling :=
  (if v.geldt then art137d_lid2 else art137d_lid1).als (openbaar && aanzetten)

/-- Art. 137e lid 1: zulke uitlatingen openbaar maken of verspreiden, anders dan voor zakelijke berichtgeving. -/
@[artikel "137e" 1]
def art137e_lid1 : Strafbepaling := strafbaar sr!"137e" 1 (gevangenisOfBoete (maand 6) .derde)
/-- Art. 137e lid 2: beroep, gewoonte of vereniging. -/
@[artikel "137e" 2]
def art137e_lid2 : Strafbepaling := strafbaar sr!"137e" 2 (gevangenisOfBoete (jaar 1) .vierde)

/-- De feiten van art. 137e. -/
@[artikel "137e" 1]
structure Uitlating where
  grond : Discriminatiegrond
  beledigend : Bool := false
  /-- Zet aan tot haat, discriminatie of gewelddadig optreden. -/
  aanzettend : Bool := false
  weetOfMoetVermoeden : Bool := true
  zakelijkeBerichtgeving : Bool := false
  /-- 1°: de uitlating openbaar maken. -/
  openbaarGemaakt : Bool := false
  /-- 2°: een voorwerp met de uitlating ongevraagd toezenden, verspreiden of daarvoor in voorraad hebben. -/
  voorwerpVerspreid : Bool := false
  deriving DecidableEq, Repr

/-- Art. 137e: welk lid geldt? -/
@[artikel "137e" 1, artikel "137e" 2]
def Uitlating.toepasselijk (u : Uitlating) (v : Verzwarend) : Option Strafbepaling :=
  (if v.geldt then art137e_lid2 else art137e_lid1).als
    (!u.zakelijkeBerichtgeving && ((u.beledigend && u.grond.bijBelediging) || u.aanzettend) && u.weetOfMoetVermoeden &&
      (u.openbaarGemaakt || u.voorwerpVerspreid))

/-- **Een groep beledigen wegens geslacht is geen misdrijf, tegen haar aanzetten tot haat wel.** Geslacht staat in art. 137d,
maar niet in art. 137c, en in art. 137e alleen bij het aanzetten. -/
theorem belediging_geslachtOntbreekt (v : Verzwarend) :
    art137c_toepasselijk true true .geslacht v = none ∧ (art137d_toepasselijk true true .geslacht v).isSome = true := by
  constructor <;> rfl

/-- Art. 137f: deelnemen aan of steunen van activiteiten die op discriminatie zijn gericht. -/
@[artikel "137f"]
def art137f : Strafbepaling := strafbaar sr!"137f" 0 (gevangenisOfBoete (maand 3) .tweede)

/-- Art. 137f: de bestanddelen; alle gronden tellen. -/
@[artikel "137f"]
def art137f_vervuld (deelnemenOfSteunen gerichtOpDiscriminatie : Bool) (_g : Discriminatiegrond) : Bool :=
  deelnemenOfSteunen && gerichtOpDiscriminatie

/-- Art. 137g lid 1: opzettelijk discrimineren in ambt, beroep of bedrijf. -/
@[artikel "137g" 1]
def art137g_lid1 : Strafbepaling := strafbaar sr!"137g" 1 (gevangenisOfBoete (maand 6) .derde)
/-- Art. 137g lid 2: gewoonte of vereniging. -/
@[artikel "137g" 2]
def art137g_lid2 : Strafbepaling := strafbaar sr!"137g" 2 (gevangenisOfBoete (jaar 1) .vierde)

/-- Art. 137g: welk lid geldt? Alleen ras is een grond. Zonder opzet, of op een andere grond, geldt de overtreding van
art. 429quater. -/
@[artikel "137g" 1, artikel "137g" 2]
def art137g_toepasselijk (inAmbtBeroepOfBedrijf opzettelijkDiscrimineren : Bool) (g : Discriminatiegrond) (v : Verzwarend) :
    Option Strafbepaling :=
  (if v.geldt137g then art137g_lid2 else art137g_lid1).als
    (inAmbtBeroepOfBedrijf && opzettelijkDiscrimineren && g == .ras)

/-- Art. 137h: wie het feit in zijn beroep begaat, kan uit dat beroep worden ontzet. -/
@[artikel "137h"]
def art137h_bijkomend (a : Artikelnr) (inBeroepBegaan : Bool) : Bijkomend :=
  { beroep := inBeroepBegaan && srs!"131 t/m 134, 137c t/m 137g".bevat a }

/-- **De terrorismetrainer kan zijn beroep blijven uitoefenen.** Art. 137h stopt bij art. 134; het later ingevoegde
art. 134a valt erbuiten, terwijl daar de zwaarste straf op staat. -/
theorem art137h_zonder134a : art137h_bijkomend sr!"134a" true = {} ∧ (art137h_bijkomend sr!"134" true).beroep = true ∧
    art134_lid1.gevangenis < art134a.gevangenis := by decide

/-! ## Art. 138–139: huis-, lokaal- en computervredebreuk -/

/-- Hoe iemand ergens binnenkomt of blijft (art. 138 en 139). -/
@[artikel "138", artikel "139"]
structure Binnentreden where
  wederrechtelijkBinnengedrongen : Bool := false
  /-- Wederrechtelijk aanwezig, en niet meteen vertrokken na de vordering van de rechthebbende of ambtenaar. -/
  blijftNaVordering : Bool := false
  /-- Lid 2: braak, inklimming, valse sleutels, een valse order of een vals kostuum. -/
  listigeToegang : Bool := false
  /-- Lid 2: zonder voorkennis binnengekomen, niet bij vergissing, en in de nachtrusttijd aangetroffen. -/
  heimelijkInDeNacht : Bool := false
  /-- Lid 3: bedreigingen uiten of middelen gebruiken die vrees aanjagen. -/
  dreigend : Bool := false
  personen : Nat := 1
  deriving DecidableEq, Repr

/-- Lid 2 van art. 138 en 139: ook wie listig of heimelijk binnenkomt, geldt als binnengedrongen. -/
@[artikel "138" 2, artikel "139" 2]
def Binnentreden.binnengedrongen (b : Binnentreden) : Bool :=
  b.wederrechtelijkBinnengedrongen || b.listigeToegang || b.heimelijkInDeNacht

/-- Art. 138 lid 1: huisvredebreuk. -/
@[artikel "138" 1]
def art138_lid1 : Strafbepaling := strafbaar sr!"138" 1 (gevangenisOfBoete (jaar 1) .derde)
/-- Art. 138 lid 3: met bedreiging. -/
@[artikel "138" 3]
def art138_lid3 : Strafbepaling := strafbaar sr!"138" 3 (gevangenisOfBoete (jaar 2) .vierde)
/-- Art. 139 lid 1: vredebreuk in een lokaal voor de openbare dienst. -/
@[artikel "139" 1]
def art139_lid1 : Strafbepaling := strafbaar sr!"139" 1 (gevangenisOfBoete (maand 3) .tweede)
/-- Art. 139 lid 3: met bedreiging. -/
@[artikel "139" 3]
def art139_lid3 : Strafbepaling := strafbaar sr!"139" 3 (gevangenisOfBoete (jaar 1) .derde)

/-- De plaats die art. 138 en 139 beschermen. -/
@[artikel "138" 1, artikel "139" 1]
inductive Vredeplaats where
  /-- Art. 138: woning, besloten lokaal of erf, bij een ander in gebruik. -/
  | woningLokaalOfErf (bijAnderInGebruik : Bool)
  /-- Art. 139: een lokaal voor de openbare dienst. -/
  | openbareDienst
  deriving DecidableEq, Repr

/-- Art. 138 en 139: welke bepaling geldt, met een derde erbij voor twee of meer verenigde personen (lid 4)? -/
@[artikel "138" 1, artikel "138" 2, artikel "138" 3, artikel "138" 4, artikel "139" 1, artikel "139" 2, artikel "139" 3,
  artikel "139" 4]
def Binnentreden.toepasselijk (b : Binnentreden) (p : Vredeplaats) : Option Strafbepaling :=
  let (licht, dreigend, beschermd) := match p with
    | .woningLokaalOfErf g => (art138_lid1, art138_lid3, g)
    | .openbareDienst => (art139_lid1, art139_lid3, true)
  ((if b.dreigend then dreigend else licht).derdeHogerAls (decide (2 ≤ b.personen))).als
    (beschermd && (b.binnengedrongen || b.blijftNaVordering))

/-- Een samen gepleegde huisvredebreuk met bedreiging: twee jaar en acht maanden. -/
example : ({ listigeToegang := true, dreigend := true, personen := 2 } : Binnentreden).toepasselijk (.woningLokaalOfErf true) =
    some (strafbaar sr!"138" 3 (gevangenisOfBoete (maand 32) .vierde)) := by decide

/-- Art. 138a lid 1: kraken. -/
@[artikel "138a" 1]
def art138a_lid1 : Strafbepaling := strafbaar sr!"138a" 1 (gevangenisOfBoete (jaar 1) .derde)
/-- Art. 138a lid 2: met bedreiging. -/
@[artikel "138a" 2]
def art138a_lid2 : Strafbepaling := strafbaar sr!"138a" 2 (gevangenisOfBoete (jaar 2) .vierde)

/-- Art. 138a: welk lid geldt, met een derde erbij voor verenigde personen (lid 3)? Een vordering om te vertrekken is hier
niet nodig: wederrechtelijk vertoeven volstaat. -/
@[artikel "138a" 1, artikel "138a" 2, artikel "138a" 3]
def art138a_toepasselijk (gebruikBeeindigdDoorRechthebbende binnengedrongenOfVertoevend dreigend : Bool) (personen : Nat) :
    Option Strafbepaling :=
  ((if dreigend then art138a_lid2 else art138a_lid1).derdeHogerAls (decide (2 ≤ personen))).als
    (gebruikBeeindigdDoorRechthebbende && binnengedrongenOfVertoevend)

/-- **Een leeg pand is even sterk beschermd als een bewoond huis.** De straffen van kraken en huisvredebreuk zijn gelijk; het
kantoor van de openbare dienst blijft daar ver onder. -/
theorem kraken_alsHuisvredebreuk : art138a_lid1.straf = art138_lid1.straf ∧ art138a_lid2.straf = art138_lid3.straf ∧
    art139_lid1.gevangenis * 4 = art138_lid1.gevangenis := by decide

/-- Art. 138aa lid 1: onbevoegd verblijf op een besloten distributie- of overslagplaats in een haven, luchthaven of
spoorwegemplacement. -/
@[artikel "138aa" 1]
def art138aa_lid1 : Strafbepaling := strafbaar sr!"138aa" 1 (gevangenisOfBoete (jaar 1) .derde)
/-- Art. 138aa lid 2: met listige toegang. -/
@[artikel "138aa" 2]
def art138aa_lid2 : Strafbepaling := strafbaar sr!"138aa" 2 (gevangenisOfBoete (jaar 2) .vierde)

/-- De feiten van art. 138aa. -/
@[artikel "138aa"]
structure Havenverblijf where
  wederrechtelijkVerblijf : Bool
  /-- Lid 2: braak, inklimming, valse sleutels, valse order of vals kostuum, een valse of andermans toegangspas, een valse
  hoedanigheid of misleiding van een bewaker. -/
  listigeToegang : Bool := false
  /-- Lid 3 onder a: op die plaats ook een gebouw, ruimte of vervoermiddel voor de opslag binnengekomen met een middel van
  art. 138 lid 2. -/
  gebouwOfVervoermiddel : Bool := false
  /-- Lid 3 onder b. -/
  personen : Nat := 1
  deriving DecidableEq, Repr

/-- Art. 138aa: welk lid geldt? -/
@[artikel "138aa" 1, artikel "138aa" 2, artikel "138aa" 3]
def Havenverblijf.toepasselijk (h : Havenverblijf) : Option Strafbepaling :=
  if h.listigeToegang then some (art138aa_lid2.derdeHogerAls (h.gebouwOfVervoermiddel || decide (2 ≤ h.personen)))
  else (art138aa_lid1.derdeHogerAls (h.gebouwOfVervoermiddel || decide (2 ≤ h.personen))).als h.wederrechtelijkVerblijf

/-- Art. 138ab lid 1: computervredebreuk. -/
@[artikel "138ab" 1]
def art138ab_lid1 : Strafbepaling := strafbaar sr!"138ab" 1 (gevangenisOfBoete (jaar 2) .vierde)
/-- Art. 138ab lid 2: en daarna gegevens overnemen, aftappen of opnemen. -/
@[artikel "138ab" 2]
def art138ab_lid2 : Strafbepaling := strafbaar sr!"138ab" 2 (gevangenisOfBoete (jaar 4) .vierde)
/-- Art. 138ab lid 3: via een openbaar netwerk, en daarna verwerkingscapaciteit gebruiken of doordringen bij een derde. -/
@[artikel "138ab" 3]
def art138ab_lid3 : Strafbepaling := strafbaar sr!"138ab" 3 (gevangenisOfBoete (jaar 4) .vierde)

/-- De feiten van art. 138ab. -/
@[artikel "138ab"]
structure Computervredebreuk where
  opzettelijkEnWederrechtelijk : Bool
  /-- Lid 1 onder a: een beveiliging doorbreken. -/
  beveiligingDoorbroken : Bool := false
  technischeIngreep : Bool := false
  valseSignalenOfSleutel : Bool := false
  valseHoedanigheid : Bool := false
  /-- Op een andere manier binnengedrongen; de opsomming van lid 1 is niet uitputtend ("in ieder geval"). -/
  andersBinnengedrongen : Bool := false
  gegevensOvergenomen : Bool := false
  viaOpenbaarNetwerk : Bool := false
  /-- Lid 3 onder a: verwerkingscapaciteit gebruikt met het oogmerk van wederrechtelijke bevoordeling. -/
  capaciteitGebruiktVoorVoordeel : Bool := false
  /-- Lid 3 onder b: van daaruit toegang tot het werk van een derde. -/
  doorgedrongenBijDerde : Bool := false
  deriving DecidableEq, Repr

/-- Art. 138ab lid 1: is iemand binnengedrongen? Een beveiliging doorbreken is niet nodig. -/
@[artikel "138ab" 1]
def Computervredebreuk.binnengedrongen (c : Computervredebreuk) : Bool :=
  c.beveiligingDoorbroken || c.technischeIngreep || c.valseSignalenOfSleutel || c.valseHoedanigheid || c.andersBinnengedrongen

/-- Art. 138ab lid 1 tot en met 3: welk lid geldt? Lid 4 (buitenlandse mogendheid) staat in `Strafbepaling.voorMogendheid`. -/
@[artikel "138ab" 1, artikel "138ab" 2, artikel "138ab" 3]
def Computervredebreuk.toepasselijk (c : Computervredebreuk) : Option Strafbepaling :=
  (if c.gegevensOvergenomen then art138ab_lid2
    else if c.viaOpenbaarNetwerk && (c.capaciteitGebruiktVoorVoordeel || c.doorgedrongenBijDerde) then art138ab_lid3
    else art138ab_lid1).als (c.opzettelijkEnWederrechtelijk && c.binnengedrongen)

/-- Art. 138b lid 1: een geautomatiseerd werk hinderen door er gegevens heen te sturen. -/
@[artikel "138b" 1]
def art138b_lid1 : Strafbepaling := strafbaar sr!"138b" 1 (gevangenisOfBoete (jaar 2) .vierde)
/-- Art. 138b lid 2: met een netwerk van getroffen computers, of om zich wederrechtelijk te bevoordelen. -/
@[artikel "138b" 2]
def art138b_lid2 : Strafbepaling := strafbaar sr!"138b" 2 (gevangenisOfBoete (jaar 3) .vierde)
/-- Art. 138b lid 3: met ernstige schade, of tegen vitale infrastructuur. -/
@[artikel "138b" 3]
def art138b_lid3 : Strafbepaling := strafbaar sr!"138b" 3 (gevangenisOfBoete (jaar 5) .vierde)

/-- De feiten van art. 138b. -/
@[artikel "138b"]
structure Bestokingsfeiten where
  opzettelijkEnWederrechtelijkBelemmerd : Bool
  /-- Lid 2 onder a: een aanzienlijk aantal werken, getroffen door een middel van art. 139d lid 2 dat daarvoor is gemaakt. -/
  aanzienlijkAantalGetroffenWerken : Bool := false
  oogmerkBevoordeling : Bool := false
  ernstigeSchade : Bool := false
  vitaleInfrastructuur : Bool := false
  /-- Lid 4: gepleegd ten behoeve van een buitenlandse mogendheid. -/
  voorMogendheid : Bool := false
  /-- Lid 5: oogmerk een terroristisch misdrijf voor te bereiden of gemakkelijk te maken. -/
  oogmerkVoorbereiden : Bool := false
  /-- Lid 6: zelf begaan met een terroristisch oogmerk. -/
  oogmerk : Oogmerk := {}
  deriving DecidableEq, Repr

/-- Art. 138b lid 1 tot en met 3: het gewone feit. -/
@[artikel "138b" 1, artikel "138b" 2, artikel "138b" 3]
def Bestokingsfeiten.basis (f : Bestokingsfeiten) : Strafbepaling :=
  if f.ernstigeSchade || f.vitaleInfrastructuur then art138b_lid3
  else if f.aanzienlijkAantalGetroffenWerken || f.oogmerkBevoordeling then art138b_lid2
  else art138b_lid1

/-- Art. 138b: welke straf geldt? Lid 6 gaat voor lid 5, en dat voor lid 4, als er meer passen. -/
@[artikel "138b" 4, artikel "138b" 5, artikel "138b" 6]
def Bestokingsfeiten.toepasselijk (f : Bestokingsfeiten) : Option Strafbepaling :=
  (if f.oogmerk.terroristisch then strafbaar sr!"138b" 6 f.basis.straf.helftHoger
    else if f.oogmerkVoorbereiden then strafbaar sr!"138b" 5 f.basis.straf.terroristischVoorbereidend
    else f.basis.voorMogendheid f.voorMogendheid).als f.opzettelijkEnWederrechtelijkBelemmerd

/-- **Een terroristische aanval op vitale computers is lichter bedreigd dan hulp daarbij.** Art. 138b lid 6 komt tot zeven
en een half jaar; voorbereidingshulp in de zin van art. 134a tot acht. Voorbereiding van art. 138b zelf is naar de
algemene regel van art. 46 niet strafbaar. -/
theorem art138b_lichterDanHulp (f : Bestokingsfeiten) :
    (f.toepasselijk.map (·.gevangenis)).getD 0 ≤ jaar 7 + maand 6 ∧ jaar 7 + maand 6 < art134a.gevangenis := by
  constructor
  · unfold Bestokingsfeiten.toepasselijk Strafbepaling.als Bestokingsfeiten.basis
    cases f.voorMogendheid <;> repeat' split
    all_goals decide
  · decide

/-- Art. 138c lid 1: niet-openbare gegevens overnemen of doorgeven. -/
@[artikel "138c" 1]
def art138c_lid1 : Strafbepaling := strafbaar sr!"138c" 1 (gevangenisOfBoete (jaar 1) .vierde)
/-- Art. 138c lid 2: gegevens over een niet-contant betaalinstrument (art. 80septies). -/
@[artikel "138c" 2]
def art138c_lid2 : Strafbepaling := strafbaar sr!"138c" 2 (gevangenisOfBoete (jaar 2) .vierde)
/-- Art. 138c lid 3: met het oogmerk van wederrechtelijke bevoordeling. -/
@[artikel "138c" 3]
def art138c_lid3 : Strafbepaling := strafbaar sr!"138c" 3 (gevangenisOfBoete (jaar 3) .vierde)

/-- **Een terroristische aanval op vitale computers is zelf geen terroristisch misdrijf meer**, zo volgt uit de plaats die art. 138b er nu aan
geeft (lid 6) en de tekst van art. 83, die lid 5 noemt. Een aanval voor een vreemde staat telt juist wel, als voorbereidend misdrijf. -/
theorem art138b_nietInArt83 (o : Oogmerk) (h : o.terroristisch = true) :
    let f : Bestokingsfeiten := { opzettelijkEnWederrechtelijkBelemmerd := true, vitaleInfrastructuur := true }
    (({ f with oogmerk := o } : Bestokingsfeiten).toepasselijk.map fun b => b.plaats.terroristischOfVoorbereidend o) = some false ∧
    (({ f with voorMogendheid := true } : Bestokingsfeiten).toepasselijk.map fun b => b.plaats.terroristischOfVoorbereidend {}) = some true := by
  constructor
  · simp only [Bestokingsfeiten.toepasselijk, h, ite_true, Strafbepaling.als, Option.map_some, strafbaar, Wetsplaats.terroristischOfVoorbereidend,
      (art83_138bVerschoven o).1, (art83_138bVerschoven o).2.1, Bool.or_false]
  · decide

/-- Art. 138c lid 1 tot en met 3: welk lid geldt? Lid 4 staat in `Strafbepaling.voorMogendheid`. -/
@[artikel "138c" 1, artikel "138c" 2, artikel "138c" 3]
def art138c_toepasselijk (opzettelijkEnWederrechtelijk nietOpenbaarOpgeslagen overnemenOfDoorgeven betaalinstrument
    oogmerkBevoordeling : Bool) : Option Strafbepaling :=
  (if oogmerkBevoordeling then art138c_lid3 else if betaalinstrument then art138c_lid2 else art138c_lid1).als
    (opzettelijkEnWederrechtelijk && nietOpenbaarOpgeslagen && overnemenOfDoorgeven)

/-! ## Art. 139a–139g: afluisteren, opnemen en beelden -/

/-- De rol van wie een gesprek afluistert of opneemt. -/
@[artikel "139a", artikel "139b"]
inductive Gespreksrol where
  | deelnemer | inOpdrachtVanDeelnemer | buitenstaander
  deriving DecidableEq, Repr

/-- Lid 1 van art. 139a en 139b: afluisteren mag alleen in opdracht van een deelnemer (1°); opnemen mag een deelnemer ook
zelf (2°). Een deelnemer luistert niet af. -/
@[artikel "139a" 1, artikel "139b" 1]
def Gespreksrol.verboden (r : Gespreksrol) (afluisteren opnemen : Bool) : Bool := r == .buitenstaander && (afluisteren || opnemen)

/-- Waarom opnemen niet strafbaar is (art. 139a lid 2). -/
@[artikel "139a" 2]
structure Opnamegrond where
  /-- 1°: gegevens die lopen via telecommunicatie of een geautomatiseerd werk; daarvoor is er art. 139c. -/
  telecomOfComputer : Bool := false
  /-- 2°: een niet heimelijk hulpmiddel, aanwezig op gezag van wie de plaats gebruikt. -/
  zichtbaarOpGezag : Bool := false
  kennelijkMisbruik : Bool := false
  /-- 3°: uitvoering van de Wet op de inlichtingen- en veiligheidsdiensten 2017. -/
  inlichtingenwet : Bool := false
  deriving DecidableEq, Repr

/-- Art. 139a: een gesprek in een woning, besloten lokaal of erf. -/
@[artikel "139a" 1]
def art139a : Strafbepaling := strafbaar sr!"139a" 1 (gevangenisOfBoete (maand 6) .vierde)
/-- Art. 139b: een gesprek elders, heimelijk. -/
@[artikel "139b" 1]
def art139b : Strafbepaling := strafbaar sr!"139b" 1 (gevangenisOfBoete (maand 3) .derde)

/-- Art. 139a en 139b: is het afluisteren of opnemen strafbaar? De uitzonderingen zien alleen op opnemen. -/
@[artikel "139a" 1, artikel "139a" 2, artikel "139b" 1, artikel "139b" 2]
def gesprek_toepasselijk (inWoningLokaalOfErf technischHulpmiddel opzet heimelijk afluisteren opnemen : Bool) (r : Gespreksrol)
    (g : Opnamegrond := {}) : Option Strafbepaling :=
  let vrij := g.telecomOfComputer || g.inlichtingenwet
  if inWoningLokaalOfErf then
    art139a.als (technischHulpmiddel && opzet &&
      r.verboden afluisteren (opnemen && !(vrij || (g.zichtbaarOpGezag && !g.kennelijkMisbruik))))
  else art139b.als (technischHulpmiddel && opzet && heimelijk && r.verboden afluisteren (opnemen && !vrij))

/-- **Wie zelf meepraat, mag altijd opnemen.** Ook heimelijk, in een woning en tegen de wil van de ander. -/
theorem deelnemer_magOpnemen (w t o h : Bool) (g : Opnamegrond) :
    gesprek_toepasselijk w t o h false true .deelnemer g = none := by
  unfold gesprek_toepasselijk Gespreksrol.verboden Strafbepaling.als
  cases w <;> simp

/-- Art. 139c lid 1: gegevens aftappen of opnemen die niet voor de dader zijn bestemd. -/
@[artikel "139c" 1]
def art139c : Strafbepaling := strafbaar sr!"139c" 1 (gevangenisOfBoete (jaar 2) .vierde)

/-- Art. 139c lid 2: de uitzonderingen. -/
@[artikel "139c" 2]
inductive Aftapgrond where
  | geen
  /-- 1°: uit de ether ontvangen. -/
  | radio (bijzondereInspanning verbodenInrichting : Bool)
  /-- 2°: door of namens de gerechtigde tot de aansluiting. -/
  | gerechtigdeAansluiting (kennelijkMisbruik : Bool)
  /-- 3°: voor de goede werking van het netwerk, de strafvordering of de inlichtingenwet. -/
  | netwerkStrafvorderingOfInlichtingen
  deriving DecidableEq, Repr

/-- Art. 139c lid 2: is het aftappen toegestaan? -/
@[artikel "139c" 2]
def Aftapgrond.toegestaan : Aftapgrond → Bool
  | .geen => false
  | .radio i v => !(i || v)
  | .gerechtigdeAansluiting m => !m
  | .netwerkStrafvorderingOfInlichtingen => true

/-- Art. 139c: de bestanddelen. -/
@[artikel "139c" 1, artikel "139c" 2]
def art139c_vervuld (opzettelijkEnWederrechtelijk technischHulpmiddel nietVoorHemBestemd : Bool) (g : Aftapgrond) : Bool :=
  opzettelijkEnWederrechtelijk && technischHulpmiddel && nietVoorHemBestemd && !g.toegestaan

/-- Art. 139d lid 1: een hulpmiddel plaatsen om wederrechtelijk af te luisteren, te tappen of op te nemen. -/
@[artikel "139d" 1]
def art139d_lid1 : Strafbepaling := strafbaar sr!"139d" 1 (gevangenisOfBoete (jaar 2) .vierde)
/-- Art. 139d lid 2: hulpmiddelen of wachtwoorden maken, verhandelen of bezitten voor art. 138ab lid 1, 138b of 139c. -/
@[artikel "139d" 2]
def art139d_lid2 : Strafbepaling := strafbaar sr!"139d" 2 art139d_lid1.straf
/-- Art. 139d lid 3: hetzelfde voor art. 138ab lid 2 of 3. -/
@[artikel "139d" 3]
def art139d_lid3 : Strafbepaling := strafbaar sr!"139d" 3 (gevangenisOfBoete (jaar 4) .vierde)

/-- Art. 139d lid 2 en 3: de straf volgt het misdrijf waarop het oogmerk is gericht. -/
@[artikel "139d" 2, artikel "139d" 3]
def art139d_middel (hulpmiddelOfToegangscode : Bool) (doel : Wetsplaats) : Option Strafbepaling :=
  if !hulpmiddelOfToegangscode then none
  else if [art138ab_lid2.plaats, art138ab_lid3.plaats].contains doel then some art139d_lid3
  else art139d_lid2.als (doel == art138ab_lid1.plaats || srs!"138b, 139c".bevat doel.artikel)

/-- Art. 139d lid 1: de bestanddelen. -/
@[artikel "139d" 1]
def art139d_lid1_vervuld (hulpmiddelGeplaatst oogmerkWederrechtelijkAfluisteren : Bool) : Bool :=
  hulpmiddelGeplaatst && oogmerkWederrechtelijkAfluisteren

/-- **Het gereedschap is even zwaar bedreigd als de inbraak.** Voor computervredebreuk staat op het voorhanden hebben van
een hulpmiddel dezelfde straf als op het feit zelf, terwijl de algemene regel van art. 46 daar geen voorbereiding kent. -/
theorem art139d_gelijk :
    (art139d_middel true art138ab_lid1.plaats).map (·.straf) = some art138ab_lid1.straf ∧
    (art139d_middel true art138ab_lid2.plaats).map (·.straf) = some art138ab_lid2.straf ∧
    art138ab_lid2.voorbereidingStrafbaar = false := by decide

/-- Art. 139e: afgeluisterde of afgetapte gegevens bezitten, bekendmaken of doorgeven. -/
@[artikel "139e"]
def art139e : Strafbepaling := strafbaar sr!"139e" 0 (gevangenisOfBoete (maand 6) .vierde)

/-- Art. 139e: de drie onderdelen. -/
@[artikel "139e"]
def art139e_vervuld (uitWederrechtelijkAfluisteren weetOfMoetVermoeden voorwerpInBezit opzettelijkBekendGemaakt
    voorwerpOpzettelijkDoorgegeven : Bool) : Bool :=
  uitWederrechtelijkAfluisteren && weetOfMoetVermoeden &&
    (voorwerpInBezit || opzettelijkBekendGemaakt || voorwerpOpzettelijkDoorgegeven)

/-- Art. 139f: heimelijk een afbeelding maken van iemand in een woning of niet-openbare plaats. -/
@[artikel "139f"]
def art139f : Strafbepaling := strafbaar sr!"139f" 0 (gevangenisOfBoete (jaar 1) .vierde)

/-- Art. 139f: de bestanddelen. -/
@[artikel "139f"]
def art139f_vervuld (hulpmiddelNietKenbaar opzettelijkEnWederrechtelijk woningOfNietOpenbaar afbeeldingGemaakt : Bool) : Bool :=
  hulpmiddelNietKenbaar && opzettelijkEnWederrechtelijk && woningOfNietOpenbaar && afbeeldingGemaakt

/-- Art. 139g: door misdrijf verkregen niet-openbare gegevens. -/
@[artikel "139g" 1]
def art139g : Strafbepaling := strafbaar sr!"139g" 1 (gevangenisOfBoete (jaar 1) .vierde)

/-- Art. 139g: onder a verwerven of voorhanden hebben, met wetenschap bij het verkrijgen; onder b doorgeven, of uit
winstbejag houden of gebruiken, met wetenschap op dat moment. Lid 2: niet strafbaar is wie te goeder trouw kon aannemen dat
het algemeen belang dit eiste. -/
@[artikel "139g" 1, artikel "139g" 2]
def art139g_vervuld (doorMisdrijfVerkregen verworvenOfVoorhanden wistBijVerkrijgen doorgegevenOfWinstbejag weetNu
    algemeenBelangTeGoederTrouw : Bool) : Bool :=
  doorMisdrijfVerkregen && ((verworvenOfVoorhanden && wistBijVerkrijgen) || (doorgegevenOfWinstbejag && weetNu)) &&
    !algemeenBelangTeGoederTrouw

/-- **Wie de herkomst pas later ontdekt, mag de gegevens houden maar niet delen.** -/
theorem art139g_laterOntdekt : art139g_vervuld true true false false true false = false ∧
    art139g_vervuld true true false true true false = true := by decide

/-! ## Art. 140–141a: organisaties en openlijk geweld -/

/-- Art. 140 lid 1: deelnemen aan een organisatie die misdrijven beoogt. -/
@[artikel "140" 1]
def art140_lid1 : Strafbepaling := strafbaar sr!"140" 1 (gevangenisOfBoete (jaar 6) .vijfde)
/-- Art. 140 lid 2: een verboden organisatie voortzetten. -/
@[artikel "140" 2]
def art140_lid2 : Strafbepaling := strafbaar sr!"140" 2 (gevangenisOfBoete (jaar 2) .vierde)
/-- Art. 140 lid 3: het oogmerk is gericht op misdrijven waarop twaalf jaar of meer staat. -/
@[artikel "140" 3]
def art140_lid3 : Strafbepaling := strafbaar sr!"140" 3 (gevangenisOfBoete (jaar 10) .vijfde)
/-- Art. 140a lid 1: deelnemen aan een terroristische organisatie. -/
@[artikel "140a" 1]
def art140a_lid1 : Strafbepaling := strafbaar sr!"140a" 1 (gevangenisOfBoete (jaar 15) .vijfde)
/-- Art. 140a lid 2: het oogmerk is gericht op terroristische misdrijven waarop levenslang staat. -/
@[artikel "140a" 2]
def art140a_lid2 : Strafbepaling := strafbaar sr!"140a" 2 (gevangenisOfBoete (jaar 20) .vijfde)
/-- Art. 140a lid 3: oprichters, leiders en bestuurders. -/
@[artikel "140a" 3]
def art140a_lid3 : Strafbepaling := strafbaar sr!"140a" 3 levenslangOfBoete

/-- Wat iemand voor een organisatie doet. -/
@[artikel "140" 4, artikel "140" 5]
inductive Organisatierol where
  | geen
  | deelnemer
  /-- Lid 5: geldelijke of stoffelijke steun, of gelden of personen werven. -/
  | steunOfWerving
  | oprichterLeiderOfBestuurder
  deriving DecidableEq, Repr

/-- Art. 140 lid 5: steun en werving zijn deelneming. -/
@[artikel "140" 5, artikel "140a" 4]
def Organisatierol.deelneming : Organisatierol → Bool
  | .geen => false
  | _ => true

/-- Art. 140 lid 1, 3 en 4: de straf hangt af van de beoogde misdrijven en van de rol. -/
@[artikel "140" 1, artikel "140" 3, artikel "140" 4]
def art140_deelneming (r : Organisatierol) (beoogd : List Strafbepaling) : Option Strafbepaling :=
  ((if beoogd.any (·.straf.jarenOfMeer 12) then art140_lid3 else art140_lid1).derdeHogerAls
    (r == .oprichterLeiderOfBestuurder)).als (r.deelneming && !beoogd.isEmpty)

/-- Art. 140 lid 2: voortzetting na een onherroepelijk of wettelijk verbod, of na een verklaring van art. 10:122 BW. -/
@[artikel "140" 2, artikel "140" 4]
def art140_lid2_toepasselijk (voortgezet onherroepelijkVerboden vanRechtswegeVerboden verklaringArt122Boek10 : Bool)
    (r : Organisatierol) : Option Strafbepaling :=
  (art140_lid2.derdeHogerAls (r == .oprichterLeiderOfBestuurder)).als
    (voortgezet && (onherroepelijkVerboden || vanRechtswegeVerboden || verklaringArt122Boek10))

/-- Art. 140a: het oogmerk is gericht op terroristische misdrijven. -/
@[artikel "140a" 1, artikel "140a" 2, artikel "140a" 3, artikel "140a" 4]
def art140a_toepasselijk (r : Organisatierol) (beoogt : Strafbepaling) (o : Oogmerk) : Option Strafbepaling :=
  (if r == .oprichterLeiderOfBestuurder then art140a_lid3 else if beoogt.straf.levenslang then art140a_lid2 else art140a_lid1).als
    (r.deelneming && terroristischMisdrijf beoogt.plaats o)

/-- **Wie geld geeft aan een groep die een staatsgreep wil plegen, kan twintig jaar krijgen**, vijf meer dan bij een groep die alleen zulke
plannen voorbereidt. Geldelijke steun is deelneming (lid 4). -/
theorem art140a_financier (o : Oogmerk) (h : o.terroristisch = true) :
    art140a_toepasselijk .steunOfWerving art92 o = some art140a_lid2 ∧ art140a_toepasselijk .steunOfWerving art96_lid1 o = some art140a_lid1 ∧
    art140a_lid2.gevangenis = art140a_lid1.gevangenis + jaar 5 := by
  simp only [art140a_toepasselijk, terroristischMisdrijf, h, Bool.and_true]
  refine ⟨by decide, by decide, by decide⟩

/-- **De financier van een moordorganisatie krijgt nooit meer dan de deelnemer.** Alleen de leider stijgt, tot dertien jaar
en vier maanden. -/
theorem art140_maxima : (art140_deelneming .steunOfWerving [art92]).map (·.gevangenis) = some (jaar 10) ∧
    (art140_deelneming .oprichterLeiderOfBestuurder [art92]).map (·.gevangenis) = some (jaar 13 + maand 4) := by decide

/-- Art. 141 lid 1: openlijk in vereniging geweld plegen tegen personen of goederen. -/
@[artikel "141" 1]
def art141_lid1 : Strafbepaling := strafbaar sr!"141" 1 (gevangenisOfBoete (jaar 4 + maand 6) .vierde)
/-- Art. 141 lid 2 onder 1°: goederen vernielen, of enig letsel. -/
@[artikel "141" 2]
def art141_lid2_onder1 : Strafbepaling := strafbaar sr!"141" 2 (gevangenisOfBoete (jaar 6) .vierde) 1
/-- Art. 141 lid 2 onder 2°: zwaar letsel. -/
@[artikel "141" 2]
def art141_lid2_onder2 : Strafbepaling := strafbaar sr!"141" 2 (gevangenisOfBoete (jaar 9) .vijfde) 2
/-- Art. 141 lid 2 onder 3°: de dood. -/
@[artikel "141" 2]
def art141_lid2_onder3 : Strafbepaling := strafbaar sr!"141" 2 (gevangenisOfBoete (jaar 12) .vijfde) 3

/-- Art. 141: welk onderdeel geldt? Alleen het eigen geweld van de dader telt voor de gevolgen. Iemand bewusteloos maken is
hier geen geweld, want art. 81 blijft buiten toepassing (lid 3); `geweld` betekent dus lichamelijke kracht. -/
@[artikel "141" 1, artikel "141" 2, artikel "141" 3]
def art141_toepasselijk (openlijkInVereniging geweld vernieltOpzettelijk : Bool) (doorEigenGeweld : Letselgevolg) :
    Option Strafbepaling :=
  (match doorEigenGeweld with
    | .dood => art141_lid2_onder3
    | .zwaarLetsel => art141_lid2_onder2
    | .letsel => art141_lid2_onder1
    | .geen => if vernieltOpzettelijk then art141_lid2_onder1 else art141_lid1).als (openlijkInVereniging && geweld)

/-- Art. 141a: opzettelijk gelegenheid, middelen of inlichtingen verschaffen tot geweld. -/
@[artikel "141a"]
def art141a : Strafbepaling := strafbaar sr!"141a" 0 (gevangenisOfBoete (jaar 3) .vierde)

/-- Art. 141a: het geweld hoeft niet te volgen. -/
@[artikel "141a"]
def art141a_vervuld (opzettelijkVerschaft totGeweld : Bool) : Bool := opzettelijkVerschaft && totGeweld

/-- **Hulp aan openlijk geweld kan op twee straffen uitkomen.** Medeplichtigheid aan art. 141 lid 1 (twee derde, art. 49)
levert ook drie jaar op, gelijk aan art. 141a. Bij zwaar letsel is medeplichtigheid zes jaar, en blijft art. 141a op
drie. -/
theorem art141a_medeplichtig : art141_lid1.gevangenis * 2 / 3 = art141a.gevangenis ∧
    art141_lid2_onder2.gevangenis * 2 / 3 = 2 * art141a.gevangenis := by decide

/-! ## Art. 142–146: alarm, vergaderingen en betogingen -/

/-- Art. 142 lid 1: de rust verstoren met vals alarm. -/
@[artikel "142" 1]
def art142_lid1 : Strafbepaling := strafbaar sr!"142" 1 (gevangenisOfBoete (jaar 1) .vierde)
/-- Art. 142 lid 2: onnodig een alarmnummer gebruiken. -/
@[artikel "142" 2]
def art142_lid2 : Strafbepaling := strafbaar sr!"142" 2 (gevangenisOfBoete (maand 3) .derde)

/-- Art. 142: welk lid geldt? -/
@[artikel "142" 1, artikel "142" 2]
def art142_toepasselijk (opzet valsAlarm rustVerstoord alarmnummerGebruikt noodzaak : Bool) : Option Strafbepaling :=
  art142_lid1.als (opzet && valsAlarm && rustVerstoord) <|> art142_lid2.als (opzet && alarmnummerGebruikt && !noodzaak)

/-- Art. 142a lid 1: een nepbom achterlaten, plaatsen of versturen. -/
@[artikel "142a" 1]
def art142a_lid1 : Strafbepaling := strafbaar sr!"142a" 1 (gevangenisOfBoete (jaar 4) .vierde)
/-- Art. 142a lid 2: een valse bommelding. -/
@[artikel "142a" 2]
def art142a_lid2 : Strafbepaling := strafbaar sr!"142a" 2 art142a_lid1.straf

/-- Art. 142a: welk lid geldt? Het oogmerk is een ander ten onrechte te doen geloven in een ontploffing. -/
@[artikel "142a" 1, artikel "142a" 2]
def art142a_toepasselijk (oogmerkMisleiding voorwerpVerzondenOfGeplaatst gegevensDoorgegeven : Bool) : Option Strafbepaling :=
  art142a_lid1.als (oogmerkMisleiding && voorwerpVerzondenOfGeplaatst) <|>
    art142a_lid2.als (oogmerkMisleiding && gegevensDoorgegeven)

/-- Art. 143: een vergadering of betoging met geweld verhinderen. -/
@[artikel "143"]
def art143 : Strafbepaling := strafbaar sr!"143" 0 (gevangenisOfBoete (maand 9) .derde)
/-- Art. 144: een vergadering of betoging storen. -/
@[artikel "144"]
def art144 : Strafbepaling := strafbaar sr!"144" 0 (gevangenisOfBoete 14 .tweede)
/-- Art. 145: een godsdienstige of levensbeschouwelijke samenkomst of plechtigheid met geweld verhinderen. -/
@[artikel "145"]
def art145 : Strafbepaling := strafbaar sr!"145" 0 (gevangenisOfBoete (jaar 1) .derde)
/-- Art. 146: zo'n samenkomst of plechtigheid storen. -/
@[artikel "146"]
def art146 : Strafbepaling := strafbaar sr!"146" 0 (gevangenisOfBoete (maand 2) .tweede)

/-- De samenkomsten van art. 143–146. -/
@[artikel "143", artikel "144", artikel "145", artikel "146"]
inductive Samenkomst where
  | openbareVergadering
  | betoging
  /-- Openbare samenkomst tot het belijden van godsdienst of levensovertuiging, of een plechtigheid of lijkplechtigheid. -/
  | godsdienstigOfPlechtigheid
  deriving DecidableEq, Repr

/-- Wat iemand een samenkomst aandoet. -/
@[artikel "143", artikel "144", artikel "145", artikel "146"]
inductive Verstoring where
  /-- Verhinderen door geweld of bedreiging met geweld. -/
  | verhinderenMetGeweld
  /-- Opzettelijk storen door wanorde te verwekken. -/
  | storenDoorWanorde
  /-- Opzettelijk storen door gedruis te maken. -/
  | storenDoorGedruis
  deriving DecidableEq, Repr

/-- Art. 143–146: welke bepaling geldt? Alleen een geoorloofde samenkomst is beschermd. -/
@[artikel "143", artikel "144", artikel "145", artikel "146"]
def Verstoring.toepasselijk (v : Verstoring) (s : Samenkomst) (geoorloofd : Bool) : Option Strafbepaling :=
  match v, s with
  | .verhinderenMetGeweld, .godsdienstigOfPlechtigheid => art145.als geoorloofd
  | .verhinderenMetGeweld, _ => art143.als geoorloofd
  | _, .godsdienstigOfPlechtigheid => art146.als geoorloofd
  | .storenDoorGedruis, .betoging => none
  | _, _ => art144.als geoorloofd

/-- **Een betoging overstemmen is niet strafbaar.** Voor een vergadering noemt art. 144 wanorde en gedruis, voor een betoging
alleen wanorde. -/
theorem betoging_gedruis : Verstoring.toepasselijk .storenDoorGedruis .betoging true = none ∧
    Verstoring.toepasselijk .storenDoorGedruis .openbareVergadering true = some art144 := by decide

/-- **Een kerkdienst is sterker beschermd dan een vergadering.** Storen kost er ruim vier keer zoveel gevangenisstraf. -/
theorem samenkomst_godsdienst (v : Verstoring) : art144.gevangenis * 4 < art146.gevangenis ∧
    ((v.toepasselijk .openbareVergadering true).map (·.gevangenis)).getD 0 <
      ((v.toepasselijk .godsdienstigOfPlechtigheid true).map (·.gevangenis)).getD 0 := by
  cases v <;> decide

/-! ## Art. 148–151: graven en lijken -/

/-- Art. 148: toegang tot een begraafplaats of crematorium, of lijkvervoer, belemmeren. -/
@[artikel "148"]
def art148 : Strafbepaling := strafbaar sr!"148" 0 (gevangenisOfBoete (maand 1) .tweede)
/-- Art. 149: grafschennis of een grafteken vernielen. -/
@[artikel "149"]
def art149 : Strafbepaling := strafbaar sr!"149" 0 (gevangenisOfBoete (jaar 1) .derde)
/-- Art. 150: een lijk opgraven, wegnemen, verplaatsen of vervoeren. -/
@[artikel "150"]
def art150 : Strafbepaling := strafbaar sr!"150" 0 (gevangenisOfBoete (jaar 1) .derde)
/-- Art. 151: een lijk verbergen of vernietigen om het overlijden te verhelen. -/
@[artikel "151"]
def art151 : Strafbepaling := strafbaar sr!"151" 0 (gevangenisOfBoete (jaar 2) .vierde)

/-- De feiten rond graven en lijken. -/
@[artikel "148", artikel "149", artikel "150", artikel "151"]
inductive Lijkfeit where
  /-- Art. 148: geoorloofde toegang of geoorloofd vervoer verhinderen of belemmeren. -/
  | toegangOfVervoerBelemmerd (opzet : Bool)
  | grafGeschonden (opzet : Bool)
  | gedenktekenVernield (opzettelijkEnWederrechtelijk : Bool)
  | opgegravenOfWeggenomen (opzettelijkEnWederrechtelijk : Bool)
  /-- Een opgegraven of weggenomen lijk verplaatsen of vervoeren. -/
  | verplaatst (opzettelijkEnWederrechtelijk : Bool)
  /-- Art. 151: begraven, verbranden, vernietigen, verbergen, wegvoeren of wegmaken. -/
  | weggemaakt (oogmerkVerhelen : Bool)
  deriving DecidableEq, Repr

/-- Art. 148–151: welke bepaling geldt? -/
@[artikel "148", artikel "149", artikel "150", artikel "151"]
def Lijkfeit.toepasselijk : Lijkfeit → Option Strafbepaling
  | .toegangOfVervoerBelemmerd o => art148.als o
  | .grafGeschonden o | .gedenktekenVernield o => art149.als o
  | .opgegravenOfWeggenomen o | .verplaatst o => art150.als o
  | .weggemaakt o => art151.als o

/-! ## Art. 151a–151c: pleegkinderen en draagmoederschap -/

/-- Art. 151a: uit winstbejag een zuigeling zonder toestemming als pleegkind laten opnemen. -/
@[artikel "151a"]
def art151a : Strafbepaling := strafbaar sr!"151a" 0 (gevangenisOfBoete (maand 6) .derde)

/-- Art. 151a: een kind jonger dan zes maanden, niet onder voogdij van een rechtspersoon, zonder voorafgaande schriftelijke
toestemming van de raad voor de kinderbescherming. -/
@[artikel "151a"]
def art151a_vervuld (winstbejag opzettelijkBevorderd voogdijRechtspersoon schriftelijkeToestemming : Bool)
    (leeftijdMaanden : Nat) : Bool :=
  winstbejag && opzettelijkBevorderd && decide (leeftijdMaanden < 6) && !voogdijRechtspersoon && !schriftelijkeToestemming

/-- Art. 151b lid 1: beroepsmatig bemiddelen bij draagmoederschap. -/
@[artikel "151b" 1]
def art151b_lid1 : Strafbepaling := strafbaar sr!"151b" 1 (gevangenisOfBoete (jaar 1) .vierde)
/-- Art. 151b lid 2: zulke diensten in het openbaar aanbieden, of vraag en aanbod van draagmoeders openbaar maken. -/
@[artikel "151b" 2]
def art151b_lid2 : Strafbepaling := strafbaar sr!"151b" 2 art151b_lid1.straf

/-- Art. 151b lid 3: een draagmoeder is zwanger geworden met het voornemen een kind te baren voor een ander die het gezag of
de duurzame verzorging wil. -/
@[artikel "151b" 3]
def art151b_lid3_draagmoeder (zwangerMetVoornemen anderWilGezag anderWilVerzorging : Bool) : Bool :=
  zwangerMetVoornemen && (anderWilGezag || anderWilVerzorging)

/-- Art. 151b: welk lid geldt? Lid 2 eist geen beroep of bedrijf en geen opzet. -/
@[artikel "151b" 1, artikel "151b" 2]
def art151b_toepasselijk (beroepOfBedrijf opzettelijkBemiddeld openbaarAangeboden vraagOfAanbodOpenbaar : Bool) :
    Option Strafbepaling :=
  art151b_lid1.als (beroepOfBedrijf && opzettelijkBemiddeld) <|> art151b_lid2.als (openbaarAangeboden || vraagOfAanbodOpenbaar)

/-- **De draagmoeder die zelf adverteert, is strafbaar.** Lid 2 onder b treft "degene die openbaar maakt dat een vrouw
draagmoeder wenst te worden", zonder de vrouw zelf uit te zonderen. -/
theorem art151b_eigenAdvertentie : art151b_toepasselijk false false false true = some art151b_lid2 := by decide

/-- Art. 151c lid 1: beroepsmatig bemiddelen bij afstand van een kind. -/
@[artikel "151c" 1]
def art151c : Strafbepaling := strafbaar sr!"151c" 1 (gevangenisOfBoete (maand 6) .derde)

/-- Art. 151c: niet strafbaar zijn de raad voor de kinderbescherming, een door de raad aangewezen rechtspersoon, en wie naar
zo'n rechtspersoon verwijst. Bemiddeling voor een draagmoeder blijft onder art. 151b vallen. -/
@[artikel "151c" 1, artikel "151c" 2]
def art151c_vervuld (beroepOfBedrijf opzettelijkBemiddeld raadOfAangewezen verwijzing : Bool) : Bool :=
  beroepOfBedrijf && opzettelijkBemiddeld && !raadOfAangewezen && !verwijzing

/-! ## Art. 151d en 151e: beelden en voorwerpen opdringen -/

/-- Art. 151d: een voor de eerbaarheid aanstotelijk beeld of voorwerp openlijk tonen of ongevraagd toezenden. -/
@[artikel "151d"]
def art151d : Strafbepaling := strafbaar sr!"151d" 0 (gevangenisOfBoete (maand 2) .derde)
/-- Art. 151d: de bestanddelen; `voorwerp`: het gaat niet om een beeld. -/
@[artikel "151d"]
def art151d_vervuld (w : Weergave) (voorwerp aanstotelijk weetOfErnstigVermoeden openlijkAanOpenbareWeg ongevraagdToegezonden : Bool) : Bool :=
  (w.visueel || voorwerp) && aanstotelijk && weetOfErnstigVermoeden && (openlijkAanOpenbareWeg || ongevraagdToegezonden)

/-- **Een ongevraagde piemelfoto is strafbaar, een ongevraagde schunnige tekst niet.** Alleen beelden en voorwerpen tellen. -/
theorem art151d_dickpic : art151d_vervuld .beeld false true true false true = true ∧
    art151d_vervuld .geenBeeld false true true false true = false := by decide

/-- Art. 151e: een schadelijk beeld of voorwerp aan iemand onder de zestien verstrekken, aanbieden of vertonen. -/
@[artikel "151e"]
def art151e : Strafbepaling := strafbaar sr!"151e" 0 (gevangenisOfBoete (jaar 1) .vierde)
/-- Art. 151e: de bestanddelen. De dader hoeft de leeftijd niet te kennen; het oude art. 240a eiste dat hij haar kende of moest vermoeden. -/
@[artikel "151e"]
def art151e_vervuld (w : Weergave) (voorwerp schadelijkOnder16 verstrektOfVertoond : Bool) (leeftijd : Nat) : Bool :=
  (w.visueel || voorwerp) && schadelijkOnder16 && verstrektOfVertoond && decide (leeftijd < 16)

/-- **Porno tonen aan een vijftienjarige is strafbaar, hoe oud hij er ook uitziet; aan een zestienjarige niet**, zolang die er zelf om vroeg
(art. 151d). -/
theorem art151e_leeftijd (l : Nat) : art151e_vervuld .beeld false true true l = decide (l < 16) := by
  simp [art151e_vervuld, Weergave.visueel]

/-! ## Art. 152: bijkomende straffen -/

/-- Art. 152: ontzetting van het kiesrecht bij art. 138b lid 5 en 140a (lid 1), en van ambten, gewapende macht, raadsman en beroep bij art. 140
(lid 2). -/
@[artikel "152" 1, artikel "152" 2]
def art152_bijkomend (p : Wetsplaats) (inBeroepBegaan : Bool) : Bijkomend :=
  if (p.artikel == sr!"138b" && p.lid == 5) || p.artikel == sr!"140a" then { rechten := [.kiesrecht] }
  else if p.artikel == sr!"140" then { rechten := rechten1_2_4, beroep := inBeroepBegaan }
  else {}

/-- **Een lid van een drugsbende kan ambtenaar af zijn, een lid van een terreurgroep niet.** Voor art. 140a noemt art. 152 alleen het kiesrecht,
voor art. 140 sinds 1 januari 2026 alles behalve dat. En wie met een terroristisch doel computers platlegt (art. 138b lid 6) verliest niets, want
de verwijzing naar lid 5 is niet meegeschoven. -/
@[verkeerdeVerwijzing in "152" lid 1, staat "138b" lid 5, bedoeld "138b" lid 6]
theorem art152_ongelijk (b : Bool) :
    (art152_bijkomend art140_lid1.plaats b).rechten.contains .ambten = true ∧
    (art152_bijkomend art140a_lid1.plaats b).rechten.contains .ambten = false ∧
    (art152_bijkomend art140_lid1.plaats b).rechten.contains .kiesrecht = false ∧
    art152_bijkomend { artikel := sr!"138b", lid := 6 } b = {} := by cases b <;> decide

vereist BurgerlijkWetboek art "10:122" lid 1 voor art140_lid2_toepasselijk omdat "lid 2: de verklaring over een buitenlandse organisatie"

/-- De strafbepalingen van titel V. -/
def titelV : List Strafbepaling :=
  [art131_lid1, art131_lid2, art132_lid1, art132_lid2, art132_lid3, art133, art134_lid1, art134_lid2, art134a, art135,
   art136_lid1, art136_lid2, art137c_lid1, art137c_lid2, art137c_lid3, art137d_lid1, art137d_lid2, art137e_lid1, art137e_lid2, art137f,
   art137g_lid1, art137g_lid2, art138_lid1, art138_lid3, art138a_lid1, art138a_lid2, art138aa_lid1, art138aa_lid2,
   art138ab_lid1, art138ab_lid2, art138ab_lid3, art138b_lid1, art138b_lid2, art138b_lid3, art138c_lid1, art138c_lid2,
   art138c_lid3, art139_lid1, art139_lid3, art139a, art139b, art139c, art139d_lid1, art139d_lid2, art139d_lid3, art139e,
   art139f, art139g, art140_lid1, art140_lid2, art140_lid3, art140a_lid1, art140a_lid2, art140a_lid3,
   art141_lid1, art141_lid2_onder1, art141_lid2_onder2, art141_lid2_onder3, art141a, art142_lid1, art142_lid2, art142a_lid1,
   art142a_lid2, art143, art144, art145, art146, art148, art149, art150, art151, art151a, art151b_lid1, art151b_lid2, art151c,
   art151d, art151e, art151f_lid1, art151f_lid2, art151f_lid3]

end Wetgeving.WetboekVanStrafrecht
