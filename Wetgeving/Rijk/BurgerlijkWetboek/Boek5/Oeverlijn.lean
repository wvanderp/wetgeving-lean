import Wetgeving.Rijk.BurgerlijkWetboek.Boek5.OnroerendeZaken

/-!
# Burgerlijk Wetboek Boek 5, titel 3: de grens langs water en duin (art. 5:29–5:36)

Bron: BWBR0005288, toestand 1 januari 2024. <https://wetten.overheid.nl/BWBR0005288/2024-01-01>

De grens schuift met de oeverlijn mee tot zij is vastgelegd, bij notariële akte of bij vonnis. `Grensvastlegging.vanaf` geeft de dag waarop dat werkt.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater)

/-! ## De oeverlijn (art. 5:34) -/

/-- De waterstanden die de oeverlijn bepalen, in centimeters (art. 5:34). -/
@[artikel "5:34"]
structure Waterstand where
  normaal : Int
  /-- De normale hoogwaterstand, als het peil periodiek wisselt, zoals bij getij. -/
  normaalHoog : Option Int := none
  deriving DecidableEq, Repr

/-- Art. 5:34: ligt grond op deze hoogte aan de landzijde? Begroeiing met andere dan gewoonlijk in het water levende planten geeft de doorslag. -/
@[artikel "5:34"]
def Waterstand.landzijde (w : Waterstand) (hoogte : Int) (landplanten : Bool) : Bool := landplanten || decide (w.normaalHoog.getD w.normaal < hoogte)

/-- **Een kwelder die bij vloed onderloopt is toch land, een kaal wad op dezelfde hoogte niet.** Kale grond ligt pas aan de landzijde als zij boven de normale hoogwaterstand uitkomt; precies op die hoogte nog niet. -/
theorem art5_34_kwelder : let getij : Waterstand := { normaal := 0, normaalHoog := some 100 }
    getij.landzijde 80 true = true ∧ getij.landzijde 80 false = false ∧ Waterstand.landzijde { normaal := 0 } 80 false = true ∧ getij.landzijde 100 false = false ∧ getij.landzijde 101 false = true := by decide

/-! ## De vastlegging (art. 5:30–5:32) -/

/-- Hoe de grens is vastgelegd (art. 5:30 lid 1). -/
@[artikel "5:30" 1, artikel "5:31" 1, artikel "5:32" 1, artikel "5:32" 5]
inductive Grensvastlegging where
  /-- Art. 5:31: een notariële akte van de eigenaars van land en water. -/
  | akte (opgemaakt ingeschreven : Dag)
  /-- Art. 5:32: een vonnis. `vorderingIngeschreven`: de dag waarop de instelling van de vordering is ingeschreven; `allenGeroepen`: alle toen ingeschreven rechthebbenden en beslagleggers zijn tijdig in het geding geroepen. -/
  | vonnis (vorderingIngeschreven : Option Dag) (allenGeroepen toegewezen inKrachtVanGewijsde : Bool) (vonnisIngeschreven : Dag)
  deriving DecidableEq, Repr

/-- Art. 5:31 lid 1 en 5:32 lid 1 en 5: vanaf welke dag de grens vastligt. De akte moet binnen veertien dagen zijn ingeschreven. -/
@[artikel "5:30" 1, artikel "5:31" 1, artikel "5:32" 1, artikel "5:32" 5]
def Grensvastlegging.vanaf : Grensvastlegging → Option Dag
  | .akte op ingeschreven => if (AlgemeneTermijnenwet.einddag op (.dagen 14)).any (ingeschreven ≤ ·) then some ingeschreven else none
  | .vonnis vordering allen toegewezen gewijsde op => if vordering.isSome && allen && art3_27_inschrijfbaar toegewezen gewijsde then some op else none

/-- **Drie weken wachten met inschrijven, en de grens beweegt weer mee.** Akte van 2 maart 2026: inschrijven kan tot en met 16 maart. -/
theorem art5_31_veertienDagen : (Grensvastlegging.akte (Datum.nr ⟨2026, 3, 2⟩) (Datum.nr ⟨2026, 3, 16⟩)).vanaf = some (Datum.nr ⟨2026, 3, 16⟩) ∧
    (Grensvastlegging.akte (Datum.nr ⟨2026, 3, 2⟩) (Datum.nr ⟨2026, 3, 17⟩)).vanaf = none := by decide +kernel

/-- **Een vonnis legt de grens alleen vast als alles klopt**: de vordering ingeschreven, alle ingeschrevenen opgeroepen, toegewezen en onherroepelijk. -/
theorem art5_32_vereisten (v i : Dag) : (Grensvastlegging.vonnis (some v) true true true i).vanaf = some i ∧ (Grensvastlegging.vonnis none true true true i).vanaf = none ∧ (Grensvastlegging.vonnis (some v) false true true i).vanaf = none ∧
    (Grensvastlegging.vonnis (some v) true false true i).vanaf = none ∧ (Grensvastlegging.vonnis (some v) true true false i).vanaf = none := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Art. 5:30 lid 2: de vastlegging geldt ook als niet de werkelijke eigenaar partij was maar wie als eigenaar stond ingeschreven, tenzij de werkelijke eigenaar zich vóór de inschrijving verzette. -/
@[artikel "5:30" 2]
def art5_30_geldtVoorEigenaar (wasPartij ingeschrevenSchijneigenaarWasPartij verzetVoorInschrijving : Bool) : Bool := wasPartij || (ingeschrevenSchijneigenaarWasPartij && !verzetVoorInschrijving)

/-- **Wie zijn eigendom niet inschrijft, kan door een ander grond verliezen**, zelfs als de tegenpartij wist hoe het zat: art. 5:30 vraagt geen goede trouw, anders dan art. 3:24. -/
theorem art5_30_schijneigenaar : art5_30_geldtVoorEigenaar false true false = true ∧ art5_30_geldtVoorEigenaar false true true = false ∧
    art3_24_tegenwerpbaar .anderInschrijfbaar ⟨true, true, true⟩ = true := by decide

/-- Wie bij de vastlegging bij akte buiten stond (art. 5:31 lid 2 en 3). -/
@[artikel "5:31" 2, artikel "5:31" 3]
inductive OeverDerde where
  /-- Als rechthebbende of met een beslag ingeschreven. -/
  | ingeschrevenRechthebbendeOfBeslaglegger
  /-- Een ander met een recht op een van de erven. -/
  | anderRechthebbende
  | huurderOfPachter
  | buitenstaander
  deriving DecidableEq, Repr

/-- Art. 5:31 lid 3: wijkt de akte af van de oeverlijn van toen, dan mag deze derde de oeverlijn aanhouden. Hij moet zijn positie hebben "op het ogenblik van de inschrijving": `vanaf` is de dag waarop zijn recht, huur, pacht of ingeschreven beslag begon, `tot` de dag waarop dat eindigde, `ingeschreven` die van de inschrijving van de akte. -/
@[artikel "5:31" 3]
def OeverDerde.magOeverlijnAanhouden (d : OeverDerde) (akteWijktAf : Bool) (vanaf : Dag) (tot : Option Dag) (ingeschreven : Dag) : Bool :=
  akteWijktAf && d != .buitenstaander && decide (vanaf ≤ ingeschreven) && !tot.any (· ≤ ingeschreven)

/-- Art. 5:31 lid 2: de bewaarder mag deze derde de inschrijving melden; hij hoeft niet. -/
@[artikel "5:31" 2]
def OeverDerde.bewaarderMagMelden (d : OeverDerde) : Bool := d == .ingeschrevenRechthebbendeOfBeslaglegger

/-- **De pachter hoeft niet te accepteren dat de eigenaars zijn weiland weggeven, maar niemand vertelt het hem**: de bewaarder mag alleen ingeschrevenen inlichten, en pacht staat niet in het register (art. 3:17 lid 2). -/
theorem art5_31_pachter (v i : Dag) (h : v ≤ i) : OeverDerde.huurderOfPachter.magOeverlijnAanhouden true v none i = true ∧ OeverDerde.huurderOfPachter.bewaarderMagMelden = false ∧ OeverDerde.ingeschrevenRechthebbendeOfBeslaglegger.bewaarderMagMelden = true ∧
    InschrijfbaarFeit.persoonlijkRecht.inschrijfbaar false = false := by
  refine ⟨by simp [OeverDerde.magOeverlijnAanhouden, h], rfl, rfl, rfl⟩

/-- **Wie pas na de inschrijving van de akte gaat pachten, zit eraan vast**, en wie toen al weg was, kan er ook niets meer mee. Eindigt de pacht later, dan verandert dat niets. Klopt de akte met de oeverlijn, dan valt er niets aan te houden, en een buitenstaander heeft hier nooit iets te zeggen. -/
theorem art5_31_latereDerde (d : OeverDerde) (v i : Dag) (t : Option Dag) (b : Bool) : (i < v → d.magOeverlijnAanhouden b v t i = false) ∧ d.magOeverlijnAanhouden b v (some i) i = false ∧ (v ≤ i → OeverDerde.anderRechthebbende.magOeverlijnAanhouden true v (some (i + 1)) i = true) ∧
    d.magOeverlijnAanhouden false v t i = false ∧ OeverDerde.buitenstaander.magOeverlijnAanhouden b v t i = false := by
  refine ⟨fun h => ?_, ?_, fun h => ?_, ?_, ?_⟩
  · simp [OeverDerde.magOeverlijnAanhouden, Nat.not_le.2 h]
  all_goals simp_all [OeverDerde.magOeverlijnAanhouden]

/-- Art. 5:30 lid 1 en 5:31 lid 3: welke grens na een akte tegenover deze persoon geldt, als maat langs een meetlijn. De akte bepaalt de grens "jegens een ieder", ook als zij van de oeverlijn van toen afwijkt; alleen wie dat volgens lid 3 mag, kan de oeverlijn aanhouden (hier: doet dat). -/
@[artikel "5:30" 1, artikel "5:31" 3]
def OeverDerde.geldendeGrens (d : OeverDerde) (beschreven toenmaligeOeverlijn : Int) (vanaf : Dag) (tot : Option Dag) (ingeschreven : Dag) : Int :=
  if d.magOeverlijnAanhouden (beschreven != toenmaligeOeverlijn) vanaf tot ingeschreven then toenmaligeOeverlijn else beschreven

/-- **Leggen de eigenaars bij akte de oude lijn vast terwijl het water al 40 meter is opgeschoven, dan geldt de oude lijn weer.** Alleen wie bij de inschrijving al een recht, huur of pacht had, mag de oeverlijn van toen aanhouden. -/
theorem art5_31_oudeLijn (v i : Dag) (h : v ≤ i) : OeverDerde.buitenstaander.geldendeGrens 0 40 v none i = 0 ∧ OeverDerde.huurderOfPachter.geldendeGrens 0 40 v none i = 40 ∧ OeverDerde.huurderOfPachter.geldendeGrens 0 40 (i + 1) none i = 0 := by
  simp [OeverDerde.geldendeGrens, OeverDerde.magOeverlijnAanhouden, h]

/-- Een geding over de grens (art. 5:32 lid 2–4). -/
@[artikel "5:32" 2, artikel "5:32" 3, artikel "5:32" 4]
structure Grensgeding where
  /-- De plaats van de oeverlijn toen de vordering werd ingeschreven, als maat langs een meetlijn. -/
  oeverlijnBijInschrijving : Int
  oeverlijnBijVonnis : Int
  eiser : String
  /-- Nadere maatregelen die de rechter bij de betekening beval. -/
  maatregel : Betekeningsmaatregel := {}
  deriving DecidableEq, Repr

/-- Art. 5:32 lid 2 en 3: de grens en wie de kosten draagt. De oeverlijn van de inschrijving telt, en de eiser betaalt altijd. -/
@[artikel "5:32" 2, artikel "5:32" 3]
def Grensgeding.uitkomst (g : Grensgeding) : Int × String := (g.oeverlijnBijInschrijving, g.eiser)

/-- Art. 5:32 lid 2, tweede zin: kan de rechter een maatregel bevelen of een bewijsopdracht geven "in het belang van niet-verschenen belanghebbenden"? Alleen "alvorens de eis toe te wijzen", en als hij dat nuttig oordeelt. Niemand hoeft erom te vragen. -/
@[artikel "5:32" 2]
def art5_32_magMaatregelBevelen (eisAlToegewezen belanghebbendeNietVerschenen nuttigGeoordeeld : Bool) : Bool := !eisAlToegewezen && belanghebbendeNietVerschenen && nuttigGeoordeeld

/-- **Blijft een opgeroepen hypotheekhouder weg, dan kan de rechter toch bewijs vragen voordat hij de grens vastlegt.** Is iedereen verschenen, of is de eis al toegewezen, dan geeft dit lid die bevoegdheid niet. -/
theorem art5_32_nietVerschenen (n b : Bool) : art5_32_magMaatregelBevelen false true n = n ∧ art5_32_magMaatregelBevelen true b n = false ∧ art5_32_magMaatregelBevelen false false n = false := by cases n <;> cases b <;> decide

/-- Art. 5:32 lid 4: de laatste dag voor verzet na betekening van het vonnis. Anders dan in art. 143 Rv hoeft die niet in persoon te gebeuren, tenzij de rechter meer beval en dat niet is gebeurd; dezelfde regel
als art. 3:29 lid 3. Dat geldt alleen bij betekening "aan de ingeschrevene". -/
@[artikel "5:32" 4]
def Grensgeding.verzetTot (g : Grensgeding) (ingeschreven inPersoon : Bool) (betekend : Dag) : Option Dag := art3_29_lid3_verzetTot g.maatregel ingeschreven inPersoon betekend

attribute [artikel "5:32" 4] rechtsmiddelIngeschrevenTot

/-- **Een procedure over de oever duurt lang, maar het water wint er niets mee**: de lijn van de inschrijving telt. De eiser betaalt ook als hij wint. En bij verzet telt voor een ingeschrevene de brief in de bus, tenzij een bevel van de rechter is genegeerd. -/
theorem art5_32_geding (g : Grensgeding) (nieuw : Int) (d : Dag) : Grensgeding.uitkomst { g with oeverlijnBijVonnis := nieuw } = g.uitkomst ∧
    (Grensgeding.verzetTot { g with maatregel := {} } true false d).isSome = true ∧ Grensgeding.verzetTot { g with maatregel := {} } true false d = Grensgeding.verzetTot { g with maatregel := {} } true true d ∧
    Grensgeding.verzetTot { g with maatregel := { bevolen := true } } true false d = none ∧ g.verzetTot false false d = none := ⟨rfl, (art3_29_brievenbus d false).1, rfl, rfl, rfl⟩

/-- **Wie in beroep gaat over de grens, moet dat binnen acht dagen laten inschrijven**, anders is het beroep niet-ontvankelijk. Ingesteld op maandag 2 maart 2026: tot en met 10 maart. Dat is korter dan de veertien dagen voor de akte. -/
theorem art5_32_achtDagen : rechtsmiddelIngeschrevenTot (Datum.nr ⟨2026, 3, 2⟩) = some (Datum.nr ⟨2026, 3, 10⟩) ∧
    (Grensvastlegging.akte (Datum.nr ⟨2026, 3, 2⟩) (Datum.nr ⟨2026, 3, 11⟩)).vanaf.isSome = true := by decide +kernel

/-! ## Schuift de grens mee? (art. 5:29 en 5:30) -/

/-- Waardoor de oeverlijn verschuift (art. 5:29). -/
@[artikel "5:29"]
inductive Oeververschuiving where
  /-- Aanslibbing, afkalving en dergelijke. `verschovenOp`: de dag waarop de oeverlijn verschoof; `none`: zij verschuift op de dag waarnaar wordt gevraagd. -/
  | natuurlijk (verschovenOp : Option Dag := none)
  | opzettelijkeDrooglegging
  /-- `drooggevallenOp`: de dag waarop het water van het land week; `droogleggingBegonnenOp`: de dag waarop men begon het droog te leggen. `none`: (nog) niet gebeurd. -/
  | overstroming (begonnen : Dag) (drooggevallenOp droogleggingBegonnenOp : Option Dag := none)
  deriving DecidableEq, Repr

/-- Art. 5:29: op welke dag, uiterlijk `op`, neemt deze verschuiving de grens mee? `none`: niet, of nog niet. Een natuurlijke verschuiving doet dat op haar eigen dag; een blijvende overstroming op de dag dat de tien jaar vol zijn. Een overstroming geldt als tijdelijk tot het land na tien jaar nog overspoeld is en de drooglegging niet is begonnen. Of dat zo is, wordt bekeken op de dag dat de tien jaar vol zijn; een latere drooglegging draait de verplaatsing niet terug, want die is opzettelijk. Valt het land later vanzelf droog, dan is dat een nieuwe, natuurlijke verschuiving, waarmee de grens weer meeschuift. Leeskeuze: eerder staat de tekst een beroep op blijvend
landverlies niet toe. -/
@[artikel "5:29"]
def Oeververschuiving.verplaatstOp (o : Oeververschuiving) (op : Dag) : Option Dag := match o with
  | .natuurlijk verschoven => (some (verschoven.getD op)).filter (· ≤ op)
  | .opzettelijkeDrooglegging => none
  | .overstroming begonnen drooggevallen drooglegging => let toets := jarenLater begonnen 10
    if decide (toets ≤ op) && !drooggevallen.any (· ≤ toets) && !drooglegging.any (· ≤ toets) then some toets else none

/-- Art. 5:29 en 5:30 lid 1: heeft deze verschuiving de grens tussen land en water op dag `op` verplaatst? Een verschuiving "nadat deze is vastgelegd" doet dat niet meer. De dag van de verschuiving telt, niet de dag waarop men kijkt: een latere vastlegging maakt een eerdere verschuiving niet vanzelf ongedaan. Wel kan een akte zelf een andere grens beschrijven, ook de oude; dan geldt die (`OeverDerde.geldendeGrens`). -/
@[artikel "5:29", artikel "5:30" 1]
def grensVerplaatst (v : Option Grensvastlegging) (o : Oeververschuiving) (op : Dag) : Bool := (o.verplaatstOp op).any fun dag => !(v.bind (·.vanaf)).any (· ≤ dag)

/-- **Na tien jaar onder water is het land van de eigenaar van het water, tenzij iemand is begonnen te pompen.** Een polder aanleggen levert de aanlegger langs deze weg nooit grond op. -/
theorem art5_29_tienJaar : let v := Oeververschuiving.overstroming (Datum.nr ⟨2016, 3, 1⟩)
    grensVerplaatst none v (Datum.nr ⟨2026, 2, 28⟩) = false ∧ grensVerplaatst none v (Datum.nr ⟨2026, 3, 1⟩) = true ∧
    grensVerplaatst none (.overstroming (Datum.nr ⟨2016, 3, 1⟩) none (some (Datum.nr ⟨2026, 2, 28⟩))) (Datum.nr ⟨2026, 3, 1⟩) = false ∧ grensVerplaatst none .opzettelijkeDrooglegging (Datum.nr ⟨2026, 3, 1⟩) = false := by decide +kernel

/-- **Wie pas na twaalf jaar gaat pompen, krijgt zijn land niet terug.** De toets valt na tien jaar; wat daarna wordt drooggelegd, is "opzettelijke drooglegging" en verplaatst de grens niet. Valt het daarna vanzelf droog, dan schuift de grens wel weer mee, als een nieuwe natuurlijke verschuiving. Was het land al voor die tijd vanzelf droog, dan is de grens door de overstroming nooit verschoven. Begint het pompen op de dag dat de tien jaar vol zijn, dan is dat nog op tijd. -/
theorem art5_29_tePompen : let v (droog pomp : Option Dag) := Oeververschuiving.overstroming (Datum.nr ⟨2016, 3, 1⟩) droog pomp; let later := Datum.nr ⟨2028, 6, 1⟩
    grensVerplaatst none (v none (some (Datum.nr ⟨2028, 3, 1⟩))) later = true ∧ grensVerplaatst none (v (some (Datum.nr ⟨2028, 5, 1⟩)) (some (Datum.nr ⟨2028, 3, 1⟩))) later = true ∧
    grensVerplaatst none (v none (some (Datum.nr ⟨2025, 3, 1⟩))) later = false ∧ grensVerplaatst none (v (some (Datum.nr ⟨2020, 3, 1⟩)) none) later = false ∧
    grensVerplaatst none (v none (some (Datum.nr ⟨2026, 3, 1⟩))) later = false ∧ grensVerplaatst none (v none (some (Datum.nr ⟨2026, 3, 2⟩))) later = true ∧
    grensVerplaatst none (v (some (Datum.nr ⟨2026, 3, 1⟩)) none) later = false ∧ grensVerplaatst none (v (some (Datum.nr ⟨2026, 3, 2⟩)) none) later = true ∧
    grensVerplaatst none .natuurlijk later = true ∧ grensVerplaatst none .opzettelijkeDrooglegging later = false := by decide +kernel

/-- **Ligt de grens vast, dan kan de rivier doen wat zij wil**: geen verschuiving van op of na die dag verplaatst haar nog. Een te laat ingeschreven akte legt niets vast. -/
theorem art5_30_vast (g : Grensvastlegging) (d op : Dag) (o : Oeververschuiving) (h : g.vanaf = some d) (hd : ∀ dag, o.verplaatstOp op = some dag → d ≤ dag) : grensVerplaatst (some g) o op = false ∧
    (d ≤ op → grensVerplaatst (some g) .natuurlijk op = false) ∧ (Grensvastlegging.vonnis none true true true d).vanaf = none ∧ grensVerplaatst (some (.vonnis none true true true d)) .natuurlijk op = true := by
  refine ⟨?_, fun hn => by simp [grensVerplaatst, Oeververschuiving.verplaatstOp, h, hn], rfl, by simp [grensVerplaatst, Oeververschuiving.verplaatstOp, Grensvastlegging.vanaf]⟩
  cases ho : o.verplaatstOp op with
  | none => simp [grensVerplaatst, ho]
  | some dag => simp [grensVerplaatst, ho, h, hd dag ho]

/-- **Een akte van 2027 maakt de verschuiving van 2026 niet vanzelf ongedaan**, tenzij zij zelf een andere grens beschrijft (`art5_31_oudeLijn`). De overstroming van 1 maart 2016 verplaatste de grens op 1 maart 2026; een akte die pas daarna is ingeschreven, neemt niet weg dat dat is gebeurd. Een akte van voor die dag houdt de grens wel op haar plaats. Voor een rivier die zich verlegt geldt hetzelfde: verlegde zij zich voor de akte, dan schoof de grens mee, daarna niet meer. -/
theorem art5_30_latereAkte : let ramp := Oeververschuiving.overstroming (Datum.nr ⟨2016, 3, 1⟩); let op := Datum.nr ⟨2028, 6, 1⟩
    let akte (d : Datum) := some (Grensvastlegging.akte d.nr d.nr)
    grensVerplaatst (akte ⟨2027, 3, 1⟩) ramp op = true ∧ grensVerplaatst (akte ⟨2026, 3, 2⟩) ramp op = true ∧ grensVerplaatst (akte ⟨2026, 3, 1⟩) ramp op = false ∧ grensVerplaatst (akte ⟨2025, 3, 3⟩) ramp op = false ∧
    grensVerplaatst (akte ⟨2027, 3, 1⟩) .natuurlijk op = false ∧ grensVerplaatst (akte ⟨2027, 3, 1⟩) (.natuurlijk (some (Datum.nr ⟨2020, 5, 1⟩))) op = true ∧ grensVerplaatst (akte ⟨2027, 3, 1⟩) (.natuurlijk (some (Datum.nr ⟨2027, 5, 1⟩))) op = false ∧
    grensVerplaatst none (.natuurlijk (some (op + 1))) op = false := by decide +kernel

/-! ## Na de vastlegging (art. 5:33) -/

/-- Wie het water voor enig doel gebruikt dat zich terugtrekt (art. 5:33 lid 2 en 3). -/
@[artikel "5:33" 2, artikel "5:33" 3]
inductive Watergebruiker where
  /-- Lid 2: "de eigenaar van het aanliggende erf". -/
  | eigenaarAanliggendErf
  /-- Lid 3: iemand die "daartoe een erfdienstbaarheid op het aan het water liggende erf heeft". -/
  | metErfdienstbaarheidDaartoe
  /-- Een ander, zoals een huurder van het oevererf. -/
  | anders
  deriving DecidableEq, Repr

/-- Wat er na de vastlegging met het water gebeurt (art. 5:33 lid 1–3). -/
@[artikel "5:33" 1, artikel "5:33" 2, artikel "5:33" 3]
inductive LatereVerschuiving where
  /-- Lid 1: een openbaar water overspoelt het erf; `functiesOmgevingswet`: dit gebruik past bij de functies die aan het water zijn toegekend. -/
  | landinwaarts (openbaarWater functiesOmgevingswet : Bool)
  /-- Lid 2 en 3: het water trekt zich terug. `mochtWaterGebruiken`: deze persoon mag het water voor enig doel gebruiken. -/
  | vanHetErfAf (wie : Watergebruiker) (mochtWaterGebruiken : Bool)
  deriving DecidableEq, Repr

@[artikel "5:33" 1, artikel "5:33" 2, artikel "5:33" 3]
inductive Verschuivingsgevolg where
  | geen
  /-- De eigenaar van het overspoelde erf moet het gebruik van het water dulden. -/
  | gebruikDulden
  /-- Hij kan een erfdienstbaarheid op de drooggevallen grond vorderen. -/
  | erfdienstbaarheidVorderen
  deriving DecidableEq, Repr

/-- Art. 5:33 lid 4: vanaf wanneer lid 1–3 gelden: bij een vonnis al vanaf de inschrijving van de vordering. -/
@[artikel "5:33" 4]
def Grensvastlegging.gevolgenVanaf : Grensvastlegging → Option Dag
  | .vonnis v allen t g op => (Grensvastlegging.vonnis v allen t g op).vanaf.bind fun _ => v
  | g => g.vanaf

/-- Art. 5:33: wat de verschuiving na de vastlegging meebrengt. De grens zelf blijft liggen. -/
@[artikel "5:33" 1, artikel "5:33" 2, artikel "5:33" 3, artikel "5:33" 4]
def LatereVerschuiving.gevolg (l : LatereVerschuiving) (g : Grensvastlegging) (op : Dag) : Verschuivingsgevolg :=
  if !g.gevolgenVanaf.any (· ≤ op) then .geen else match l with
    | .landinwaarts openbaar functies => if openbaar && functies then .gebruikDulden else .geen
    | .vanHetErfAf wie mocht => if mocht && wie != .anders then .erfdienstbaarheidVorderen else .geen

vereist Omgevingswet art "4.2" lid 1 voor LatereVerschuiving.gevolg omdat "art. 5:33 lid 1: de functies die aan het water zijn toegekend"

/-- **Wie tijdens het geding zijn aanlegsteiger droog ziet vallen, houdt toch toegang tot het water**: het gevolg gaat in bij de inschrijving van de vordering, de grens zelf pas bij die van het vonnis. -/
theorem art5_33_tijdensGeding (v op i : Dag) (h1 : v ≤ op) (h2 : op < i) : let g := Grensvastlegging.vonnis (some v) true true true i
    (LatereVerschuiving.vanHetErfAf .eigenaarAanliggendErf true).gevolg g op = .erfdienstbaarheidVorderen ∧ g.vanaf = some i ∧ grensVerplaatst (some g) .natuurlijk op = true := by
  simp [LatereVerschuiving.gevolg, Grensvastlegging.gevolgenVanaf, Grensvastlegging.vanaf, art3_27_inschrijfbaar, grensVerplaatst, Oeververschuiving.verplaatstOp, h1, Nat.not_le.2 h2]

/-- **Komt het erf na de vastlegging onder een openbaar water te staan, dan moet de eigenaar het varen dulden, maar alleen voor zover dat past bij de functies van dat water.** Bij een particuliere plas hoeft hij niets te dulden, en zolang de grens niet vastligt geldt het artikel niet. Akte van 2 maart 2026, ingeschreven op 11 maart. Werd zij pas op 17 maart ingeschreven, dan is dat te laat (art. 5:31 lid 1), ligt er niets vast en hoeft hij ook dan niets te dulden. -/
theorem art5_33_overspoeld (b : Bool) : let g := Grensvastlegging.akte (Datum.nr ⟨2026, 3, 2⟩) (Datum.nr ⟨2026, 3, 11⟩); let na := Datum.nr ⟨2026, 4, 1⟩
    (LatereVerschuiving.landinwaarts true true).gevolg g na = .gebruikDulden ∧ (LatereVerschuiving.landinwaarts true false).gevolg g na = .geen ∧ (LatereVerschuiving.landinwaarts false b).gevolg g na = .geen ∧
    (LatereVerschuiving.landinwaarts true true).gevolg g (Datum.nr ⟨2026, 3, 10⟩) = .geen ∧ (LatereVerschuiving.landinwaarts true true).gevolg (.akte (Datum.nr ⟨2026, 3, 2⟩) (Datum.nr ⟨2026, 3, 17⟩)) na = .geen := by cases b <;> decide +kernel

/-- **De huurder van het oevererf kan geen erfdienstbaarheid vorderen als het water zich terugtrekt, de eigenaar wel**, en ook wie al een erfdienstbaarheid had om bij het water te komen (art. 5:33 lid 2 en 3). Wie het water niet mocht gebruiken, krijgt niets. -/
theorem art5_33_huurder (w : Watergebruiker) (m : Bool) : let g := Grensvastlegging.akte (Datum.nr ⟨2026, 3, 2⟩) (Datum.nr ⟨2026, 3, 11⟩); let na := Datum.nr ⟨2026, 4, 1⟩
    (LatereVerschuiving.vanHetErfAf .anders m).gevolg g na = .geen ∧ (LatereVerschuiving.vanHetErfAf .eigenaarAanliggendErf true).gevolg g na = .erfdienstbaarheidVorderen ∧
    (LatereVerschuiving.vanHetErfAf .metErfdienstbaarheidDaartoe true).gevolg g na = .erfdienstbaarheidVorderen ∧ (LatereVerschuiving.vanHetErfAf w false).gevolg g na = .geen := by cases w <;> cases m <;> decide +kernel

/-! ## Duinen (art. 5:35) -/

/-- Een verandering van het duin (art. 5:35). -/
@[artikel "5:35" 1, artikel "5:35" 2, artikel "5:35" 4]
inductive Duinverandering where
  /-- Lid 1: nieuw duin op het strand; `eenGeheel`: het is niet meer van het oude duin te onderscheiden. -/
  | nieuwDuin (eenGeheel : Bool)
  /-- Lid 2: duin dat strand is geworden. -/
  | duinWerdStrand
  /-- Lid 4: elke andere uitbreiding of afneming, zoals landinwaarts verstuiven. -/
  | anders
  deriving DecidableEq, Repr

/-- De twee eigenaars tussen wie duingrond kan overgaan (art. 5:35 lid 1 en 2). -/
@[artikel "5:35" 1, artikel "5:35" 2]
inductive Kusteigenaar where
  | vanHetDuin | vanHetStrand
  deriving DecidableEq, Repr

/-- Art. 5:35: naar wie gaat de grond over? `none`: de eigendom wijzigt niet. Nieuw duin gaat naar de eigenaar van het aangrenzende duin (lid 1); wat strand werd, verliest hij (lid 2), aan de eigenaar van het strand waarvan het deel is geworden. Na vaststelling van de grens niet meer (lid 3, met art. 5:30–5:32). -/
@[artikel "5:35" 1, artikel "5:35" 2, artikel "5:35" 3, artikel "5:35" 4]
def Duinverandering.nieuweEigenaar (d : Duinverandering) (v : Option Grensvastlegging) (op : Dag) : Option Kusteigenaar := if (v.bind (·.vanaf)).any (· ≤ op) then none else match d with
  | .nieuwDuin geheel => if geheel then some .vanHetDuin else none
  | .duinWerdStrand => some .vanHetStrand
  | .anders => none

/-- **Zand dat aan zee aangroeit is van de duineigenaar, duin dat wegslaat raakt hij kwijt aan het strand, en zand dat landinwaarts stuift maakt de buurman niets armer.** Een los duintje op het strand blijft van de eigenaar van het strand. Ligt de grens vast, dan verandert er niets meer. -/
theorem art5_35_stuifzand (op : Dag) (d : Duinverandering) : (Duinverandering.nieuwDuin true).nieuweEigenaar none op = some .vanHetDuin ∧ (Duinverandering.nieuwDuin false).nieuweEigenaar none op = none ∧
    Duinverandering.duinWerdStrand.nieuweEigenaar none op = some .vanHetStrand ∧ Duinverandering.anders.nieuweEigenaar none op = none ∧
    d.nieuweEigenaar (some (.vonnis (some op) true true true op)) op = none := by
  simp [Duinverandering.nieuweEigenaar, Grensvastlegging.vanaf, art3_27_inschrijfbaar]

/-! ## Een afscheiding als grens (art. 5:36) -/

/-- Wat twee erven scheidt (art. 5:36, 5:59 en 5:62). -/
@[artikel "5:36"]
inductive Afscheiding where
  /-- `steuntEenzijdig`: de muur steunt maar aan één kant een gebouw of werk. -/
  | muur (steuntEenzijdig : Bool)
  | hek
  | heg
  | greppel
  /-- Stromend water, sloot, gracht en dergelijke. -/
  | watergang (bevaarbaar : Bool)
  deriving DecidableEq, Repr

/-- Art. 5:36: wordt het midden van de afscheiding vermoed de grens te zijn? Leeskeuze: "niet bevaarbaar" geldt voor elke watergang, want sloot en gracht staan in de zin naast een niet bevaarbaar water, met "dergelijke watergang" erachter. Andere lezing, naar de letter: de eis hoort alleen bij "stromend water", zodat ook het midden van een bevaarbare gracht als grens wordt vermoed. -/
@[artikel "5:36"]
def Afscheiding.middenIsGrens : Afscheiding → Bool
  | .muur eenzijdig => !eenzijdig
  | .hek | .heg | .greppel => true
  | .watergang bevaarbaar => !bevaarbaar

/-- **Steunt alleen de schuur van de buren op de muur, dan wordt niet vermoed dat de grens er middendoor loopt.** Van wie de muur wel is, zegt het artikel niet. Een sloot of heg deelt de grond door het midden. -/
theorem art5_36_schuur : (Afscheiding.muur true).middenIsGrens = false ∧ (Afscheiding.muur false).middenIsGrens = true ∧ Afscheiding.heg.middenIsGrens = true ∧
    (Afscheiding.watergang true).middenIsGrens = false := by decide

end Wetgeving.BurgerlijkWetboek
