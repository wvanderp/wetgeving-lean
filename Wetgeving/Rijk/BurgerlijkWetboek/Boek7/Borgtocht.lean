import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Rechtshandelingen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verjaring
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Vernietiging
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.OnverschuldigdeBetaling
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.OvergangVorderingen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Schuldeisersverzuim
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Tekortkoming
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Verbintenissen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.WettelijkeRente

/-!
# Burgerlijk Wetboek Boek 7, titel 14: borgtocht (art. 7:850–7:870)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Afdelingen 1 (art. 7:850–7:856), 2 (art. 7:857–7:864) en 3 (art. 7:865–7:870) staan hier.

Koppelingen. De hoofdelijkheid van de borg met de hoofdschuldenaar is art. 6:6 (`art6_6_verdeling`); art. 7:850 lid 3 maakt die bepalingen van toepassing, dus ook art. 6:7 lid 2 (`art6_7_restMedeschuld`) en art. 6:9 lid 1 en 2 (`art6_9_medeschuldenaar`). Het verzuim (art. 6:81–6:83, `Tekortkoming`, `Ingebrekestelling`), de rente (art. 6:119, `art6_119_rente`), de vordering tot schadevergoeding (art. 6:74, `Tekortkoming.heeftSchadevorderingBij`) en de opschorting (art. 6:52 en 6:262–6:263, `Opschortingsgrond`) komen uit de bestaande regels. Ook de verjaring (art. 3:52 en 3:319 e.v.) en de vernietiging (art. 3:49 e.v.) komen daar vandaan. Het verhaal van de borg (art. 6:10 en 6:12) gebruiken art. 7:866 en 7:869; die staan in afdeling 3.

Bedragen in centen; een percentage is naar beneden afgerond. Open normen ("redelijk", "tijdig", "voldoende bepaalbaar", de kosten) zijn invoer. Een lid zonder regel heeft een docstring met de reden. Tijden zijn hele dagen, zoals in `Tekortkoming`.

Leeskeuzes, op één plek:
- Art. 7:850 lid 3: de verdeling tussen borg en hoofdschuldenaar is hoofdelijk (art. 6:6), tenzij een afwijking uit de titel of een andere rechtshandeling anders bepaalt (`afwijkendeVerdeling`). De tekst zegt "voor zover daarvan in deze titel niet wordt afgeweken"; of een afwijking buiten de titel voorgaat, volgt uit art. 6:6 lid 2 en 3.
- Art. 7:851 lid 1: de borgverplichting bestaat op een dag alleen als de hoofdverbintenis er op die dag is en de borgtocht niet teniet is (art. 7:853). De hoofdverbintenis is invoer.
- Art. 7:852 lid 2: de borg schort op gedurende de termijn, de dag van stellen en de laatste dag inbegrepen. De hoofdschuldenaar is bevoegd zolang de vernietigingsgrond niet is verjaard, stuiting en verlenging meegerekend (art. 3:52 en 3:316 e.v., `Vernietigingspoging.laatsteDag`). Is de bevoegdheid vervallen door opheffing van het nadeel (art. 3:54), bevestiging of een verlopen keuzetermijn (art. 3:55, `Vernietigingspoging.vervallen`), dan schort de borg ook niet meer op. Leeskeuze: "bevoegd om ... een beroep op een vernietigingsgrond te doen" is het zwaard, de vordering of de verklaring, en dat verjaart. Art. 3:51 lid 3 laat het verweer "te allen tijde" toe, en dat blijft na verjaring (`art3_51_schild`). De termijn van lid 2 geldt "ter uitoefening van die bevoegdheid", en een verweer krijgt geen termijn. Andere lezing: ook na verjaring schort de borg op binnen de termijn, zolang de hoofdschuldenaar zich ter afwering kan beroepen. Zie `art7_852_lid2_verweerBlijft`.
- Art. 7:853: "voltooiing van de verjaring" is de dag ná de laatste dag van de termijn. De laatste dag komt van `Vordering.laatsteDag` of `verjaringMet` (met stuiting), in Boek 3.
- Art. 7:854: de vordering tot schadevergoeding is die van art. 6:74, ook wegens vertraging of een gebrek (`Tekortkoming.heeftSchadevorderingBij`). De vorm in geld (art. 6:103) blijft buiten beschouwing.
- Art. 7:855 lid 1: "tekort geschoten" is: de prestatie is op de dag van opeisbaarheid niet verricht. Toerekening en verzuim doen er niet aan af. Overmacht maakt de hoofdschuldenaar dus ook tekort. De tekst zegt dat niet uitdrukkelijk. Leeskeuze: die tekortkoming is die van art. 6:74 lid 1, dat haar van de toerekening scheidt. Schuldeisersverzuim van de hoofdschuldenaar (art. 6:58) doet er ook niet aan af: hij is dan tekort, maar niet in verzuim (art. 6:61). Andere lezing: art. 6:80 lid 1 laat de gevolgen van niet-nakoming al vóór de opeisbaarheid intreden (een mededeling dat hij zal tekortschieten, of vrees na een schriftelijke aanmaning). Dan is de hoofdschuldenaar tekort vanaf die dag (`Tekortkoming.vervroegd`), en is de borg eerder vorderbaar. De regel volgt de eerste lezing.
- Art. 7:855 lid 2: "overeenkomstig artikel 82" betekent een ingebrekestelling die verzuim geeft (`verzuimVanaf`). "Tegelijkertijd" is: de borg heeft de mededeling (`borgMedeOp`) uiterlijk op de dag waarop de ingebrekestelling werkt (`bezorgdOp`). Dat de mededeling over deze ingebrekestelling gaat, is verondersteld; een algemene waarschuwing lang ervoor is het niet. Andere lezing: de dag van verzending telt.
- Art. 7:856 lid 1: de borg betaalt rente over de dagen dat hij zelf in verzuim is, en daarnaast over de dagen dat de hoofdschuldenaar krachtens art. 6:83 onder b in verzuim is. Beide tijdvakken (`Tekortkoming.verzuimtijdvakken`) beginnen en eindigen volgens art. 6:81 en 6:61: het verzuim stopt bij nakoming, bij schuldeisersverzuim en bij blijvende onmogelijkheid. Leeskeuze: schuldeisersverzuim tegenover de hoofdschuldenaar raakt het eigen verzuim van de borg niet. Andere lezing: dan stopt ook dat.
- Art. 7:856 lid 2: de mededeling moet er zijn uiterlijk op de dag dat de kosten worden gemaakt, en zo vroeg dat de borg ze kon voorkomen (`genoegTijd`, open norm).

Niet uitgewerkt in afdeling 1: het bedrag van de kosten (`kosten` is invoer), de hoofdsom van de rente (invoer), en de stuiting van de verjaring van de hoofdvordering (invoer, als resultaat van `verjaringMet`).

Afdeling 2 (art. 7:857–7:864), leeskeuzes:
- Art. 7:858 tot en met 7:862 gelden alleen voor een borgtocht als in art. 7:857. Elke regel vraagt daarom als eerste `scope`, de uitkomst van `art7_857_van_toepassing`; alleen lid 2 van 7:861 niet, want dat speelt pas na een opzegging volgens lid 1. Voor een bank of een bv beperkt de afdeling niets.
- Art. 7:857: de uitzondering vraagt vier feiten tegelijk: een nv of bv, de borg als bestuurder, de meerderheid der aandelen alleen of met medebestuurders, en de normale uitoefening van het bedrijf van die vennootschap. Dan geldt de afdeling niet. Een stichting, of een bv zonder meerderheid, valt wel binnen de afdeling.
- Art. 7:858 lid 2: "ongeacht dit maximum" is gelezen als "ook als er een maximum is": rente en kosten komen bovenop het gekapte bedrag. Zonder geldige borgtocht (lid 1) vordert niemand er rente of kosten over. Andere lezing: ook bij nietigheid blijven rente en kosten verschuldigd. De rente loopt over de hoofdsom na het maximum, want dat is wat de borg werkelijk schuldig is.
- Art. 7:858 lid 2 bij een vast bedrag: is daar toch een maximum afgesproken, dan komen rente en kosten er ook bovenop. Andere lezing: "dit maximum" is alleen dat van lid 1, en bij een vrijwillig maximum beslist de afspraak.
- Art. 7:861 lid 1, onder b: "na vijf jaren" is vanaf de dag `jarenLater aangegaan 5`, en die dag zelf telt mee. Andere lezing: pas de dag erna. Boek 3 rekent een termijn van vijf jaar zo dat de vijfde verjaardag de laatste dag is (`Verjaringstermijn.laatsteDag` in `Boek3/Verjaring.lean`), en dat steunt die andere lezing. De Algemene termijnenwet geldt niet voor termijnen van jaren (art. 4 onder a van die wet) en beslist dit niet. Het recht van opzegging is dat van de borg ("kan").
- Art. 7:861 lid 2: "reeds ontstaan" is vóór de dag van opzegging. Een verbintenis die op die dag ontstaat, telt niet mee.
- Art. 7:861 lid 4: "nadat" is op een dag vóór die van de rechtshandeling. Op dezelfde dag telt het niet.
- Art. 7:862, onder b: de borg wordt gesubrogeerd als hij de schuld voldoet (art. 7:850 lid 3 met 6:12; art. 7:866 lid 2 noemt artikel 12). De plichten van art. 6:154 gelden dus ook jegens de borg, al vóór de voldoening ("mogelijke subrogatie"), behalve als de hele schuld hem zelf aangaat: dan gaat er niets op hem over.
- Art. 7:863: "met een andere inhoud" is een eis; een overeenkomst met dezelfde inhoud valt er niet onder.
- Art. 7:864 lid 1, eerste zin: wat de afdeling de opdrachtgever als borg zou hebben belet, is invoer (`geblokkeerd`). Een voorbeeld rekent het uit met art. 7:858 lid 1. Dat is het effect van de hele afdeling; wat de opdrachtnemer verder terugkrijgt, volgt uit andere regels en is hier niet gemodelleerd.
- Art. 7:864 lid 1, tweede zin: de opzegging van art. 7:861 geldt onder dezelfde voorwaarden als de eerste zin (`geldt`). Gekozen is de naaste lezing: de tweede zin volgt op die voorwaarden in hetzelfde lid. Andere lezing: de tweede zin staat op zichzelf en geldt ook als de opdrachtgever geen persoon onder art. 7:857 is, of geen opdracht voor rekening. Lid 2 laat afwijken "van het eerste lid", en dat lid bevat ook de tweede zin; bij een geldige afwijking geeft de tweede zin dus geen opzegrecht meer en beslist de afspraak.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Afdeling 1: algemene regels (art. 7:850–7:856) -/

/-! ### De borgtocht (art. 7:850) -/

/-- Art. 7:850 lid 1: de verbintenis van de hoofdschuldenaar die de borg dekt, een verbintenis die hij "heeft of zal krijgen". -/
@[artikel "7:850" 1]
inductive Hoofdverbintenis where
  | heeft
  | zalKrijgen
  deriving DecidableEq, Repr

/-- Art. 7:850 lid 1: borgtocht is de overeenkomst waarbij de borg zich tegenover de schuldeiser verbindt tot nakoming van een verbintenis die de hoofdschuldenaar "heeft of zal krijgen". -/
@[artikel "7:850" 1]
structure Borgtocht where
  hoofd : Hoofdverbintenis
  /-- Art. 7:851 lid 2: "voldoende bepaalbaar" (open norm: invoer). Telt alleen mee bij een verbintenis die nog moet ontstaan. -/
  bepaalbaar : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:850 lid 2: voor de geldigheid van een borgtocht is niet vereist dat de hoofdschuldenaar haar kent. Zijn kennis telt dus niet mee; de overige geldigheidseisen zijn invoer (`overigGeldig`). -/
@[artikel "7:850" 2]
def art7_850_lid2_geldig (_hoofdschuldenaarKent overigGeldig : Bool) : Bool := overigGeldig

/-- **De hoofdschuldenaar hoeft de borgtocht niet te kennen: zonder kennis is zij geldig als de overige eisen gelden, en ongeldig als die niet gelden.** Telt kennis mee, of negeert de regel de overige eisen, dan faalt deze stelling. -/
theorem art7_850_lid2_kennis :
    art7_850_lid2_geldig false true = true ∧ art7_850_lid2_geldig true true = true ∧
    art7_850_lid2_geldig false false = false ∧ art7_850_lid2_geldig true false = false := by
  decide

/-- Art. 7:850 lid 3: op borgtocht zijn de bepalingen omtrent hoofdelijke verbintenissen van toepassing, "voor zover daarvan in deze titel niet wordt afgeweken". Voor de verdeling tussen borg en hoofdschuldenaar betekent dat art. 6:6: hoofdelijk, tenzij een afwijking (`afwijkendeVerdeling`) anders bepaalt. -/
@[artikel "7:850" 3]
def art7_850_lid3_verdeling (afwijkendeVerdeling : Option VerdelingAansprakelijkheid) : VerdelingAansprakelijkheid :=
  art6_6_verdeling false (afwijkendeVerdeling.or (some .hoofdelijk)) none false

/-- **Zonder afwijking zijn borg en hoofdschuldenaar hoofdelijk: de schuldeiser kan het geheel van elk van beiden vorderen.** Een afwijking gaat voor. -/
theorem art7_850_lid3_hoofdelijk (schuld : Nat) :
    (art7_850_lid3_verdeling none).teVorderen schuld 2 = (schuld, 1) ∧
    art7_850_lid3_verdeling (some .gelijk) = .gelijk ∧
    art7_850_lid3_verdeling (some (.ongelijk 300)) = .ongelijk 300 := by
  simp [art7_850_lid3_verdeling, art6_6_verdeling, VerdelingAansprakelijkheid.teVorderen]

/-- Art. 7:850 lid 3 met art. 6:7 lid 2: nakoming door de hoofdschuldenaar bevrijdt ook de borg, voor het voldane. Wat overblijft, is de rest van de schuld; is er een maximum (art. 7:858), dan is de borg daarvan niet meer dan dat maximum verschuldigd. -/
@[artikel "7:850" 3, artikel "6:7" 2]
theorem art7_850_lid3_bevrijding (schuld nakoming : Nat) :
    art6_7_restMedeschuld schuld nakoming 0 none false false = schuld - nakoming ∧
    art6_7_restMedeschuld schuld schuld 0 none false false = 0 := by
  simp [art6_7_restMedeschuld]

/-- Art. 7:850 lid 3 met art. 6:9 lid 1 en 2: een afstand om niet die de hoofdschuldenaar aanvaardt, werkt voor de borg als zij hem betreft. Uitstel aan de hoofdschuldenaar werkt voor de borg alleen als de schuldeiser dat bedoelde. -/
@[artikel "7:850" 3, artikel "6:9" 1, artikel "6:9" 2]
theorem art7_850_lid3_medeschuldenaar :
    (art6_9_medeschuldenaar true true false false).1 = true ∧
    (art6_9_medeschuldenaar true false false false).1 = false ∧
    (art6_9_medeschuldenaar false false true true).2 = true ∧
    (art6_9_medeschuldenaar false false true false).2 = false := by
  decide

/-! ### Afhankelijkheid en toekomstige verbintenissen (art. 7:851) -/

/-- Art. 7:851 lid 1: "De borgtocht is afhankelijk van de verbintenis van de hoofdschuldenaar, waarvoor zij is aangegaan." Op een dag is er een borgverplichting alleen als die verbintenis er is (`hoofdBestaatOp`) en de borgtocht niet teniet is (`tenietOp`, art. 7:853). -/
@[artikel "7:851" 1]
def art7_851_lid1_borgVerplicht (hoofdBestaatOp tenietOp : Bool) : Bool := hoofdBestaatOp && !tenietOp

/-- Art. 7:851 lid 2: borgtocht kan "slechts voor toekomstige verbintenissen van de hoofdschuldenaar worden aangegaan, voor zover zij voldoende bepaalbaar zijn". Voor een verbintenis die al bestaat geldt die eis niet. -/
@[artikel "7:851" 2]
def Borgtocht.bepaalbaarOk (b : Borgtocht) : Bool :=
  match b.hoofd with
  | .heeft => true
  | .zalKrijgen => b.bepaalbaar

/-- **Een borgtocht voor een verbintenis die nog moet ontstaan, vraagt bepaalbaarheid; voor een bestaande verbintenis niet.** -/
theorem art7_851_lid2_bepaalbaar :
    ({ hoofd := .heeft, bepaalbaar := false } : Borgtocht).bepaalbaarOk = true ∧
    ({ hoofd := .zalKrijgen, bepaalbaar := false } : Borgtocht).bepaalbaarOk = false ∧
    ({ hoofd := .zalKrijgen } : Borgtocht).bepaalbaarOk = true := by decide

/-! ### Verweermiddelen en opschorting (art. 7:852) -/

/-- Waarop een verweermiddel van de hoofdschuldenaar betrekking heeft (art. 7:852 lid 1). `ander`: alles behalve het bestaan, de inhoud of het tijdstip van nakoming. -/
inductive Verweerbetreft where
  | bestaan
  | inhoud
  | tijdstip
  | ander
  deriving DecidableEq, Repr

/-- Art. 7:852 lid 1: verweermiddelen die de hoofdschuldenaar jegens de schuldeiser heeft, kunnen ook door de borg worden ingeroepen, "indien zij het bestaan, de inhoud of het tijdstip van nakoming van de verbintenis van de hoofdschuldenaar betreffen". -/
@[artikel "7:852" 1]
def art7_852_lid1_inroepbaar (hoofdHeeftVerweer : Bool) (betreft : Verweerbetreft) : Bool :=
  hoofdHeeftVerweer && betreft != .ander

/-- **Een verweer over het bestaan, de inhoud of het tijdstip van nakoming kan de borg inroepen; een ander verweer van de hoofdschuldenaar niet.** -/
theorem art7_852_lid1_verweer :
    art7_852_lid1_inroepbaar true .bestaan = true ∧ art7_852_lid1_inroepbaar true .inhoud = true ∧
    art7_852_lid1_inroepbaar true .tijdstip = true ∧ art7_852_lid1_inroepbaar true .ander = false ∧
    art7_852_lid1_inroepbaar false .bestaan = false := by decide

/-- Art. 7:852 lid 2: is de hoofdschuldenaar bevoegd een vernietigingsgrond in te roepen, en is hem door de borg of de schuldeiser een redelijke termijn gesteld, dan is de borg "gedurende die termijn" bevoegd op te schorten. `vernietiging`: de vernietiging die de hoofdschuldenaar kan proberen (`Vernietigingspoging`), of `none` als hij geen grond heeft. Bevoegd op dag `op` is hij als de grond in zijn belang bestaat, niet is verjaard (`Vernietigingspoging.laatsteDag`, met stuiting en verlenging) en niet is vervallen (art. 3:54 en 3:55). Heeft hij al vernietigd, dan is de bevoegdheid gebruikt en heeft de borg een verweer uit lid 1; de weg en de dag in `vernietiging` tellen niet. `termijnGesteld` en `redelijk` zijn invoer; de termijn loopt van `van` tot en met `tot`. -/
@[artikel "7:852" 2]
def art7_852_lid2_schorten (vernietiging : Option Vernietigingspoging) (termijnGesteld redelijk : Bool) (van tot op : Dag) : Bool :=
  vernietiging.any (fun v => v.doorBeschermde && !{ v with op := op }.vervallen && !isVerjaard v.laatsteDag op && !v.eerderVernietigdOp.any (· ≤ op)) && termijnGesteld && redelijk && decide (van ≤ op) && decide (op ≤ tot)

/-- **De borg schort alleen op binnen de termijn. Zonder een redelijke termijn, of zonder grond, schort hij niet op.** Ook niet als de hoofdschuldenaar het bedrog ontdekte en de overeenkomst bevestigde, of als de grond alleen een ander beschermt. Vernietigt hij binnen de termijn, dan eindigt het opschorten die dag. -/
theorem art7_852_lid2_termijn : let v : Vernietigingspoging := { weg := .verklaring { partijen := true }, grond := .bedrogDwalingOfBenadeling none, op := 0 }
    art7_852_lid2_schorten (some v) true true 10 20 10 = true ∧
    art7_852_lid2_schorten (some v) true true 10 20 20 = true ∧
    art7_852_lid2_schorten (some v) true true 10 20 21 = false ∧
    art7_852_lid2_schorten (some v) true true 10 20 9 = false ∧
    art7_852_lid2_schorten (some v) true false 10 20 15 = false ∧
    art7_852_lid2_schorten (some v) false true 10 20 15 = false ∧
    art7_852_lid2_schorten (some { v with grond := .bedrogDwalingOfBenadeling (some 5) }) true true 10 20 15 = true ∧
    art7_852_lid2_schorten (some { v with grond := .bedrogDwalingOfBenadeling (some 5), bevestigdOp := some 12 }) true true 10 20 15 = false ∧
    art7_852_lid2_schorten (some { v with doorBeschermde := false }) true true 10 20 15 = false ∧
    art7_852_lid2_schorten (some { v with eerderVernietigdOp := some 12 }) true true 10 20 11 = true ∧
    art7_852_lid2_schorten (some { v with eerderVernietigdOp := some 12 }) true true 10 20 12 = false ∧
    art7_852_lid2_schorten none true true 10 20 15 = false := by decide +kernel

/-- **Heeft de hoofdschuldenaar op tijd gestuit, dan kan de borg ook in het vierde jaar nog opschorten.** Bedrog ontdekt op 1 februari 2020, gestuit op 1 juni 2022 met een andere daad van rechtsvervolging dan een eis (art. 3:316 lid 1): in maart 2024 loopt de grond nog. Zonder stuiting was hij op 1 februari 2023 verjaard; de borg heeft dan niets aan een termijn. -/
theorem art7_852_lid2_gestuit : let v : Vernietigingspoging := { weg := .vordering { partijen := true }, grond := .bedrogDwalingOfBenadeling (some (Datum.nr ⟨2020, 2, 1⟩)), op := 0 }
    let stuit : List Stuiting := [⟨Datum.nr ⟨2022, 6, 1⟩, (Stuitingshandeling.rechtsvervolging true false).gevolg false (Datum.nr ⟨2022, 6, 1⟩)⟩]
    let schort (v : Vernietigingspoging) : Bool := art7_852_lid2_schorten (some v) true true (Datum.nr ⟨2024, 3, 1⟩) (Datum.nr ⟨2024, 3, 31⟩) (Datum.nr ⟨2024, 3, 15⟩)
    schort { v with stuitingen := stuit } = true ∧ schort v = false := by decide +kernel

/-- **Is de vernietigingsgrond verjaard, ook met stuiting en verlenging, dan schort de borg niet meer op, ook niet binnen de termijn.** -/
theorem art7_852_lid2_verjaard (v : Vernietigingspoging) (e van tot op : Dag) (h : v.laatsteDag = some e) (hop : e < op) :
    art7_852_lid2_schorten (some v) true true van tot op = false := by
  simp [art7_852_lid2_schorten, h, isVerjaard, hop]

/-- **Na verjaring blijft alleen het verweer over (art. 3:51 lid 3): de borg schort dan niet meer op, maar de hoofdschuldenaar kan zich nog ter afwering beroepen, tenzij zijn bevoegdheid is vervallen.** Dat past bij de leeskeuze: lid 2 gaat over het zwaard, dat de termijn krijgt om uit te oefenen. -/
@[artikel "7:852" 2, artikel "3:51" 3]
theorem art7_852_lid2_verweerBlijft (v : Vernietigingspoging) (e van tot op : Dag) (h : v.laatsteDag = some e) (hop : e < op) (hb : v.doorBeschermde = true) (hv : { v with op := op }.vervallen = false) :
    art7_852_lid2_schorten (some v) true true van tot op = false ∧ { v with weg := .verweer, op := op }.slaagt = true := by
  refine ⟨art7_852_lid2_verjaard v e van tot op h hop, ?_⟩
  rw [art3_51_alleenVerval _ rfl]
  have hw : { v with weg := .verweer, op := op }.vervallen = false := hv
  rw [hw]
  simp [hb]

/-- Art. 7:852 lid 3: "Zolang de hoofdschuldenaar bevoegdelijk de nakoming van zijn verbintenis jegens de schuldeiser opschort, is ook de borg bevoegd de nakoming van zijn verbintenis op te schorten." Dat is dezelfde grond en hetzelfde beletsel als bij de hoofdschuldenaar (art. 6:52, 6:262–6:263, `Opschortingsgrond.magOpschorten`). `hoofdSchortOp`: hij schort ook werkelijk op; dat hij het zou mogen, is niet genoeg. -/
@[artikel "7:852" 3]
def art7_852_lid3_schorten (hoofdSchortOp : Bool) (hoofdGrond : Opschortingsgrond) (hoofdBeletsel : Opschortingsbeletsel) : Bool :=
  hoofdSchortOp && hoofdGrond.magOpschorten hoofdBeletsel

/-- **De borg mag pas opschorten als de hoofdschuldenaar dat bevoegdelijk doet.** Schuldeisersverzuim, of een vordering zonder samenhang, laat ook de borg niet opschorten. -/
theorem art7_852_lid3_meeOpschorten :
    art7_852_lid3_schorten true (.algemeen true true) {} = true ∧
    art7_852_lid3_schorten true (.algemeen true true) { schuldeisersverzuim := true } = false ∧ art7_852_lid3_schorten false (.algemeen true true) {} = false ∧
    art7_852_lid3_schorten true (.algemeen true false) {} = false := by decide

/-! ### De verjaring (art. 7:853) -/

/-- Art. 7:853: "Door voltooiing van de verjaring van de rechtsvordering tot nakoming van de verbintenis van de hoofdschuldenaar, gaat de borgtocht teniet." `hoofdLaatsteDag`: de laatste dag van die verjaring, zonder stuiting (`Vordering.laatsteDag`) of met (`verjaringMet`). Voltooid is de verjaring op de dag ná die laatste dag (`isVerjaard`). -/
@[artikel "7:853"]
def art7_853_teniet (hoofdLaatsteDag : Option Dag) (op : Dag) : Bool := isVerjaard hoofdLaatsteDag op

/-- **De borgtocht gaat teniet de dag ná de laatste dag van de verjaring, niet op die dag zelf. Loopt er geen termijn, dan gaat zij niet teniet.** -/
theorem art7_853_laatsteDag (e : Dag) :
    art7_853_teniet (some e) e = false ∧ art7_853_teniet (some e) (e + 1) = true ∧
    art7_853_teniet none (e + 1000) = false := by
  simp [art7_853_teniet, isVerjaard]

/-- **Zonder verbintenis van de hoofdschuldenaar geen borgverplichting, en na de verjaring ook niet (art. 7:851 lid 1 en 7:853).** -/
theorem art7_851_lid1_afhankelijk (e : Dag) :
    art7_851_lid1_borgVerplicht false false = false ∧ art7_851_lid1_borgVerplicht true false = true ∧
    art7_851_lid1_borgVerplicht true (art7_853_teniet (some e) (e + 1)) = false ∧
    art7_851_lid1_borgVerplicht true (art7_853_teniet (some e) e) = true := by
  simp [art7_851_lid1_borgVerplicht, art7_853_teniet, isVerjaard]

/-! ### Schadevergoeding in plaats van de prestatie (art. 7:854) -/

/-- Art. 7:854: "Strekt de verbintenis van de hoofdschuldenaar tot iets anders dan tot betaling van een geldsom, dan geldt de borgtocht voor de vordering tot schadevergoeding in geld, verschuldigd op grond van niet-nakoming van die verbintenis, tenzij uitdrukkelijk anders is bedongen." De vordering is die van art. 6:74 (`Tekortkoming.heeftSchadevorderingBij`), ook als één dag te laat is nagekomen. `gebrek`: de prestatie was gebrekkig; ook die schade is er "op grond van niet-nakoming", als er op tijd is geklaagd (art. 6:89); de vorm in geld (art. 6:103) blijft buiten beschouwing. Bij een geldsom zegt dit artikel niets. Ook als het verzuim voorbij is, bijvoorbeeld omdat de hoofdschuldenaar alsnog nakwam, blijft de schade over de dagen van zijn verzuim verschuldigd (art. 6:85, `Tekortkoming.vertragingsdagen`) en blijft de borg daarvoor instaan. -/
@[artikel "7:854"]
def art7_854_dekt (t : Tekortkoming) (d : Dag) (geldsom uitdrukkelijkAnders : Bool) (gebrek : Option Prestatiegebrek := none) : Bool :=
  !geldsom && !uitdrukkelijkAnders && t.heeftSchadevorderingBij gebrek d

/-- **Bij een niet-geldsom verbintenis dekt de borgtocht de schade wegens niet-nakoming, tenzij uitdrukkelijk anders is bedongen. Een geldsom valt hier niet onder, en schade zonder toerekening (overmacht) ook niet. Levert de hoofdschuldenaar te laat, dan dekt zij nog de schade van de vertraging.** -/
theorem art7_854_schade :
    art7_854_dekt { opeisbaar := 10, oorzaak := { schuld := true }, gronden := [.termijn 9] } 12 false false = true ∧
    art7_854_dekt { opeisbaar := 10, oorzaak := { schuld := true }, gronden := [.termijn 9] } 12 true false = false ∧
    art7_854_dekt { opeisbaar := 10, oorzaak := { schuld := true }, gronden := [.termijn 9] } 12 false true = false ∧
    art7_854_dekt { opeisbaar := 10, oorzaak := { schuld := true }, gronden := [.termijn 9], nagekomen := some 20 } 25 false false = true ∧
    art7_854_dekt { opeisbaar := 10, oorzaak := { schuld := true }, gronden := [.termijn 9], nagekomen := some 11 } 25 false false = true ∧
    art7_854_dekt { opeisbaar := 10, oorzaak := { schuld := true }, gronden := [.termijn 9], nagekomen := some 10 } 25 false false = false ∧
    art7_854_dekt { opeisbaar := 10, oorzaak := { schuld := true }, gronden := [.termijn 9], schuldeiser := some ⟨.verhindering true true, 15, none⟩ } 16 false false = true ∧
    art7_854_dekt { opeisbaar := 10, oorzaak := { schuld := true }, vervroeging := some (.mededeling 5), nagekomen := some 8 } 25 false false = false ∧
    art7_854_dekt { opeisbaar := 10, oorzaak := { schuld := true }, gronden := [.termijn 9] } 9 false false = false ∧ art7_854_dekt { opeisbaar := 10, oorzaak := { schuld := true }, gronden := [.termijn 9] } 10 false false = true ∧
    art7_854_dekt { opeisbaar := 10, gronden := [.termijn 9] } 12 false false = false := by decide

/-- **De borg staat ook in voor de waterschade door de lekkende leiding**, zonder dat de loodgieter in verzuim is (art. 6:74 lid 2), maar niet als er niet op tijd is geklaagd (art. 6:89). Het werk was klaar op dag 10; klagen kon tot en met dag 25. -/
theorem art7_854_gebrek : let t : Tekortkoming := { opeisbaar := 10, oorzaak := { schuld := true } }
    let lek (protest : Option Dag) : Prestatiegebrek := { geleverd := 10, blijvendeSchade := 700, hadMoetenOntdekken := 11, bekwameDagen := 14, protest }
    art7_854_dekt t 15 false false (some (lek (some 12))) = true ∧ art7_854_dekt t 15 false false = false ∧ art7_854_dekt t 26 false false (some (lek (some 12))) = true ∧ art7_854_dekt t 26 false false (some (lek none)) = false ∧
    art7_854_dekt t 15 true false (some (lek (some 12))) = false ∧ art7_854_dekt t 15 false true (some (lek (some 12))) = false := by decide

/-! ### Pas na tekortkoming, en de mededeling aan de borg (art. 7:855) -/

/-- Art. 7:855 lid 1: "De borg is niet gehouden tot nakoming voordat de hoofdschuldenaar in de nakoming van zijn verbintenis is tekort geschoten." Tekort geschoten is hij zodra de prestatie op de dag van opeisbaarheid niet is verricht (`Tekortkoming.openstaand`); vanaf die dag kan de borg worden aangesproken. Komt de hoofdschuldenaar later alsnog na, dan blijft over wat hij dan nog schuldig is, zoals vertragingsschade (art. 7:854) of rente; voor het voldane is de borg bevrijd (art. 6:7 lid 2). Toerekening (art. 6:75 e.v.) en verzuim (art. 6:81) doen er niet aan af: de tekst zegt "tekort geschoten", niet "in verzuim". Art. 6:74 lid 1 scheidt de tekortkoming al van de toerekening. -/
@[artikel "7:855" 1]
def art7_855_lid1_vorderbaar (t : Tekortkoming) (d : Dag) : Bool :=
  decide (t.opeisbaar ≤ d) && t.openstaand t.opeisbaar

/-- **De borg is niet aan te spreken vóór de tekortkoming van de hoofdschuldenaar, en nooit als die op tijd nakwam.** Te laat nakomen maakt de tekortkoming niet ongedaan; de borg staat dan nog in voor wat overblijft. -/
theorem art7_855_lid1_tekort :
    art7_855_lid1_vorderbaar { opeisbaar := 10 } 9 = false ∧
    art7_855_lid1_vorderbaar { opeisbaar := 10 } 10 = true ∧
    art7_855_lid1_vorderbaar { opeisbaar := 10, nagekomen := some 10 } 15 = false ∧ art7_855_lid1_vorderbaar { opeisbaar := 10, nagekomen := some 12 } 15 = true := by decide

/-- De dag waarop de ingebrekestelling werkt (art. 3:37 lid 3, `Bezorging.werktOp`). -/
def Ingebrekestelling.bezorgdOp : Ingebrekestelling → Option Dag
  | .aanmaning _ b _ _ | .aansprakelijkstelling _ b _ _ => b.werktOp

/-- Art. 7:855 lid 2: de schuldeiser die de hoofdschuldenaar "overeenkomstig artikel 82 van Boek 6 in gebreke stelt, is verplicht hiervan tegelijkertijd de borg mededeling te doen". `i` is die ingebrekestelling; één die verzuim geeft (`verzuimVanaf`) is overeenkomstig art. 6:82. "Tegelijkertijd" is op dagniveau uiterlijk de dag waarop zij werkt (`bezorgdOp`). `borgMedeOp`: de dag waarop de borg de mededeling kreeg. Is er geen ingebrekestelling volgens art. 6:82, dan is er geen plicht. -/
@[artikel "7:855" 2]
def art7_855_lid2_voldaan (i : Ingebrekestelling) (borgMedeOp : Option Dag) : Bool :=
  match i.verzuimVanaf, i.bezorgdOp with
  | some _, some d => borgMedeOp.any (decide <| · ≤ d)
  | _, _ => true

/-- **De borg moet het weten zodra de ingebrekestelling werkt, en mag het eerder weten; een mondelinge aanmaning brengt die plicht niet mee.** -/
theorem art7_855_lid2_mededeling :
    let i := Ingebrekestelling.aansprakelijkstelling .schriftelijk ⟨some 10, 10, false, none⟩ true false
    art7_855_lid2_voldaan i (some 10) = true ∧ art7_855_lid2_voldaan i (some 9) = true ∧ art7_855_lid2_voldaan i (some 11) = false ∧
    art7_855_lid2_voldaan i none = false ∧
    art7_855_lid2_voldaan (.aansprakelijkstelling .mondeling ⟨some 10, 10, false, none⟩ true false) none = true := by
  decide

/-! ### Rente en kosten (art. 7:856) -/

/-- Een tijdvak bij een rij losse tijdvakken voegen: wat aansluit of overlapt, wordt er één. Van elk tijdvak telt de laatste dag niet mee. -/
def voegTijdvakToe (t : Dag × Dag) : List (Dag × Dag) → List (Dag × Dag)
  | [] => [t]
  | u :: us => if max t.1 u.1 ≤ min t.2 u.2 then voegTijdvakToe (min t.1 u.1, max t.2 u.2) us else u :: voegTijdvakToe t us

/-- Wat van een tijdvak overblijft als een ander tijdvak eruit gaat: het deel ervoor en het deel erna. -/
def zonderTijdvak (weg t : Dag × Dag) : List (Dag × Dag) :=
  [(t.1, min t.2 weg.1), (max t.1 weg.2, t.2)].filter fun r => decide (r.1 < r.2)

/-- Het tijdvak vóór dag `tot` waarin iemand door deze ene grond in verzuim is: de eerste dag, en de dag waarop het voorbij is (die telt niet mee). Het begint volgens art. 6:81 (`Tekortkoming.inVerzuim`) en eindigt door nakoming, door
schuldeisersverzuim (art. 6:61 lid 1) of als nakoming blijvend onmogelijk wordt. -/
@[artikel "7:856" 1, artikel "6:81", artikel "6:61" 1]
def Tekortkoming.verzuimDoor (t : Tekortkoming) (g : Verzuimgrond) (tot : Dag) : Option (Dag × Dag) :=
  ((t.begin_ g).filter fun d => ({ t with gronden := [g] } : Tekortkoming).inVerzuim d).bind fun b =>
    let einden := [t.nagekomen, t.schuldeiser.bind fun s => if s.grond.geldt then some s.van else none, t.onmogelijk.map (·.sinds)]
    let einde := einden.foldr (fun c r => min r ((c.filter (decide <| b < ·)).getD tot)) tot
    if b < einde then some (b, einde) else none

/-- De tijdvakken vóór dag `tot` waarin iemand in verzuim is door een van de gronden die `telt` aanwijst. Het kunnen er meer zijn: na schuldeisersverzuim kan een nieuwe grond een nieuw verzuim geven. -/
@[artikel "7:856" 1, artikel "6:81", artikel "6:61" 1]
def Tekortkoming.verzuimtijdvakken (t : Tekortkoming) (telt : Verzuimgrond → Bool) (tot : Dag) : List (Dag × Dag) :=
  ((t.gronden.filter telt).filterMap (t.verzuimDoor · tot)).foldr voegTijdvakToe []

/-- Art. 7:856 lid 1, uitzondering: telt deze verzuimgrond van de hoofdschuldenaar? Alleen die van art. 6:83 onder b: een verbintenis uit onrechtmatige daad of tot schadevergoeding die niet terstond is nagekomen. -/
@[artikel "7:856" 1, artikel "6:83"]
def isGrond83b : Verzuimgrond → Bool
  | .schadevergoeding _ => true
  | _ => false

/-- Art. 7:856 lid 1: de tijdvakken vóór `tot` waarover de borg rente verschuldigd is: "het tijdvak dat hijzelf in verzuim is", en dat waarin de hoofdschuldenaar "in verzuim is krachtens artikel 83 onder b van Boek 6". Sluiten zij aan of overlappen zij, dan is het er één. -/
@[artikel "7:856" 1]
def art7_856_lid1_tijdvakken (borg hoofd : Tekortkoming) (tot : Dag) : List (Dag × Dag) :=
  (borg.verzuimtijdvakken (fun _ => true) tot ++ hoofd.verzuimtijdvakken isGrond83b tot).foldr voegTijdvakToe []

/-- De wettelijke rente (art. 6:119) over een rij tijdvakken. -/
def renteOver (voet : Dag → Nat) (hoofdsom : Nat) (tijdvakken : List (Dag × Dag)) : Nat :=
  (tijdvakken.map fun t => art6_119_rente voet hoofdsom t.1 t.2).sum

/-- Art. 7:856 lid 1: de wettelijke rente over de hoofdsom van de borg (art. 6:119 lid 1) over de tijdvakken van `art7_856_lid1_tijdvakken`; dag `tot` telt niet mee. -/
@[artikel "7:856" 1]
def art7_856_lid1_rente (voet : Dag → Nat) (hoofdsom : Nat) (borg hoofd : Tekortkoming) (tot : Dag) : Nat :=
  renteOver voet hoofdsom (art7_856_lid1_tijdvakken borg hoofd tot)

/-- Een verbintenis die door schuld niet is nagekomen, voor de voorbeelden. -/
private def nietNagekomen (opeisbaar : Dag) (g : Verzuimgrond) : Tekortkoming := { opeisbaar := opeisbaar, oorzaak := { schuld := true }, gronden := [g] }

/-- **De borg betaalt rente over zijn eigen verzuim, en over dat van de hoofdschuldenaar alleen als die schadevergoeding schuldig is (art. 6:83 onder b).** Is de hoofdschuldenaar op een andere grond in verzuim, dan telt zijn tijdvak niet mee. -/
theorem art7_856_lid1_tijdvakken_stel :
    art7_856_lid1_tijdvakken (nietNagekomen 10 (.termijn 9)) (nietNagekomen 0 (.schadevergoeding 4)) 20 = [(4, 20)] ∧
    art7_856_lid1_tijdvakken (nietNagekomen 10 (.termijn 9)) (nietNagekomen 0 (.termijn 4)) 20 = [(10, 20)] ∧
    art7_856_lid1_tijdvakken { opeisbaar := 10 } (nietNagekomen 0 (.schadevergoeding 4)) 20 = [(4, 20)] ∧
    art7_856_lid1_tijdvakken { opeisbaar := 10 } (nietNagekomen 0 (.termijn 4)) 20 = [] ∧
    art7_856_lid1_tijdvakken (nietNagekomen 10 (.termijn 9)) (nietNagekomen 0 (.termijn 4)) 10 = [] := by
  decide

/-- **De rente stopt als het verzuim stopt**: bij betaling, als de schuldeiser zelf in verzuim raakt, of als nakoming blijvend onmogelijk wordt. Wie op tijd betaalde, is nooit in verzuim geweest. Twee losse tijdvakken blijven los, ook als na schuldeisersverzuim een nieuwe termijn een nieuw verzuim geeft. -/
@[artikel "7:856" 1, artikel "6:61" 1, artikel "6:81"]
theorem art7_856_lid1_einde : let h := nietNagekomen 0 (.schadevergoeding 4); let b := nietNagekomen 10 (.termijn 9)
    art7_856_lid1_tijdvakken { opeisbaar := 10 } { h with nagekomen := some 8 } 20 = [(4, 8)] ∧
    art7_856_lid1_tijdvakken { opeisbaar := 10 } { h with schuldeiser := some ⟨.verhindering true true, 6, none⟩ } 20 = [(4, 6)] ∧
    art7_856_lid1_tijdvakken { opeisbaar := 10 } { h with schuldeiser := some ⟨.verhindering true true, 2, none⟩ } 20 = [] ∧
    art7_856_lid1_tijdvakken { opeisbaar := 10 } { h with schuldeiser := some ⟨.verhindering true true, 2, some 3⟩ } 20 = [(4, 20)] ∧
    art7_856_lid1_tijdvakken { opeisbaar := 10 } { h with schuldeiser := some ⟨.verhindering true false, 6, none⟩ } 20 = [(4, 20)] ∧
    art7_856_lid1_tijdvakken { opeisbaar := 10 } { h with onmogelijk := some { sinds := 7 } } 20 = [(4, 7)] ∧
    art7_856_lid1_tijdvakken { b with nagekomen := some 8 } (nietNagekomen 0 (.termijn 4)) 20 = [] ∧
    art7_856_lid1_tijdvakken b { h with nagekomen := some 8 } 20 = [(4, 8), (10, 20)] ∧
    art7_856_lid1_tijdvakken { b with gronden := [.termijn 9, .termijn 15], schuldeiser := some ⟨.verhindering true true, 12, some 14⟩ } (nietNagekomen 0 (.termijn 4)) 20 = [(10, 12), (16, 20)] ∧
    art7_856_lid1_tijdvakken b { h with nagekomen := some 10 } 20 = [(4, 20)] := by
  decide

/-- **De rente van de borg is die van art. 6:119 over het tijdvak van art. 7:856, en nul zonder tijdvak.** -/
theorem art7_856_lid1_rente_bedrag (voet : Dag → Nat) (hoofdsom : Nat) :
    art7_856_lid1_rente voet hoofdsom (nietNagekomen 10 (.termijn 9)) (nietNagekomen 0 (.schadevergoeding 4)) 20 = art6_119_rente voet hoofdsom 4 20 ∧
    art7_856_lid1_rente voet hoofdsom { opeisbaar := 10 } (nietNagekomen 0 (.termijn 4)) 20 = 0 := by
  have h1 : art7_856_lid1_tijdvakken (nietNagekomen 10 (.termijn 9)) (nietNagekomen 0 (.schadevergoeding 4)) 20 = [(4, 20)] := by decide
  have h2 : art7_856_lid1_tijdvakken { opeisbaar := 10 } (nietNagekomen 0 (.termijn 4)) 20 = [] := by decide
  simp [art7_856_lid1_rente, renteOver, h1, h2]

/-- Art. 7:856 lid 2: de borg is gehouden de kosten van rechtsvervolging van de hoofdschuldenaar te vergoeden, "indien hij tijdig door mededeling van het voornemen tot rechtsvervolging in de gelegenheid is gesteld deze kosten te voorkomen". De mededeling is gedaan uiterlijk op de dag waarop de kosten zijn gemaakt (`kostenOp`), en zo vroeg dat hij ze kon voorkomen (`genoegTijd`: "tijdig", open norm). `kosten` is invoer. -/
@[artikel "7:856" 2]
def art7_856_lid2_kosten (kosten : Nat) (mededelingOp : Option Dag) (kostenOp : Dag) (genoegTijd : Bool) : Nat :=
  if mededelingOp.any (· ≤ kostenOp) && genoegTijd then kosten else 0

/-- **De borg betaalt de kosten alleen als hij zo tijdig is gewaarschuwd dat hij ze kon voorkomen. Anders, of zonder waarschuwing, betaalt hij niets.** -/
theorem art7_856_lid2_tijdig :
    art7_856_lid2_kosten 500 (some 3) 5 true = 500 ∧ art7_856_lid2_kosten 500 (some 5) 5 true = 500 ∧ art7_856_lid2_kosten 500 (some 6) 5 true = 0 ∧
    art7_856_lid2_kosten 500 (some 4) 5 false = 0 ∧ art7_856_lid2_kosten 500 none 5 true = 0 := by decide

/-! ## Afdeling 2: borgtocht buiten beroep of bedrijf (art. 7:857–7:864) -/

/-! ### Het toepassingsgebied (art. 7:857) -/

/-- Art. 7:857, de vennootschap waarvoor de borg handelt: de feiten van de uitzondering ("waarvan hij bestuurder is en alleen of met zijn medebestuurders de meerderheid der aandelen heeft", en "ten behoeve van de normale uitoefening van het bedrijf"). Alle vier moeten gelden. -/
structure Vennootschapsbelang where
  nvOfBv : Bool
  bestuurder : Bool
  meerderheid : Bool
  normaleUitoefening : Bool
  deriving DecidableEq, Repr

/-- Art. 7:857: de afdeling geldt voor een borgtocht van een natuurlijk persoon die noch handelde in de uitoefening van zijn beroep of bedrijf, noch ten behoeve van de normale uitoefening van het bedrijf van zo'n vennootschap. `vennootschap`: `none` als er geen is. -/
@[artikel "7:857"]
def art7_857_van_toepassing (natuurlijkPersoon beroepOfBedrijf : Bool) (vennootschap : Option Vennootschapsbelang) : Bool :=
  natuurlijkPersoon && !beroepOfBedrijf &&
    !(vennootschap.any fun v => v.nvOfBv && v.bestuurder && v.meerderheid && v.normaleUitoefening)

/-- **Alleen een natuurlijk persoon buiten beroep of bedrijf valt onder de afdeling. Handelt hij voor de normale uitoefening van een nv of bv waarvan hij bestuurder is met de meerderheid, dan niet. Een stichting of een bv zonder meerderheid blijft binnen de afdeling.** -/
theorem art7_857_scope :
    art7_857_van_toepassing true false none = true ∧
    art7_857_van_toepassing false false none = false ∧
    art7_857_van_toepassing true true none = false ∧
    art7_857_van_toepassing true false (some ⟨true, true, true, true⟩) = false ∧
    art7_857_van_toepassing true false (some ⟨true, true, false, true⟩) = true ∧
    art7_857_van_toepassing true false (some ⟨true, true, true, false⟩) = true ∧
    art7_857_van_toepassing true false (some ⟨true, false, true, true⟩) = true ∧
    art7_857_van_toepassing true false (some ⟨false, true, true, true⟩) = true := by
  decide

/-! ### Het maximum (art. 7:858) -/

/-- Art. 7:858 lid 1: is het bedrag van de verbintenis van de hoofdschuldenaar op het aangaan niet vast, dan is de borgtocht slechts geldig voor zover een in geld uitgedrukt maximum is overeengekomen (`maximum`, in centen). `vastBedrag` is invoer. Dat geldt alleen voor een borg van art. 7:857 (`scope`). -/
@[artikel "7:858" 1]
def art7_858_lid1_geldig (scope vastBedrag : Bool) (maximum : Option Nat) : Bool :=
  !scope || vastBedrag || maximum.isSome

/-- Art. 7:858 lid 1: het deel van de hoofdsom waarvoor de borg geldig instaat: niet meer dan een afgesproken maximum, ook als het bedrag vaststaat. Zonder maximum de hele hoofdsom, of niets als de borgtocht zonder maximum niet geldig is. -/
@[artikel "7:858" 1]
def art7_858_lid1_hoofdsom (scope vastBedrag : Bool) (maximum : Option Nat) (hoofdsom : Nat) : Nat :=
  if art7_858_lid1_geldig scope vastBedrag maximum then min (maximum.getD hoofdsom) hoofdsom else 0

/-- Art. 7:858 lid 2: rente en kosten, verschuldigd volgens art. 7:856, "kunnen ongeacht dit maximum worden gevorderd". Leeskeuze: "ongeacht dit maximum" is gelezen als "ook als er een maximum is", dus zij komen bovenop het deel van lid 1. Bij een borgtocht die niet geldig is (lid 1) geeft de regel nul; de andere lezing, dat rente en kosten ook dan verschuldigd blijven, staat in de moduledoc. `rente` en `kosten` komen uit art. 7:856 lid 1 en lid 2. Buiten art. 7:857 (`scope`) zegt lid 2 niets (`none`): of rente en kosten boven een maximum komen, hangt dan van de afspraak af. -/
@[artikel "7:858" 2]
def art7_858_lid2_vordering (scope vastBedrag : Bool) (maximum : Option Nat) (hoofdsom rente kosten : Nat) : Option Nat :=
  if !scope then none
  else if art7_858_lid1_geldig scope vastBedrag maximum then
    some (art7_858_lid1_hoofdsom scope vastBedrag maximum hoofdsom + rente + kosten)
  else some 0

/-- **Een particulier die borg staat voor een bedrag dat nog niet vaststaat, zit nergens aan vast zonder maximum in geld.** Een afgesproken maximum telt altijd, ook bij een vast bedrag. -/
theorem art7_858_lid1_maximum :
    art7_858_lid1_geldig true false (some 500) = true ∧ art7_858_lid1_geldig true false none = false ∧
    art7_858_lid1_geldig true true none = true ∧
    art7_858_lid1_hoofdsom true false (some 500) 800 = 500 ∧ art7_858_lid1_hoofdsom true false (some 500) 300 = 300 ∧
    art7_858_lid1_hoofdsom true false none 800 = 0 ∧ art7_858_lid1_hoofdsom true true none 800 = 800 ∧
    art7_858_lid1_hoofdsom true true (some 500) 800 = 500 := by
  decide

/-- **Een bank die borg staat zonder maximum, staat voor alles in**: buiten art. 7:857 geldt de eis niet. -/
theorem art7_858_bank (hoofdsom : Nat) : art7_858_lid1_geldig (art7_857_van_toepassing false true none) false none = true ∧
    art7_858_lid1_hoofdsom (art7_857_van_toepassing false true none) false none hoofdsom = hoofdsom := by
  have h : art7_857_van_toepassing false true none = false := by decide
  simp [art7_858_lid1_hoofdsom, art7_858_lid1_geldig, h]

/-- **Rente en kosten gaan buiten het maximum: bij 500 maximum, een hoofdsom van 800, 20 rente en 15 kosten is de vordering 535. Zonder geldig maximum vordert niemand er iets over.** -/
theorem art7_858_lid2_buitenMaximum :
    art7_858_lid2_vordering true false (some 500) 800 20 15 = some 535 ∧
    art7_858_lid2_vordering true false none 800 20 15 = some 0 ∧
    art7_858_lid2_vordering true true none 800 20 15 = some 835 ∧ art7_858_lid2_vordering false false (some 500) 800 20 15 = none := by
  decide

/-- **De rente van art. 7:856 loopt over het gekapte bedrag en komt bovenop het maximum: de vordering is het gekapte bedrag plus die rente.** -/
theorem art7_858_lid2_renteOverGekapt (voet : Dag → Nat) (m hoofdsom tot : Nat) (borg hoofd : Tekortkoming) :
    art7_858_lid2_vordering true false (some m) hoofdsom
        (art7_856_lid1_rente voet (art7_858_lid1_hoofdsom true false (some m) hoofdsom) borg hoofd tot) 0 =
      some (min m hoofdsom + art7_856_lid1_rente voet (min m hoofdsom) borg hoofd tot) := by
  simp [art7_858_lid2_vordering, art7_858_lid1_geldig, art7_858_lid1_hoofdsom]

/-! ### Het bewijs (art. 7:859) -/

/-- Het bewijs dat er van een borgtocht is, of van de overeenkomst die tot het aangaan ervan verplicht (art. 7:859). -/
@[artikel "7:859" 1, artikel "7:859" 2, artikel "7:859" 3]
structure Borgbewijs where
  /-- Lid 1: een door de borg ondertekend geschrift. -/
  doorBorgOndertekend : Bool := false
  /-- Ander bewijs, zoals getuigen of een geschrift van iemand anders. -/
  anderBewijs : Bool := false
  /-- Lid 2: vast staat dat de borg de verbintenis van de hoofdschuldenaar geheel of gedeeltelijk is nagekomen. -/
  geheelOfDeelsNagekomen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:859 lid 1 tot en met 3: is de borgtocht, of de verplichting om haar aan te gaan, bewezen? "Tegenover de borg" (`tegenDeBorg`) alleen door zijn ondertekend geschrift, of na nakoming door alle middelen. Beroept de borg zelf zich erop, of valt hij niet onder art. 7:857 (`scope`), dan telt elk bewijs. -/
@[artikel "7:859" 1, artikel "7:859" 2, artikel "7:859" 3]
def Borgbewijs.voldoet (b : Borgbewijs) (scope tegenDeBorg : Bool) : Bool :=
  b.doorBorgOndertekend || (b.anderBewijs && (b.geheelOfDeelsNagekomen || !(scope && tegenDeBorg)))

/-- **Tegen een particuliere borg telt zonder zijn handtekening geen enkel bewijs, tot hij zelf iets heeft betaald.** Beroept hij zichzelf op de borgtocht, of is hij een bank, dan telt ook ander bewijs. -/
theorem art7_859_bewijs :
    ({ doorBorgOndertekend := true } : Borgbewijs).voldoet true true = true ∧ ({ anderBewijs := true } : Borgbewijs).voldoet true true = false ∧
    ({ anderBewijs := true, geheelOfDeelsNagekomen := true } : Borgbewijs).voldoet true true = true ∧ ({ geheelOfDeelsNagekomen := true } : Borgbewijs).voldoet true true = false ∧
    ({ anderBewijs := true } : Borgbewijs).voldoet true false = true ∧ ({ anderBewijs := true } : Borgbewijs).voldoet false true = true := by
  decide

/-! ### De voorwaarden van de borg (art. 7:860) -/

/-- Art. 7:860: een voorwaarde van de borgtocht. `zwaarderDanHoofd`: zij is bezwarender dan die waaronder de hoofdschuldenaar gebonden is (invoer). `betreftBewijs`: zij gaat over de wijze waarop tegenover de borg het bewijs van bestaan en omvang van de verbintenis van de hoofdschuldenaar kan worden geleverd. -/
structure BorgVoorwaarde where
  zwaarderDanHoofd : Bool
  betreftBewijs : Bool
  deriving DecidableEq, Repr

/-- Art. 7:860: de borg is aan een voorwaarde gebonden, tenzij zij bezwarender is dan die van de hoofdschuldenaar, en niet over het bewijs gaat. Is alleen een deel zwaarder ("voor zover"), zoals tien procent rente tegenover zes, dan is hij aan dat meerdere niet gebonden; geef zo'n voorwaarde in als twee. -/
@[artikel "7:860"]
def art7_860_gebonden (scope : Bool) (v : BorgVoorwaarde) : Bool := !scope || !v.zwaarderDanHoofd || v.betreftBewijs

/-- **Een zwaardere voorwaarde bindt de borg niet, behalve een over het bewijs van de hoofdverbintenis. Een voorwaarde die niet zwaarder is, bindt hem altijd, en een bank is ook aan een zwaardere gebonden.** -/
theorem art7_860_zwaarder :
    art7_860_gebonden true ⟨true, false⟩ = false ∧ art7_860_gebonden true ⟨true, true⟩ = true ∧
    art7_860_gebonden true ⟨false, false⟩ = true ∧ art7_860_gebonden true ⟨false, true⟩ = true ∧ art7_860_gebonden false ⟨true, false⟩ = true := by
  decide

/-! ### Opzegging voor toekomstige verbintenissen (art. 7:861) -/

/-- Art. 7:861 lid 1: een borgtocht voor toekomstige verbintenissen (`zalKrijgen`) kan worden opgezegd: a. te allen tijde zonder bepaalde duur; b. na vijf jaren met bepaalde duur, gerekend vanaf de dag van aangaan (`aangegaan`); de vijfde verjaardag zelf telt mee. `opzegOp`: de dag van opzegging. Voor een bestaande verbintenis (`heeft`) geeft lid 1 geen recht. Leeskeuze: de vijfde verjaardag zelf telt mee; de andere lezing, pas de dag erna, staat in de moduledoc. Buiten art. 7:857 (`scope`) geeft lid 1 geen recht. -/
@[artikel "7:861" 1]
def art7_861_lid1_opzegbaar (scope : Bool) (b : Borgtocht) (bepaaldeDuur : Bool) (aangegaan opzegOp : Dag) : Bool :=
  scope && match b.hoofd with
  | .heeft => false
  | .zalKrijgen => !bepaaldeDuur || decide (Kalender.jarenLater aangegaan 5 ≤ opzegOp)

/-- **Zonder bepaalde duur kan een borgtocht voor toekomstige verbintenissen altijd worden opgezegd; met bepaalde duur pas vanaf de vijfde verjaardag. Voor een bestaande verbintenis geeft lid 1 geen recht.** -/
theorem art7_861_lid1_opzegging (a o : Dag) :
    art7_861_lid1_opzegbaar true { hoofd := .zalKrijgen } false a o = true ∧
    (art7_861_lid1_opzegbaar true { hoofd := .zalKrijgen } true a o = true ↔ Kalender.jarenLater a 5 ≤ o) ∧
    art7_861_lid1_opzegbaar true { hoofd := .heeft } true a o = false ∧ art7_861_lid1_opzegbaar true { hoofd := .heeft } false a o = false ∧
    art7_861_lid1_opzegbaar false { hoofd := .zalKrijgen } false a o = false := by
  simp [art7_861_lid1_opzegbaar]

/-- Art. 7:861 lid 2: na de opzegging duurt de borgtocht voor de reeds ontstane verbintenissen voort. `opzegOp`: de dag van opzegging (`none`: niet opgezegd); `ontstaan`: de dag waarop de verbintenis ontstond. Reeds ontstaan is: vóór de dag van opzegging. Of de opzegging geldig was, beslist lid 1; een ongeldige opzegging telt hier niet als opzegging. -/
@[artikel "7:861" 2]
def art7_861_lid2_voortduur (opzegOp : Option Dag) (ontstaan : Dag) : Bool :=
  opzegOp.all fun d => decide (ontstaan < d)

/-- **Na de opzegging dekt de borgtocht wat al was ontstaan, niet wat later ontstaat. Op de dag van opzegging zelf is het niet meer reeds ontstaan.** -/
theorem art7_861_lid2_grens :
    art7_861_lid2_voortduur (some 10) 9 = true ∧ art7_861_lid2_voortduur (some 10) 10 = false ∧
    art7_861_lid2_voortduur none 50 = true := by
  decide

/-- Art. 7:861 lid 3: een borg is niet verbonden voor toekomstige schadevergoeding waarvoor de hoofdschuldenaar aansprakelijk is, voor zover de schuldeiser die schade door een redelijk toezicht had kunnen voorkomen. `toekomstig` en `hoofdAansprakelijk`: invoer; `schade`: het bedrag; `voorkombaar`: het deel dat de schuldeiser had kunnen voorkomen (open norm: invoer). Het gebonden bedrag is wat overblijft.
Is de hoofdschuldenaar niet aansprakelijk, dan is er niets om voor in te staan (art. 7:851 lid 1). -/
@[artikel "7:861" 3, artikel "7:851" 1]
def art7_861_lid3_gebonden (scope toekomstig hoofdAansprakelijk : Bool) (schade voorkombaar : Nat) : Nat :=
  if !hoofdAansprakelijk then 0 else if scope && toekomstig then schade - voorkombaar else schade

/-- **De borg hoeft niet op te draaien voor schade die de schuldeiser door beter op te letten had voorkomen, en niet voor schade waarvoor de hoofdschuldenaar zelf niet aansprakelijk is.** Voor schade die al bestond, en voor een bank, geldt de vermindering niet. -/
theorem art7_861_lid3_voorkombaar (s t : Bool) :
    art7_861_lid3_gebonden true true true 100 30 = 70 ∧ art7_861_lid3_gebonden true true true 100 150 = 0 ∧
    art7_861_lid3_gebonden s t false 100 30 = 0 ∧ art7_861_lid3_gebonden true false true 100 30 = 100 ∧ art7_861_lid3_gebonden false true true 100 30 = 100 := by
  cases s <;> cases t <;> decide

/-- Art. 7:861 lid 4: een borg is niet verbonden voor toekomstige verbintenissen uit een rechtshandeling die de schuldeiser onverplicht heeft verricht, nadat hij bekend was geworden met omstandigheden die het verhaal op de hoofdschuldenaar aanmerkelijk verminderden, tenzij de borg uitdrukkelijk heeft ingestemd of de handeling geen uitstel kon lijden. `bekendOp`: de dag van die bekendheid (`none`: nooit); `verrichtOp`: de dag van de rechtshandeling. "Nadat" is: op een dag vóór die van de rechtshandeling. `toekomstigUitHandeling`, `onverplicht`, `ingestemd` en `geenUitstel` zijn invoer. -/
@[artikel "7:861" 4]
def art7_861_lid4_verbonden (scope toekomstigUitHandeling onverplicht : Bool) (bekendOp : Option Dag) (verrichtOp : Dag)
    (ingestemd geenUitstel : Bool) : Bool :=
  !(scope && toekomstigUitHandeling && onverplicht && bekendOp.any (fun d => decide (d < verrichtOp)) &&
    !(ingestemd || geenUitstel))

/-- **Na bekendheid met minder verhaal, bij een onverplichte rechtshandeling, is de borg niet verbonden, tenzij hij heeft ingestemd of uitstel niet kon lijden. Op de dag van bekendheid zelf telt "nadat" niet.** -/
theorem art7_861_lid4_grenzen :
    art7_861_lid4_verbonden true true true (some 5) 10 false false = false ∧
    art7_861_lid4_verbonden true true true (some 5) 10 true false = true ∧
    art7_861_lid4_verbonden true true true (some 5) 10 false true = true ∧
    art7_861_lid4_verbonden true true true (some 10) 10 false false = true ∧
    art7_861_lid4_verbonden true true true none 10 false false = true ∧
    art7_861_lid4_verbonden true true false (some 5) 10 false false = true ∧
    art7_861_lid4_verbonden true false true (some 5) 10 false false = true ∧
    art7_861_lid4_verbonden false true true (some 5) 10 false false = true := by
  decide

/-! ### Niet ten nadele van de borg (art. 7:862) -/

/-- Art. 7:862, onder a: van de artikelen 852 tot en met 856 en 858 tot en met 861 kan niet ten nadele van de borg worden afgeweken. `artikel`: het nummer van de bepaling die wordt afgeweken (in Boek 7, titel 14); `tenNadeel`: de afwijking is ten nadele van de borg. Alleen voor een borg van art. 7:857 (`scope`). -/
@[artikel "7:862"]
def art7_862_a_verboden (scope : Bool) (artikel : Nat) (tenNadeel : Bool) : Bool :=
  scope && tenNadeel && ((decide (852 ≤ artikel) && decide (artikel ≤ 856)) || (decide (858 ≤ artikel) && decide (artikel ≤ 861)))

/-- **Van 852 tot en met 856 en 858 tot en met 861 kan niet ten nadele van een particuliere borg worden afgeweken; 851, 857 en 862 tot en met 864 noemt onderdeel a niet (voor 864 zie lid 2 daarvan). Een afwijking die niet ten nadele is, mag altijd, en een bank of bv kan van al deze artikelen afwijken.** -/
theorem art7_862_a_lijst (n : Nat) (t : Bool) :
    (art7_862_a_verboden true n true = true ↔ (852 ≤ n ∧ n ≤ 856) ∨ (858 ≤ n ∧ n ≤ 861)) ∧
    art7_862_a_verboden true n false = false ∧ art7_862_a_verboden false n t = false := by
  simp [art7_862_a_verboden]

/-- Wat een beding met de plichten van art. 6:154 doet (art. 7:862 onder b). -/
@[artikel "7:862"]
inductive Beding154 where
  /-- Het staat de schuldeiser een gedraging toe, zoals het vrijgeven van een pand. -/
  | staatToe (doetAfbreuk mochtRechtVerwachten : Bool)
  /-- Het sluit de plicht zelf of het gevolg van een schending uit of beperkt het, zoals "hoogstens € 1.000 schadevergoeding". -/
  | beperktPlicht
  deriving DecidableEq, Repr

/-- Wijkt het beding af van art. 6:154, als er `gaatOver` op de borg zou overgaan? Toestaan is alleen afwijken als de gedraging anders een schending is; een beperking van de plicht zelf is dat altijd, zolang de plicht tegenover hem bestaat. -/
@[artikel "7:862"]
def Beding154.wijktAf (gaatOver : Nat) : Beding154 → Bool
  | .staatToe a v => art6_154_geschonden gaatOver a v
  | .beperktPlicht => art6_154_geschonden gaatOver true true

/-- Art. 7:862, onder b: ook van "de verplichtingen die de schuldeiser krachtens artikel 154 van Boek 6 jegens de borg heeft met het oog op diens mogelijke subrogatie", kan niet ten nadele van de borg worden afgeweken. De borg wordt gesubrogeerd volgens art. 6:12: voor de `schuld` die hij voldoet, min wat haar hemzelf aangaat (`eigenDeel`). -/
@[artikel "7:862"]
def art7_862_b_verboden (scope : Bool) (schuld eigenDeel : Nat) (beding : Beding154) (tenNadeel : Bool) : Bool :=
  scope && beding.wijktAf (art6_12_subrogatie schuld eigenDeel (schuld - eigenDeel)) && tenNadeel

/-- **De bank kan met een particuliere borg niet afspreken dat zij het pand van de schuldenaar mag vrijgeven**, als de borg daarop mocht rekenen: betaalt hij, dan krijgt hij haar rechten (art. 6:12), dus geldt art. 6:154 tegenover hem. Haar schadevergoeding vooraf beperken kan ook niet. Met een bank of bv als borg kan het wel, en ook als het beding niet nadelig is, de borg op dat pand niet mocht rekenen of de hele schuld hem zelf aangaat. -/
theorem art7_862_b_subrogatie (schuld : Nat) (h : 0 < schuld) (scope a v n : Bool) (b : Beding154) :
    art7_862_b_verboden scope schuld 0 (.staatToe a v) n = (scope && a && v && n) ∧ art7_862_b_verboden scope schuld 0 .beperktPlicht n = (scope && n) ∧
    art7_862_b_verboden scope schuld schuld b n = false ∧ art7_862_b_verboden true schuld 0 (.staatToe a v) true = art6_154_geschonden schuld a v := by
  cases b <;> simp [art7_862_b_verboden, Beding154.wijktAf, art6_154_geschonden, art6_12_subrogatie, h, Bool.and_assoc]

/-! ### Overeenkomsten als een borgtocht (art. 7:863) -/

/-- Art. 7:863: de afdeling geldt overeenkomstig voor een overeenkomst waarbij iemand als bedoeld in art. 7:857 zich verbindt tot een bepaalde prestatie voor het geval een derde een bepaalde verbintenis met een andere inhoud jegens de schuldeiser niet nakomt. `scope`: de uitkomst van art. 7:857 voor die persoon; `voorwaardeDerde`: de prestatie hangt af van de niet-nakoming door de derde; `andereInhoud`: die verbintenis heeft een andere inhoud. De andere regels van de afdeling krijgen dezelfde invoer en staan hier niet opnieuw. -/
@[artikel "7:863"]
def art7_863_geldt (scope voorwaardeDerde andereInhoud : Bool) : Bool :=
  scope && voorwaardeDerde && andereInhoud

/-- **Een overeenkomst als in art. 7:863 valt onder de afdeling alleen als de persoon onder art. 7:857 valt, de prestatie van de niet-nakoming van de derde afhangt, en de verbintenis van de derde een andere inhoud heeft.** -/
theorem art7_863_scope :
    art7_863_geldt (art7_857_van_toepassing true false none) true true = true ∧
    art7_863_geldt (art7_857_van_toepassing true true none) true true = false ∧
    art7_863_geldt (art7_857_van_toepassing true false none) true false = false ∧
    art7_863_geldt (art7_857_van_toepassing true false none) false true = false := by
  decide

/-! ### Opdracht en rekening (art. 7:864) -/

/-- Art. 7:864 lid 1, eerste zin: is de opdrachtnemer in opdracht en voor rekening van iemand als bedoeld in art. 7:857 een borgtocht of een overeenkomst als bedoeld in art. 7:863 aangegaan voor de verbintenis van een ander, dan heeft hij voor wat hij aan de schuldeiser heeft voldaan geen recht op vergoeding voor zover de afdeling de opdrachtgever als borg zou hebben belet. `opdrachtVoorRekening`, `borgtochtOf863`: invoer; `opdrachtgeverVan857`: de uitkomst van art. 7:857 voor de opdrachtgever. -/
@[artikel "7:864" 1]
def art7_864_lid1_geldt (opdrachtVoorRekening borgtochtOf863 opdrachtgeverVan857 : Bool) : Bool :=
  opdrachtVoorRekening && borgtochtOf863 && opdrachtgeverVan857

/-- Art. 7:864 lid 1, eerste zin: de vergoeding waarop de opdrachtnemer van de opdrachtgever nog recht heeft voor wat hij de schuldeiser voldeed. `geldt`: lid 1 is van toepassing; `afwijkingGeldig`: lid 2 laat een afwijking toe, dan zegt deze regel niets (`none`). `voldaan`: wat hij de schuldeiser betaalde; `geblokkeerd`: het bedrag dat de afdeling de opdrachtgever als borg zou hebben belet (invoer, bijvoorbeeld uit art. 7:858 lid 1). `some x`: hij heeft recht op ten hoogste `x`. Dat geblokkeerde bedrag is het effect van de hele afdeling: de tekst zegt "voor zover de onderhavige afdeling ... in de weg gestaan zou hebben". Wat de opdrachtnemer verder terugkrijgt, volgt uit andere regels en is hier niet gemodelleerd. Buiten lid 1 beperkt de afdeling niets: de regel geeft dan `some voldaan`, en dat betekent alleen dat de afdeling hem niet beperkt; of en hoe hij vergoeding krijgt, volgt uit andere regels. -/
@[artikel "7:864" 1]
def art7_864_lid1_vergoeding (geldt afwijkingGeldig : Bool) (voldaan geblokkeerd : Nat) : Option Nat :=
  if !geldt then some voldaan
  else if afwijkingGeldig then none
  else some (voldaan - geblokkeerd)

/-- Art. 7:864 lid 1, tweede zin: art. 7:861 is tussen opdrachtgever en opdrachtnemer van overeenkomstige toepassing; hier lid 1, de opzegging. `geldt`: de voorwaarden van de eerste zin (`art7_864_lid1_geldt`), en er is geen geldige afwijking (`art7_864_lid2_afwijkingGeldig`); dat geldt ook voor de twee regels hierna. Leeskeuze: de tweede zin valt onder dezelfde "indien" als de eerste, de naaste lezing. De andere lezing staat in de moduledoc. -/
@[artikel "7:864" 1]
def art7_864_lid1_opzegbaar (geldt : Bool) (b : Borgtocht) (bepaaldeDuur : Bool) (aangegaan opzegOp : Dag) : Bool :=
  art7_861_lid1_opzegbaar geldt b bepaaldeDuur aangegaan opzegOp

/-- Art. 7:864 lid 1, tweede zin, met art. 7:861 lid 2 en 4: moet de opdrachtgever ook voor deze verbintenis van de hoofdschuldenaar instaan tegenover de opdrachtnemer? Niet als zij pas na de opzegging ontstond (lid 2), of uit een onverplichte handeling nadat het verhaal bekend slechter was geworden (lid 4, `uitgesloten4`:
de tegenhanger van `art7_861_lid4_verbonden`). -/
@[artikel "7:864" 1]
def art7_864_lid1_verbonden (geldt : Bool) (opzegOp : Option Dag) (ontstaan : Dag) (uitgesloten4 : Bool) : Bool :=
  !geldt || (art7_861_lid2_voortduur opzegOp ontstaan && !uitgesloten4)

/-- Art. 7:864 lid 1, tweede zin, met art. 7:861 lid 3: het deel van toekomstige schade waarvoor de opdrachtgever tegenover de opdrachtnemer instaat. -/
@[artikel "7:864" 1]
def art7_864_lid1_schade (geldt toekomstig hoofdAansprakelijk : Bool) (schade voorkombaar : Nat) : Nat :=
  art7_861_lid3_gebonden geldt toekomstig hoofdAansprakelijk schade voorkombaar

/-- Art. 7:864 lid 2: van lid 1 kan slechts worden afgeweken bij een door de opdrachtgever ondertekend geschrift dat de aard van de afwijking omschrijft, en als het een opdracht betreft aan een bank of andere instelling die het verstrekken van borgtochten als bedrijf doet. `afgesproken`: er is een afwijking afgesproken. Alle vier moeten gelden. -/
@[artikel "7:864" 2]
def art7_864_lid2_afwijkingGeldig (afgesproken ondertekend aardOmschreven aanInstelling : Bool) : Bool :=
  afgesproken && ondertekend && aardOmschreven && aanInstelling

/-- **Het geblokkeerde deel is wat de borgtocht van de opdrachtgever boven het maximum zou zijn. Bij een maximum van 500 en een betaling van 800 krijgt de opdrachtnemer 500 terug. Is de opdrachtgever geen persoon onder art. 7:857, dan beperkt de afdeling niets; bij een geldige afwijking geldt de afspraak.** -/
theorem art7_864_lid1_maximum :
    art7_864_lid1_vergoeding (art7_864_lid1_geldt true true (art7_857_van_toepassing true false none)) false 800
        (800 - art7_858_lid1_hoofdsom true false (some 500) 800) = some 500 ∧
    art7_864_lid1_vergoeding (art7_864_lid1_geldt true true (art7_857_van_toepassing false false none)) false 800 300 =
      some 800 ∧
    art7_864_lid1_vergoeding (art7_864_lid1_geldt true true (art7_857_van_toepassing true false none)) true 800 300 =
      none ∧
    art7_864_lid1_vergoeding (art7_864_lid1_geldt true false (art7_857_van_toepassing true false none)) false 800 300 =
      some 800 := by
  decide

/-- **Lid 1 geldt alleen bij een opdracht voor rekening, voor een borgtocht of 863-overeenkomst, voor iemand onder art. 7:857.** -/
theorem art7_864_lid1_geldt_eisen :
    art7_864_lid1_geldt true true true = true ∧ art7_864_lid1_geldt false true true = false ∧
    art7_864_lid1_geldt true false true = false ∧ art7_864_lid1_geldt true true false = false := by
  decide

/-- **Van lid 1 kan alleen worden afgeweken met een ondertekend geschrift dat de aard omschrijft, bij een opdracht aan een bank of andere instelling. Ontbreekt één van de vier, dan geldt lid 1.** -/
theorem art7_864_lid2_eisen :
    art7_864_lid2_afwijkingGeldig true true true true = true ∧
    art7_864_lid2_afwijkingGeldig false true true true = false ∧
    art7_864_lid2_afwijkingGeldig true false true true = false ∧
    art7_864_lid2_afwijkingGeldig true true false true = false ∧
    art7_864_lid2_afwijkingGeldig true true true false = false := by
  decide

/-- **Tussen opdrachtgever en opdrachtnemer geldt dezelfde opzegging als bij art. 7:861: bij bepaalde duur pas vanaf de vijfde verjaardag van het aangaan. Dat geldt alleen onder de voorwaarden van de eerste zin: zonder die voorwaarden geeft de tweede zin, ook bij een borgtocht zonder bepaalde duur, geen opzegrecht.** -/
theorem art7_864_lid1_opzegging (a o : Dag) :
    (art7_864_lid1_opzegbaar true { hoofd := .zalKrijgen } true a o = true ↔ Kalender.jarenLater a 5 ≤ o) ∧
    art7_864_lid1_opzegbaar false { hoofd := .zalKrijgen } false a o = false := by
  simp [art7_864_lid1_opzegbaar, art7_861_lid1_opzegbaar]

/-- **Laat iemand een bank borg staan en zegt hij dat op, dan draait hij niet meer op voor wat de hoofdschuldenaar daarna nog schuldig wordt.** Ook het gebrek aan toezicht en de onverplichte lening van art. 7:861 lid 3 en 4 kan hij de bank tegenwerpen. Is van lid 1 geldig afgeweken (lid 2), dan heeft hij dit opzegrecht niet. -/
theorem art7_864_lid1_als861 : art7_864_lid1_verbonden true (some 10) 12 false = false ∧ art7_864_lid1_verbonden true (some 10) 9 false = true ∧
    art7_864_lid1_verbonden true none 12 (!art7_861_lid4_verbonden true true true (some 5) 10 false false) = false ∧ art7_864_lid1_verbonden false (some 10) 12 true = true ∧
    art7_864_lid1_schade true true true 100 30 = 70 ∧ art7_864_lid1_schade false true true 100 30 = 100 ∧
    art7_864_lid1_opzegbaar (art7_864_lid1_geldt true true true && !art7_864_lid2_afwijkingGeldig true true true true) { hoofd := .zalKrijgen } false 0 5 = false ∧
    art7_864_lid1_opzegbaar (art7_864_lid1_geldt true true true && !art7_864_lid2_afwijkingGeldig true true true false) { hoofd := .zalKrijgen } false 0 5 = true := by
  decide

/-! ## Afdeling 3: de gevolgen tussen hoofdschuldenaar en borg, en tussen borgen (art. 7:865–7:870)

Leeskeuzes, op één plek:
- Art. 7:865: de aanhef noemt artikel 2 van Boek 6, niet de verhaalsregels van art. 6:10 e.v. Gevolgd is de tekst uit `boek7.xml`: art. 6:2 leden 1 en 2 gelden overeenkomstig voor de betrekking tussen hoofdschuldenaar en borg, en voor die tussen borgen en niet-schuldenaren. De verhaalsregels van art. 6:10 gelden daarnaast via art. 7:850 lid 3 (hoofdelijke verbintenissen), en art. 7:866 lid 1 noemt art. 6:10 uitdrukkelijk. Niet nagegaan: of de aanhef in de officiële bekendmaking zo luidt.
- Art. 7:866 lid 1: "het gehele bedrag" is hoofdsom, rente en kosten samen, en de grens van `hoofdDeel` geldt op dat totaal (`min(hoofdsom + rente + kosten, hoofdDeel)`). Andere lezing: de grens geldt alleen de hoofdsom, en rente en kosten komen daarbovenop (`min(hoofdsom, hoofdDeel) + rente + kosten`). Het verschil ligt bij een `hoofdDeel` kleiner dan het totaal: bij hoofdsom 800, rente 20, kosten 15 en `hoofdDeel` 500 is de regel 500, de andere lezing 535.
- Art. 7:866 lid 2: niet elk eigen verzuim van de borg telt, alleen dat "door hem persoonlijk betreffende omstandigheden" (`persoonlijk`, invoer), zoals geldgebrek. Is de borg in verzuim omdat de hoofdschuldenaar hem verkeerd inlichtte, dan verhaalt hij ook die rente. Andere lezing: elk eigen verzuim telt; dan blijft er van de rente in lid 1 weinig over.
- Art. 7:866 lid 2: "in redelijkheid niet behoefden te worden gemaakt" is invoer (`nietNodig`), een open norm.
- Art. 7:866 lid 3: bij twee of meer hoofdelijk verbonden hoofdschuldenaren mag de borg van elk het volle verhaalbare bedrag vorderen, niet het aandeel. `meerdereHoofdelijk` is invoer. `verhaalbaar` is het bedrag zonder de grens van het aandeel: de leden 1 en 2 met de volle schuld als `hoofdDeel`. Krijgt de hoofdelijke tak het aandeel als `hoofdDeel`, dan blijft hij bij het aandeel steken; zie `art7_866_lid3_tweeHoofdschuldenaren`.
- Art. 7:867 gaat over de overdracht van de vordering wegens onverschuldigde betaling (art. 6:203), niet over verweermiddelen; die staan in art. 7:868. Of de hoofdschuldenaar volstaat, is aan hemzelf (`kan`).
- Art. 7:868: de aanspreekvoorwaarde (art. 6:10) is invoer (`aangesproken`); zonder aanspreken is er geen verweer, ook als het bij het ontstaan wel bestond. Leeskeuze: een afwijkende regel (lid 4 van art. 6:11) maakt de leden 1–3 van art. 6:11 niet van toepassing, maar niet de aanspreekvoorwaarde van art. 7:868. Andere lezing: een afwijkende regel tussen hen geeft het verweer ook aan een niet-aangesproken hoofdschuldenaar. Art. 7:868 noemt de leden 2 en 4 van art. 6:11, niet lid 3. Gelezen: het verweer telt zoals in lid 1, en een verjaring die bij het ontstaan van de verhaalsvordering al was voltooid, is een gewoon verweer. Lid 3 is daarom niet als aparte beperking gemodelleerd (`verjaring` staat uit). Andere lezingen: (B) verjaring is alleen in lid 3 geregeld, dus de hoofdschuldenaar kan zich er niet op beroepen; (C) lid 3 blijft gelden, met de eis dat ook de borg de verjaring had kunnen inroepen. Het moment van ontstaan van de verhaalsvordering is dat van de voldoening door de borg.
- Art. 7:869: het omslaan geldt over de borg zelf (`art7_869_eigenDeel`), medeborgen en niet-schuldenaren. Lid 3 van art. 6:152 geldt mee, want de tekst noemt art. 152 als geheel; de leeskeuze over eerder teruggehaalde bedragen staat bij `art7_869_terug`.
- Art. 7:870: de achterborg krijgt het verhaal dat de borg zou hebben gehad, dus met de beperkingen van art. 7:866. Gelezen: de borg wordt in gedachte nagekomen op het moment van de achterborg, met zijn eigen verzuim zoals het toen was. Andere lezing: de borg zou zonder verzuim hebben betaald; dan telt de beperking van lid 2 niet mee.
-/

/-! ### De regel van art. 6:2 tussen hoofdschuldenaar en borg (art. 7:865) -/

/-- Art. 7:865 met art. 6:2 lid 1: op de rechtsbetrekking tussen hoofdschuldenaar en borg, en tussen borgen en niet-schuldenaren, is art. 6:2 van overeenkomstige toepassing. Lid 1: zij gedragen zich naar redelijkheid en billijkheid. `gedragRedelijkEnBillijk`: het gedrag was dat. -/
@[artikel "7:865", artikel "6:2" 1]
def art7_865_gedrag (gedragRedelijkEnBillijk : Bool) : Bool :=
  art6_2_gedragNageleefd true gedragRedelijkEnBillijk

/-- Art. 7:865 met art. 6:2 lid 2: een regel die tussen hen geldt (krachtens wet, gewoonte of rechtshandeling) geldt voor zover haar toepassing niet naar redelijkheid en billijkheid onaanvaardbaar is. `regelGeldt`: de regel geldt op zichzelf; `toepassingOnaanvaardbaar`: invoer. -/
@[artikel "7:865", artikel "6:2" 2]
def art7_865_regelGeldt (regelGeldt toepassingOnaanvaardbaar : Bool) : Bool :=
  art6_2_regelGeldt regelGeldt true toepassingOnaanvaardbaar

/-- **Tussen hoofdschuldenaar en borg geldt redelijkheid en billijkheid, en een regel tussen hen die onaanvaardbaar is, geldt niet.** -/
@[artikel "7:865", artikel "6:2" 1, artikel "6:2" 2]
theorem art7_865_overeenkomstig :
    art7_865_gedrag false = false ∧ art7_865_gedrag true = true ∧
    art7_865_regelGeldt true false = true ∧ art7_865_regelGeldt true true = false ∧
    art7_865_regelGeldt false false = false := by
  decide

/-! ### Verhaal van de borg op de hoofdschuldenaar (art. 7:866) -/

/-- Art. 7:866 lid 1: de borg die hoofdsom, rente en kosten aan de schuldeiser heeft voldaan, heeft krachtens art. 6:10 een vordering op de hoofdschuldenaar voor dat gehele bedrag. `hoofdsom`, `rente` en `kosten` zijn wat hij voldeed; rente en kosten gaan hier in op hun verhaalbare deel (lid 2). `hoofdDeel` is het deel van de schuld dat de hoofdschuldenaar intern aangaat; art. 6:10 lid 2 begrenst op dat deel. Bij één hoofdschuldenaar is dat deel de volle schuld, want de borg heeft zelf geen aandeel. "De hele schuld" is hier hoofdsom, rente en kosten samen, omdat de tekst "het gehele bedrag" noemt; de grens geldt dus op dat totaal. Andere lezing en het verschil: zie de afdelingsdoc. -/
@[artikel "7:866" 1, artikel "6:10" 1, artikel "6:10" 2]
def art7_866_lid1_vordering (hoofdsom rente kosten hoofdDeel : Nat) : Nat :=
  (art6_10_bijdrage (hoofdsom + rente + kosten) 0 hoofdDeel hoofdDeel 0 false).1

/-- **De borg verhaalt het gehele betaalde bedrag, tot ten hoogste het deel dat de hoofdschuldenaar aangaat. Art. 6:12 lid 1 geeft dezelfde grens.** -/
@[artikel "7:866" 1, artikel "6:10" 1, artikel "6:10" 2, artikel "6:12" 1]
theorem art7_866_lid1_gehele :
    art7_866_lid1_vordering 800 20 15 1000 = 835 ∧
    art7_866_lid1_vordering 800 20 15 500 = 500 ∧
    ∀ hoofdsom rente kosten hoofdDeel : Nat,
      art6_12_subrogatie (hoofdsom + rente + kosten) 0 hoofdDeel =
        art7_866_lid1_vordering hoofdsom rente kosten hoofdDeel := by
  refine ⟨by decide, by decide, ?_⟩
  intro hoofdsom rente kosten hoofdDeel
  simp [art6_12_subrogatie, art7_866_lid1_vordering, art6_10_bijdrage]

/-- Art. 7:866 lid 2: de tijdvakken van art. 7:856 waarover de borg de rente op de hoofdschuldenaar kan verhalen, ook via art. 6:12. Niet "over de periode waarin hij door hem persoonlijk betreffende omstandigheden in verzuim is geweest" (`persoonlijk`, invoer): dan vallen de dagen van zijn eigen verzuim weg, en blijft over wat vóór
en na dat verzuim ligt. Anders is alles verhaalbaar. -/
@[artikel "7:866" 2]
def art7_866_lid2_tijdvakken (persoonlijk : Bool) (borg hoofd : Tekortkoming) (tot : Dag) : List (Dag × Dag) :=
  if !persoonlijk then art7_856_lid1_tijdvakken borg hoofd tot
  else (borg.verzuimtijdvakken (fun _ => true) tot).foldr (fun eigen r => r.flatMap (zonderTijdvak eigen)) (hoofd.verzuimtijdvakken isGrond83b tot)

/-- Art. 7:866 lid 2: de wettelijke rente die de borg op de hoofdschuldenaar kan verhalen (art. 6:119 over `art7_866_lid2_tijdvakken`). -/
@[artikel "7:866" 2, artikel "6:119" 1]
def art7_866_lid2_renteVerhaalbaar (voet : Dag → Nat) (hoofdsom : Nat) (persoonlijk : Bool) (borg hoofd : Tekortkoming) (tot : Dag) : Nat :=
  renteOver voet hoofdsom (art7_866_lid2_tijdvakken persoonlijk borg hoofd tot)

/-- **Betaalt de borg te laat omdat hij zelf krap zat, dan is de rente over die dagen voor hem; lag het aan iets anders, dan verhaalt hij alles.** De rente over de dagen vóór en na zijn eigen verzuim verhaalt hij altijd. -/
@[artikel "7:866" 2]
theorem art7_866_lid2_persoonlijk : let borg := nietNagekomen 10 (.termijn 9); let hoofd := nietNagekomen 0 (.schadevergoeding 4)
    art7_866_lid2_tijdvakken true borg hoofd 20 = [(4, 10)] ∧ art7_866_lid2_tijdvakken false borg hoofd 20 = [(4, 20)] ∧
    art7_866_lid2_tijdvakken true { borg with nagekomen := some 15 } hoofd 20 = [(4, 10), (15, 20)] ∧
    art7_866_lid2_tijdvakken true borg (nietNagekomen 0 (.termijn 4)) 20 = [] ∧ art7_866_lid2_tijdvakken false borg (nietNagekomen 0 (.termijn 4)) 20 = [(10, 20)] ∧
    art7_866_lid2_tijdvakken true { borg with gronden := [.termijn 9, .termijn 15], schuldeiser := some ⟨.verhindering true true, 12, some 14⟩ } hoofd 20 = [(4, 10), (12, 16)] ∧
    art7_866_lid2_tijdvakken true { opeisbaar := 10 } hoofd 20 = [(4, 20)] := by
  decide

/-- **Lag het verzuim niet aan de borg persoonlijk, dan verhaalt hij precies de rente die hij zelf schuldig was.** Lag het wel aan hem, en was de hoofdschuldenaar niet krachtens art. 6:83 onder b in verzuim, dan verhaalt hij niets. -/
@[artikel "7:866" 2, artikel "7:856" 1]
theorem art7_866_lid2_volledig (voet : Dag → Nat) (hoofdsom : Nat) (borg hoofd : Tekortkoming) (tot : Dag) :
    art7_866_lid2_renteVerhaalbaar voet hoofdsom false borg hoofd tot = art7_856_lid1_rente voet hoofdsom borg hoofd tot ∧
    (hoofd.verzuimtijdvakken isGrond83b tot = [] → art7_866_lid2_renteVerhaalbaar voet hoofdsom true borg hoofd tot = 0) := by
  refine ⟨by simp [art7_866_lid2_renteVerhaalbaar, art7_866_lid2_tijdvakken, art7_856_lid1_rente], fun h => ?_⟩
  have leeg : ∀ l : List (Dag × Dag), l.foldr (fun eigen r => r.flatMap (zonderTijdvak eigen)) ([] : List (Dag × Dag)) = [] := by
    intro l; induction l with
    | nil => rfl
    | cons x xs ih => simp only [List.foldr_cons, ih]; rfl
  simp only [art7_866_lid2_renteVerhaalbaar, art7_866_lid2_tijdvakken, h, leeg, renteOver]
  rfl

/-- Art. 7:866 lid 2: kosten die de borg persoonlijk betreffen, of die hij in redelijkheid niet behoefde te maken, verhaalt hij niet (art. 6:10 lid 3). De overige kosten verhaalt hij volledig: de hoofdschuldenaar draagt alle kosten, dus deel en schuld zijn gelijk. `nietNodig`: open norm, invoer. -/
@[artikel "7:866" 2, artikel "6:10" 3]
def art7_866_lid2_kostenVerhaalbaar (kosten : Nat) (kostenPersoonlijk nietNodig : Bool) : Nat :=
  if nietNodig then 0 else (art6_10_bijdrage 0 0 1 1 kosten kostenPersoonlijk).2

/-- **Kosten die de borg persoonlijk betreffen, of die niet nodig waren, verhaalt hij niet; de overige kosten volledig.** -/
@[artikel "7:866" 2]
theorem art7_866_lid2_kosten :
    art7_866_lid2_kostenVerhaalbaar 15 false false = 15 ∧
    art7_866_lid2_kostenVerhaalbaar 15 true false = 0 ∧
    art7_866_lid2_kostenVerhaalbaar 15 false true = 0 := by
  decide

/-- Art. 7:866 lid 3: heeft de borg zich voor twee of meer hoofdelijk verbonden hoofdschuldenaren ingestaan voor dezelfde verbintenis, dan zijn zij hem jegens de borg hoofdelijk verbonden voor wat hij op hen kan verhalen, in afwijking van art. 6:10 lid 1 en art. 6:12 lid 1. Anders geldt de gewone grens van art. 6:12 lid 1: het aandeel van de hoofdschuldenaar. `verhaalbaar`: wat de borg op hen kan verhalen zonder de grens van het aandeel, dus de leden 1 en 2 met de volle schuld als `hoofdDeel`. Anders zit de grens van lid 1 er al in, en komt de hoofdelijke tak niet verder dan het aandeel. `aandeel`: het interne aandeel van die hoofdschuldenaar; alleen de niet-hoofdelijke tak past het toe. -/
@[artikel "7:866" 3, artikel "6:10" 1, artikel "6:12" 1]
def art7_866_lid3_verhaal (meerdereHoofdelijk : Bool) (verhaalbaar aandeel : Nat) : Nat :=
  if meerdereHoofdelijk then verhaalbaar else art6_12_subrogatie verhaalbaar 0 aandeel

/-- **Bij twee of meer hoofdschuldenaren kan de borg van elk het volle verhaalbare bedrag vorderen. Anders is het aandeel van elk de grens.** -/
@[artikel "7:866" 3]
theorem art7_866_lid3_hoofdelijk :
    art7_866_lid3_verhaal true 800 400 = 800 ∧ art7_866_lid3_verhaal false 800 400 = 400 ∧
    art7_866_lid3_verhaal false 800 900 = 800 := by
  decide

/-- **Twee hoofdschuldenaren van elk 400 voor een schuld van 800: hoofdelijk vordert de borg van elk 800, niet 400. De grens van het aandeel zit al in lid 1, dus daar moet de volle schuld als `hoofdDeel` komen.** -/
@[artikel "7:866" 3, artikel "7:866" 1, artikel "6:10" 1, artikel "6:12" 1]
theorem art7_866_lid3_tweeHoofdschuldenaren :
    art7_866_lid3_verhaal true (art7_866_lid1_vordering 800 0 0 800) 400 = 800 ∧
    art7_866_lid3_verhaal false (art7_866_lid1_vordering 800 0 0 800) 400 = 400 ∧
    art7_866_lid1_vordering 800 0 0 400 = 400 := by
  decide

/-- Art. 7:866 lid 4: uit de rechtsverhouding tussen de borg en een of meer hoofdschuldenaren kan iets anders voortvloeien dan de leden 1 tot en met 3. Dan geldt dat andere, en anders de uitkomst van die leden. `anders`: de uitkomst van zo'n afwijking, als er een is (invoer). -/
@[artikel "7:866" 4]
def art7_866_lid4_vordering (anders : Option Nat) (uitLeden1tot3 : Nat) : Nat :=
  anders.getD uitLeden1tot3

/-- **Een afwijking uit de rechtsverhouding gaat voor op de leden 1 tot en met 3; zonder afwijking gelden die leden.** -/
@[artikel "7:866" 4]
theorem art7_866_lid4_afwijking :
    art7_866_lid4_vordering (some 300) 835 = 300 ∧ art7_866_lid4_vordering none 835 = 835 := by
  decide

/-! ### Betaling zonder mededeling aan de hoofdschuldenaar (art. 7:867) -/

/-- Art. 7:867: de borg is nagekomen zonder de hoofdschuldenaar daarvan mededeling te doen, en de hoofdschuldenaar heeft daarna zelf de schuldeiser betaald. Dan kan hij tegenover de borg volstaan met overdracht van zijn vordering wegens onverschuldigde betaling op de schuldeiser. `zonderMededeling` en `hoofdBetaaldDaarna`: invoer. -/
@[artikel "7:867"]
def art7_867_volstaan (zonderMededeling hoofdBetaaldDaarna : Bool) : Bool :=
  zonderMededeling && hoofdBetaaldDaarna

/-- Art. 7:867 met art. 6:203: de overgedragen vordering is de terugvordering van wat de hoofdschuldenaar onverschuldigd betaalde: zonder rechtsgrond, want de borg had al voldaan. `betaald`: wat hij aan de schuldeiser betaalde. -/
@[artikel "7:867", artikel "6:203" 1]
def art7_867_overdracht (volstaan : Bool) (betaald : Nat) : Option PrestatieZonderRechtsgrond :=
  if volstaan then art6_203_terugvordering false (.geldsom betaald) else none

/-- **De hoofdschuldenaar kan alleen volstaan met overdracht als de borg zonder mededeling voldeed en hij daarna zelf betaalde. Dan draagt hij de terugvordering van zijn betaling over.** -/
@[artikel "7:867", artikel "6:203" 1]
theorem art7_867_stel :
    art7_867_volstaan true true = true ∧ art7_867_volstaan false true = false ∧
    art7_867_volstaan true false = false ∧
    art7_867_overdracht true 800 = some (.geldsom 800) ∧ art7_867_overdracht false 800 = none := by
  decide

/-! ### De verweermiddelen van de hoofdschuldenaar (art. 7:868) -/

/-- Art. 7:868: de hoofdschuldenaar die krachtens art. 6:10 is aangesproken, kan de verweermiddelen die hij op het tijdstip van het ontstaan van de verhaalsvordering jegens de schuldeiser had, ook tegen de borg inroepen. Leden 2 en 4 van art. 6:11 zijn van overeenkomstige toepassing. `aangesproken`: invoer; een hoofdschuldenaar die niet krachtens art. 6:10 is aangesproken, heeft het verweer tegen de borg niet. `afwijkendeRegel`: lid 4. `bijOntstaanBeschikbaar`: het verweer was er op dat moment (ook een voltooide verjaring, zie de afdelingsdoc). `laterDoorHandelingMetOfJegensAangesprokene`: lid 2. De verjaring van lid 3 is niet van toepassing; daarom staat die uit. -/
@[artikel "7:868", artikel "6:11" 1, artikel "6:11" 2, artikel "6:11" 4]
def art7_868_verweer (aangesproken : Bool) (afwijkendeRegel : Option Bool) (bijOntstaanBeschikbaar laterDoorHandelingMetOfJegensAangesprokene : Bool) : Bool :=
  aangesproken && art6_11_verweer afwijkendeRegel bijOntstaanBeschikbaar laterDoorHandelingMetOfJegensAangesprokene false true

/-- **Alleen een aangesproken hoofdschuldenaar kan tegen de borg het verweer inroepen dat hij bij het ontstaan van de verhaalsvordering had, tenzij het later uit een handeling van de schuldeiser met of jegens hem is ontstaan. Een afwijkende regel tussen hen gaat voor.** -/
@[artikel "7:868", artikel "6:11" 1, artikel "6:11" 2, artikel "6:11" 4]
theorem art7_868_stel :
    art7_868_verweer true none true false = true ∧ art7_868_verweer true none false false = false ∧
    art7_868_verweer true none true true = false ∧ art7_868_verweer true (some true) false true = true ∧
    art7_868_verweer true (some false) true false = false ∧
    art7_868_verweer false none true false = false := by
  decide

/-! ### Omslag van het onverhaalbare deel (art. 7:869) -/

/-- Art. 7:869: de borg te wiens laste de schuld is gedelgd, kan met overeenkomstige toepassing van art. 6:152 het onverhaalbaar gebleken gedeelte omslaan over zich zelf, zijn medeborgen en de niet-schuldenaren die voor de verbintenis aansprakelijk waren. `onvoldaan`: het deel van zijn verhaal dat niet verhaald kon worden (invoer). `eigenAansprakelijk` en `anderen`: waarvoor de borg en elk ander bij de voldoening aansprakelijk waren, en wat op elk verhaalbaar was (art. 6:152 lid 1 en 2). Dit is wat van elk ander te vorderen is. -/
@[artikel "7:869", artikel "6:152" 1, artikel "6:152" 2]
def art7_869_vorderbaar (onvoldaan eigenAansprakelijk : Nat) (anderen : List MedeZekerheidsgever) : List Nat :=
  art6_152_omslag onvoldaan eigenAansprakelijk anderen

/-- Art. 7:869 met art. 6:152 lid 1 en 2: het deel dat de borg zelf draagt, is wat na de omslag overblijft. -/
@[artikel "7:869", artikel "6:152" 1, artikel "6:152" 2]
def art7_869_eigenDeel (onvoldaan eigenAansprakelijk : Nat) (anderen : List MedeZekerheidsgever) : Nat :=
  onvoldaan - (art7_869_vorderbaar onvoldaan eigenAansprakelijk anderen).sum

/-- Art. 7:869 met art. 6:152 lid 3: wat iemand bijdroeg, kan hij later alsnog terugvragen van wie niets bood. `bijgedragen` en `teruggehaald`: invoer. Leeskeuze: wat nog openstaat is `bijgedragen - teruggehaald` per persoon (in de natuurlijke getallen: 0 als er meer is teruggehaald dan bijgedragen; de lijsten moeten even lang zijn, anders valt het eind weg). De tekst noemt alleen het bijgedragene; dat eerder teruggehaalde bedragen ervan af gaan, is een lezing, zodat niet twee keer wordt teruggevorderd. Andere lezing: lid 3 geeft het volle bijgedragene, ongeacht wat al is teruggehaald; dan telt `teruggehaald` hier niet mee. -/
@[artikel "7:869", artikel "6:152" 3]
def art7_869_terug (bijgedragen teruggehaald : List Nat) : List Nat :=
  art6_152_lid3_terug bijgedragen teruggehaald

/-- **De borg draagt van het onverhaalbare deel wat de anderen niet kunnen opbrengen, en de anderen niet meer dan wat van hen te halen was. Wat overblijft, blijft bij hem.** -/
@[artikel "7:869", artikel "6:152" 1, artikel "6:152" 2]
theorem art7_869_stel :
    art7_869_vorderbaar 90000 100000 [⟨50000, 50000⟩] = [30000] ∧
    art7_869_vorderbaar 90000 100000 [⟨50000, 20000⟩] = [20000] ∧
    art7_869_eigenDeel 90000 100000 [⟨50000, 50000⟩] = 60000 ∧
    art7_869_eigenDeel 90000 100000 [⟨50000, 20000⟩] = 70000 := by
  decide

/-- **Wie meebetaalde aan wat eerst niet te verhalen was, kan dat later alsnog terugvragen van wie toen geen verhaal bood, voor zover hij het nog niet terug heeft.** -/
@[artikel "7:869", artikel "6:152" 3]
theorem art7_869_terug_stel :
    art7_869_terug [30000] [0] = [30000] ∧ art7_869_terug [30000] [30000] = [0] := by
  decide

/-! ### De achterborg (art. 7:870) -/

/-- Art. 7:870: de achterborg die de verbintenis van de borg is nagekomen, kan ten behoeve van zichzelf het verhaal uitoefenen dat de borg, als hij zelf de verbintenis was nagekomen, zou hebben gehad jegens de hoofdschuldenaar, of jegens medeborgen of niet-schuldenaren. `nagekomen`: de achterborg heeft de verbintenis van de borg nagekomen. `verhaalVanBorg`: wat de borg dan zou hebben gehad, uit art. 7:866 (leden 1 en 2), art. 7:869 of art. 6:10 bij medeborgen (invoer). De achterborg krijgt niet meer dan de borg. -/
@[artikel "7:870"]
def art7_870_verhaal (nagekomen : Bool) (verhaalVanBorg : Nat) : Nat :=
  if nagekomen then verhaalVanBorg else 0

/-- **De achterborg krijgt wat de borg zou hebben gekregen, niet meer, en niets als hij de verbintenis van de borg niet nakwam. Personele kosten van de borg verhaalt hij niet.** -/
@[artikel "7:870", artikel "7:866" 2]
theorem art7_870_stel :
    art7_870_verhaal true (art7_866_lid1_vordering 800 0 (art7_866_lid2_kostenVerhaalbaar 15 true false) 1000) = 800 ∧
    art7_870_verhaal true (art7_866_lid1_vordering 800 0 (art7_866_lid2_kostenVerhaalbaar 15 false false) 1000) = 815 ∧
    art7_870_verhaal false 815 = 0 := by
  decide

end Wetgeving.BurgerlijkWetboek
