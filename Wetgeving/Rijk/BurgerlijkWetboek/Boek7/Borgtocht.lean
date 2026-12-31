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

Koppelingen. De hoofdelijkheid van de borg met de hoofdschuldenaar is art. 6:6 (`art6_6_verdeling`); art. 7:850 lid 3 maakt die bepalingen van toepassing, dus ook art. 6:7 lid 2 (`art6_7_restMedeschuld`) en art. 6:9 lid 1 en 2 (`art6_9_medeschuldenaar`). Het verzuim (art. 6:81–6:83, `Tekortkoming`, `Ingebrekestelling`), de rente (art. 6:119, `art6_119_rente`), de schadeplicht (art. 6:74, `Tekortkoming.schadeplichtig`) en de opschorting (art. 6:52 en 6:262–6:263, `Opschortingsgrond`) komen uit de bestaande regels. Ook de verjaring (art. 3:52 en 3:319 e.v.) en de vernietiging (art. 3:49 e.v.) komen daar vandaan. Het verhaal van de borg (art. 6:10 en 6:12) gebruiken art. 7:866 en 7:869; die staan in afdeling 3.

Bedragen in centen; een percentage is naar beneden afgerond. Open normen ("redelijk", "tijdig", "voldoende bepaalbaar", de kosten) zijn invoer. Een lid zonder regel heeft een docstring met de reden. Tijden zijn hele dagen, zoals in `Tekortkoming`.

Leeskeuzes, op één plek:
- Art. 7:850 lid 3: de verdeling tussen borg en hoofdschuldenaar is hoofdelijk (art. 6:6), tenzij een afwijking uit de titel of een andere rechtshandeling anders bepaalt (`afwijkendeVerdeling`). De tekst zegt "voor zover daarvan in deze titel niet wordt afgeweken"; of een afwijking buiten de titel voorgaat, volgt uit art. 6:6 lid 2 en 3.
- Art. 7:851 lid 1: de borgverplichting bestaat op een dag alleen als de hoofdverbintenis er op die dag is en de borgtocht niet teniet is (art. 7:853). De hoofdverbintenis is invoer.
- Art. 7:852 lid 2: de borg schort op gedurende de termijn, de dag van stellen en de laatste dag inbegrepen. De hoofdschuldenaar is bevoegd zolang de vernietigingsgrond niet is verjaard (art. 3:52, `Vernietigingsgrond.laatsteDag`). Bevestiging en keuzetermijn (art. 3:54–3:55) zijn hier niet verwerkt. Leeskeuze: "bevoegd om ... een beroep op een vernietigingsgrond te doen" is het zwaard, de vordering of de verklaring, en dat verjaart. Art. 3:51 lid 3 laat het verweer "te allen tijde" toe, en dat blijft na verjaring (`art3_51_schild`). De termijn van lid 2 geldt "ter uitoefening van die bevoegdheid", en een verweer krijgt geen termijn. Andere lezing: ook na verjaring schort de borg op binnen de termijn, zolang de hoofdschuldenaar zich ter afwering kan beroepen. Zie `art7_852_lid2_verweerBlijft`.
- Art. 7:853: "voltooiing van de verjaring" is de dag ná de laatste dag van de termijn. De laatste dag komt van `Vordering.laatsteDag` of `verjaringMet` (met stuiting), in Boek 3.
- Art. 7:854: de schadeplicht is die van art. 6:74 (`Tekortkoming.schadeplichtig`). De vorm in geld (art. 6:103) blijft buiten beschouwing.
- Art. 7:855 lid 1: "tekort geschoten" is: de prestatie is opeisbaar (de dag zelf telt mee) en op die dag niet verricht. Toerekening en verzuim doen er niet aan af. Overmacht maakt de hoofdschuldenaar dus ook tekort. De tekst zegt dat niet uitdrukkelijk. Leeskeuze: die tekortkoming is die van art. 6:74 lid 1, dat haar van de toerekening scheidt. Schuldeisersverzuim van de hoofdschuldenaar (art. 6:58) doet er ook niet aan af: hij is dan tekort, maar niet in verzuim (art. 6:61). Andere lezing: art. 6:80 lid 1 laat de gevolgen van niet-nakoming al vóór de opeisbaarheid intreden (een mededeling dat hij zal tekortschieten, of vrees na een schriftelijke aanmaning). Dan is de hoofdschuldenaar tekort vanaf die dag (`Tekortkoming.vervroegd`), en is de borg eerder vorderbaar. De regel volgt de eerste lezing.
- Art. 7:855 lid 2: "overeenkomstig artikel 82" betekent een ingebrekestelling die verzuim geeft (`verzuimVanaf`). "Tegelijkertijd" is de dag waarop de ingebrekestelling werkt (`bezorgdOp`). "Doen" is hier de dag waarop de borg de mededeling ontvangt (`borgMedeOp`), want een mededeling werkt pas als zij bereikt (art. 3:37 lid 3). Andere lezing: de dag waarop de schuldeiser haar verzendt; dan telt een mededeling die de borg later ontvangt wel.
- Art. 7:856 lid 1: "over het tijdvak dat hijzelf in verzuim is, tenzij de hoofdschuldenaar krachtens artikel 83 onder b van Boek 6 in verzuim is". Dan telt ook het verzuim van de hoofdschuldenaar mee, en dat is het verzuim van art. 6:81 met zijn voorwaarden: toerekenbaar, prestatie nog openstaand, niet blijvend onmogelijk, en geen schuldeisersverzuim op die dag (art. 6:61 lid 2). Dat is `hoofdVerzuim83b`. De borg betaalt rente vanaf het eerste van beide (`eerste`). Leeskeuze: het schuldeisersverzuim van de hoofdschuldenaar reikt niet tot het eigen tijdvak van de borg, want art. 6:61 gaat over de schuldenaar van de eigen verbintenis, en de tekst koppelt alleen art. 83 onder b. Andere lezing: de borg is met de hoofdschuldenaar verbonden, dus stopt diens schuldeisersverzuim ook zijn eigen verzuim, en valt rente over die dagen weg. Beperking: het eigen tijdvak (`Tekortkoming.eersteVerzuimdag`) houdt geen rekening met schuldeisersverzuim of blijvende onmogelijkheid van de borg zelf. Art. 6:119 gaat daar ook van uit (`art6_119_overVerzuim`), en de regel neemt aan dat de borgverbintenis die niet heeft.
- Art. 7:856 lid 2: "tijdig" betekent dat de mededeling vóór de dag van de kosten is gedaan. Op dezelfde dag is het te laat.

Niet uitgewerkt in afdeling 1: het bedrag van de kosten (`kosten` is invoer), de hoofdsom van de rente (invoer), en de stuiting van de verjaring van de hoofdvordering (invoer, als resultaat van `verjaringMet`).

Afdeling 2 (art. 7:857–7:864), leeskeuzes:
- Art. 7:857: de uitzondering vraagt vier feiten tegelijk: een nv of bv, de borg als bestuurder, de meerderheid der aandelen alleen of met medebestuurders, en de normale uitoefening van het bedrijf van die vennootschap. Dan geldt de afdeling niet. Een stichting, of een bv zonder meerderheid, valt wel binnen de afdeling.
- Art. 7:858 lid 2: "ongeacht dit maximum" is gelezen als "ook als er een maximum is": rente en kosten komen bovenop het gekapte bedrag. Zonder geldige borgtocht (lid 1) vordert niemand er rente of kosten over. Andere lezing: ook bij nietigheid blijven rente en kosten verschuldigd. De rente loopt over de hoofdsom na het maximum, want dat is wat de borg werkelijk schuldig is.
- Art. 7:861 lid 1, onder b: "na vijf jaren" is vanaf de dag `jarenLater aangegaan 5`, en die dag zelf telt mee. Andere lezing: pas de dag erna. Boek 3 rekent een termijn van vijf jaar zo dat de vijfde verjaardag de laatste dag is (`Verjaringstermijn.laatsteDag` in `Boek3/Verjaring.lean`), en dat steunt die andere lezing. De ATW-regel over het tellen van jaren is niet gecontroleerd; de tekst staat niet in bw-bron. Het recht van opzegging is dat van de borg ("kan").
- Art. 7:861 lid 2: "reeds ontstaan" is vóór de dag van opzegging. Een verbintenis die op die dag ontstaat, telt niet mee.
- Art. 7:861 lid 4: "nadat" is op een dag vóór die van de rechtshandeling. Op dezelfde dag telt het niet.
- Art. 7:862, onder b: "met het oog op diens mogelijke subrogatie" wordt op het moment van de voldoening gelezen: de grond van art. 6:150 is die van dat moment (`gaatOver`), en het beding is gemaakt bij het aangaan. Andere lezing: de mogelijkheid van subrogatie op het moment van het beding telt. Dan hoort de grond bij dat moment, ook als zij bij de voldoening is weggevallen.
- Art. 7:863: "met een andere inhoud" is een eis; een overeenkomst met dezelfde inhoud valt er niet onder.
- Art. 7:864 lid 1, eerste zin: wat de afdeling de opdrachtgever als borg zou hebben belet, is invoer (`geblokkeerd`). Een voorbeeld rekent het uit met art. 7:858 lid 1. Dat is het effect van de hele afdeling; wat de opdrachtnemer verder terugkrijgt, volgt uit andere regels en is hier niet gemodelleerd.
- Art. 7:864 lid 1, tweede zin: de opzegging van art. 7:861 geldt onder dezelfde voorwaarden als de eerste zin (`geldt`). Gekozen is de naaste lezing: de tweede zin volgt op die voorwaarden in hetzelfde lid. Andere lezing: de tweede zin staat op zichzelf en geldt ook als de opdrachtgever geen persoon onder art. 7:857 is, of geen opdracht voor rekening. Open: lid 2 laat afwijken "van het eerste lid", en dat lid bevat ook de tweede zin. Of een geldige afwijking ook de opzegging uit de tweede zin wegneemt, is hier niet gemodelleerd.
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

/-- Art. 7:850 lid 3 met art. 6:7 lid 2: nakoming door de hoofdschuldenaar bevrijdt ook de borg, voor het voldane. Wat overblijft, is wat de borg nog verschuldigd is. -/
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

/-- Art. 7:852 lid 2: is de hoofdschuldenaar bevoegd een vernietigingsgrond in te roepen, en is hem door de borg of de schuldeiser een redelijke termijn gesteld, dan is de borg "gedurende die termijn" bevoegd op te schorten. `grond`: de vernietigingsgrond (art. 3:49 e.v., `Vernietigingsgrond`), of `none`. Bevoegd op dag `op` is de hoofdschuldenaar als die grond niet is verjaard (art. 3:52, `Vernietigingsgrond.laatsteDag`). `termijnGesteld` en `redelijk` zijn invoer; de termijn loopt van `van` tot en met `tot`. -/
@[artikel "7:852" 2]
def art7_852_lid2_schorten (grond : Option Vernietigingsgrond) (termijnGesteld redelijk : Bool) (van tot op : Dag) : Bool :=
  grond.any (fun g => !isVerjaard g.laatsteDag op) && termijnGesteld && redelijk && decide (van ≤ op) && decide (op ≤ tot)

/-- **De borg schort alleen op binnen de termijn. Zonder een redelijke termijn, of zonder grond, schort hij niet op.** -/
theorem art7_852_lid2_termijn :
    art7_852_lid2_schorten (some (.bedrogDwalingOfBenadeling none)) true true 10 20 10 = true ∧
    art7_852_lid2_schorten (some (.bedrogDwalingOfBenadeling none)) true true 10 20 20 = true ∧
    art7_852_lid2_schorten (some (.bedrogDwalingOfBenadeling none)) true true 10 20 21 = false ∧
    art7_852_lid2_schorten (some (.bedrogDwalingOfBenadeling none)) true true 10 20 9 = false ∧
    art7_852_lid2_schorten (some (.bedrogDwalingOfBenadeling none)) true false 10 20 15 = false ∧
    art7_852_lid2_schorten none true true 10 20 15 = false := by decide

/-- **Is de vernietigingsgrond verjaard, dan schort de borg niet meer op, ook niet binnen de termijn.** -/
theorem art7_852_lid2_verjaard (g : Vernietigingsgrond) (e van tot op : Dag) (h : g.laatsteDag = some e) (hop : e < op) :
    art7_852_lid2_schorten (some g) true true van tot op = false := by
  simp [art7_852_lid2_schorten, h, isVerjaard, hop]

/-- **Na verjaring blijft alleen het verweer over (art. 3:51 lid 3): de borg schort dan niet meer op, maar de hoofdschuldenaar kan zich nog ter afwering beroepen.** Dat past bij de leeskeuze: lid 2 gaat over het zwaard, dat de termijn krijgt om uit te oefenen. -/
@[artikel "7:852" 2, artikel "3:51" 3]
theorem art7_852_lid2_verweerBlijft (g : Vernietigingsgrond) (e van tot op : Dag) (h : g.laatsteDag = some e) (hop : e < op)
    (ha : ∀ d, g ≠ .bedreigingOfMisbruik d) :
    art7_852_lid2_schorten (some g) true true van tot op = false ∧
      Vernietigingspoging.slaagt { weg := .verweer, grond := g, op := op } = true :=
  ⟨art7_852_lid2_verjaard g e van tot op h hop, (art3_51_schild g op e h hop ha).2.2⟩

/-- Art. 7:852 lid 3: "Zolang de hoofdschuldenaar bevoegdelijk de nakoming van zijn verbintenis jegens de schuldeiser opschort, is ook de borg bevoegd de nakoming van zijn verbintenis op te schorten." Dat is dezelfde grond en hetzelfde beletsel als bij de hoofdschuldenaar (art. 6:52, 6:262–6:263, `Opschortingsgrond.magOpschorten`). -/
@[artikel "7:852" 3]
def art7_852_lid3_schorten (hoofdGrond : Opschortingsgrond) (hoofdBeletsel : Opschortingsbeletsel) : Bool :=
  hoofdGrond.magOpschorten hoofdBeletsel

/-- **De borg mag pas opschorten als de hoofdschuldenaar dat bevoegdelijk mag.** Schuldeisersverzuim, of een vordering zonder samenhang, laat ook de borg niet opschorten. -/
theorem art7_852_lid3_meeOpschorten :
    art7_852_lid3_schorten (.algemeen true true) {} = true ∧
    art7_852_lid3_schorten (.algemeen true true) { schuldeisersverzuim := true } = false ∧
    art7_852_lid3_schorten (.algemeen true false) {} = false := by decide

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

/-- Art. 7:854: "Strekt de verbintenis van de hoofdschuldenaar tot iets anders dan tot betaling van een geldsom, dan geldt de borgtocht voor de vordering tot schadevergoeding in geld, verschuldigd op grond van niet-nakoming van die verbintenis, tenzij uitdrukkelijk anders is bedongen." De schadeplicht is die van art. 6:74 (`Tekortkoming.schadeplichtig`); de vorm in geld (art. 6:103) blijft buiten beschouwing. Bij een geldsom zegt dit artikel niets. -/
@[artikel "7:854"]
def art7_854_dekt (t : Tekortkoming) (d : Dag) (geldsom uitdrukkelijkAnders : Bool) : Bool :=
  !geldsom && !uitdrukkelijkAnders && t.schadeplichtig d

/-- **Bij een niet-geldsom verbintenis dekt de borgtocht de schade wegens niet-nakoming, tenzij uitdrukkelijk anders is bedongen. Een geldsom valt hier niet onder, en schade zonder toerekening (overmacht) ook niet.** -/
theorem art7_854_schade :
    art7_854_dekt { opeisbaar := 10, oorzaak := { schuld := true }, gronden := [.termijn 9] } 12 false false = true ∧
    art7_854_dekt { opeisbaar := 10, oorzaak := { schuld := true }, gronden := [.termijn 9] } 12 true false = false ∧
    art7_854_dekt { opeisbaar := 10, oorzaak := { schuld := true }, gronden := [.termijn 9] } 12 false true = false ∧
    art7_854_dekt { opeisbaar := 10, gronden := [.termijn 9] } 12 false false = false := by decide

/-! ### Pas na tekortkoming, en de mededeling aan de borg (art. 7:855) -/

/-- Art. 7:855 lid 1: "De borg is niet gehouden tot nakoming voordat de hoofdschuldenaar in de nakoming van zijn verbintenis is tekort geschoten." Tekort op dag `d`: de prestatie is opeisbaar (de dag zelf telt mee) en op die dag nog niet verricht (`Tekortkoming.openstaand`). Toerekening (art. 6:75 e.v.) en verzuim (art. 6:81) doen er niet aan af: de tekst zegt "tekort geschoten", niet "in verzuim". Art. 6:74 lid 1 scheidt de tekortkoming al van de toerekening. -/
@[artikel "7:855" 1]
def art7_855_lid1_vorderbaar (t : Tekortkoming) (d : Dag) : Bool :=
  decide (t.opeisbaar ≤ d) && t.openstaand d

/-- **De borg is niet vorderbaar vóór de tekortkoming van de hoofdschuldenaar, en niet meer als die alsnog nakomt.** -/
theorem art7_855_lid1_tekort :
    art7_855_lid1_vorderbaar { opeisbaar := 10 } 9 = false ∧
    art7_855_lid1_vorderbaar { opeisbaar := 10 } 10 = true ∧
    art7_855_lid1_vorderbaar { opeisbaar := 10, nagekomen := some 10 } 10 = false := by decide

/-- De dag waarop de ingebrekestelling werkt (art. 3:37 lid 3, `Bezorging.werktOp`). -/
def Ingebrekestelling.bezorgdOp : Ingebrekestelling → Option Dag
  | .aanmaning _ b _ _ | .aansprakelijkstelling _ b _ _ => b.werktOp

/-- Art. 7:855 lid 2: de schuldeiser die de hoofdschuldenaar "overeenkomstig artikel 82 van Boek 6 in gebreke stelt, is verplicht hiervan tegelijkertijd de borg mededeling te doen". `i` is die ingebrekestelling; één die verzuim geeft (`verzuimVanaf`) is overeenkomstig art. 6:82. "Tegelijkertijd" is op dagniveau de dag waarop zij werkt (`bezorgdOp`). `borgMedeOp`: de dag waarop de borg de mededeling kreeg. Is er geen ingebrekestelling volgens art. 6:82, dan is er geen plicht. -/
@[artikel "7:855" 2]
def art7_855_lid2_voldaan (i : Ingebrekestelling) (borgMedeOp : Option Dag) : Bool :=
  match i.verzuimVanaf, i.bezorgdOp with
  | some _, some d => borgMedeOp == some d
  | _, _ => true

/-- **De schuldeiser moet de borg dezelfde dag informeren als de ingebrekestelling werkt; een mondelinge aanmaning brengt die plicht niet mee.** -/
theorem art7_855_lid2_mededeling :
    let i := Ingebrekestelling.aansprakelijkstelling .schriftelijk ⟨some 10, 10, false, none⟩ true false
    art7_855_lid2_voldaan i (some 10) = true ∧ art7_855_lid2_voldaan i (some 11) = false ∧
    art7_855_lid2_voldaan i none = false ∧
    art7_855_lid2_voldaan (.aansprakelijkstelling .mondeling ⟨some 10, 10, false, none⟩ true false) none = true := by
  decide

/-! ### Rente en kosten (art. 7:856) -/

/-- Art. 7:856 lid 1, uitzondering: de hoofdschuldenaar is krachtens art. 6:83 onder b in verzuim, zonder ingebrekestelling, als zijn verbintenis uit onrechtmatige daad voortvloeit of strekt tot schadevergoeding van art. 6:74 lid 1 en zij niet terstond is nagekomen (`Verzuimgrond.schadevergoeding`). Dat is verzuim van art. 6:81, dus met zijn voorwaarden: de tekortkoming is toerekenbaar, de prestatie staat op die dag nog open, nakoming is niet blijvend onmogelijk, en de schuldeiser is die dag niet zelf in verzuim (art. 6:61 lid 2). Dat toetst `Tekortkoming.inVerzuim` met die ene grond. Het begin is de eerste dag waarop dat verzuim geldt. -/
@[artikel "7:856" 1]
def hoofdVerzuim83b (hoofd : Tekortkoming) : Option Dag :=
  hoofd.gronden.foldr (fun g r => match g with
    | .schadevergoeding _ =>
      eerste ((hoofd.begin_ g).filter fun b => ({ hoofd with gronden := [g] } : Tekortkoming).inVerzuim b) r
    | _ => r) none

/-- Art. 7:856 lid 1: de borg is rente verschuldigd "over het tijdvak dat hijzelf in verzuim is", tenzij de hoofdschuldenaar krachtens art. 6:83 onder b in verzuim is; dan telt ook dat tijdvak mee. Het begin is het eerste van beide (`eerste`). -/
@[artikel "7:856" 1]
def art7_856_lid1_renteVanaf (borg hoofd : Tekortkoming) : Option Dag :=
  eerste borg.eersteVerzuimdag (hoofdVerzuim83b hoofd)

/-- Art. 7:856 lid 1: de wettelijke rente over de hoofdsom van de borg (art. 6:119 lid 1, `art6_119_rente`), van het begin uit `art7_856_lid1_renteVanaf` tot en met de dag `tot`. Zonder begin is er geen rente. -/
@[artikel "7:856" 1]
def art7_856_lid1_rente (voet : Dag → Nat) (hoofdsom : Nat) (borg hoofd : Tekortkoming) (tot : Dag) : Nat :=
  match art7_856_lid1_renteVanaf borg hoofd with
  | some van => art6_119_rente voet hoofdsom van tot
  | none => 0

/-- **De borg betaalt rente vanaf zijn eigen verzuim, of eerder als de hoofdschuldenaar krachtens art. 6:83 onder b in verzuim is. Is de hoofdschuldenaar op een andere grond in verzuim, dan telt zijn tijdvak niet mee.** -/
theorem art7_856_lid1_renteVanaf_stel :
    art7_856_lid1_renteVanaf { opeisbaar := 10, oorzaak := { schuld := true }, gronden := [.termijn 9] }
        { opeisbaar := 0, oorzaak := { schuld := true }, gronden := [.schadevergoeding 4] } = some 4 ∧
    art7_856_lid1_renteVanaf { opeisbaar := 10, oorzaak := { schuld := true }, gronden := [.termijn 9] }
        { opeisbaar := 0, oorzaak := { schuld := true }, gronden := [.termijn 4] } = some 10 ∧
    art7_856_lid1_renteVanaf { opeisbaar := 10 }
        { opeisbaar := 0, oorzaak := { schuld := true }, gronden := [.schadevergoeding 4] } = some 4 ∧
    art7_856_lid1_renteVanaf { opeisbaar := 10 }
        { opeisbaar := 0, oorzaak := { schuld := true }, gronden := [.termijn 4] } = none := by
  decide

/-- **Een schadevergoedingsverzuim van de hoofdschuldenaar telt niet mee als zijn schuldeiser op die dag zelf in verzuim is, of als nakoming blijvend onmogelijk is (art. 6:61 lid 2, 6:81). Is het schuldeisersverzuim eerder geëindigd, dan telt het verzuim wel.** -/
@[artikel "7:856" 1, artikel "6:61" 2, artikel "6:83"]
theorem art7_856_lid1_hoofdVerzuimVoorwaarden :
    art7_856_lid1_renteVanaf { opeisbaar := 10 }
        { opeisbaar := 0, oorzaak := { schuld := true }, gronden := [.schadevergoeding 4],
          schuldeiser := some ⟨.verhindering true true, 2, none⟩ } = none ∧
    art7_856_lid1_renteVanaf { opeisbaar := 10 }
        { opeisbaar := 0, oorzaak := { schuld := true }, gronden := [.schadevergoeding 4],
          schuldeiser := some ⟨.verhindering true true, 2, some 3⟩ } = some 4 ∧
    art7_856_lid1_renteVanaf { opeisbaar := 10 }
        { opeisbaar := 0, oorzaak := { schuld := true }, gronden := [.schadevergoeding 4],
          onmogelijk := some { sinds := 4 } } = none := by
  decide

/-- **De rente van de borg is die van art. 6:119 over het tijdvak van art. 7:856, en nul zonder tijdvak.** -/
theorem art7_856_lid1_rente_bedrag (voet : Dag → Nat) (hoofdsom tot : Nat) :
    art7_856_lid1_rente voet hoofdsom { opeisbaar := 10, oorzaak := { schuld := true }, gronden := [.termijn 9] }
        { opeisbaar := 0, oorzaak := { schuld := true }, gronden := [.schadevergoeding 4] } tot =
      art6_119_rente voet hoofdsom 4 tot ∧
    art7_856_lid1_rente voet hoofdsom { opeisbaar := 10 }
        { opeisbaar := 0, oorzaak := { schuld := true }, gronden := [.termijn 4] } tot = 0 :=
  ⟨rfl, rfl⟩

/-- Art. 7:856 lid 2: de borg is gehouden de kosten van rechtsvervolging van de hoofdschuldenaar te vergoeden, "indien hij tijdig door mededeling van het voornemen tot rechtsvervolging in de gelegenheid is gesteld deze kosten te voorkomen". Tijdig: de mededeling is gedaan vóór de dag waarop de kosten zijn gemaakt (`kostenOp`); op dezelfde dag is het te laat. `kosten` is invoer. -/
@[artikel "7:856" 2]
def art7_856_lid2_kosten (kosten : Nat) (mededelingOp : Option Dag) (kostenOp : Dag) : Nat :=
  if mededelingOp.any (· < kostenOp) then kosten else 0

/-- **De borg betaalt de kosten alleen als hij vóór die kosten is gewaarschuwd. Op dezelfde dag, of helemaal niet, betaalt hij niets.** -/
theorem art7_856_lid2_tijdig :
    art7_856_lid2_kosten 500 (some 3) 5 = 500 ∧ art7_856_lid2_kosten 500 (some 5) 5 = 0 ∧
    art7_856_lid2_kosten 500 none 5 = 0 := by decide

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

/-- Art. 7:858 lid 1: is het bedrag van de verbintenis van de hoofdschuldenaar op het aangaan niet vast, dan is de borgtocht slechts geldig voor zover een in geld uitgedrukt maximum is overeengekomen (`maximum`, in centen). `vastBedrag` is invoer. -/
@[artikel "7:858" 1]
def art7_858_lid1_geldig (vastBedrag : Bool) (maximum : Option Nat) : Bool :=
  vastBedrag || maximum.isSome

/-- Art. 7:858 lid 1: het deel van de hoofdsom waarvoor de borg geldig instaat. Bij een vast bedrag de hele hoofdsom; anders het maximum, en zonder maximum niets. -/
@[artikel "7:858" 1]
def art7_858_lid1_hoofdsom (vastBedrag : Bool) (maximum : Option Nat) (hoofdsom : Nat) : Nat :=
  if vastBedrag then hoofdsom else match maximum with
    | some m => min m hoofdsom
    | none => 0

/-- Art. 7:858 lid 2: rente en kosten, verschuldigd volgens art. 7:856, "kunnen ongeacht dit maximum worden gevorderd". Leeskeuze: "ongeacht dit maximum" is gelezen als "ook als er een maximum is", dus zij komen bovenop het deel van lid 1. Bij een borgtocht die niet geldig is (lid 1) geeft de regel nul; de andere lezing, dat rente en kosten ook dan verschuldigd blijven, staat in de moduledoc. `rente` en `kosten` komen uit art. 7:856 lid 1 en lid 2. -/
@[artikel "7:858" 2]
def art7_858_lid2_vordering (vastBedrag : Bool) (maximum : Option Nat) (hoofdsom rente kosten : Nat) : Nat :=
  if art7_858_lid1_geldig vastBedrag maximum then
    art7_858_lid1_hoofdsom vastBedrag maximum hoofdsom + rente + kosten
  else 0

/-- **Een niet-vast bedrag vraagt een in geld uitgedrukt maximum, en de borg staat niet in voor meer dan dat. Een vast bedrag heeft geen maximum nodig.** -/
theorem art7_858_lid1_maximum :
    art7_858_lid1_geldig false (some 500) = true ∧ art7_858_lid1_geldig false none = false ∧
    art7_858_lid1_geldig true none = true ∧
    art7_858_lid1_hoofdsom false (some 500) 800 = 500 ∧ art7_858_lid1_hoofdsom false (some 500) 300 = 300 ∧
    art7_858_lid1_hoofdsom false none 800 = 0 ∧ art7_858_lid1_hoofdsom true none 800 = 800 := by
  decide

/-- **Rente en kosten gaan buiten het maximum: bij 500 maximum, een hoofdsom van 800, 20 rente en 15 kosten is de vordering 535. Zonder geldig maximum vordert niemand er iets over.** -/
theorem art7_858_lid2_buitenMaximum :
    art7_858_lid2_vordering false (some 500) 800 20 15 = 535 ∧
    art7_858_lid2_vordering false none 800 20 15 = 0 ∧
    art7_858_lid2_vordering true none 800 20 15 = 835 := by
  decide

/-- **De rente van art. 7:856 loopt over het gekapte bedrag en komt bovenop het maximum: de vordering is het gekapte bedrag plus die rente.** -/
theorem art7_858_lid2_renteOverGekapt (voet : Dag → Nat) (m hoofdsom tot : Nat) (borg hoofd : Tekortkoming) :
    art7_858_lid2_vordering false (some m) hoofdsom
        (art7_856_lid1_rente voet (art7_858_lid1_hoofdsom false (some m) hoofdsom) borg hoofd tot) 0 =
      art7_858_lid1_hoofdsom false (some m) hoofdsom +
        art7_856_lid1_rente voet (art7_858_lid1_hoofdsom false (some m) hoofdsom) borg hoofd tot := by
  simp [art7_858_lid2_vordering, art7_858_lid1_geldig, art7_858_lid1_hoofdsom]

/-! ### Het bewijs (art. 7:859) -/

/-- Art. 7:859 lid 1: tegenover de borg wordt de borgtocht slechts bewezen door een door hem ondertekend geschrift. `ondertekend`: zo'n geschrift is er. -/
@[artikel "7:859" 1]
def art7_859_lid1_bewezen (ondertekend : Bool) : Bool := ondertekend

/-- Art. 7:859 lid 2: staat vast dat de borg de verbintenis van de hoofdschuldenaar geheel of gedeeltelijk is nagekomen, dan kan de borgtocht door alle middelen worden bewezen. `nagekomen`: die nakoming staat vast; `andersBewezen`: er is ander bewijs dan het geschrift. -/
@[artikel "7:859" 2]
def art7_859_lid2_alleMiddelen (nagekomen andersBewezen : Bool) : Bool := nagekomen && andersBewezen

/-- Art. 7:859 lid 3: voor het bewijs van de overeenkomst die tot het aangaan van de borgtocht verplicht, geldt dezelfde eis als lid 1, en bij nakoming dezelfde vrijheid als lid 2. -/
@[artikel "7:859" 3]
def art7_859_lid3_verplichting (ondertekend nagekomen andersBewezen : Bool) : Bool :=
  art7_859_lid1_bewezen ondertekend || art7_859_lid2_alleMiddelen nagekomen andersBewezen

/-- **Zonder geschrift is er geen bewijs tenzij de borg (ook gedeeltelijk) heeft nagekomen. Bij nakoming telt elk ander bewijs; zonder nakoming telt het niet, ook niet met een geschrift van iemand anders.** -/
theorem art7_859_bewijs :
    art7_859_lid1_bewezen true = true ∧
    art7_859_lid3_verplichting false false true = false ∧
    art7_859_lid3_verplichting false true true = true ∧
    art7_859_lid3_verplichting false true false = false ∧
    art7_859_lid3_verplichting true false false = true := by
  decide

/-! ### De voorwaarden van de borg (art. 7:860) -/

/-- Art. 7:860: een voorwaarde van de borgtocht. `zwaarderDanHoofd`: zij is bezwarender dan die waaronder de hoofdschuldenaar gebonden is (invoer). `betreftBewijs`: zij gaat over de wijze waarop tegenover de borg het bewijs van bestaan en omvang van de verbintenis van de hoofdschuldenaar kan worden geleverd. -/
structure BorgVoorwaarde where
  zwaarderDanHoofd : Bool
  betreftBewijs : Bool
  deriving DecidableEq, Repr

/-- Art. 7:860: de borg is aan een voorwaarde gebonden, tenzij zij bezwarender is dan die van de hoofdschuldenaar, en niet over het bewijs gaat. -/
@[artikel "7:860"]
def art7_860_gebonden (v : BorgVoorwaarde) : Bool := !v.zwaarderDanHoofd || v.betreftBewijs

/-- **Een zwaardere voorwaarde bindt de borg niet, behalve een over het bewijs van de hoofdverbintenis. Een voorwaarde die niet zwaarder is, bindt hem altijd.** -/
theorem art7_860_zwaarder :
    art7_860_gebonden ⟨true, false⟩ = false ∧ art7_860_gebonden ⟨true, true⟩ = true ∧
    art7_860_gebonden ⟨false, false⟩ = true ∧ art7_860_gebonden ⟨false, true⟩ = true := by
  decide

/-! ### Opzegging voor toekomstige verbintenissen (art. 7:861) -/

/-- Art. 7:861 lid 1: een borgtocht voor toekomstige verbintenissen (`zalKrijgen`) kan worden opgezegd: a. te allen tijde zonder bepaalde duur; b. na vijf jaren met bepaalde duur, gerekend vanaf de dag van aangaan (`aangegaan`); de vijfde verjaardag zelf telt mee. `opzegOp`: de dag van opzegging. Voor een bestaande verbintenis (`heeft`) geeft lid 1 geen recht. Leeskeuze: de vijfde verjaardag zelf telt mee; de andere lezing, pas de dag erna, staat in de moduledoc. De ATW-regel over het tellen van jaren is niet gecontroleerd (de tekst staat niet in bw-bron). -/
@[artikel "7:861" 1]
def art7_861_lid1_opzegbaar (b : Borgtocht) (bepaaldeDuur : Bool) (aangegaan opzegOp : Dag) : Bool :=
  match b.hoofd with
  | .heeft => false
  | .zalKrijgen => !bepaaldeDuur || decide (Kalender.jarenLater aangegaan 5 ≤ opzegOp)

/-- **Zonder bepaalde duur kan een borgtocht voor toekomstige verbintenissen altijd worden opgezegd; met bepaalde duur pas vanaf de vijfde verjaardag. Voor een bestaande verbintenis geeft lid 1 geen recht.** -/
theorem art7_861_lid1_opzegging (a o : Dag) :
    art7_861_lid1_opzegbaar { hoofd := .zalKrijgen } false a o = true ∧
    (art7_861_lid1_opzegbaar { hoofd := .zalKrijgen } true a o = true ↔ Kalender.jarenLater a 5 ≤ o) ∧
    art7_861_lid1_opzegbaar { hoofd := .heeft } true a o = false := by
  simp [art7_861_lid1_opzegbaar]

/-- Art. 7:861 lid 2: na de opzegging duurt de borgtocht voor de reeds ontstane verbintenissen voort. `opzegOp`: de dag van opzegging (`none`: niet opgezegd); `ontstaan`: de dag waarop de verbintenis ontstond. Reeds ontstaan is: vóór de dag van opzegging. -/
@[artikel "7:861" 2]
def art7_861_lid2_voortduur (opzegOp : Option Dag) (ontstaan : Dag) : Bool :=
  opzegOp.all fun d => decide (ontstaan < d)

/-- **Na de opzegging dekt de borgtocht wat al was ontstaan, niet wat later ontstaat. Op de dag van opzegging zelf is het niet meer reeds ontstaan.** -/
theorem art7_861_lid2_grens :
    art7_861_lid2_voortduur (some 10) 9 = true ∧ art7_861_lid2_voortduur (some 10) 10 = false ∧
    art7_861_lid2_voortduur none 50 = true := by
  decide

/-- Art. 7:861 lid 3: een borg is niet verbonden voor toekomstige schadevergoeding waarvoor de hoofdschuldenaar aansprakelijk is, voor zover de schuldeiser die schade door een redelijk toezicht had kunnen voorkomen. `toekomstig` en `schadeAansprakelijk`: invoer; `schade`: het bedrag; `voorkombaar`: het deel dat de schuldeiser had kunnen voorkomen (open norm: invoer). Het gebonden bedrag is wat overblijft. -/
@[artikel "7:861" 3]
def art7_861_lid3_gebonden (toekomstig schadeAansprakelijk : Bool) (schade voorkombaar : Nat) : Nat :=
  if toekomstig && schadeAansprakelijk then schade - voorkombaar else schade

/-- **De borg is niet gebonden voor het deel van toekomstige schade dat de schuldeiser door redelijk toezicht had kunnen voorkomen. Voor andere schade blijft hij gebonden.** -/
theorem art7_861_lid3_voorkombaar :
    art7_861_lid3_gebonden true true 100 30 = 70 ∧ art7_861_lid3_gebonden true true 100 150 = 0 ∧
    art7_861_lid3_gebonden true false 100 30 = 100 ∧ art7_861_lid3_gebonden false true 100 30 = 100 := by
  decide

/-- Art. 7:861 lid 4: een borg is niet verbonden voor toekomstige verbintenissen uit een rechtshandeling die de schuldeiser onverplicht heeft verricht, nadat hij bekend was geworden met omstandigheden die het verhaal op de hoofdschuldenaar aanmerkelijk verminderden, tenzij de borg uitdrukkelijk heeft ingestemd of de handeling geen uitstel kon lijden. `bekendOp`: de dag van die bekendheid (`none`: nooit); `verrichtOp`: de dag van de rechtshandeling. "Nadat" is: op een dag vóór die van de rechtshandeling. `toekomstigUitHandeling`, `onverplicht`, `ingestemd` en `geenUitstel` zijn invoer. -/
@[artikel "7:861" 4]
def art7_861_lid4_verbonden (toekomstigUitHandeling onverplicht : Bool) (bekendOp : Option Dag) (verrichtOp : Dag)
    (ingestemd geenUitstel : Bool) : Bool :=
  !(toekomstigUitHandeling && onverplicht && bekendOp.any (fun d => decide (d < verrichtOp)) &&
    !(ingestemd || geenUitstel))

/-- **Na bekendheid met minder verhaal, bij een onverplichte rechtshandeling, is de borg niet verbonden, tenzij hij heeft ingestemd of uitstel niet kon lijden. Op de dag van bekendheid zelf telt "nadat" niet.** -/
theorem art7_861_lid4_grenzen :
    art7_861_lid4_verbonden true true (some 5) 10 false false = false ∧
    art7_861_lid4_verbonden true true (some 5) 10 true false = true ∧
    art7_861_lid4_verbonden true true (some 5) 10 false true = true ∧
    art7_861_lid4_verbonden true true (some 10) 10 false false = true ∧
    art7_861_lid4_verbonden true true none 10 false false = true ∧
    art7_861_lid4_verbonden true false (some 5) 10 false false = true ∧
    art7_861_lid4_verbonden false true (some 5) 10 false false = true := by
  decide

/-! ### Niet ten nadele van de borg (art. 7:862) -/

/-- Art. 7:862, onder a: van de artikelen 852 tot en met 856 en 858 tot en met 861 kan niet ten nadele van de borg worden afgeweken. `artikel`: het nummer van de bepaling die wordt afgeweken (in Boek 7, titel 14); `tenNadeel`: de afwijking is ten nadele van de borg. -/
@[artikel "7:862"]
def art7_862_a_verboden (artikel : Nat) (tenNadeel : Bool) : Bool :=
  tenNadeel && ((decide (852 ≤ artikel) && decide (artikel ≤ 856)) || (decide (858 ≤ artikel) && decide (artikel ≤ 861)))

/-- **Van 851, 857 en 862 tot en met 864 kan wel worden afgeweken; van 852 tot en met 856 en 858 tot en met 861 niet ten nadele van de borg. Een afwijking die niet ten nadele is, mag altijd.** -/
theorem art7_862_a_lijst :
    art7_862_a_verboden 851 true = false ∧ art7_862_a_verboden 852 true = true ∧
    art7_862_a_verboden 856 true = true ∧ art7_862_a_verboden 857 true = false ∧
    art7_862_a_verboden 858 true = true ∧ art7_862_a_verboden 861 true = true ∧
    art7_862_a_verboden 862 true = false ∧ art7_862_a_verboden 864 true = false ∧
    art7_862_a_verboden 856 false = false := by
  decide

/-- Art. 7:862, onder b: ook de verplichtingen die de schuldeiser krachtens art. 6:154 jegens de borg heeft, mogen niet ten nadele van de borg worden afgeweken. `g`: de subrogatiegrond van art. 6:150, zoals die bij de voldoening geldt (`gaatOver` op dat moment); `bedingUitsluit`: een beding dat die plicht uitsluit. Leeskeuze: het beding is gemaakt bij het aangaan, de grond is die bij de voldoening. Die momenten kunnen verschillen; de regel neemt het moment van de voldoening. De andere lezing, dat de mogelijkheid van subrogatie op het moment van het beding telt, staat in de moduledoc. -/
@[artikel "7:862"]
def art7_862_b_verboden (g : Subrogatiegrond) (bedingUitsluit tenNadeel : Bool) : Bool :=
  bedingUitsluit && tenNadeel && g.gaatOver

/-- **Een beding dat de plicht van art. 6:154 uitsluit, mag niet ten nadele van de borg zijn. Zonder overgang van de vordering (`geen`) speelt die plicht niet, en telt het beding niet mee.** -/
theorem art7_862_b_subrogatie :
    art7_862_b_verboden .eigenGoedVerbonden true true = true ∧
    art7_862_b_verboden .eigenGoedVerbonden true false = false ∧
    art7_862_b_verboden .eigenGoedVerbonden false true = false ∧
    art7_862_b_verboden .geen true true = false := by
  decide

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

/-- Art. 7:864 lid 1, tweede zin: art. 7:861 is tussen opdrachtgever en opdrachtnemer van overeenkomstige toepassing. `geldt`: de voorwaarden van de eerste zin (`art7_864_lid1_geldt`). Leeskeuze: de tweede zin valt onder dezelfde "indien" als de eerste, de naaste lezing; zonder `geldt` geeft deze regel geen opzegrecht (`false`). De andere lezing staat in de moduledoc. Verder dezelfde opzegging als art. 7:861 lid 1, met dezelfde invoer. -/
@[artikel "7:864" 1]
def art7_864_lid1_opzegbaar (geldt : Bool) (b : Borgtocht) (bepaaldeDuur : Bool) (aangegaan opzegOp : Dag) : Bool :=
  geldt && art7_861_lid1_opzegbaar b bepaaldeDuur aangegaan opzegOp

/-- Art. 7:864 lid 2: van lid 1 kan slechts worden afgeweken bij een door de opdrachtgever ondertekend geschrift dat de aard van de afwijking omschrijft, en als het een opdracht betreft aan een bank of andere instelling die het verstrekken van borgtochten als bedrijf doet. `afgesproken`: er is een afwijking afgesproken. Alle vier moeten gelden. -/
@[artikel "7:864" 2]
def art7_864_lid2_afwijkingGeldig (afgesproken ondertekend aardOmschreven aanInstelling : Bool) : Bool :=
  afgesproken && ondertekend && aardOmschreven && aanInstelling

/-- **Het geblokkeerde deel is wat de borgtocht van de opdrachtgever boven het maximum zou zijn. Bij een maximum van 500 en een betaling van 800 krijgt de opdrachtnemer 500 terug. Is de opdrachtgever geen persoon onder art. 7:857, dan beperkt de afdeling niets; bij een geldige afwijking geldt de afspraak.** -/
theorem art7_864_lid1_maximum :
    art7_864_lid1_vergoeding (art7_864_lid1_geldt true true (art7_857_van_toepassing true false none)) false 800
        (800 - art7_858_lid1_hoofdsom false (some 500) 800) = some 500 ∧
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

/-! ## Afdeling 3: de gevolgen tussen hoofdschuldenaar en borg, en tussen borgen (art. 7:865–7:870)

Leeskeuzes, op één plek:
- Art. 7:865: de aanhef noemt artikel 2 van Boek 6, niet de verhaalsregels van art. 6:10 e.v. Gevolgd is de tekst uit `boek7.xml`: art. 6:2 leden 1 en 2 gelden overeenkomstig voor de betrekking tussen hoofdschuldenaar en borg, en voor die tussen borgen en niet-schuldenaren. De verhaalsregels van art. 6:10 gelden daarnaast via art. 7:850 lid 3 (hoofdelijke verbintenissen), en art. 7:866 lid 1 noemt art. 6:10 uitdrukkelijk. Niet nagegaan: of de aanhef in de officiële bekendmaking zo luidt.
- Art. 7:866 lid 1: "het gehele bedrag" is hoofdsom, rente en kosten samen, en de grens van `hoofdDeel` geldt op dat totaal (`min(hoofdsom + rente + kosten, hoofdDeel)`). Andere lezing: de grens geldt alleen de hoofdsom, en rente en kosten komen daarbovenop (`min(hoofdsom, hoofdDeel) + rente + kosten`). Het verschil ligt bij een `hoofdDeel` kleiner dan het totaal: bij hoofdsom 800, rente 20, kosten 15 en `hoofdDeel` 500 is de regel 500, de andere lezing 535.
- Art. 7:866 lid 2: "persoonlijk betreffende omstandigheden" is gelezen als het eigen verzuim van de borg (`eersteVerzuimdag`). Het verhaalbare deel van de rente is het deel vóór dat verzuim. Andere lezing: alleen verzuim dat uit de persoon van de borg voortkomt, niet elk eigen verzuim. De regel maakt dat onderscheid niet.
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

/-- Art. 7:866 lid 2: de rente over het tijdvak waarin de borg zelf in verzuim is, kan hij niet op de hoofdschuldenaar verhalen, ook niet via art. 6:12. Verhaalbaar is de rente van art. 7:856 vanaf `van` tot het eigen verzuim van de borg (`borg.eersteVerzuimdag`, die dag niet meegerekend); zonder eigen verzuim is alles verhaalbaar. `tot` telt zoals in art. 6:119 zelf niet mee. Leeskeuze: zie de afdelingsdoc. -/
@[artikel "7:866" 2, artikel "6:119" 1]
def art7_866_lid2_renteVerhaalbaar (voet : Dag → Nat) (hoofdsom : Nat) (borg hoofd : Tekortkoming) (tot : Dag) : Nat :=
  match art7_856_lid1_renteVanaf borg hoofd, borg.eersteVerzuimdag with
  | some van, some eigen => if van < eigen then art6_119_rente voet hoofdsom van (min tot eigen) else 0
  | some van, none => art6_119_rente voet hoofdsom van tot
  | none, _ => 0

/-- **De rente over de dagen vóór het eigen verzuim van de borg is verhaalbaar, tot dat verzuim.** -/
@[artikel "7:866" 2, artikel "6:119" 1]
theorem art7_866_lid2_voorEigenVerzuim (voet : Dag → Nat) (hoofdsom tot : Nat) (borg hoofd : Tekortkoming) (van eigen : Dag)
    (hv : art7_856_lid1_renteVanaf borg hoofd = some van) (he : borg.eersteVerzuimdag = some eigen) (hvoor : van < eigen) :
    art7_866_lid2_renteVerhaalbaar voet hoofdsom borg hoofd tot = art6_119_rente voet hoofdsom van (min tot eigen) := by
  simp [art7_866_lid2_renteVerhaalbaar, hv, he, hvoor]

/-- **Vanaf het eigen verzuim van de borg is de rente niet verhaalbaar.** -/
@[artikel "7:866" 2]
theorem art7_866_lid2_vanEigenVerzuim (voet : Dag → Nat) (hoofdsom tot : Nat) (borg hoofd : Tekortkoming) (van eigen : Dag)
    (hv : art7_856_lid1_renteVanaf borg hoofd = some van) (he : borg.eersteVerzuimdag = some eigen) (hge : eigen ≤ van) :
    art7_866_lid2_renteVerhaalbaar voet hoofdsom borg hoofd tot = 0 := by
  have hniet : ¬ van < eigen := Nat.not_lt.mpr hge
  simp [art7_866_lid2_renteVerhaalbaar, hv, he, hniet]

/-- **Heeft de borg zelf geen verzuim, dan is de hele rente van art. 7:856 verhaalbaar.** -/
@[artikel "7:866" 2, artikel "6:119" 1]
theorem art7_866_lid2_geenEigenVerzuim (voet : Dag → Nat) (hoofdsom tot : Nat) (borg hoofd : Tekortkoming) (van : Dag)
    (hv : art7_856_lid1_renteVanaf borg hoofd = some van) (he : borg.eersteVerzuimdag = none) :
    art7_866_lid2_renteVerhaalbaar voet hoofdsom borg hoofd tot = art6_119_rente voet hoofdsom van tot := by
  simp [art7_866_lid2_renteVerhaalbaar, hv, he]

/-- **Zonder tijdvak is niets verhaalbaar: is de borg niet in verzuim en de hoofdschuldenaar alleen op een termijn, dan is de rente van art. 7:856 nul en verhaalt de borg geen cent.** Bij een hoofdsom van € 1.000 en een voet van 4% is dat nul, niet één cent. -/
@[artikel "7:866" 2, artikel "7:856" 1]
theorem art7_866_lid2_geenTijdvak :
    art7_866_lid2_renteVerhaalbaar (fun _ => 400) 100000
        { opeisbaar := 10 }
        { opeisbaar := 0, oorzaak := { schuld := true }, gronden := [.termijn 4] } 20 = 0 := by
  decide

/-- **Bij een borg die vanaf dag 10 zelf in verzuim is, en een hoofdschuldenaar die vanaf dag 4 in verzuim is, is verhaalbaar de rente van dag 4 tot 10. Gaat de hoofdschuldenaar pas vanaf dag 10, dan is niets verhaalbaar.** -/
@[artikel "7:866" 2]
theorem art7_866_lid2_voorbeeld (voet : Dag → Nat) (hoofdsom : Nat) :
    art7_866_lid2_renteVerhaalbaar voet hoofdsom
        { opeisbaar := 10, oorzaak := { schuld := true }, gronden := [.termijn 9] }
        { opeisbaar := 0, oorzaak := { schuld := true }, gronden := [.schadevergoeding 4] } 20 =
      art6_119_rente voet hoofdsom 4 10 ∧
    art7_866_lid2_renteVerhaalbaar voet hoofdsom
        { opeisbaar := 10, oorzaak := { schuld := true }, gronden := [.termijn 9] }
        { opeisbaar := 0, oorzaak := { schuld := true }, gronden := [.termijn 4] } 20 = 0 :=
  ⟨art7_866_lid2_voorEigenVerzuim voet hoofdsom 20 _ _ 4 10 (by decide) (by decide) (by decide),
    art7_866_lid2_vanEigenVerzuim voet hoofdsom 20 _ _ 10 10 (by decide) (by decide) (Nat.le_refl 10)⟩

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

/-- **Wat de borg van een ander nog niet terug heeft gekregen, kan hij later alsnog vorderen.** -/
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
