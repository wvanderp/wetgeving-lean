import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Rechtshandelingen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verjaring
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Vernietiging
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Schuldeisersverzuim
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Tekortkoming
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Verbintenissen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.WettelijkeRente

/-!
# Burgerlijk Wetboek Boek 7, titel 14: borgtocht (art. 7:850–7:870)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Afdeling 1 (art. 7:850–7:856) staat hier. De afdelingen 2 (art. 7:857–7:864) en 3 (art. 7:865–7:870) komen later in dit bestand, onder hun eigen kopjes.

Koppelingen. De hoofdelijkheid van de borg met de hoofdschuldenaar is art. 6:6 (`art6_6_verdeling`); art. 7:850 lid 3 maakt die bepalingen van toepassing. Het verzuim (art. 6:81–6:83, `Tekortkoming`, `Ingebrekestelling`), de rente (art. 6:119, `art6_119_rente`), de schadeplicht (art. 6:74, `Tekortkoming.schadeplichtig`) en de opschorting (art. 6:52 en 6:262–6:263, `Opschortingsgrond`) komen uit de bestaande regels. Ook de verjaring (art. 3:52 en 3:319 e.v.) en de vernietiging (art. 3:49 e.v.) komen daar vandaan. Het verhaal van de borg (art. 6:10 en 6:12) gebruiken art. 7:866 en 7:869; die volgen in hun afdelingen.

Bedragen in centen; een percentage is naar beneden afgerond. Open normen ("redelijk", "tijdig", "voldoende bepaalbaar", de kosten) zijn invoer. Een lid zonder regel heeft een docstring met de reden. Tijden zijn hele dagen, zoals in `Tekortkoming`.

Leeskeuzes, op één plek:
- Art. 7:850 lid 3: de verdeling tussen borg en hoofdschuldenaar is hoofdelijk (art. 6:6), tenzij een afwijking uit de titel of een andere rechtshandeling anders bepaalt (`afwijkendeVerdeling`). De tekst zegt "voor zover daarvan in deze titel niet wordt afgeweken"; of een afwijking buiten de titel voorgaat, volgt uit art. 6:6 lid 2 en 3.
- Art. 7:851 lid 1: de borgverplichting bestaat op een dag alleen als de hoofdverbintenis er op die dag is en de borgtocht niet teniet is (art. 7:853). De hoofdverbintenis is invoer.
- Art. 7:852 lid 2: de borg schort op gedurende de termijn, de dag van stellen en de laatste dag inbegrepen. De hoofdschuldenaar is bevoegd zolang de vernietigingsgrond niet is verjaard (art. 3:52, `Vernietigingsgrond.laatsteDag`). Bevestiging en keuzetermijn (art. 3:54–3:55) zijn hier niet verwerkt.
- Art. 7:853: "voltooiing van de verjaring" is de dag ná de laatste dag van de termijn. De laatste dag komt van `Vordering.laatsteDag` of `verjaringMet` (met stuiting), in Boek 3.
- Art. 7:854: de schadeplicht is die van art. 6:74 (`Tekortkoming.schadeplichtig`). De vorm in geld (art. 6:103) blijft buiten beschouwing.
- Art. 7:855 lid 1: "tekort geschoten" is: de prestatie is opeisbaar (de dag zelf telt mee) en op die dag niet verricht. Toerekening en verzuim doen er niet aan af. Overmacht maakt de hoofdschuldenaar dus ook tekort. De tekst zegt dat niet uitdrukkelijk.
- Art. 7:855 lid 2: "overeenkomstig artikel 82" betekent een ingebrekestelling die verzuim geeft (`verzuimVanaf`). "Tegelijkertijd" is de dag waarop de ingebrekestelling werkt (`bezorgdOp`).
- Art. 7:856 lid 1: "over het tijdvak dat hijzelf in verzuim is, tenzij de hoofdschuldenaar krachtens artikel 83 onder b van Boek 6 in verzuim is". Dan telt ook het tijdvak van de hoofdschuldenaar mee; de borg betaalt rente vanaf het eerste van beide (`eerste`). De tijdvak van de hoofdschuldenaar telt alleen mee als zijn prestatie op die dag nog openstaat en de tekortkoming toerekenbaar is.
- Art. 7:856 lid 2: "tijdig" betekent dat de mededeling vóór de dag van de kosten is gedaan. Op dezelfde dag is het te laat.

Niet uitgewerkt in afdeling 1: het bedrag van de kosten (`kosten` is invoer), de hoofdsom van de rente (invoer), en de stuiting van de verjaring van de hoofdvordering (invoer, als resultaat van `verjaringMet`).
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

/-- **De hoofdschuldenaar hoeft de borgtocht niet te kennen: of hij haar kent, verandert de uitkomst niet.** -/
theorem art7_850_lid2_kennis (k overig : Bool) :
    art7_850_lid2_geldig k overig = art7_850_lid2_geldig (!k) overig := rfl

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

/-- Art. 7:855 lid 1: "De borg is niet gehouden tot nakoming voordat de hoofdschuldenaar in de nakoming van zijn verbintenis is tekort geschoten." Tekort op dag `d`: de prestatie is opeisbaar (de dag zelf telt mee) en op die dag nog niet verricht (`Tekortkoming.openstaand`). Toerekening (art. 6:75 e.v.) en verzuim (art. 6:81) doen er niet aan af: de tekst zegt "tekort geschoten", niet "in verzuim". -/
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

/-- Art. 7:856 lid 1, uitzondering: de hoofdschuldenaar is krachtens art. 6:83 onder b in verzuim, zonder ingebrekestelling, als zijn verbintenis uit onrechtmatige daad voortvloeit of strekt tot schadevergoeding van art. 6:74 lid 1 en zij niet terstond is nagekomen (`Verzuimgrond.schadevergoeding`). Dan is het begin van dat verzuim de eerste dag waarop de borg rente kan betalen. Het telt alleen mee als de tekortkoming toerekenbaar is en de prestatie op die dag nog openstaat. -/
@[artikel "7:856" 1]
def hoofdVerzuim83b (hoofd : Tekortkoming) : Option Dag :=
  if hoofd.oorzaak.toerekenbaar then
    hoofd.gronden.foldr (fun g r => match g with
      | .schadevergoeding _ => eerste ((hoofd.begin_ g).filter hoofd.openstaand) r
      | _ => r) none
  else none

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

end Wetgeving.BurgerlijkWetboek
