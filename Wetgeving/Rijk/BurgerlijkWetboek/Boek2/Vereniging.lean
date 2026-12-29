import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Besluitvorming
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Administratie
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Goederen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Verbintenissen
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender

/-!
# Burgerlijk Wetboek Boek 2: notariële akte, leden en bestuur van de vereniging

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 2:27 lid 2–5 en 2:28: de vereniging zonder akte kan bij besluit van de
algemene vergadering alsnog akte en statuten laten passeren. Nederlands mag,
Fries alleen bij zetel in Fryslân. De volmacht moet schriftelijk zijn.
De notaris is aansprakelijk voor door zijn verzuim veroorzaakte schade. -/
@[artikel "2:27" 2, artikel "2:27" 5, artikel "2:28" 1, artikel "2:28" 2]
def art2_28_statutenInAkte (later statutenAlInAkte vergaderingBesloot nederlands fries zetelFryslân : Bool)
    (volmachtNodig volmachtSchriftelijk : Bool) (statuten : Statuten) (schadeDoorVerzuimNotaris : Nat) :
    Bool × Nat :=
  let voldoet := (nederlands || (fries && zetelFryslân)) && (!volmachtNodig || volmachtSchriftelijk) &&
    art2_27_lid4_volledig statuten
  let bevoegd := !later || (!statutenAlInAkte && vergaderingBesloot)
  (bevoegd && voldoet, if voldoet then 0 else schadeDoorVerzuimNotaris)

/-- Art. 2:29: de vereniging met akte moet bij het handelsregister worden
ingeschreven en een authentiek afschrift of uittreksel met de statuten neerleggen.
De handelend bestuurder is voor het geheel medeaansprakelijk zolang een van
beide opgaven ontbreekt. -/
@[artikel "2:29" 1, artikel "2:29" 2]
def art2_29_aansprakelijk (statutenInAkte eersteInschrijvingOpgegeven authentiekStukNeergelegd
    bestuurderBondVereniging : Bool) : Bool :=
  statutenInAkte && bestuurderBondVereniging && !(eersteInschrijvingOpgegeven && authentiekStukNeergelegd)

/-- Art. 2:30 lid 1: beperkte rechtsbevoegdheid sluit verkrijging van een
registergoed en optreden als erfgenaam uit. -/
@[artikel "2:30" 1]
def art2_30_magVerkrijgen (statutenInAkte alsErfgenaam : Bool) (goed : Goed) : Bool :=
  statutenInAkte || (!alsErfgenaam && !goed.registergoed)

/-- Art. 2:30 lid 2–4: bij een vereniging zonder akte gaan de bestuurders ten tijde
van opeisbaarheid voor, gevolgd door de bestuurders ten tijde van de handeling.
Wie nooit is geraadpleegd en voor eigen verantwoordelijkheid weigerde, is uitgesloten.
Als niemand resteert zijn de handelenden aansprakelijk. Bij inschrijving moet
de wederpartij aannemelijk maken welk bedrag de vereniging niet zal voldoen. -/
@[artikel "2:30" 2, artikel "2:30" 3, artikel "2:30" 4]
def art2_30_verbondenen (inschrijving : Bool) (bestuurBijOpeisbaar bestuurBijHandeling
    nietGeraadpleegdEnGeweigerd handelenden : List Nat) (schuld aannemelijkOnbetaald : Nat) : List Nat × Nat :=
  let uitgezonderd := fun n => !nietGeraadpleegdEnGeweigerd.contains n
  let eerst := bestuurBijOpeisbaar.filter uitgezonderd
  let daarna := bestuurBijHandeling.filter uitgezonderd
  let wie := if !eerst.isEmpty then eerst else if !daarna.isEmpty then daarna else handelenden
  (wie, if inschrijving then min schuld aannemelijkOnbetaald else schuld)

/-- De informele vereniging kan geen grond verkrijgen. Inschrijving zonder
notariële akte beperkt het bedrag waarvoor de bestuurders instaan tot wat
aannemelijk onbetaald blijft. Bij een akte volstaat de inschrijving alleen niet. -/
theorem art2_29_en_30_inschrijving :
    art2_29_aansprakelijk true true false true = true ∧
    art2_29_aansprakelijk true true true true = false ∧
    art2_30_magVerkrijgen false false voorbeeldGrond = false ∧
    art2_30_magVerkrijgen false false voorbeeldFiets = true ∧
    art2_30_magVerkrijgen false true voorbeeldFiets = false ∧
    art2_30_verbondenen true [1, 2] [3] [1] [4] 100 40 = ([2], 40) ∧
    art2_30_verbondenen false [1] [3] [1, 3] [4] 100 40 = ([4], 100) := by decide

/-- Art. 2:33: behoudens afwijkende statuten laat het bestuur toe, met de
mogelijkheid van toelating alsnog door de algemene vergadering. -/
@[artikel "2:33"]
def art2_33_toelating (bestuurLaatToe vergaderingLaatAlsnogToe : Bool) (statutaireUitkomst : Option Bool) : Bool :=
  statutaireUitkomst.getD (bestuurLaatToe || vergaderingLaatAlsnogToe)

/-- Art. 2:34: een lidmaatschap is als regel persoonlijk, met overgang na fusie of
splitsing van een rechtspersoon op de verkrijger die uit de wettelijke regels en de
splitsingsbeschrijving volgt. De statuten kunnen anders bepalen. -/
@[artikel "2:34" 1, artikel "2:34" 2]
def art2_34_overgang (verkrijgerBijFusieOfSplitsing : Option Nat)
    (statutaireUitkomst : Option (Option Nat)) : Option Nat :=
  statutaireUitkomst.getD verkrijgerBijFusieOfSplitsing

/-- Art. 2:35 lid 1–3: overlijden beëindigt het lidmaatschap tenzij het krachtens
de statuten vererft. Opzegging door de vereniging vereist een statutaire grond,
vervallen geschiktheid of onredelijkheid van voortzetting. Ontzetting vereist
normschending of onredelijke benadeling van de vereniging. -/
@[artikel "2:35" 1, artikel "2:35" 2, artikel "2:35" 3]
def art2_35_gronden (overleden vererft lidZegtOp orgaanBevoegd verenigingZegtOp statutaireGrond
    voldoetNietMeer voortzettingOnredelijk ontzet normGeschonden onredelijkBenadeeld : Bool) : Bool :=
  (overleden && !vererft) || lidZegtOp ||
    (orgaanBevoegd && ((verenigingZegtOp && (statutaireGrond || voldoetNietMeer || voortzettingOnredelijk)) ||
      (ontzet && (normGeschonden || onredelijkBenadeeld))))

/-- Art. 2:35 lid 4: na schriftelijk gemotiveerde kennisgeving staat beroep open,
behalve bij een statutair opgedragen besluit van de algemene vergadering.
De statutaire termijn bedraagt ten minste één maand. Tijdens de beroepstermijn
en hangende een tijdig beroep is het lid geschorst. -/
@[artikel "2:35" 4]
def art2_35_beroep (doorVergaderingVolgensStatuten : Bool) (kennisgeving : Option Dag)
    (maandenVolgensStatuten : Nat) (ingesteld : Option Dag) (beroepAanhangig : Bool) (d : Dag) : Bool × Bool :=
  let einde := kennisgeving.bind (fun k => AlgemeneTermijnenwet.einddag k (.maanden (max maandenVolgensStatuten 1)))
  let geldigBeroep := !doorVergaderingVolgensStatuten &&
    ingesteld.any (fun i => kennisgeving.any (· ≤ i) && einde.any (i ≤ ·))
  let beroepNogOpen := !doorVergaderingVolgensStatuten && kennisgeving.any (· ≤ d) && einde.any (d ≤ ·)
  (geldigBeroep, beroepNogOpen || (geldigBeroep && beroepAanhangig))

/-- Art. 2:35 lid 5 en 6: bij beëindiging tijdens het boekjaar blijft de gehele
jaarbijdrage verschuldigd tenzij de statuten anders bepalen. De opzeggegevens
staan vindbaar, op de homepage en op bladzijde één, twee of drie van een gebruikt ledenblad. -/
@[artikel "2:35" 5, artikel "2:35" 6]
def art2_35_nevengevolgen (jaarbijdrage : Nat) (afwijkendeBijdrage : Option Nat)
    (vindbaar heeftWebsite opHomepage heeftLedenblad : Bool) (bladzijde : Option Nat) : Nat × Bool :=
  (afwijkendeBijdrage.getD jaarbijdrage, vindbaar && (!heeftWebsite || opHomepage) &&
    (!heeftLedenblad || bladzijde.any (fun n => decide (1 ≤ n ∧ n ≤ 3))))

/-- Niet-toelating door het bestuur kan door de ledenvergadering worden doorbroken.
Bij uitsluiting van overgang door de statuten eindigt een persoonlijk
lidmaatschap ook bij fusie. Een statutaire grond voor opzegging is op zichzelf
geen grond voor ontzetting. -/
theorem art2_33_tot_35_lidmaatschap :
    art2_33_toelating false true none = true ∧
    art2_34_overgang (some 7) (some none) = none ∧
    art2_35_gronden false false false true true true false false false false false = true ∧
    art2_35_gronden false false false true false true false false true false false = false ∧
    art2_35_nevengevolgen 80 none true true true true (some 4) = (80, false) := by decide

/-- Art. 2:36 lid 1 en 2: de vroegst toegelaten reguliere opzegging tegen
boekjaareinde. Vier weken zijn 28 dagen zonder verlenging volgens de ATW.
De wettelijke uiterste mogelijkheid is het einde van het volgende boekjaar.
De statutaire datum wordt alleen gegeven als deze voor de gekozen opzeggingsdag geldt. -/
@[artikel "2:36" 1, artikel "2:36" 2]
def art2_36_reguliereOpzegging (ontvangen opgezegdTegen eindeBoekjaar volgendEinde : Dag)
    (statutaireDatum : Option Dag) (voortzettingOnredelijk : Bool) : Dag :=
  if voortzettingOnredelijk then ontvangen
  else
    let einde := if ontvangen + 28 ≤ eindeBoekjaar && opgezegdTegen ≤ eindeBoekjaar then eindeBoekjaar else volgendEinde
    min volgendEinde (statutaireDatum.getD einde)

/-- Art. 2:36 lid 3 en 4: één maand voor onmiddellijke opzegging na beperking of
verzwaring, behoudens een toegestane statutaire uitsluiting. Na mededeling van
omzetting, fusie of splitsing geldt die uitzondering niet. -/
@[artikel "2:36" 3, artikel "2:36" 4]
def art2_36_onmiddellijk (bekendmaking opzegging : Dag) (beperkingOfVerzwaring statutaireUitsluiting
    omzettingFusieOfSplitsing : Bool) : Bool :=
  decide (bekendmaking ≤ opzegging) &&
    (AlgemeneTermijnenwet.einddag bekendmaking (.maanden 1)).any (opzegging ≤ ·) &&
    (omzettingFusieOfSplitsing || (beperkingOfVerzwaring && !statutaireUitsluiting))

/-- Bij 27 dagen resteert te weinig tijd voor reguliere opzegging tegen het
komende boekjaareinde. Na mededeling van een fusie kan het lid dezelfde dag
opzeggen, ook als de statuten wijziging van financiële rechten uitzonderen. -/
theorem art2_36_opzegging :
    let eind := art2_10a_eindeBoekjaar 2026 none
    let volgendEind := art2_10a_eindeBoekjaar 2027 none
    art2_36_reguliereOpzegging (eind - 27) eind eind volgendEind none false = volgendEind ∧
    art2_36_reguliereOpzegging (eind - 28) eind eind volgendEind none false = eind ∧
    art2_36_onmiddellijk eind eind true true false = false ∧
    art2_36_onmiddellijk eind eind false true true = true := by decide +kernel

/-- Art. 2:37 lid 1–3: bestuurders komen uit de leden behoudens statutaire
uitzondering, en de leden kunnen rechtstreeks of middellijk stemmen.
Statutaire benoeming door anderen mag hoogstens een minderheid betreffen. -/
@[artikel "2:37" 1, artikel "2:37" 2, artikel "2:37" 3]
def art2_37_benoeming (isLid statutenBuitenLeden vergaderingBenoemt afwijkingMetDeelnameElkLid
    benoemingDoorDerde statutenLatenDerdeToe : Bool) (benoemdDoorDerden totaalBestuur : Nat) : Bool :=
  (isLid || statutenBuitenLeden) &&
    (if benoemingDoorDerde then statutenLatenDerdeToe && decide (2 * benoemdDoorDerden < totaalBestuur)
    else vergaderingBenoemt || afwijkingMetDeelnameElkLid)

/-- Art. 2:37 lid 4: een bindende voordracht kan met minstens twee derde van
de stemmen worden doorbroken. Een statutair quorum mag maximaal twee derde
van het maximale aantal stemmen bedragen. -/
@[artikel "2:37" 4]
def art2_37_doorbreektVoordracht (voor uitgebracht quorum maximaal mogelijk : Nat) : Bool :=
  decide (0 < uitgebracht ∧ 2 * uitgebracht ≤ 3 * voor ∧ quorum ≤ mogelijk ∧ 3 * quorum ≤ 2 * maximaal)

/-- Art. 2:37 lid 5: een statutaire minimumdrempel voor het voordragen van
kandidaten bedraagt hoogstens één vijfde van de kiezers en voor benoeming
hoogstens twee derde van de uitgebrachte stemmen. -/
@[artikel "2:37" 5]
def art2_37_drempels (nodigVoorVoordracht aantalKiezers stemmenNodig uitgebracht : Nat) : Bool :=
  decide (5 * nodigVoorVoordracht ≤ aantalKiezers ∧ 3 * stemmenNodig ≤ 2 * uitgebracht)

/-- Art. 2:37 lid 6 en 7: het benoemende orgaan kan steeds ontslaan of schorsen.
De rechter kan de arbeidsovereenkomst met de bestuurder niet herstellen.
Het bestuur verdeelt de drie functies uit eigen midden behoudens statutaire afwijking. -/
@[artikel "2:37" 6, artikel "2:37" 7]
def art2_37_ontslagEnFuncties (benoemendOrgaan statutenRegelenFunctiesAnders : Bool) : Bool × Bool × Bool :=
  (benoemendOrgaan, false, !statutenRegelenFunctiesAnders)

/-- Precies twee derde van de stemmen volstaat om de voordracht te doorbreken.
Een gelijke helft door buitenstaanders benoemde bestuurders is te veel. -/
theorem art2_37_stemmingen :
    art2_37_doorbreektVoordracht 6 9 10 15 10 = true ∧
    art2_37_doorbreektVoordracht 6 9 11 15 11 = false ∧
    art2_37_drempels 2 10 6 9 = true ∧ art2_37_drempels 3 10 6 9 = false ∧
    art2_37_benoeming true false false false true true 2 4 = false ∧
    art2_37_ontslagEnFuncties true false = (true, false, true) := by decide

/-- Art. 2:38 lid 1–5: geschorste leden hebben toegang om hun schorsing te
bespreken. Stemgerechtigden kunnen elkaar schriftelijk of elektronisch
machtigen, behoudens statutaire afwijking. Niet-leden uit andere organen
brengen gezamenlijk ten hoogste de helft van de ledenstemmen uit. -/
@[artikel "2:38" 1, artikel "2:38" 3, artikel "2:38" 4, artikel "2:38" 5]
def art2_38_stemmen (isLid geschorst behandelingSchorsing nietLidInOrgaan statutenGevenStem
    statutenSluitenVolmachtUit schriftelijkOfElektronisch gemachtigdeStemgerechtigd : Bool)
    (stemmenNietLeden stemmenLeden : Nat) : Bool × Bool × Bool :=
  let stemrecht := (isLid && !geschorst) || (nietLidInOrgaan && statutenGevenStem &&
    decide (2 * stemmenNietLeden ≤ stemmenLeden))
  (stemrecht || (isLid && geschorst && behandelingSchorsing), stemrecht,
    stemrecht && !statutenSluitenVolmachtUit && schriftelijkOfElektronisch && gemachtigdeStemgerechtigd)

/-- Art. 2:38 lid 6–9: elektronische deelname moet statutair mogelijk zijn,
met identificatie, directe kennisneming en stemmogelijkheid. Beraadslaging kan
extra vereist zijn. Vooraf stemmen kan vanaf dertig dagen voor de vergadering
bij een statutaire regeling. Nadere voorwaarden moeten waar vereist bij
de oproeping bekend zijn gemaakt. -/
@[artikel "2:38" 6, artikel "2:38" 7, artikel "2:38" 8, artikel "2:38" 9]
def art2_38_elektronisch (statutenStaanToe identificeerbaar directKennisnemen stemmenMogelijk
    beraadslagingVereist beraadslagenMogelijk voorwaardenGeldig voorafStemmenStatutair : Bool)
    (dagenVoorVergadering : Nat) : Bool × Bool :=
  let kan := statutenStaanToe && identificeerbaar && directKennisnemen && stemmenMogelijk &&
    (!beraadslagingVereist || beraadslagenMogelijk) && voorwaardenGeldig
  (kan, voorafStemmenStatutair && kan && decide (dagenVoorVergadering ≤ 30))

/-- Een geschorst lid wordt over de eigen schorsing gehoord maar stemt niet.
Een elektronische voorstem op de dertigste dag kan meetellen, op de
eenendertigste dag nog niet. -/
theorem art2_38_schorsingEnVoorstem :
    art2_38_stemmen true true true false false false true true 0 10 = (true, false, false) ∧
    art2_38_elektronisch true true true true false false true true 30 = (true, true) ∧
    art2_38_elektronisch true true true true false false true true 31 = (true, false) := by decide

/-- Een vereniging die de statuten alsnog in een akte opneemt, moet ook de
wettelijke inhoudseisen naleven. Een Friese akte buiten Fryslân is gebrekkig. -/
theorem art2_28_latereAkte :
    let s : Statuten := ⟨some "Vereniging", some "Leeuwarden", some "Sport", true, true, true, true⟩
    art2_28_statutenInAkte true false true false true true true true s 500 = (true, 0) ∧
    art2_28_statutenInAkte true false true false true false true true s 500 = (false, 500) ∧
    art2_28_statutenInAkte true false true true false true false false
      { s with bestemmingSaldo := false } 500 = (false, 500) := by decide

/-- De algemene vergadering kan de schorsende beroepsfase niet doorlopen als
zij zelf krachtens de statuten de ontzetting heeft uitgesproken. Een andere
ontzetting kan op de dag van mededeling in beroep. -/
theorem art2_35_beroepNaOntzetting :
    let d := Datum.nr ⟨2026, 12, 1⟩
    art2_35_beroep false (some d) 0 (some d) true d = (true, true) ∧
    art2_35_beroep true (some d) 0 (some d) true d = (false, false) ∧
    art2_35_beroep false (some d) 0 (some (Datum.nr ⟨2027, 1, 15⟩)) false
      (Datum.nr ⟨2027, 1, 15⟩) = (false, false) := by decide +kernel

/-- Art. 2:30 lid 3: het bestuur kan de vereniging zonder akte inschrijven.
Zijn de statuten op schrift gesteld, dan moet daarbij een afschrift worden neergelegd. -/
@[artikel "2:30" 3]
def art2_30_magInschrijven (statutenOpSchrift afschriftNeergelegd : Bool) : Bool :=
  !statutenOpSchrift || afschriftNeergelegd

/-- Art. 2:38 lid 2: de voorzitter en secretaris van het bestuur treden
als regel ook op bij de algemene vergadering. -/
@[artikel "2:38" 2]
def art2_38_bestuursfunctiesBijVergadering (statutenAnders : Bool) : Bool := !statutenAnders

/-- Bij schriftelijke statuten is een afschrift nodig voor de facultatieve
inschrijving. De statuten kunnen bepalen wie de ledenvergadering voorzit. -/
theorem art2_30_en_38_statuten :
    art2_30_magInschrijven true false = false ∧ art2_30_magInschrijven false false = true ∧
    art2_38_bestuursfunctiesBijVergadering false = true ∧
    art2_38_bestuursfunctiesBijVergadering true = false := by decide

end Wetgeving.BurgerlijkWetboek
