import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Verenigingsvergadering
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Openbaarmaking
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.OntbindingEnVereffening

/-!
# Burgerlijk Wetboek Boek 2: het bestuur, toezicht en de stukken van de vereniging

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

Art. 2:44a is nog niet in werking; het staat in `Boek2/Bestuurstaken.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 2:41a: op de afdeling zonder rechtspersoonlijkheid met een bestuur en
algemene vergadering werken art. 2:37–2:41 overeenkomstig. Het afdelingsreglement
kan daarbij de plaats van de statuten innemen. -/
@[artikel "2:41a"]
def art2_41a_afdeling (afdelingRechtspersoon heeftVergadering heeftBestuur : Bool) : Bool :=
  !afdelingRechtspersoon && heeftVergadering && heeftBestuur

/-- Een afdeling zonder eigen rechtspersoonlijkheid maar met de beide organen
is bij het verzoek tot bijeenroeping gebonden aan art. 2:41. -/
theorem art2_41a_oproepAfdeling :
    let d := Datum.nr ⟨2026, 9, 1⟩
    (if art2_41a_afdeling false true true then
      art2_41_verzoek d (d + 15) 10 100 none true false false false false else (none, false)) =
        (some (d + 28), true) ∧ art2_41a_afdeling true true true = false := by decide +kernel

/-- Art. 2:44 lid 1 en 2: bijzondere overeenkomsten over registergoederen
of zekerheid voor anderen vereisen statutaire aanwijzing. Beperkingen werken
ook door in de vertegenwoordiging tenzij de statuten anders bepalen. -/
@[artikel "2:44" 1, artikel "2:44" 2]
def art2_44_bestuursbevoegdheid (bijzondereOvereenkomst statutairToegekend binnenBeperkingen
    andersVoorVertegenwoordiging : Bool) : Bool × Bool :=
  let besluiten := binnenBeperkingen && (!bijzondereOvereenkomst || statutairToegekend)
  (besluiten, besluiten || andersVoorVertegenwoordiging)

/-- Art. 2:44 lid 3 en 6 en 2:47 lid 2 en 7: het betrokken orgaan kan na
uitsluiting van leden met een persoonlijk tegenstrijdig belang eventueel zelf
besluiten. Zo niet, dan beslist het wettelijk of statutair aangewezen orgaan. -/
@[artikel "2:44" 3, artikel "2:44" 6, artikel "2:47" 2, artikel "2:47" 7]
inductive OrgaanVereniging where
  | bestuur | raadVanCommissarissen | algemeneVergadering | statutairAangewezen
  deriving DecidableEq, Repr

/-- Art. 2:44 lid 6 en 2:47 lid 7: doorschuiven bij tegenstrijdig belang. -/
@[artikel "2:44" 6, artikel "2:47" 7]
def art2_44_en_47_beslisser (bestuursbesluit orgaanKanNogBesluiten raadAanwezig statutenWijzenAnderAan : Bool) :
    OrgaanVereniging :=
  if orgaanKanNogBesluiten then
    if bestuursbesluit then .bestuur else .raadVanCommissarissen
  else if bestuursbesluit && raadAanwezig then .raadVanCommissarissen
  else if statutenWijzenAnderAan then .statutairAangewezen else .algemeneVergadering

/-- Art. 2:44 lid 4 en 5 en 2:47 lid 4 en 5: geen bestuurder of commissaris brengt
meer stemmen uit dan de anderen samen. De statuten moeten voorzien in vervanging
bij belet of ontstentenis van allen. Wie dan statutair optreedt wordt voor die
handelingen gelijkgesteld met het tijdelijk vervangen orgaanlid. -/
@[artikel "2:44" 4, artikel "2:44" 5, artikel "2:47" 4, artikel "2:47" 5]
def art2_44_en_47_stemmenEnBelet (stemmenVanEen stemmenAnderen : Nat)
    (meervoudigeStemStatutair allenBelet vervangingGeregeld handeltKrachtensVervanging : Bool) : Bool × Bool × Bool :=
  (decide (stemmenVanEen ≤ stemmenAnderen) && (decide (stemmenVanEen ≤ 1) || meervoudigeStemStatutair),
    !allenBelet || vervangingGeregeld, handeltKrachtensVervanging && vervangingGeregeld)

/-- Art. 2:44 lid 7 en 8: de algemene vergadering kan bezoldigen behoudens
statutaire uitzondering. Bestuurders hebben een raadgevende stem. -/
@[artikel "2:44" 7, artikel "2:44" 8]
def art2_44_adviesEnBezoldiging (isBestuurder statutenAnders : Bool) : Bool × Bool :=
  (isBestuurder, isBestuurder && !statutenAnders)

/-- Een bestuurder kan nooit meer stemmen dan de andere bestuurders samen.
Wanneer het bestuur door tegenstrijdige belangen niet kan besluiten, komt de
raad vóór de algemene vergadering. -/
theorem art2_44_bestuurEnBelang :
    art2_44_bestuursbevoegdheid true false true false = (false, false) ∧
    art2_44_bestuursbevoegdheid true false true true = (false, true) ∧
    art2_44_en_47_stemmenEnBelet 7 6 true true false false = (false, false, false) ∧
    art2_44_en_47_beslisser true false true true = .raadVanCommissarissen ∧
    art2_44_en_47_beslisser false false true false = .algemeneVergadering ∧
    art2_44_adviesEnBezoldiging true true = (true, false) := by decide

/-- Art. 2:45: bestuur, aangewezen bestuurders en statutair aangewezen derden
kunnen vertegenwoordigen. Statutaire samenwerkingseisen en wettelijk mogelijke
beperkingen worden tegen een onkundige wederpartij volgens art. 2:6 beoordeeld.
Alleen de vereniging kan zich op zulke beperkingen beroepen. -/
@[artikel "2:45" 1, artikel "2:45" 2, artikel "2:45" 3, artikel "2:45" 4]
def art2_45_vertegenwoordigt (bestuurOfStatutairAangewezen medewerkingVereist medewerkingVerleend verenigingRoeptIn
    beperkingWettelijk wederpartijWist : Bool) (openbaar : Option Dag) (d : Dag) : Bool :=
  bestuurOfStatutairAangewezen && (!medewerkingVereist || medewerkingVerleend ||
    !(verenigingRoeptIn && art2_6_tegenwerpelijk beperkingWettelijk wederpartijWist openbaar d))

/-- Art. 2:46: rechten bedingen kan behoudens statutaire uitsluiting, verplichtingen
voor leden aangaan alleen met uitdrukkelijke statutaire toestemming. Een lid
kan zich verzetten tegen nakoming en schadevergoeding die de vereniging voor hem vordert. -/
@[artikel "2:46"]
def art2_46_leden (statutenSluitenRechtenUit uitdrukkelijkeMachtiging lidVerzetZich : Bool) : Bool × Bool × Bool :=
  (!statutenSluitenRechtenUit, uitdrukkelijkeMachtiging, !statutenSluitenRechtenUit && !lidVerzetZich)

/-- Een tegenwerpelijke medewerkingseis kan alleen de vereniging inroepen.
Een vereniging kan zonder statutaire machtiging wel rechten voor het lid
bedingen, maar geen verplichtingen voor hem aangaan. -/
theorem art2_45_en_46_leden (d : Dag) :
    art2_45_vertegenwoordigt true true false true true false (some d) d = false ∧
    art2_45_vertegenwoordigt true true false false true false (some d) d = true ∧
    art2_46_leden false false false = (true, false, true) ∧
    art2_46_leden false false true = (true, false, false) := by
  simp [art2_45_vertegenwoordigt, art2_6_tegenwerpelijk, art2_46_leden]

/-- Art. 2:47 lid 1, 3 en 8–11: een statutaire raad van natuurlijke personen
kan toezicht houden en adviseren. Zonder afwijking mag hij een door de
vergadering benoemde bestuurder schorsen. Het bestuur informeert tijdig
en rapporteert over strategie, risico's en beheersing minstens jaarlijks schriftelijk. -/
@[artikel "2:47" 1, artikel "2:47" 3, artikel "2:47" 8, artikel "2:47" 9, artikel "2:47" 10, artikel "2:47" 11]
def art2_47_raad (statutair ingesteldMonistischBestuur alleLedenNatuurlijkePersonen : Bool) (zetels : Nat)
    (bestuurderDoorVergadering statutenTegenSchorsing schorsingOpgeheven
      tijdigGeïnformeerd jaarlijksSchriftelijkVerslag : Bool) : Bool × Bool × Bool :=
  let bestaat := statutair && !ingesteldMonistischBestuur && alleLedenNatuurlijkePersonen && decide (0 < zetels)
  (bestaat, bestaat && bestuurderDoorVergadering && !statutenTegenSchorsing && !schorsingOpgeheven,
    !bestaat || (tijdigGeïnformeerd && jaarlijksSchriftelijkVerslag))

/-- Art. 2:47a lid 1 en 2: benoeming, schorsing en ontslag volgen art. 2:37
behoudens benoeming bij oprichting of benoeming volgens art. 2:63f.
De aanbeveling moet gemotiveerd zijn en de vereiste kandidaat- en
functievermeldingen bevatten. Bij herbenoeming telt het eerdere functioneren mee. -/
@[artikel "2:47a" 1, artikel "2:47a" 2]
def art2_47a_toets (alBijOprichting benoemdViaArt63f art37Nageleefd gegevensEnBetrekkingenVermeld
    gemotiveerd herbenoeming functionerenMeegewogen : Bool) : Bool :=
  (alBijOprichting || benoemdViaArt63f || art37Nageleefd) && gegevensEnBetrekkingenVermeld && gemotiveerd &&
    (!herbenoeming || functionerenMeegewogen)

/-- De jaarlijkse rapportage aan de raad kan niet door algemene tijdige
informatie worden vervangen. Een ongemotiveerde herbenoeming voldoet niet. -/
theorem art2_47_en_47a_toezicht :
    art2_47_raad true false true 1 true false false true false = (true, true, false) ∧
    art2_47_raad true false true 1 true false true true true = (true, false, true) ∧
    art2_47a_toets false false true true false true true = false ∧
    art2_47a_toets false false true true true true false = false := by decide

/-- Art. 2:48 lid 1 en 3: in beginsel binnen zes maanden bespreekt de
vergadering het verslag en de stukken. Ontbrekende handtekeningen moeten
worden toegelicht. De netto-omzet van inschrijfplichtige ondernemingen wordt vermeld. -/
@[artikel "2:48" 1, artikel "2:48" 3]
def art2_48_gewoneStukken (eindeBoekjaar : Dag) (vergadering : Option Dag) (verlengdTot : Option Dag)
    (stukkenOvergelegd ondertekendOfRedenGemeld ondernemingInschrijfplichtig omzetVermeld : Bool) : Bool :=
  vergadering.any (· ≤ verlengdTot.getD (Kalender.maandenLater eindeBoekjaar 6)) &&
    stukkenOvergelegd && ondertekendOfRedenGemeld && (!ondernemingInschrijfplichtig || omzetVermeld)

/-- Art. 2:48 lid 2 en 2:49 lid 4: zonder raad en accountantsverklaring is een
kascommissie van ten minste twee leden nodig. Bestuurders mogen er niet in
zitten en het bestuur moet de benodigde inzage en inlichtingen verschaffen. -/
@[artikel "2:48" 2, artikel "2:49" 4]
def art2_48_kascommissie (raadAanwezig : Bool) (verklaring : Option Controleverklaring)
    (leden : Nat) (geenBestuurders inlichtingenEnInzage verslag : Bool) : Bool :=
  raadAanwezig || verklaring.any (·.door.bevoegd) ||
    (decide (2 ≤ leden) && geenBestuurders && inlichtingenEnInzage && verslag)

/-- Art. 2:49 lid 1–5: de grote vereniging in de zin van art. 2:360 lid 3 stelt
stukken binnen zes maanden op, verlengbaar met maximaal vier maanden om
bijzondere omstandigheden. Na afloop van die termijn is er maximaal een maand
voor de vergadering. Vaststelling houdt geen kwijting in. -/
@[artikel "2:49" 1, artikel "2:49" 2, artikel "2:49" 3, artikel "2:49" 4, artikel "2:49" 5]
def art2_49_termijnen (f : Ondernemingsfeiten) (eindeBoekjaar : Dag) (verlening : Nat)
    (bijzondereOmstandigheden : Bool) : Option (Dag × Dag) :=
  if art2_360_titel9 f .vereniging then
    let verlenging := if bijzondereOmstandigheden then min verlening 4 else 0
    let opmaak := Kalender.maandenLater eindeBoekjaar (6 + verlenging)
    some (opmaak, Kalender.maandenLater opmaak 1)
  else none

/-- Art. 2:49 lid 6: ontheffing van opmaken, overleggen en vaststellen
vergt een verzoek en gewichtige redenen. -/
@[artikel "2:49" 6]
def art2_49_ontheffingMogelijk (verzocht gewichtigeRedenen : Bool) : Bool := verzocht && gewichtigeRedenen

vereist AlgemeneWetBestuursrecht art "4:20b" voor art2_49_ontheffingMogelijk omdat
  "art. 2:49 lid 6: afdeling 4.1.3.3 over een positieve beschikking bij niet tijdig beslissen"

/-- Art. 2:50 en 2:392: de jaarstukken van de in art. 2:360 lid 3 bedoelde
vereniging liggen vanaf de oproep op kantoor, inclusief overige gegevens voor
zover die vereist zijn. Leden kunnen kosteloos een afschrift verkrijgen. -/
@[artikel "2:50"]
def art2_50_verstrekt (f : Ondernemingsfeiten) (g : Grootte) (stukkenVanafOproep afschriftKosteloos : Bool)
    (vereisteGegevensGetoond : List OverigGegeven) : Bool :=
  !art2_360_titel9 f .vereniging || (stukkenVanafOproep && afschriftKosteloos &&
    ([OverigGegeven.accountantsverklaring, .winstbestemming, .bijdrageInTekort,
      .bijzondereZeggenschap, .stemrechtlozeAandelen, .nevenvestigingen]).all
      (fun gegeven => !gegeven.verplicht .vereniging g || vereisteGegevensGetoond.contains gegeven))

/-- Art. 2:50a: kwalificatie voor overeenkomstige toepassing van art. 2:138
lid 2 en art. 2:139 of 2:150. Voor de commissaris geldt bovendien de interne
aansprakelijkheid van art. 2:9. -/
@[artikel "2:50a" 1, artikel "2:50a" 2, artikel "2:50a" 3]
def art2_50a_aanvullendeAansprakelijkheid (notariëleAkte vennootschapsbelasting verplichteGelijkwaardigeJaarrekening
    commissaris onbehoorlijk ernstigVerwijt nalatig : Bool) : Bool × Bool :=
  ((notariëleAkte && vennootschapsbelasting) || verplichteGelijkwaardigeJaarrekening,
    commissaris && art2_9_aansprakelijk onbehoorlijk ernstigVerwijt nalatig)

/-- Zonder accountant of raad moet een kascommissie ten minste twee
niet-bestuurders hebben. Interne aansprakelijkheid van een commissaris hangt
onafhankelijk van vennootschapsbelasting af van de toets uit art. 2:9. -/
theorem art2_48_tot_50a_verklaring :
    let groot : Ondernemingsfeiten := { inHandelsregister := true, omzetten := [8000000, 8000000] }
    art2_48_kascommissie false none 1 true true true = false ∧
    art2_48_kascommissie false none 2 true true true = true ∧
    art2_49_ontheffingMogelijk true false = false ∧
    art2_50_verstrekt groot .groot true true [] = false ∧
    art2_50_verstrekt groot .klein true true [] = true ∧
    art2_50a_aanvullendeAansprakelijkheid false false false true true true false = (false, true) := by decide

/-- Voor de gewone vereniging geldt art. 2:48 naast de administratieverplichting.
Bij een vereniging van art. 2:360 lid 3 is de langere verlenging van art. 2:49
begrensd op vier maanden. -/
theorem art2_48_en_49_eindeBoekjaar :
    let eind := art2_10a_eindeBoekjaar 2025 none
    let groot : Ondernemingsfeiten := { inHandelsregister := true, omzetten := [8000000, 8000000] }
    art2_48_gewoneStukken eind (some (Datum.nr ⟨2026, 6, 30⟩)) none true true true false = false ∧
    art2_48_gewoneStukken eind (some (Datum.nr ⟨2026, 6, 30⟩)) none true true false false = true ∧
    art2_49_termijnen groot eind 5 true = some (Datum.nr ⟨2026, 10, 31⟩, Datum.nr ⟨2026, 11, 30⟩) := by decide +kernel

/-- Art. 2:51: de aankondiging van faillissement of surseance van een
ingeschreven vereniging wordt ook opgegeven aan het handelsregister. -/
@[artikel "2:51"]
def art2_51_registerOpgave (ingeschreven faillissementOfSurseance aankondigingStaatscourantVereist : Bool) : Bool :=
  ingeschreven && faillissementOfSurseance && aankondigingStaatscourantVereist

vereist Faillissementswet voor art2_51_registerOpgave omdat
  "art. 2:51: aankondigingen in de Staatscourant bij faillissement en surseance"

/-- Art. 2:52: een in deze titel toegelaten statutaire afwijking vereist
schriftelijke statuten. -/
@[artikel "2:52"]
def art2_52_magAfwijken (wetStaatAfwijkingToe schriftelijkeStatuten : Bool) : Bool :=
  art2_25_afwijkingToegestaan true wetStaatAfwijkingToe && schriftelijkeStatuten

/-- Alleen voor een ingeschreven vereniging komt naast de aankondiging in
de Staatscourant een opgave in het register. Een toegestane afwijking
krachtens ongeschreven statuten heeft geen effect. -/
theorem art2_51_en_52_vorm :
    art2_51_registerOpgave true true true = true ∧
    art2_51_registerOpgave false true true = false ∧
    art2_52_magAfwijken true false = false ∧ art2_52_magAfwijken true true = true := by decide

end Wetgeving.BurgerlijkWetboek
