import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Besluitvorming
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.VerbodenRechtspersoon
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Evenredig

/-!
# Burgerlijk Wetboek Boek 2: omzetting, ontbinding en vereffening

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 2:17: aan de oprichting van een rechtspersoon is geen einddatum verbonden.
Een latere ontbindingsgrond kan het bestaan wel beëindigen. -/
@[artikel "2:17"]
def art2_17_einddatumBijOprichting : Option Dag := none

/-- Art. 2:18 lid 2–5: de omstandigheden bij het besluit en de akte van omzetting. -/
@[artikel "2:18" 2, artikel "2:18" 3, artikel "2:18" 4, artikel "2:18" 5]
structure OmzettingRechtspersoon where
  oud : Rechtsvorm
  nieuw : Rechtsvorm
  besluitOmzetting : Besluitgebreken := {}
  besluitStatutenwijziging : Besluitgebreken := {}
  aanVereistenStatutenwijzigingVoldaan : Bool := true
  voorStemmen : Nat := 0
  uitgebrachteStemmen : Nat := 0
  vorderingVernietigingAanhangig : Bool := false
  akteMetNieuweStatuten : Bool := false
  rechtspersoonVerzoektMetNotarieelOntwerp : Bool := false
  belangenOnvoldoendeOntzien : Bool := false
  machtigingVerleendInAkteVerklaard : Bool := false

/-- Art. 2:18 lid 2 onder a en lid 3: negen tienden van de uitgebrachte stemmen,
behalve bij omzetting van een stichting of omzetting tussen nv en bv. -/
@[artikel "2:18" 2, artikel "2:18" 3]
def OmzettingRechtspersoon.stemmenVolstaan (o : OmzettingRechtspersoon) : Bool :=
  let vennootschap := fun r => ([Rechtsvorm.naamlozeVennootschap, .beslotenVennootschap]).contains r
  o.oud == .stichting || (vennootschap o.oud && vennootschap o.nieuw) ||
    decide (0 < o.uitgebrachteStemmen ∧ 9 * o.uitgebrachteStemmen ≤ 10 * o.voorStemmen)

/-- Art. 2:18 lid 4: rechterlijke machtiging bij omzetting van of in een stichting
en van een nv of bv in een vereniging. -/
@[artikel "2:18" 4]
def OmzettingRechtspersoon.machtigingVereist (o : OmzettingRechtspersoon) : Bool :=
  o.oud == .stichting || o.nieuw == .stichting || (o.nieuw == .vereniging &&
    ([Rechtsvorm.naamlozeVennootschap, .beslotenVennootschap]).contains o.oud)

/-- Art. 2:18 lid 1–5: de rechtsvorm wijzigt na de vereiste besluiten en notariële
akte. Als machtiging is vereist, moet de rechtspersoon die met het notariële
ontwerp hebben gevraagd. Een nietig vereist besluit, een vernietigingsgeding
of onvoldoende ontziene belangen staat dan aan machtiging in de weg. -/
@[artikel "2:18" 1, artikel "2:18" 2, artikel "2:18" 3, artikel "2:18" 4, artikel "2:18" 5]
def OmzettingRechtspersoon.vormNa (o : OmzettingRechtspersoon) : Rechtsvorm :=
  let besluitenGeldigOfVernietigbaar := o.besluitOmzetting.geldigheid != .nietig && o.besluitStatutenwijziging.geldigheid != .nietig
  let machtiging := !o.machtigingVereist ||
    (o.rechtspersoonVerzoektMetNotarieelOntwerp && !o.vorderingVernietigingAanhangig &&
      !o.belangenOnvoldoendeOntzien && o.machtigingVerleendInAkteVerklaard)
  if art2_3_rechtspersoon o.oud && art2_3_rechtspersoon o.nieuw && besluitenGeldigOfVernietigbaar &&
    o.aanVereistenStatutenwijzigingVoldaan && o.stemmenVolstaan && o.akteMetNieuweStatuten && machtiging then o.nieuw
  else o.oud

/-- Art. 2:18 lid 6–8: bij omzetting blijft de rechtspersoon bestaan, schrijft hij
de omzetting in de registers in en mogen vermogen en vruchten van de omgezette
stichting alleen met rechterlijke toestemming anders worden besteed. Die begrenzing
werkt ook door na fusie of splitsing. -/
@[artikel "2:18" 6, artikel "2:18" 7, artikel "2:18" 8]
def OmzettingRechtspersoon.gevolgen (o : OmzettingRechtspersoon)
    (overgegaanStichtingsvermogenAndersBesteed toestemmingRechter : Bool) : Bool × Bool × Bool :=
  let omgezet := o.vormNa != o.oud
  (art2_3_rechtspersoon o.vormNa, omgezet,
    !overgegaanStichtingsvermogenAndersBesteed || toestemmingRechter)

/-- Negen van tien stemmen volstaan voor omzetting van een vereniging in een bv.
Met acht stemmen blijft de rechtsvorm gelijk. Omzetting van een bv in een stichting
vereist bovendien rechterlijke machtiging en laat de rechtspersoon voortbestaan. -/
theorem art2_18_stemmenEnMachtiging :
    let o : OmzettingRechtspersoon :=
      { oud := .vereniging, nieuw := .beslotenVennootschap, voorStemmen := 9, uitgebrachteStemmen := 10,
        akteMetNieuweStatuten := true }
    let stichting := { o with oud := .beslotenVennootschap, nieuw := .stichting }
    o.vormNa = .beslotenVennootschap ∧
    ({ o with voorStemmen := 8 } : OmzettingRechtspersoon).vormNa = .vereniging ∧
    stichting.vormNa = .beslotenVennootschap ∧
    ({ stichting with rechtspersoonVerzoektMetNotarieelOntwerp := true, machtigingVerleendInAkteVerklaard := true } :
      OmzettingRechtspersoon).gevolgen false false = (true, true, true) := by decide

/-- Art. 2:19 lid 1: de ontbindingsgrond bepaalt of de rechtspersoon van rechtswege
dan wel door besluit, beschikking of uitspraak wordt ontbonden. -/
@[artikel "2:19" 1]
inductive OntbindingsgrondRechtspersoon where
  | besluit (bevoegdVolgensWetEnStatuten : Bool) (gebrek : Besluitgebreken)
  | statutaireGebeurtenis (ingetreden buitenBesluitEnHandeling : Bool)
  | faillissement (opgehevenWegensBoedeltoestand insolventie : Bool)
  | ontbrekenAlleLeden
  | beschikkingKamerVanKoophandel (ontbonden : Bool)
  | rechterlijkeUitspraak (ontbonden : Bool)

/-- Art. 2:19 lid 1: een ontbindingsgrond werkt alleen voor een rechtspersoon die
onder Boek 2 valt. Het ontbreken van alle leden leidt alleen bij ledenorganisaties
van rechtswege tot ontbinding. -/
@[artikel "2:19" 1]
def OntbindingsgrondRechtspersoon.geldt (vorm : Rechtsvorm) : OntbindingsgrondRechtspersoon → Bool
  | .besluit bevoegd gebrek => art2_3_rechtspersoon vorm && bevoegd && gebrek.geldigheid != .nietig
  | .statutaireGebeurtenis ingetreden buiten => art2_3_rechtspersoon vorm && ingetreden && buiten
  | .faillissement opgeheven insolventie => art2_3_rechtspersoon vorm && (opgeheven || insolventie)
  | .ontbrekenAlleLeden => ([Rechtsvorm.vereniging, .cooperatie, .onderlingeWaarborgmaatschappij]).contains vorm
  | .beschikkingKamerVanKoophandel ontbonden | .rechterlijkeUitspraak ontbonden =>
    art2_3_rechtspersoon vorm && ontbonden

/-- Art. 2:19 lid 2: ontbinding door een statutaire gebeurtenis of het wegvallen van
alle leden kan op verzoek van bestuur, belanghebbende of OM voor eenieder bindend
door de rechtbank worden vastgesteld. -/
@[artikel "2:19" 2]
def OntbindingsgrondRechtspersoon.verklaringRechtbank (grond : OntbindingsgrondRechtspersoon)
    (vorm : Rechtsvorm) (verzoekBevoegde : Bool) : Bool :=
  match grond with
  | .statutaireGebeurtenis .. | .ontbrekenAlleLeden => verzoekBevoegde && grond.geldt vorm
  | _ => false

/-- Art. 2:19 lid 3 en 4: degene die de ontbinding of onmiddellijke beëindiging
aan het register opgeeft. -/
@[artikel "2:19" 3, artikel "2:19" 4]
inductive OpgaveOntbinding where
  | bestuur | vereffenaar | curator | kamerVanKoophandel | griffier
  deriving DecidableEq, Repr

/-- Art. 2:19 lid 3 en 4: de opgave van ontbinding volgt de grond. Als het
bestaan meteen eindigt wegens gebrek aan baten, doet het bestuur daarvan opgave,
behalve bij ontbinding door de Kamer van Koophandel. De tweede uitkomst betreft
de afzonderlijke opgave van dat onmiddellijke einde. -/
@[artikel "2:19" 3, artikel "2:19" 4]
def OntbindingsgrondRechtspersoon.opgave (grond : OntbindingsgrondRechtspersoon)
    (vereffenaarAanwezig onmiddellijkEinde : Bool) : OpgaveOntbinding × Option OpgaveOntbinding :=
  let ontbinding := match grond with
    | .beschikkingKamerVanKoophandel _ => OpgaveOntbinding.kamerVanKoophandel
    | .faillissement .. => .curator
    | .rechterlijkeUitspraak _ => .griffier
    | _ => if vereffenaarAanwezig then .vereffenaar else .bestuur
  let einde := match grond with
    | .beschikkingKamerVanKoophandel _ => OpgaveOntbinding.kamerVanKoophandel
    | _ => .bestuur
  (ontbinding, if onmiddellijkEinde then some einde else none)

/-- Na rechterlijke ontbinding zonder baten verzorgt de griffier de opgave
van ontbinding en het bestuur die van het onmiddellijke einde. -/
theorem art2_19_opgaveZonderBaten :
    (OntbindingsgrondRechtspersoon.rechterlijkeUitspraak true).opgave false true =
      (.griffier, some .bestuur) ∧
    (OntbindingsgrondRechtspersoon.beschikkingKamerVanKoophandel true).opgave false true =
      (.kamerVanKoophandel, some .kamerVanKoophandel) := by decide

/-- Art. 2:19 lid 4–7 naast art. 2:17: zonder baten eindigt het bestaan met
ontbinding, anders pas bij het einde van de vereffening. Tot dan moet de naam
in uitgaande stukken met 'in liquidatie' worden aangevuld. -/
@[artikel "2:19" 4, artikel "2:19" 5, artikel "2:19" 6, artikel "2:19" 7]
def art2_19_eindeRechtspersoon (ontbonden : Option Dag) (hadBaten : Bool)
    (vereffeningGeëindigd : Option Dag) : Option Dag :=
  match ontbonden with
  | none => art2_17_einddatumBijOprichting
  | some d => if hadBaten then vereffeningGeëindigd else some d

/-- Art. 2:19 lid 5 en 7: tijdens vereffening staat 'in liquidatie' bij de naam.
De bewaarde registergegevens zijn na het eindtijdstip tien jaar beschikbaar. -/
@[artikel "2:19" 5, artikel "2:19" 7]
def art2_19_registerGevolgen (ontbonden : Dag) (hadBaten : Bool)
    (vereffeningGeëindigd : Option Dag) (op : Dag) : Bool × Option Dag :=
  let einde := art2_19_eindeRechtspersoon (some ontbonden) hadBaten vereffeningGeëindigd
  (hadBaten && decide (ontbonden ≤ op) && einde.all (op < ·), einde.map (fun d => Kalender.jarenLater d 10))

/-- Een vereniging zonder leden raakt ontbonden. Zij blijft met baten bestaan
tot de vereffening klaar is, zonder baten eindigt het bestaan direct. -/
theorem art2_19_baten (o e : Dag) (h : o < e) :
    OntbindingsgrondRechtspersoon.ontbrekenAlleLeden.verklaringRechtbank .vereniging true = true ∧
    OntbindingsgrondRechtspersoon.ontbrekenAlleLeden.verklaringRechtbank .stichting true = false ∧
    art2_19_eindeRechtspersoon (some o) false none = some o ∧
    art2_19_registerGevolgen o true (some e) o = (true, some (Kalender.jarenLater e 10)) ∧
    art2_19_registerGevolgen o true (some e) e = (false, some (Kalender.jarenLater e 10)) := by
  simp [OntbindingsgrondRechtspersoon.verklaringRechtbank, OntbindingsgrondRechtspersoon.geldt,
    art2_19_registerGevolgen, art2_19_eindeRechtspersoon, h]

/-- Art. 2:21: de rechtbank ontbindt op verzoek van een belanghebbende of het OM
bij gebrekkige totstandkoming, onwettige statuten of een onjuiste rechtsvorm.
Tijdig herstel voorkomt verplichte ontbinding. Overtreden wettelijke verboden
of ernstige statutenstrijd kunnen tot ontbinding leiden. -/
@[artikel "2:21" 1, artikel "2:21" 2, artikel "2:21" 3, artikel "2:21" 4]
def art2_21_ontbinding (verzoekBevoegde gebrekkigOntstaan onwettigeStatuten onjuisteRechtsvorm
    hersteldBinnenVergundeTermijn overtredenVerbod ernstigeStrijdStatuten : Bool) : Bool × Bool :=
  if !verzoekBevoegde then (false, false)
  else
    let verplicht := (gebrekkigOntstaan || onwettigeStatuten || onjuisteRechtsvorm) && !hersteldBinnenVergundeTermijn
    (verplicht, verplicht || overtredenVerbod || ernstigeStrijdStatuten)

/-- Herstel binnen de rechterlijke termijn voorkomt ontbinding wegens een
gebrekkige oprichting. Een ernstig handelen in strijd met statuten is een
zelfstandige, discretionaire grond. -/
theorem art2_21_herstel :
    art2_21_ontbinding true true false false false false false = (true, true) ∧
    art2_21_ontbinding true true false false true false false = (false, false) ∧
    art2_21_ontbinding true true false false true false true = (false, true) ∧
    art2_21_ontbinding false true true true false true true = (false, false) := by decide

/-- Art. 2:22 lid 1, 2 en 4: bewind kan op verzoek tijdens het geding worden
ingesteld. Het werkt vanaf de in de beschikking vermelde dag, en eindigt uiterlijk
als de uitspraak over ontbinding onherroepelijk wordt. -/
@[artikel "2:22" 1, artikel "2:22" 2, artikel "2:22" 4]
def art2_22_bewind (verzoekAanhangig bewindVerzocht : Bool) (ingang intrekking onherroepelijk : Option Dag) (d : Dag) : Bool :=
  verzoekAanhangig && bewindVerzocht && ingang.any (· ≤ d) && (eerste intrekking onherroepelijk).all (d < ·)

/-- Art. 2:22 lid 3, 5 en 6: een orgaan heeft voorafgaande goedkeuring nodig, een
vertegenwoordiger medewerking. Voor inschrijving wordt de wederpartij beschermd
als zij onbekend was met het bewind en dat ook mocht zijn. -/
@[artikel "2:22" 3, artikel "2:22" 5, artikel "2:22" 6]
def art2_22_werking (bewindActief rechterBepaaltAnders toestemming : Bool)
    (handelingVertegenwoordiger alIngeschreven kendeOfBehoordeTeKennen : Bool) : Bool :=
  !bewindActief || rechterBepaaltAnders || toestemming ||
    (handelingVertegenwoordiger && !alIngeschreven && !kendeOfBehoordeTeKennen)

/-- Vóór inschrijving kan een vertegenwoordiger een onkundige wederpartij
binden, ook als het orgaan zonder voorafgaande goedkeuring geen besluit mag nemen. -/
theorem art2_22_voorInschrijving (d : Dag) :
    let actief := art2_22_bewind true true (some d) none (some (d + 1)) d
    art2_22_werking actief false false true false false = true ∧
    art2_22_werking actief false false true true false = false ∧
    art2_22_werking actief false false false false false = false ∧
    art2_22_bewind true true (some d) none (some (d + 1)) (d + 1) = false := by
  simp [art2_22_bewind, art2_22_werking, eerste]

/-- Art. 2:23 lid 1–3: bij rechterlijke ontbinding benoemt de rechter de
vereffenaars. Anders gaan rechterlijk benoemden en statutair aangewezen
vereffenaars voor de bestuurders. -/
@[artikel "2:23" 1, artikel "2:23" 2, artikel "2:23" 3]
def art2_23_vereffenaars (rechterlijkeOntbinding : Bool) (doorRechter volgensStatuten bestuurders : List Nat) : List Nat :=
  if rechterlijkeOntbinding || !doorRechter.isEmpty then doorRechter
  else if !volgensStatuten.isEmpty then volgensStatuten else bestuurders

/-- Art. 2:23 lid 3 en 4: benoeming door de rechter gaat in op de dag na de
mededeling door de griffier. De vereffenaar moet zijn optreden opgeven. -/
@[artikel "2:23" 3, artikel "2:23" 4]
def art2_23_ingang (griffierDeeldeMee : Option Dag) : Option Dag :=
  griffierDeeldeMee.map (· + 1)

/-- Art. 2:23 lid 5 en 6: ontslag op eigen verzoek kan zonder gewichtige redenen.
Bij verzoek door een medevereffenaar of het OM, of ambtshalve, zijn die redenen nodig.
Na ontslag legt de vereffenaar rekening af aan opvolgers en tegenover de rechter
als de opvolger door de rechter is benoemd. -/
@[artikel "2:23" 5, artikel "2:23" 6]
def art2_23_ontslag (eigenVerzoek verzoekMedeOfOMOfAmbtshalve gewichtig
    ontslagen opvolgerDoorRechter : Bool) : Bool × Bool × Bool :=
  (eigenVerzoek || (verzoekMedeOfOMOfAmbtshalve && gewichtig), ontslagen, ontslagen && opvolgerDoorRechter)

/-- Rechterlijke ontbinding brengt geen automatische benoeming van het bestuur
mee. Na kennisgeving gaat de benoeming de volgende dag in. -/
theorem art2_23_rechter (d : Dag) :
    art2_23_vereffenaars true [] [2] [1] = [] ∧ art2_23_vereffenaars false [] [2] [1] = [2] ∧
    art2_23_vereffenaars false [] [] [1] = [1] ∧ art2_23_ingang (some d) = some (d + 1) ∧
    art2_23_ontslag false true false false false = (false, false, false) := by
  simp [art2_23_vereffenaars, art2_23_ingang, art2_23_ontslag]

/-- Art. 2:23a lid 1–3: buiten faillissement gelden de verenigbare taakregels van
een bestuurder tenzij de statuten anders bepalen. Bij meerdere vereffenaars kan
ieder optreden tenzij anders is bepaald. Bevelen van de rechtbank of
rechter-commissaris moeten worden opgevolgd. -/
@[artikel "2:23a" 1, artikel "2:23a" 2, artikel "2:23a" 3, artikel "2:23a" 5]
def art2_23a_bevoegdheden (faillissement statutenAnders verenigbaarMetTaak gezamenlijkVereist
    bevelRechtbankOfRechterCommissaris : Bool) : Bool × Bool × Bool :=
  (!faillissement && !statutenAnders && verenigbaarMetTaak,
    !faillissement && !gezamenlijkVereist, !faillissement && bevelRechtbankOfRechterCommissaris)

/-- Art. 2:23a lid 4 en 5: de vereffenaar moet aangifte tot faillietverklaring doen
bij een vermoedelijk tekort, tenzij alle bekende schuldeisers hebben ingestemd
met voortzetting buiten faillissement. -/
@[artikel "2:23a" 4, artikel "2:23a" 5]
def art2_23a_aangifteFaillissement (inFaillissement vermoedelijkTekort alleBekendeStemmenIn : Bool) : Bool :=
  !inFaillissement && vermoedelijkTekort && !alleBekendeStemmenIn

/-- Eén ontbrekende instemming houdt de aangifteplicht bij een vermoedelijk tekort
in stand. Binnen faillissement geldt de gewone bevoegdheidsregeling niet. -/
theorem art2_23a_vermoedelijkTekort :
    art2_23a_aangifteFaillissement false true false = true ∧
    art2_23a_aangifteFaillissement false true true = false ∧
    art2_23a_bevoegdheden true false true false true = (false, false, false) ∧
    art2_23a_bevoegdheden false false true false true = (true, true, true) := by decide

/-- Art. 2:23b lid 1 en 3: het overschot na betaling van de schuldeisers komt in
verhouding tot de onderlinge rechten aan de aangewezen gerechtigden toe, anders
aan leden of aandeelhouders, en bij ontbreken daarvan aan de Staat.
De rechter kan bij verbodenverklaring de Staat aanwijzen volgens art. 2:20. -/
@[artikel "2:23b" 1, artikel "2:23b" 3]
def art2_23b_verdeling (waardeVermogen schulden : Nat) (statutaireRechten ledenRechten : List Nat)
    (rechterWijstStaatAan : Bool) : List Nat × Nat :=
  let overschot := waardeVermogen - schulden
  if rechterWijstStaatAan then ([], overschot)
  else if !statutaireRechten.isEmpty then (evenredig overschot statutaireRechten, 0)
  else if !ledenRechten.isEmpty then (evenredig overschot ledenRechten, 0)
  else ([], overschot)

/-- Art. 2:23b lid 2, 4 en 5: de rekening en verantwoording is vereist, naast
een plan van verdeling bij meerdere gerechtigden. De verzettermijn van twee maanden
loopt vanaf de latere dag van nederlegging en voorgeschreven bekendmaking. -/
@[artikel "2:23b" 2, artikel "2:23b" 4, artikel "2:23b" 5]
def art2_23b_verzettermijn (aantalGerechtigden : Nat) (neergelegd volledigBekendgemaakt : Option Dag) :
    Bool × Option Dag :=
  (decide (2 ≤ aantalGerechtigden),
    neergelegd.bind fun n => volledigBekendgemaakt.bind fun b => AlgemeneTermijnenwet.einddag (max n b) (.maanden 2))

/-- Art. 2:23b lid 6 en 7: een uitkering bij voorbaat vergt na aanvang van de
verzettermijn rechterlijke machtiging. De onherroepelijke afdoening van ieder
verzet wordt op dezelfde wijze meegedeeld, met het eventueel gewijzigde plan. -/
@[artikel "2:23b" 6, artikel "2:23b" 7]
def art2_23b_uitkeringEnMelding (voldoendeVermogen verzettermijnBegonnen gemachtigd
    elkVerzetOnherroepelijkAfgedaan planGewijzigd : Bool) : Bool × Bool × Bool :=
  (voldoendeVermogen && (!verzettermijnBegonnen || gemachtigd),
    elkVerzetOnherroepelijkAfgedaan, elkVerzetOnherroepelijkAfgedaan && planGewijzigd)

/-- Art. 2:23b lid 8–10: na zes maanden sinds de laatste betaalbaarstelling
worden niet opgehaalde bedragen geconsigneerd. De vereffening eindigt zodra de
vereffenaar geen baten meer kent. Na een maand legt hij aan de betrokken rechter
rekening en verantwoording van zijn beheer af. -/
@[artikel "2:23b" 8, artikel "2:23b" 9, artikel "2:23b" 10]
def art2_23b_slot (bedragOnopgehaald : Bool) (laatsteBetaalbaarstelling : Dag)
    (geenBatenBekendVanaf : Option Dag) (rechterBetrokken : Bool) (d : Dag) : Bool × Bool × Bool :=
  (bedragOnopgehaald && decide (Kalender.maandenLater laatsteBetaalbaarstelling 6 < d),
    geenBatenBekendVanaf.any (· ≤ d),
    rechterBetrokken && geenBatenBekendVanaf.any (fun einde => decide (Kalender.maandenLater einde 1 < d)))

/-- De schulden gaan voor op de verdeling en de statutaire gerechtigden gaan
voor de leden. Bij meerdere gerechtigden is een plan nodig. Na aanvang van
de verzettermijn is voor een uitkering machtiging vereist. -/
theorem art2_23b_overschot :
    art2_23b_verdeling 600 300 [1, 2] [1, 1] false = ([100, 200], 0) ∧
    art2_23b_verdeling 600 300 [1, 2] [1, 1] true = ([], 300) ∧
    art2_23b_verzettermijn 2 (some 1) none = (true, none) ∧
    art2_23b_uitkeringEnMelding true true false true true = (false, true, true) ∧
    art2_23b_slot false 0 (some 7) true 6 = (false, false, false) := by decide

/-- Art. 2:23c lid 1: de rechtbank kan op verzoek heropenen nadat het bestaan is
geëindigd, als een schuldeiser of saldogerechtigde opkomt of nog een bate blijkt.
Herleving geldt uitsluitend voor de vereffening, met terugvordering van het teveel. -/
@[artikel "2:23c" 1]
def art2_23c_heropening (opgehouden verzoekBelanghebbende schuldeiserOfGerechtigdeOfBate
    rechterHeropent : Bool) (ontvangen recht : Nat) : Bool × Nat :=
  let herleeft := opgehouden && verzoekBelanghebbende && schuldeiserOfGerechtigdeOfBate && rechterHeropent
  (herleeft, if herleeft then ontvangen - recht else 0)

/-- Art. 2:23c lid 2 en 2:19a lid 8: voor vorderingen van of tegen de
rechtspersoon loopt de verjaring door met de verlengingsregel van art. 3:320. -/
@[artikel "2:23c" 2, artikel "2:19a" 8]
def art2_23c_verjaring (ophouden : Dag) (herleefd : Option Dag) : Verlenging :=
  { grond := .tijdelijkNietBestaandeRechtspersoon, van := ophouden, tot := herleefd }

/-- Wanneer de heropende rechtspersoon intussen zou zijn geconfronteerd met
verjaring, resteert na herleving minimaal zes maanden volgens art. 3:320. -/
theorem art2_23c_verlengd (ophouden herleven einde : Dag) (h : ophouden ≤ einde)
    (ht : einde ≤ Kalender.maandenLater herleven 6) :
    (art2_23c_verjaring ophouden (some herleven)).verleng einde =
      some (Kalender.maandenLater herleven 6) := by
  simp [art2_23c_verjaring, Verlenging.verleng, Verlenging.einde, h, Nat.max_eq_right ht]

/-- Art. 2:25: afwijking van Boek 2 is alleen toegestaan voor zover de wet de
afwijking mogelijk maakt. -/
@[artikel "2:25"]
def art2_25_afwijkingToegestaan (wijktAf wetLaatAfwijkingToe : Bool) : Bool :=
  !wijktAf || wetLaatAfwijkingToe

/-- Afwijking van de gewone taakverdeling tussen vereffenaars is wettelijk
toegelaten. Een afwijking waarvoor geen wettelijke opening bestaat heeft die ruimte niet. -/
theorem art2_25_afwijkingVereffenaars :
    art2_25_afwijkingToegestaan true true = true ∧ art2_25_afwijkingToegestaan true false = false ∧
    art2_23a_bevoegdheden false true true true false = (false, false, false) ∧
    art2_23c_heropening true true true true 300 200 = (true, 100) ∧
    art2_23c_heropening true true true false 300 200 = (false, 0) := by decide

end Wetgeving.BurgerlijkWetboek
