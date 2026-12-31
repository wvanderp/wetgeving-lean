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
  /-- Lid 2 onder a: "een besluit tot omzetting"; `none`: niet genomen. -/
  besluitOmzetting : Option Besluitgebreken := none
  /-- Lid 2 onder b: "een besluit tot wijziging van de statuten"; `none`: niet genomen. -/
  besluitStatutenwijziging : Option Besluitgebreken := none
  /-- Lid 2 onder a: het besluit tot omzetting is "genomen met inachtneming van de vereisten voor een besluit tot statutenwijziging". Die
  verschillen per rechtsvorm; `OmzettingRechtspersoon.metBesluit` (in Samenhang) rekent ze uit met art. 2:42, 2:43, 2:121, 2:231 en 2:293. -/
  aanVereistenStatutenwijzigingVoldaan : Bool := false
  voorStemmen : Nat := 0
  uitgebrachteStemmen : Nat := 0
  vorderingVernietigingAanhangig : Bool := false
  /-- Lid 2 onder c: "een notariële akte van omzetting die de nieuwe statuten bevat". -/
  notarieleAkteMetNieuweStatuten : Bool := false
  rechtspersoonVerzoektMetNotarieelOntwerp : Bool := false
  /-- Lid 5: de belangen "van stemgerechtigden die niet hebben ingestemd" zijn onvoldoende ontzien. -/
  belangenTegenstemmersOnvoldoende : Bool := false
  /-- Lid 5: de belangen "van anderen" zijn onvoldoende ontzien. -/
  belangenAnderenOnvoldoende : Bool := false
  /-- Lid 5: van die anderen heeft "ten minste iemand zich tot de rechter … gewend". -/
  andereWenddeZichTotRechter : Bool := false
  /-- De rechter heeft de machtiging op het ontwerp verleend. -/
  machtigingVerleend : Bool := false
  /-- Lid 5, laatste zin: de notaris verklaart in de akte dat de machtiging op het ontwerp is verleend. -/
  notarisVerklaartMachtiging : Bool := false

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

/-- Art. 2:18 lid 5: de rechter weigert de machtiging: een vereist besluit ontbreekt of is nietig, een vordering tot vernietiging
is aanhangig, of belangen zijn onvoldoende ontzien. Belangen van anderen dan stemgerechtigden tellen als ten minste een
van hen naar de rechter is gegaan. -/
@[artikel "2:18" 5]
def OmzettingRechtspersoon.machtigingGeweigerd (o : OmzettingRechtspersoon) : Bool :=
  !(o.besluitOmzetting.any (·.geldigheid != .nietig) && o.besluitStatutenwijziging.any (·.geldigheid != .nietig)) ||
    o.vorderingVernietigingAanhangig || o.belangenTegenstemmersOnvoldoende ||
    (o.belangenAnderenOnvoldoende && o.andereWenddeZichTotRechter)

/-- Art. 2:18 lid 1–5: de rechtsvorm wijzigt na de twee vereiste besluiten en de notariële akte. Is machtiging vereist, dan
heeft de rechtspersoon haar met het notariële ontwerp gevraagd, is zij terecht verleend en verklaart de notaris dat. -/
@[artikel "2:18" 1, artikel "2:18" 2, artikel "2:18" 3, artikel "2:18" 4, artikel "2:18" 5]
def OmzettingRechtspersoon.vormNa (o : OmzettingRechtspersoon) : Rechtsvorm :=
  let besluiten := o.besluitOmzetting.any (·.geldigheid != .nietig) && o.besluitStatutenwijziging.any (·.geldigheid != .nietig)
  let machtiging := !o.machtigingVereist || (o.rechtspersoonVerzoektMetNotarieelOntwerp && !o.machtigingGeweigerd &&
    o.machtigingVerleend && o.notarisVerklaartMachtiging)
  if art2_3_rechtspersoon o.oud && art2_3_rechtspersoon o.nieuw && besluiten && o.aanVereistenStatutenwijzigingVoldaan &&
    o.stemmenVolstaan && o.notarieleAkteMetNieuweStatuten && machtiging then o.nieuw
  else o.oud

/-- Art. 2:18 lid 7 en 8: bij omzetting blijft de rechtspersoon bestaan en geeft hij haar op aan de registers.
Uitkomst: (bestaat, moet opgave doen). -/
@[artikel "2:18" 7, artikel "2:18" 8]
def OmzettingRechtspersoon.gevolgen (o : OmzettingRechtspersoon) : Bool × Bool :=
  (art2_3_rechtspersoon o.vormNa, o.vormNa != o.oud)

/-- Art. 2:18 lid 6: het vermogen dat een stichting bij haar omzetting had en de vruchten daarvan zijn beklemd. Dat geldt ook bij
een rechtspersoon op wie dit vermogen "krachtens fusie of splitsing" is overgegaan. -/
@[artikel "2:18" 6]
def OmzettingRechtspersoon.vermogenBeklemd (o : OmzettingRechtspersoon) (overgegaanDoorFusieOfSplitsing : Bool) : Bool :=
  (o.oud == .stichting && o.vormNa != .stichting) || overgegaanDoorFusieOfSplitsing

/-- Art. 2:18 lid 6: is het vermogen beklemd, dan "moet uit de statuten blijken" dat het alleen met toestemming van de rechter anders
mag worden besteed dan voor de omzetting was voorgeschreven. Uitkomst: (de statuten voldoen, deze besteding mag). -/
@[artikel "2:18" 6]
def art2_18_lid6_besteding (beklemd blijktUitStatuten andersBesteed toestemmingRechter : Bool) : Bool × Bool :=
  (!beklemd || blijktUitStatuten, !(beklemd && andersBesteed) || toestemmingRechter)

/-- Negen van tien stemmen volstaan voor omzetting van een vereniging in een bv.
Met acht stemmen blijft de rechtsvorm gelijk. Omzetting van een bv in een stichting
vereist bovendien rechterlijke machtiging en laat de rechtspersoon voortbestaan. -/
theorem art2_18_stemmenEnMachtiging :
    let o : OmzettingRechtspersoon :=
      { oud := .vereniging, nieuw := .beslotenVennootschap, besluitOmzetting := some {}, besluitStatutenwijziging := some {},
        aanVereistenStatutenwijzigingVoldaan := true, voorStemmen := 9, uitgebrachteStemmen := 10, notarieleAkteMetNieuweStatuten := true }
    let stichting := { o with oud := .beslotenVennootschap, nieuw := .stichting }
    o.vormNa = .beslotenVennootschap ∧
    ({ o with voorStemmen := 8 } : OmzettingRechtspersoon).vormNa = .vereniging ∧
    stichting.vormNa = .beslotenVennootschap ∧
    ({ stichting with rechtspersoonVerzoektMetNotarieelOntwerp := true, machtigingVerleend := true,
                      notarisVerklaartMachtiging := true } : OmzettingRechtspersoon).gevolgen = (true, true) := by decide

/-- **Alleen besluiten tot omzetting is niet genoeg: ook de statuten moeten bij besluit worden gewijzigd.** Bij een bv die vereniging
wordt, moet de rechter weigeren als de belangen van tegenstemmers tekortkomen, en bij schuldeisers en andere
buitenstaanders pas als een van hen zich meldt. Zonder de verklaring van de notaris werkt een verleende machtiging niet. -/
theorem art2_18_besluitenEnBelangen :
    let o : OmzettingRechtspersoon :=
      { oud := .beslotenVennootschap, nieuw := .vereniging, besluitOmzetting := some {}, besluitStatutenwijziging := some {},
        aanVereistenStatutenwijzigingVoldaan := true, voorStemmen := 9, uitgebrachteStemmen := 10, notarieleAkteMetNieuweStatuten := true,
        rechtspersoonVerzoektMetNotarieelOntwerp := true, machtigingVerleend := true, notarisVerklaartMachtiging := true }
    let anderen := { o with belangenAnderenOnvoldoende := true }
    o.vormNa = .vereniging ∧ anderen.vormNa = .vereniging ∧
    ({ o with aanVereistenStatutenwijzigingVoldaan := false } : OmzettingRechtspersoon).vormNa = .beslotenVennootschap ∧
    ({ anderen with andereWenddeZichTotRechter := true } : OmzettingRechtspersoon).vormNa = .beslotenVennootschap ∧
    ({ o with belangenTegenstemmersOnvoldoende := true } : OmzettingRechtspersoon).vormNa = .beslotenVennootschap ∧
    ({ o with vorderingVernietigingAanhangig := true } : OmzettingRechtspersoon).vormNa = .beslotenVennootschap ∧
    ({ o with notarisVerklaartMachtiging := false } : OmzettingRechtspersoon).vormNa = .beslotenVennootschap ∧
    ({ o with machtigingVerleend := false } : OmzettingRechtspersoon).vormNa = .beslotenVennootschap ∧
    ({ o with nieuw := .naamlozeVennootschap, besluitStatutenwijziging := none } : OmzettingRechtspersoon).vormNa =
      .beslotenVennootschap ∧
    ({ o with nieuw := .naamlozeVennootschap, besluitOmzetting := none } : OmzettingRechtspersoon).vormNa =
      .beslotenVennootschap := by decide

/-- **Het geld van een stichting blijft voor haar doel bestemd, ook als zij een bv wordt.** Dat moet in de nieuwe statuten staan. Een
omgezette vereniging heeft die beperking niet, tenzij zij zulk vermogen door een fusie kreeg. -/
theorem art2_18_stichtingsvermogen :
    let o : OmzettingRechtspersoon :=
      { oud := .stichting, nieuw := .beslotenVennootschap, besluitOmzetting := some {}, besluitStatutenwijziging := some {},
        aanVereistenStatutenwijzigingVoldaan := true, notarieleAkteMetNieuweStatuten := true, rechtspersoonVerzoektMetNotarieelOntwerp := true, machtigingVerleend := true,
        notarisVerklaartMachtiging := true }
    let vereniging := { o with oud := .vereniging, voorStemmen := 9, uitgebrachteStemmen := 10 }
    o.vermogenBeklemd false = true ∧ ({ o with machtigingVerleend := false } : OmzettingRechtspersoon).vermogenBeklemd false = false ∧
    vereniging.vormNa = .beslotenVennootschap ∧ vereniging.vermogenBeklemd false = false ∧ vereniging.vermogenBeklemd true = true ∧
    art2_18_lid6_besteding true false true false = (false, false) ∧ art2_18_lid6_besteding true true true true = (true, true) ∧
    art2_18_lid6_besteding true true false false = (true, true) ∧ art2_18_lid6_besteding false false true false = (true, true) := by
  decide

/-- Wie besluit tot ontbinding (art. 2:19 lid 1 onder a) of een bewaarder aanwijst (art. 2:24 lid 1). -/
@[artikel "2:19" 1, artikel "2:24" 1]
inductive Ontbindingsorgaan where
  | algemeneVergadering | bestuur | ander
  deriving DecidableEq, Repr

/-- Art. 2:19 lid 1 onder a: "de algemene vergadering of, indien de rechtspersoon een stichting is, … het bestuur tenzij in de
statuten anders is voorzien". De uitzondering hoort bij de stichting. `volgensStatuten`: het orgaan dat haar statuten aanwijzen. -/
@[artikel "2:19" 1]
def art2_19_lid1_orgaan (vorm : Rechtsvorm) (volgensStatuten : Option Ontbindingsorgaan) : Ontbindingsorgaan :=
  if vorm == .stichting then volgensStatuten.getD .bestuur else .algemeneVergadering

/-- Art. 2:19 lid 1: de ontbindingsgrond bepaalt of de rechtspersoon van rechtswege
dan wel door besluit, beschikking of uitspraak wordt ontbonden. -/
@[artikel "2:19" 1]
inductive OntbindingsgrondRechtspersoon where
  /-- `door`: wie besloot; `volgensStatuten`: het orgaan dat de statuten van een stichting aanwijzen. -/
  | besluit (door : Ontbindingsorgaan) (volgensStatuten : Option Ontbindingsorgaan) (gebrek : Besluitgebreken)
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
  | .besluit door statuten gebrek =>
    art2_3_rechtspersoon vorm && door == art2_19_lid1_orgaan vorm statuten && gebrek.geldigheid != .nietig
  | .statutaireGebeurtenis ingetreden buiten => art2_3_rechtspersoon vorm && ingetreden && buiten
  | .faillissement opgeheven insolventie => art2_3_rechtspersoon vorm && (opgeheven || insolventie)
  | .ontbrekenAlleLeden => ([Rechtsvorm.vereniging, .cooperatie, .onderlingeWaarborgmaatschappij]).contains vorm
  | .beschikkingKamerVanKoophandel ontbonden | .rechterlijkeUitspraak ontbonden =>
    art2_3_rechtspersoon vorm && ontbonden

/-- **Het bestuur van een bv kan haar niet ontbinden, dat van een stichting wel**, tenzij haar statuten een ander aanwijzen. -/
theorem art2_19_bevoegdOrgaan :
    let door (o : Ontbindingsorgaan) (s : Option Ontbindingsorgaan) := OntbindingsgrondRechtspersoon.besluit o s {}
    (door .bestuur none).geldt .beslotenVennootschap = false ∧ (door .algemeneVergadering none).geldt .beslotenVennootschap = true ∧
    (door .bestuur none).geldt .stichting = true ∧ (door .bestuur (some .ander)).geldt .stichting = false ∧
    (door .ander (some .ander)).geldt .stichting = true ∧
    (door .bestuur (some .bestuur)).geldt .beslotenVennootschap = false := by decide

/-- Wie de rechtbank iets verzoekt over ontbinding of vereffening. -/
@[artikel "2:19" 2, artikel "2:23" 2]
inductive VerzoekerOntbinding where
  | bestuur | belanghebbende | openbaarMinisterie | ander
  deriving DecidableEq, Repr

/-- Art. 2:19 lid 2: op verzoek van bestuur, belanghebbende of OM verklaart de rechtbank "of en op welk tijdstip" de rechtspersoon is
ontbonden, maar alleen bij een statutaire gebeurtenis of het wegvallen van alle leden. Uitkomst: `none`: geen verklaring;
`some none`: hij is niet ontbonden; `some (some d)`: ontbonden op dag `d`. -/
@[artikel "2:19" 2]
def OntbindingsgrondRechtspersoon.verklaringRechtbank (grond : OntbindingsgrondRechtspersoon)
    (vorm : Rechtsvorm) (verzoeker : VerzoekerOntbinding) (tijdstip : Dag) : Option (Option Dag) :=
  match grond with
  | .statutaireGebeurtenis .. | .ontbrekenAlleLeden =>
    if verzoeker != .ander then some (if grond.geldt vorm then some tijdstip else none) else none
  | _ => none

/-- Art. 2:19 lid 2, laatste zin: de griffier zorgt dat de uitspraak in het register komt: zij houdt de verklaring in, is
onherroepelijk en de rechtspersoon staat ingeschreven. -/
@[artikel "2:19" 2]
def art2_19_lid2_inschrijven (verklaring : Option (Option Dag)) (inKrachtVanGewijsde inRegister : Bool) : Bool :=
  verklaring.isSome && inKrachtVanGewijsde && inRegister

/-- **De rechtbank kan ook verklaren dat een rechtspersoon nog bestaat.** Over een gewoon ontbindingsbesluit geeft zij deze verklaring niet,
en in het register komt de uitspraak pas als zij vaststaat. -/
theorem art2_19_verklaring (d : Dag) :
    (OntbindingsgrondRechtspersoon.statutaireGebeurtenis true true).verklaringRechtbank .stichting .belanghebbende d = some (some d) ∧
    (OntbindingsgrondRechtspersoon.statutaireGebeurtenis false true).verklaringRechtbank .stichting .bestuur d = some none ∧
    (OntbindingsgrondRechtspersoon.statutaireGebeurtenis true true).verklaringRechtbank .stichting .ander d = none ∧
    (OntbindingsgrondRechtspersoon.besluit .bestuur none {}).verklaringRechtbank .stichting .openbaarMinisterie d = none ∧
    art2_19_lid2_inschrijven (some none) true true = true ∧ art2_19_lid2_inschrijven (some (some d)) false true = false ∧
    art2_19_lid2_inschrijven none true true = false ∧ art2_19_lid2_inschrijven (some none) true false = false := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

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

/-- Art. 2:19 lid 6, tweede zin: het einde door afloop van de vereffening geeft de faillissementscurator op als de vereffening in
faillissement plaatsvond, en anders de vereffenaar. -/
@[artikel "2:19" 6]
def art2_19_lid6_opgave (inFaillissement : Bool) : OpgaveOntbinding := if inFaillissement then .curator else .vereffenaar

/-- Na rechterlijke ontbinding zonder baten verzorgt de griffier de opgave
van ontbinding en het bestuur die van het onmiddellijke einde. Zijn er wel baten, dan
geeft wie vereffent het einde op. -/
theorem art2_19_opgaveZonderBaten :
    (OntbindingsgrondRechtspersoon.rechterlijkeUitspraak true).opgave false true =
      (.griffier, some .bestuur) ∧
    (OntbindingsgrondRechtspersoon.beschikkingKamerVanKoophandel true).opgave false true =
      (.kamerVanKoophandel, some .kamerVanKoophandel) ∧
    art2_19_lid6_opgave true = ((OntbindingsgrondRechtspersoon.faillissement false true).opgave true false).1 ∧
    art2_19_lid6_opgave false = .vereffenaar := by decide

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
    OntbindingsgrondRechtspersoon.ontbrekenAlleLeden.verklaringRechtbank .vereniging .belanghebbende o = some (some o) ∧
    OntbindingsgrondRechtspersoon.ontbrekenAlleLeden.verklaringRechtbank .stichting .belanghebbende o = some none ∧
    art2_19_eindeRechtspersoon (some o) false none = some o ∧
    art2_19_registerGevolgen o true (some e) o = (true, some (Kalender.jarenLater e 10)) ∧
    art2_19_registerGevolgen o true (some e) e = (false, some (Kalender.jarenLater e 10)) := by
  simp [OntbindingsgrondRechtspersoon.verklaringRechtbank, OntbindingsgrondRechtspersoon.geldt,
    art2_19_registerGevolgen, art2_19_eindeRechtspersoon, h]

/-- Art. 2:21 lid 2: de termijn die de rechtbank aan de rechtspersoon heeft "vergund". -/
@[artikel "2:21" 2]
inductive HersteltermijnRechtspersoon where
  | geen | loopt
  /-- `voldoet`: hij is "na afloop daarvan een rechtspersoon … die aan de eisen van de wet voldoet". -/
  | afgelopen (voldoet : Bool)
  deriving DecidableEq, Repr

/-- Art. 2:21: de rechtbank ontbindt op verzoek van een belanghebbende of het OM bij gebreken in de totstandkoming, statuten die niet aan
de wet voldoen of een onjuiste rechtsvorm (lid 1). Zij doet dat niet als hij na een vergunde termijn "aan de eisen van de wet voldoet", en
ook nog niet zolang die termijn loopt (lid 2). Zij kan ontbinden bij overtreding van "de in dit boek voor zijn rechtsvorm gestelde
verboden" of bij ernstige strijd met de statuten (lid 3). Gekozen lezing: lid 2 houdt alleen ontbinding volgens lid 1 tegen, want de eisen
van de wet sluiten aan bij de gebreken van lid 1, en lid 3 gaat over gedrag. Naar de letter ("ontbindt de rechtspersoon niet") geldt lid 2
ook voor lid 3. Uitkomst: (moet ontbinden, kan ontbinden). -/
@[artikel "2:21" 1, artikel "2:21" 2, artikel "2:21" 3, artikel "2:21" 4]
def art2_21_ontbinding (verzoeker : VerzoekerOntbinding) (gebrekkigOntstaan onwettigeStatuten onjuisteRechtsvorm : Bool)
    (termijn : HersteltermijnRechtspersoon) (overtreedtVerbodBoek2VoorRechtsvorm ernstigeStrijdStatuten : Bool) : Bool × Bool :=
  if !(verzoeker == .belanghebbende || verzoeker == .openbaarMinisterie) then (false, false)
  else
    let verplicht := (gebrekkigOntstaan || onwettigeStatuten || onjuisteRechtsvorm) &&
      (termijn == .geen || termijn == .afgelopen false)
    (verplicht, verplicht || overtreedtVerbodBoek2VoorRechtsvorm || ernstigeStrijdStatuten)

/-- **Wie van de rechter een termijn krijgt, wordt zolang die loopt niet ontbonden om zijn gebreken, en daarna alleen als hij nog niet aan de wet
voldoet.** Wie uit zichzelf herstelt zonder termijn, valt daar niet onder. Ernstige strijd met de statuten is een eigen grond, waarbij de
rechtbank kan kiezen, ook tijdens of na zo'n termijn. Het bestuur kan deze ontbinding niet verzoeken. -/
theorem art2_21_herstel :
    let bij (t : HersteltermijnRechtspersoon) := art2_21_ontbinding .belanghebbende true false false t false false
    let om := art2_21_ontbinding .openbaarMinisterie
    bij .geen = (true, true) ∧ bij .loopt = (false, false) ∧ bij (.afgelopen true) = (false, false) ∧
    bij (.afgelopen false) = (true, true) ∧ om false true false .geen false false = (true, true) ∧
    om false false true .geen false false = (true, true) ∧ om false false false .geen false true = (false, true) ∧
    om false false false .geen true false = (false, true) ∧ om true false false (.afgelopen true) false true = (false, true) ∧
    om true false false .loopt true false = (false, true) ∧ om false false false .geen false false = (false, false) ∧
    art2_21_ontbinding .bestuur true true true .geen true true = (false, false) := by decide

/-- Art. 2:22 lid 1 en 4: bewind kan op verzoek tijdens het geding worden
ingesteld. Het werkt vanaf de in de beschikking vermelde dag, en eindigt uiterlijk
als de uitspraak over ontbinding onherroepelijk wordt. -/
@[artikel "2:22" 1, artikel "2:22" 4]
def art2_22_bewind (verzoekAanhangig bewindVerzocht : Bool) (ingang intrekking onherroepelijk : Option Dag) (d : Dag) : Bool :=
  verzoekAanhangig && bewindVerzocht && ingang.any (· ≤ d) && (eerste intrekking onherroepelijk).all (d < ·)

/-- Art. 2:22 lid 2: de beschikking is volledig: zij benoemt "een of meer bewindvoerders, en regelt hun bevoegdheden en hun beloning". -/
@[artikel "2:22" 2]
def art2_22_lid2_volledig (bewindvoerders : List Nat) (bevoegdhedenGeregeld beloningGeregeld : Bool) : Bool :=
  !bewindvoerders.isEmpty && bevoegdhedenGeregeld && beloningGeregeld

/-- Art. 2:22 lid 5 en 2:23 lid 4: de bewindvoerder geeft de beschikking op aan de registers waar de rechtspersoon is ingeschreven, de
vereffenaar zijn optreden, en beiden "de gegevens over zichzelf" die van een bestuurder worden verlangd. -/
@[artikel "2:22" 5, artikel "2:23" 4]
def opgaveAanRegister (rechtspersoonIngeschreven beschikkingOfOptreden gegevensOverZichzelf : Bool) : Bool :=
  !rechtspersoonIngeschreven || (beschikkingOfOptreden && gegevensOverZichzelf)

/-- **Een bewind zonder bewindvoerder of zonder geregelde beloning is niet af**, en wie zijn eigen gegevens weglaat, heeft geen volledige
opgave gedaan. Staat de rechtspersoon nergens ingeschreven, dan valt er niets op te geven. -/
theorem art2_22_beschikkingEnOpgave : art2_22_lid2_volledig [1] true true = true ∧ art2_22_lid2_volledig [] true true = false ∧
    art2_22_lid2_volledig [1] false true = false ∧ art2_22_lid2_volledig [1, 2] true false = false ∧
    opgaveAanRegister true true true = true ∧ opgaveAanRegister true true false = false ∧
    opgaveAanRegister true false true = false ∧ opgaveAanRegister false false false = true := by decide

/-- Art. 2:22 lid 3 en 6: een orgaan heeft voorafgaande goedkeuring nodig, een
vertegenwoordiger medewerking. Voor inschrijving wordt de wederpartij beschermd
als zij onbekend was met het bewind en dat ook mocht zijn. -/
@[artikel "2:22" 3, artikel "2:22" 6]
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

/-- Art. 2:23 lid 1, eerste en derde zin: bij rechterlijke ontbinding benoemt de rechter de
vereffenaars. Anders gaan rechterlijk benoemden en statutair aangewezen
vereffenaars voor de bestuurders. -/
@[artikel "2:23" 1]
def art2_23_vereffenaars (rechterlijkeOntbinding : Bool) (doorRechter volgensStatuten bestuurders : List Nat) : List Nat :=
  if rechterlijkeOntbinding || !doorRechter.isEmpty then doorRechter
  else if !volgensStatuten.isEmpty then volgensStatuten else bestuurders

/-- Art. 2:23 lid 1, tweede zin: de bepalingen over benoeming, schorsing, ontslag en toezicht bij bestuurders gelden voor een vereffenaar
die niet door de rechter is benoemd, "voor zover de statuten niet anders bepalen". -/
@[artikel "2:23" 1]
def art2_23_lid1_bestuurdersregels (doorRechterBenoemd statutenAnders : Bool) : Bool := !doorRechterBenoemd && !statutenAnders

/-- Art. 2:23 lid 2: benoeming van vereffenaars. Ontslaat de rechter een vereffenaar, dan kan hij een ander benoemen. "Ontbreken
vereffenaars", dan doet de rechtbank dat op verzoek van een belanghebbende of het OM. Uitkomst: (kan, moet). -/
@[artikel "2:23" 2]
def art2_23_lid2_benoeming (rechterOntsloegVereffenaar : Bool) (vereffenaars : List Nat) (verzoeker : Option VerzoekerOntbinding) :
    Bool × Bool :=
  let moet := vereffenaars.isEmpty && verzoeker.any fun v => v == .belanghebbende || v == .openbaarMinisterie
  (rechterOntsloegVereffenaar || moet, moet)

/-- Art. 2:23 lid 2, laatste zin: het recht op beloning van wie door de rechter is benoemd: wat die hem toekent. -/
@[artikel "2:23" 2]
def art2_23_lid2_beloning (doorRechterBenoemd : Bool) (toegekend : Option Nat) : Option Nat :=
  if doorRechterBenoemd then toegekend else none

/-- Art. 2:23 lid 3: vanaf wanneer de griffier de benoeming "terstond" meedeelt: bij een beslissing die bij voorraad uitvoerbaar is meteen,
"en anders, zodra zij in kracht van gewijsde is gegaan". -/
@[artikel "2:23" 3]
def art2_23_lid3_meedelenVanaf (beslissing : Dag) (uitvoerbaarBijVoorraad : Bool) (inKrachtVanGewijsde : Option Dag) : Option Dag :=
  if uitvoerbaarBijVoorraad then some beslissing else inKrachtVanGewijsde

/-- Art. 2:23 lid 3: een benoeming door de rechter gaat in "daags nadat de griffier" haar heeft meegedeeld. -/
@[artikel "2:23" 3]
def art2_23_ingang (griffierDeeldeMee : Option Dag) : Option Dag :=
  griffierDeeldeMee.map (· + 1)

/-- **Is er geen vereffenaar, dan moet de rechtbank er op verzoek een benoemen; na ontslag mag zij het.** Een beroep houdt de benoeming op,
tenzij zij bij voorraad uitvoerbaar is. Wie de rechter benoemt, valt niet onder de regels voor bestuurders en krijgt zijn beloning van de rechter. -/
theorem art2_23_benoeming (d : Dag) :
    art2_23_lid2_benoeming false (art2_23_vereffenaars true [] [2] [1]) (some .belanghebbende) = (true, true) ∧
    art2_23_lid2_benoeming false (art2_23_vereffenaars false [] [] [1]) (some .belanghebbende) = (false, false) ∧
    art2_23_lid2_benoeming false [] (some .bestuur) = (false, false) ∧ art2_23_lid2_benoeming false [] none = (false, false) ∧
    art2_23_lid2_benoeming true [1] none = (true, false) ∧
    art2_23_ingang (art2_23_lid3_meedelenVanaf d true none) = some (d + 1) ∧
    art2_23_ingang (art2_23_lid3_meedelenVanaf d false none) = none ∧
    art2_23_ingang (art2_23_lid3_meedelenVanaf d false (some (d + 90))) = some (d + 91) ∧
    art2_23_lid1_bestuurdersregels false false = true ∧ art2_23_lid1_bestuurdersregels true false = false ∧
    art2_23_lid1_bestuurdersregels false true = false ∧
    art2_23_lid2_beloning true (some 500) = some 500 ∧ art2_23_lid2_beloning false (some 500) = none := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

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

/-- De rechters die art. 2:23a lid 2 noemt. -/
@[artikel "2:23a" 2]
inductive RechterBijVereffening where
  /-- "de rechter die bij de vereffening is betrokken". -/
  | betrokkenRechter
  | kantonrechter
  deriving DecidableEq, Repr

/-- Art. 2:23a lid 2: wie op verzoek van een van de vereffenaars beslist als zij het oneens zijn: de betrokken rechter, "en anders de
kantonrechter". Dezelfde rechter kan het loon onder hen verdelen. `none`: er is geen verschil van mening of niemand verzoekt. -/
@[artikel "2:23a" 2, artikel "2:23a" 5]
def art2_23a_lid2_geschil (inFaillissement verschilVanMening verzoekVereffenaar rechterBetrokken : Bool) : Option RechterBijVereffening :=
  if !inFaillissement && verschilVanMening && verzoekVereffenaar then
    some (if rechterBetrokken then .betrokkenRechter else .kantonrechter)
  else none

/-- Een beslissing van de rechter rond de vereffening. -/
@[artikel "2:23a" 3, artikel "2:24" 2]
inductive BeslissingRondVereffening where
  /-- Een bevel of aanwijzing van de rechtbank of de rechter-commissaris (art. 2:23a lid 3). -/
  | bevelOfAanwijzing
  /-- De benoeming van een bewaarder door de kantonrechter (art. 2:24 lid 2). -/
  | benoemingBewaarder
  /-- Bijvoorbeeld het ontslag van een vereffenaar. -/
  | andere
  deriving DecidableEq, Repr

/-- Art. 2:23a lid 3 en 2:24 lid 2: tegen deze beslissing "staan geen rechtsmiddelen open". -/
@[artikel "2:23a" 3, artikel "2:24" 2]
def BeslissingRondVereffening.zonderRechtsmiddel (b : BeslissingRondVereffening) : Bool := b != .andere

/-- **Ruziënde vereffenaars gaan naar de rechter die de vereffening al kent, en anders naar de kantonrechter.** Tegen een bevel van de
rechtbank kan een vereffenaar niet in beroep, tegen zijn ontslag sluiten deze artikelen dat niet uit. -/
theorem art2_23a_geschilEnBevel : art2_23a_lid2_geschil false true true true = some .betrokkenRechter ∧
    art2_23a_lid2_geschil false true true false = some .kantonrechter ∧ art2_23a_lid2_geschil false true false true = none ∧
    art2_23a_lid2_geschil false false true true = none ∧ art2_23a_lid2_geschil true true true true = none ∧
    BeslissingRondVereffening.bevelOfAanwijzing.zonderRechtsmiddel = true ∧
    BeslissingRondVereffening.benoemingBewaarder.zonderRechtsmiddel = true ∧
    BeslissingRondVereffening.andere.zonderRechtsmiddel = false := by decide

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

/-- Art. 2:23b lid 1: het overschot na betaling van de schuldeisers gaat "in verhouding tot ieders recht" naar wie de statuten
aanwijzen, "of anders" naar leden of aandeelhouders, en als niemand recht heeft naar de Staat. Alleen de rechter die op grond van art. 2:20
verbiedt (`verbodenOpGrondVan20`), kan bepalen dat het naar de Staat gaat. In faillissement geldt het artikel niet (art. 2:23a lid 5): dan
verdeelt het niets. Er wordt gerekend in hele eenheden, bijvoorbeeld eurocent, naar beneden afgerond; wat zo blijft liggen, geeft
`art2_23b_afrondingsrest` en komt ook aan de gerechtigden toe. Uitkomst: (per gerechtigde, aan de Staat). -/
@[artikel "2:23b" 1, artikel "2:23a" 5]
def art2_23b_verdeling (inFaillissement : Bool) (waardeVermogen schulden : Nat) (statutaireRechten ledenRechten : List Nat)
    (verbodenOpGrondVan20 rechterBepaaltStaat : Bool) : List Nat × Nat :=
  let overschot := waardeVermogen - schulden
  if inFaillissement then ([], 0)
  else if verbodenOpGrondVan20 && rechterBepaaltStaat then ([], overschot)
  else if statutaireRechten.sum != 0 then (evenredig overschot statutaireRechten, 0)
  else if ledenRechten.sum != 0 then (evenredig overschot ledenRechten, 0)
  else ([], overschot)

/-- Art. 2:23b lid 1: wat door het afronden overblijft als dit overschot naar deze rechten is verdeeld. -/
@[artikel "2:23b" 1]
def art2_23b_afrondingsrest (overschot : Nat) (rechten : List Nat) : Nat := overschot - (evenredig overschot rechten).sum

/-- **Er verdwijnt geen cent**: de uitkeringen en de afrondingsrest zijn samen het overschot. Van 100 cent voor drie gelijke gerechtigden
blijft er 1 over. -/
theorem art2_23b_nietsVerdwijnt (overschot : Nat) (rechten : List Nat) :
    (evenredig overschot rechten).sum + art2_23b_afrondingsrest overschot rechten = overschot ∧
    art2_23b_afrondingsrest 100 [1, 1, 1] = 1 :=
  ⟨Nat.add_sub_of_le (evenredig_nietMeer overschot rechten), by decide⟩

/-- **Alleen bij een verbod kan de rechter het overschot aan de Staat geven**, niet bij een ontbinding wegens een gebrekkige oprichting. In
faillissement verdeelt de vereffenaar niets volgens dit artikel. -/
theorem art2_23b_staat :
    art2_23b_verdeling false 600 300 [1, 2] [1, 1] (art2_20_lid1_verbieden true { bedreigtRechtsstaat := true }) true = ([], 300) ∧
    art2_23b_verdeling false 600 300 [1, 2] [1, 1] (art2_20_lid1_verbieden true {}) true = ([100, 200], 0) ∧
    art2_23b_verdeling false 600 300 [1, 2] [1, 1] true false = ([100, 200], 0) ∧
    art2_23b_verdeling false 600 300 [] [1, 1] false false = ([150, 150], 0) ∧
    art2_23b_verdeling false 600 300 [] [] false false = ([], 300) ∧
    art2_23b_verdeling true 600 300 [1, 2] [1, 1] false false = ([], 0) := by decide

/-- Art. 2:23b lid 2: de rekening en verantwoording laat "omvang en samenstelling van het overschot" zien. "Zijn er twee of meer
gerechtigden", dan is er ook een plan van verdeling met "de grondslagen der verdeling". -/
@[artikel "2:23b" 2]
def art2_23b_lid2_stukken (aantalGerechtigden : Nat) (rekeningMetOmvangEnSamenstelling planMetGrondslagen : Bool) : Bool :=
  rekeningMetOmvangEnSamenstelling && (decide (aantalGerechtigden < 2) || planMetGrondslagen)

/-- Art. 2:23b lid 3: hoe iets anders dan geld wordt verdeeld. -/
@[artikel "2:23b" 3]
inductive OverschotVerdeling where
  /-- Onder a: ieder een gedeelte. -/
  | toedeling
  /-- Onder b: een of meer krijgen meer dan hun deel, "tegen vergoeding van de overwaarde". -/
  | overbedeling (overwaardeVergoed : Bool)
  /-- Onder c: "verdeling van de netto-opbrengst na verkoop". -/
  | verkoop
  | anders
  deriving DecidableEq, Repr

/-- Art. 2:23b lid 3: deze wijze van verdeling komt in aanmerking voor wat geen geld is. Een aanwijzing in de statuten of een rechterlijke
beschikking gaat voor. -/
@[artikel "2:23b" 3]
def OverschotVerdeling.komtInAanmerking (w : OverschotVerdeling) (aanwijzing : Option OverschotVerdeling) : Bool :=
  match aanwijzing with
  | some a => w == a
  | none => w matches .toedeling | .overbedeling true | .verkoop

/-- Art. 2:23b lid 4: waar en wanneer de rekening en het plan zijn neergelegd en bekendgemaakt. -/
@[artikel "2:23b" 4]
structure NederleggingVereffening where
  rechtspersoonIngeschreven : Bool := true
  bijRegister : Option Dag := none
  heeftKantoor : Bool := true
  opKantoor : Option Dag := none
  /-- "op een andere plaats in het arrondissement waar de rechtspersoon woonplaats heeft". -/
  eldersInArrondissement : Option Dag := none
  /-- "in een nieuwsblad bekend waar en tot wanneer zij ter inzage liggen". -/
  nieuwsblad : Option Dag := none
  /-- "De rechter kan aankondiging in de Staatscourant bevelen." -/
  staatscourantBevolen : Bool := false
  staatscourant : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 2:23b lid 4: de dag waarop de stukken overal liggen waar het moet: bij het register als de rechtspersoon is ingeschreven, "en in elk
geval" op zijn kantoor, "als dat er is, of op een andere plaats" in het arrondissement. -/
@[artikel "2:23b" 4]
def NederleggingVereffening.neergelegd (n : NederleggingVereffening) : Option Dag :=
  let terPlaatse := if n.heeftKantoor then n.opKantoor else n.eldersInArrondissement
  if n.rechtspersoonIngeschreven then terPlaatse.bind fun p => n.bijRegister.map (max p) else terPlaatse

/-- Art. 2:23b lid 4: de dag waarop de nederlegging in het nieuwsblad stond en, als de rechter dat beval, ook in de Staatscourant. -/
@[artikel "2:23b" 4]
def NederleggingVereffening.bekendgemaakt (n : NederleggingVereffening) : Option Dag :=
  if n.staatscourantBevolen then n.nieuwsblad.bind fun k => n.staatscourant.map (max k) else n.nieuwsblad

/-- Art. 2:23b lid 4: de laatste dag van de "twee maanden" waarin de stukken voor ieder ter inzage liggen. -/
@[artikel "2:23b" 4]
def NederleggingVereffening.inzageTot (n : NederleggingVereffening) : Option Dag :=
  n.neergelegd.bind (AlgemeneTermijnenwet.einddag · (.maanden 2))

/-- Art. 2:23b lid 5 en 7: het verzet, de afloop ervan en een gewijzigd plan worden meegedeeld "op de zelfde wijze" als de nederlegging: in een
nieuwsblad en, als de rechter dat beval, in de Staatscourant. -/
@[artikel "2:23b" 5, artikel "2:23b" 7]
def NederleggingVereffening.zelfdeWijze (n : NederleggingVereffening) (inNieuwsblad inStaatscourant : Bool) : Bool :=
  inNieuwsblad && (!n.staatscourantBevolen || inStaatscourant)

/-- Art. 2:23b lid 5: de laatste dag voor verzet, twee maanden na de nederlegging en de bekendmaking, welke van de twee het laatst was. -/
@[artikel "2:23b" 5, artikel "2:23a" 5]
def NederleggingVereffening.verzetUiterlijk (n : NederleggingVereffening) (inFaillissement : Bool) : Option Dag :=
  if inFaillissement then none
  else n.neergelegd.bind fun a => n.bekendgemaakt.bind fun b => AlgemeneTermijnenwet.einddag (max a b) (.maanden 2)

/-- Wie tegen de rekening of het plan van verdeling opkomt. -/
@[artikel "2:23b" 5]
inductive VerzetterVereffening where
  | schuldeiser | gerechtigde | ander
  deriving DecidableEq, Repr

/-- Art. 2:23b lid 5: "iedere schuldeiser of gerechtigde" kan op tijd in verzet komen "door het indienen van een verzoek bij de rechtbank". -/
@[artikel "2:23b" 5]
def art2_23b_lid5_verzet (wie : VerzetterVereffening) (verzoekBijRechtbank : Bool) (uiterlijk : Option Dag) (op : Dag) : Bool :=
  wie != .ander && verzoekBijRechtbank && uiterlijk.any (op ≤ ·)

/-- **De termijn voor verzet begint pas als alles is gedaan: neergelegd, in de krant en zo nodig in de Staatscourant.** Zonder een van deze loopt
zij niet. Heeft de rechtspersoon geen kantoor meer, dan liggen de stukken elders in het arrondissement. -/
theorem art2_23b_verzettermijn :
    let d := Datum.nr ⟨2026, 9, 1⟩
    let n : NederleggingVereffening := { bijRegister := some d, opKantoor := some (d - 1), nieuwsblad := some (Datum.nr ⟨2026, 9, 3⟩) }
    let stcrt := { n with staatscourantBevolen := true }
    let zonderKantoor := { n with heeftKantoor := false, opKantoor := none }
    n.verzetUiterlijk false = some (Datum.nr ⟨2026, 11, 3⟩) ∧ n.inzageTot = some (Datum.nr ⟨2026, 11, 2⟩) ∧
    n.verzetUiterlijk true = none ∧ stcrt.verzetUiterlijk false = none ∧
    ({ stcrt with staatscourant := some (Datum.nr ⟨2026, 9, 10⟩) } : NederleggingVereffening).verzetUiterlijk false =
      some (Datum.nr ⟨2026, 11, 10⟩) ∧
    ({ n with nieuwsblad := none } : NederleggingVereffening).verzetUiterlijk false = none ∧
    ({ n with bijRegister := none } : NederleggingVereffening).verzetUiterlijk false = none ∧
    ({ n with bijRegister := none, rechtspersoonIngeschreven := false } : NederleggingVereffening).neergelegd = some (d - 1) ∧
    ({ n with opKantoor := none, eldersInArrondissement := some d } : NederleggingVereffening).neergelegd = none ∧
    zonderKantoor.neergelegd = none ∧
    ({ zonderKantoor with eldersInArrondissement := some d } : NederleggingVereffening).neergelegd = some d ∧
    n.zelfdeWijze true false = true ∧ stcrt.zelfdeWijze true false = false ∧ n.zelfdeWijze false true = false ∧
    art2_23b_lid5_verzet .schuldeiser true (n.verzetUiterlijk false) (Datum.nr ⟨2026, 11, 3⟩) = true ∧
    art2_23b_lid5_verzet .gerechtigde true (n.verzetUiterlijk false) (Datum.nr ⟨2026, 11, 4⟩) = false ∧
    art2_23b_lid5_verzet .ander true (n.verzetUiterlijk false) d = false ∧
    art2_23b_lid5_verzet .schuldeiser false (n.verzetUiterlijk false) d = false := by decide +kernel

/-- Art. 2:23b lid 6 en 7: een uitkering bij voorbaat vergt na aanvang van de
verzettermijn rechterlijke machtiging. De onherroepelijke afdoening van ieder
verzet wordt meegedeeld (`NederleggingVereffening.zelfdeWijze`), met het eventueel gewijzigde plan.
Uitkomst: (uitkeren mag, afloop meedelen, gewijzigd plan meedelen). -/
@[artikel "2:23b" 6, artikel "2:23b" 7, artikel "2:23a" 5]
def art2_23b_uitkeringEnMelding (inFaillissement voldoendeVermogen verzettermijnBegonnen gemachtigd
    elkVerzetOnherroepelijkAfgedaan planGewijzigd : Bool) : Bool × Bool × Bool :=
  if inFaillissement then (false, false, false)
  else (voldoendeVermogen && (!verzettermijnBegonnen || gemachtigd),
    elkVerzetOnherroepelijkAfgedaan, elkVerzetOnherroepelijkAfgedaan && planGewijzigd)

/-- Art. 2:23b lid 8–10: bedragen waarover "niet binnen zes maanden na de laatste betaalbaarstelling is beschikt",
worden geconsigneerd. De vereffening eindigt zodra de vereffenaar geen baten meer kent. "Na verloop van een maand"
legt hij aan de betrokken rechter rekening en verantwoording van zijn beheer af; op die maand past de Algemene termijnenwet, op de zes
maanden niet (art. 4 onder a van die wet).
Uitkomst: (consigneren, vereffening geëindigd, verantwoorden). -/
@[artikel "2:23b" 8, artikel "2:23b" 9, artikel "2:23b" 10, artikel "2:23a" 5]
def art2_23b_slot (inFaillissement bedragOnopgehaald : Bool) (laatsteBetaalbaarstelling : Dag)
    (geenBatenBekendVanaf : Option Dag) (rechterBetrokken : Bool) (d : Dag) : Bool × Bool × Bool :=
  if inFaillissement then (false, false, false)
  else (bedragOnopgehaald && decide (Kalender.maandenLater laatsteBetaalbaarstelling 6 < d),
    geenBatenBekendVanaf.any (· ≤ d),
    rechterBetrokken && (geenBatenBekendVanaf.bind (AlgemeneTermijnenwet.einddag · (.maanden 1))).any (· < d))

/-- **Geld dat niemand ophaalt, gaat na zes maanden in consignatie, en een maand na het einde volgt de eindrekening.** Op de laatste dag van
die termijnen hoeft het nog niet. Eindigt de maand op zaterdag 18 juli 2026, dan loopt zij door tot en met maandag. -/
theorem art2_23b_termijnen :
    let betaalbaar := Datum.nr ⟨2026, 1, 15⟩
    let einde := Datum.nr ⟨2026, 6, 15⟩
    let slot (onopgehaald rechter : Bool) (d : Dag) := art2_23b_slot false onopgehaald betaalbaar (some einde) rechter d
    slot true true (Datum.nr ⟨2026, 7, 15⟩) = (false, true, false) ∧ slot true true (Datum.nr ⟨2026, 7, 16⟩) = (true, true, true) ∧
    slot false false (Datum.nr ⟨2026, 7, 16⟩) = (false, true, false) ∧ slot true true einde = (false, true, false) ∧
    slot true true (einde - 1) = (false, false, false) ∧
    art2_23b_slot false false betaalbaar (some (Datum.nr ⟨2026, 6, 18⟩)) true (Datum.nr ⟨2026, 7, 20⟩) = (false, true, false) ∧
    art2_23b_slot false false betaalbaar (some (Datum.nr ⟨2026, 6, 18⟩)) true (Datum.nr ⟨2026, 7, 21⟩) = (false, true, true) ∧
    art2_23b_slot true true betaalbaar (some einde) true (Datum.nr ⟨2026, 7, 16⟩) = (false, false, false) := by decide +kernel

/-- Bij meerdere gerechtigden is een plan van verdeling nodig. Een pand kan worden verkocht of met vergoeding aan een van hen
worden toegedeeld, tenzij de statuten iets aanwijzen. Na aanvang van de verzettermijn is voor een uitkering machtiging vereist. -/
theorem art2_23b_overschot :
    art2_23b_lid2_stukken 2 true false = false ∧ art2_23b_lid2_stukken 1 true false = true ∧
    art2_23b_lid2_stukken 2 true true = true ∧ art2_23b_lid2_stukken 1 false true = false ∧
    (OverschotVerdeling.overbedeling true).komtInAanmerking none = true ∧
    (OverschotVerdeling.overbedeling false).komtInAanmerking none = false ∧
    OverschotVerdeling.toedeling.komtInAanmerking none = true ∧ OverschotVerdeling.verkoop.komtInAanmerking none = true ∧
    OverschotVerdeling.anders.komtInAanmerking none = false ∧
    OverschotVerdeling.verkoop.komtInAanmerking (some .toedeling) = false ∧
    OverschotVerdeling.anders.komtInAanmerking (some .anders) = true ∧
    art2_23b_uitkeringEnMelding false true true false true true = (false, true, true) ∧
    art2_23b_uitkeringEnMelding false true true true false true = (true, false, false) ∧
    art2_23b_uitkeringEnMelding false true false false false false = (true, false, false) ∧
    art2_23b_uitkeringEnMelding true true false false true true = (false, false, false) := by decide

/-- Art. 2:23c lid 1: de rechtbank kan op verzoek heropenen nadat het bestaan is
geëindigd, als een schuldeiser of saldogerechtigde opkomt of nog een bate blijkt,
"en zo nodig een vereffenaar benoemen". Herleving geldt uitsluitend voor de vereffening, met
terugvordering van het teveel. Uitkomst: (herleeft, vereffenaar benoemen, terug te vorderen). -/
@[artikel "2:23c" 1, artikel "2:23a" 5]
def art2_23c_heropening (inFaillissement opgehouden verzoekBelanghebbende schuldeiserOfGerechtigdeOfBate
    rechterHeropent vereffenaarNodig : Bool) (ontvangen recht : Nat) : Bool × Bool × Nat :=
  let herleeft := !inFaillissement && opgehouden && verzoekBelanghebbende && schuldeiserOfGerechtigdeOfBate && rechterHeropent
  (herleeft, herleeft && vereffenaarNodig, if herleeft then ontvangen - recht else 0)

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
  simp [art2_23c_verjaring, Verlenging.verleng, Verlengingsgrond.geldt, Verlenging.einde, h, Nat.max_eq_right ht]

/-- **Wie te veel uit het overschot kreeg, moet na heropening het teveel terugbetalen.** Is er nog een vereffenaar nodig, dan benoemt de
rechtbank die, maar alleen als zij heropent. Na een vereffening in faillissement geldt dit artikel niet. -/
theorem art2_23c_heropend :
    art2_23c_heropening false true true true true true 300 200 = (true, true, 100) ∧
    art2_23c_heropening false true true true true false 200 300 = (true, false, 0) ∧
    art2_23c_heropening false true true true false true 300 200 = (false, false, 0) ∧
    art2_23c_heropening false true true false true true 300 200 = (false, false, 0) ∧
    art2_23c_heropening true true true true true true 300 200 = (false, false, 0) := by decide

/-- Art. 2:25: afwijking van Boek 2 is alleen toegestaan voor zover de wet de
afwijking mogelijk maakt. -/
@[artikel "2:25"]
def art2_25_afwijkingToegestaan (wijktAf wetLaatAfwijkingToe : Bool) : Bool :=
  !wijktAf || wetLaatAfwijkingToe

/-- Afwijking van de gewone taakverdeling tussen vereffenaars is wettelijk
toegelaten. Een afwijking waarvoor geen wettelijke opening bestaat heeft die ruimte niet. -/
theorem art2_25_afwijkingVereffenaars :
    art2_25_afwijkingToegestaan true true = true ∧ art2_25_afwijkingToegestaan true false = false ∧
    art2_23a_bevoegdheden false true true true false = (false, false, false) := by decide

/-! ## Grenzen -/

/-- **Zonder stemmen geen meerderheid, en 89 van de 100 is net te weinig.** Machtiging is niet nodig als een coöperatie vereniging wordt of een nv
coöperatie. Een ontbrekend of nietig besluit dwingt de rechter tot weigeren, een vernietigbaar besluit niet. -/
theorem art2_18_grenzen :
    let o (voor uit : Nat) : OmzettingRechtspersoon :=
      { oud := .vereniging, nieuw := .beslotenVennootschap, voorStemmen := voor, uitgebrachteStemmen := uit }
    let b : OmzettingRechtspersoon := { oud := .stichting, nieuw := .beslotenVennootschap, besluitOmzetting := some {},
                                        besluitStatutenwijziging := some { totstandkomingsgebrek := true } }
    let nietig : Option Besluitgebreken := some { materieleStrijdMetWetOfStatuten := true }
    (o 1 1).stemmenVolstaan = true ∧ (o 0 0).stemmenVolstaan = false ∧ (o 89 100).stemmenVolstaan = false ∧
    (o 90 100).stemmenVolstaan = true ∧
    ({ oud := .cooperatie, nieuw := .vereniging } : OmzettingRechtspersoon).machtigingVereist = false ∧
    ({ oud := .naamlozeVennootschap, nieuw := .cooperatie } : OmzettingRechtspersoon).machtigingVereist = false ∧
    b.machtigingGeweigerd = false ∧
    ({ b with besluitOmzetting := none } : OmzettingRechtspersoon).machtigingGeweigerd = true ∧
    ({ b with besluitStatutenwijziging := none } : OmzettingRechtspersoon).machtigingGeweigerd = true ∧
    ({ b with besluitOmzetting := nietig } : OmzettingRechtspersoon).machtigingGeweigerd = true ∧
    ({ b with besluitStatutenwijziging := nietig } : OmzettingRechtspersoon).machtigingGeweigerd = true := by decide

/-- **Een faillissement ontbindt een bv bij opheffing of bij insolventie, elk apart**, en een maatschap nooit. Wijst de rechter de ontbinding af, dan
bestaat de rechtspersoon nog. Zolang de vereffening loopt, staat "in liquidatie" achter de naam. -/
theorem art2_19_grenzen (d : Dag) :
    (OntbindingsgrondRechtspersoon.faillissement true false).geldt .beslotenVennootschap = true ∧
    (OntbindingsgrondRechtspersoon.faillissement false true).geldt .beslotenVennootschap = true ∧
    (OntbindingsgrondRechtspersoon.faillissement false false).geldt .beslotenVennootschap = false ∧
    (OntbindingsgrondRechtspersoon.faillissement true true).geldt .personenvennootschap = false ∧
    (OntbindingsgrondRechtspersoon.rechterlijkeUitspraak false).geldt .beslotenVennootschap = false ∧
    art2_19_registerGevolgen d true none d = (true, none) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  simp [art2_19_registerGevolgen, art2_19_eindeRechtspersoon]

/-- **Bewind werkt niet voor de dag die de beschikking noemt, en loopt door zolang niemand het beëindigt.** De rechter kan de organen vrijer laten.
Een vereffenaar die zelf weg wil, hoeft geen gewichtige reden te geven. -/
theorem art2_22_en_23_grenzen (d : Dag) : art2_22_bewind true true none none none d = false ∧
    art2_22_bewind true true (some d) none none d = true ∧
    art2_22_werking true true false false true true = true ∧ art2_22_werking false false false false true true = true ∧
    art2_22_werking true false true false true true = true ∧
    art2_23_ontslag true false false true true = (true, true, true) ∧ art2_23_ontslag false true true false true = (true, false, false) := by
  simp [art2_22_bewind, art2_22_werking, art2_23_ontslag, eerste]

/-- **De stukken liggen er pas als zij op alle plaatsen liggen.** Zonder termijn is er geen verzet, en zolang er baten bekend zijn, eindigt de
vereffening niet. -/
theorem art2_23b_grenzen (d : Dag) :
    ({ bijRegister := some (d + 1), opKantoor := some d } : NederleggingVereffening).neergelegd = some (d + 1) ∧
    ({ bijRegister := some d, opKantoor := some (d + 1) } : NederleggingVereffening).neergelegd = some (d + 1) ∧
    art2_23b_lid5_verzet .schuldeiser true none d = false ∧
    art2_23b_slot false false d none true d = (false, false, false) := by
  simp [NederleggingVereffening.neergelegd, art2_23b_lid5_verzet, art2_23b_slot]

end Wetgeving.BurgerlijkWetboek
