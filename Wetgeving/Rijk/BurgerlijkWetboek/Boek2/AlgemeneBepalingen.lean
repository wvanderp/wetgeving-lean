import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Rechtsvormen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Rechtshandelingen

/-!
# Burgerlijk Wetboek Boek 2: algemene regels voor rechtspersonen

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 2:1 en 2:2: publiekrechtelijke en kerkelijke rechtspersonen naast de
privaatrechtelijke rechtsvormen van art. 2:3. -/
@[artikel "2:1" 1, artikel "2:1" 2, artikel "2:2" 1]
inductive SoortRechtspersoon where
  | staatProvincieGemeenteOfWaterschap
  | grondwettelijkVerordenendLichaam
  | anderLichaamMetOverheidstaak (rechtspersoonKrachtensWet : Bool)
  | kerkgenootschapZelfstandigOnderdeelOfVerenigingDaarvan
  | privaatrechtelijk (vorm : Rechtsvorm)

/-- Art. 2:1 lid 1 en 2, 2:2 lid 1 en 2:3: welke lichamen rechtspersoonlijkheid bezitten. -/
@[artikel "2:1" 1, artikel "2:1" 2, artikel "2:2" 1, artikel "2:3"]
def SoortRechtspersoon.rechtspersoonlijkheid : SoortRechtspersoon → Bool
  | .anderLichaamMetOverheidstaak krachtensWet => krachtensWet
  | .privaatrechtelijk vorm => art2_3_rechtspersoon vorm
  | _ => true

/-- Art. 2:1 lid 3 en 2:2 lid 2: toepassing van de volgende bepalingen van titel 1.
Art. 2:5 geldt rechtstreeks. Voor kerkelijke lichamen gelden de overige bepalingen niet;
overeenkomstige toepassing is "geoorloofd, voor zover deze is te verenigen met hun statuut
en met de aard der onderlinge verhoudingen". Voor hen betekent `true` dus: het mag. -/
@[artikel "2:1" 3, artikel "2:2" 2]
def SoortRechtspersoon.titel1Geldt (s : SoortRechtspersoon) (artikelnummer : Nat)
    (verenigbaarMetStatuut verenigbaarMetVerhoudingen : Bool) : Bool :=
  s.rechtspersoonlijkheid &&
    (artikelnummer == 5 ||
      match s with
      | .privaatrechtelijk _ => true
      | .kerkgenootschapZelfstandigOnderdeelOfVerenigingDaarvan =>
        verenigbaarMetStatuut && verenigbaarMetVerhoudingen
      | _ => false)

/-- Art. 2:2 lid 2: het eigen kerkelijke statuut beheerst het kerkelijk lichaam
voor zover het statuut verenigbaar is met de wet. -/
@[artikel "2:2" 2]
def art2_2_statuutGeldt (strijdMetWet : Bool) : Bool := !strijdMetWet

/-- Een overheidslichaam dat krachtens de wet rechtspersoon is kan art. 2:5 inroepen.
Voor een kerkgenootschap kan ook art. 2:8 overeenkomstig gelden als het statuut en de
onderlinge verhoudingen zich daarvoor lenen. -/
theorem art2_1_en_2_titel1 :
    !(SoortRechtspersoon.anderLichaamMetOverheidstaak false).rechtspersoonlijkheid ∧
    (SoortRechtspersoon.anderLichaamMetOverheidstaak true).titel1Geldt 5 false false ∧
    !(SoortRechtspersoon.anderLichaamMetOverheidstaak true).titel1Geldt 8 true true ∧
    SoortRechtspersoon.kerkgenootschapZelfstandigOnderdeelOfVerenigingDaarvan.titel1Geldt 8 true true ∧
    !SoortRechtspersoon.kerkgenootschapZelfstandigOnderdeelOfVerenigingDaarvan.titel1Geldt 8 true false ∧
    art2_2_statuutGeldt true = false := by decide

/-- Art. 2:4 lid 1: ontbreekt de vereiste door de notaris ondertekende akte, dan
ontstaat de rechtspersoon niet. Bij een uiterste wilsbeschikking moet die akte
ook authentiek zijn. -/
@[artikel "2:4" 1]
def art2_4_ontstaan (akteVereist ondertekend authentiek bijUitersteWilsbeschikking : Bool) : Bool :=
  (!akteVereist || ondertekend) && (!bijUitersteWilsbeschikking || (ondertekend && authentiek))

/-- Art. 2:4 lid 2: het bestaan blijft ondanks vernietiging van de oprichtingshandeling.
Het enkele wegvallen van een oprichter tast de deelneming van de overige oprichters niet aan. -/
@[artikel "2:4" 2]
def art2_4_gevolgGebrek (ontstaan deelnemingOverigenGeldig : Bool)
    (_oprichtingVernietigd _deelnemingOprichterVervallen : Bool) : Bool × Bool :=
  (ontstaan, deelnemingOverigenGeldig)

/-- Het verlies van authenticiteit heeft bij een testamentaire oprichting gevolgen
die het bij een gewone oprichting niet heeft. Vernietiging van een oprichtingshandeling
waaruit een rechtspersoon al is ontstaan tast zijn bestaan niet aan. -/
theorem art2_4_akte :
    art2_4_ontstaan true true false false = true ∧
    art2_4_ontstaan true true false true = false ∧
    art2_4_ontstaan true false true false = false ∧
    art2_4_gevolgGebrek (art2_4_ontstaan true true false false) true true true = (true, true) := by decide

/-- Art. 2:4 lid 3 en 5: de rechter benoemt op verzoek een vereffenaar voor een vermogen
op naam van een niet bestaande rechtspersoon. Bij opvolgende oprichting kan de rechter
op verzoek inbreng in de nieuw opgerichte rechtspersoon toestaan. -/
@[artikel "2:4" 3, artikel "2:4" 5]
def art2_4_vereffening (bestaat vermogen verzoekBelanghebbendeOfOM
    opvolgerOpgericht verzochtInbreng rechterStemtIn : Bool) : Bool × Bool :=
  let boedel := !bestaat && vermogen
  let inbreng := boedel && opvolgerOpgericht && verzochtInbreng && rechterStemtIn
  (boedel && verzoekBelanghebbendeOfOM && !inbreng, inbreng)

/-- Art. 2:4 lid 4: wie voor een schuld instaat bij een niet bestaande rechtspersoon.
Identiteiten zijn nummers. Zowel de betrokken bestuurders als de handelende personen
kunnen ieder voor het geheel verbonden zijn. -/
@[artikel "2:4" 4]
def art2_4_verbondenen (bestuurBijOpeisbaarheid bestuurBijRechtshandeling handelenden : List Nat) : List Nat :=
  if !bestuurBijOpeisbaarheid.isEmpty then bestuurBijOpeisbaarheid
  else if !bestuurBijRechtshandeling.isEmpty then bestuurBijRechtshandeling
  else handelenden

/-- Art. 2:4 lid 4: wat de schuldeiser van een schuld bij deze persoon kan halen. Wie verbonden is, is
"hoofdelijk verbonden": voor het geheel, niet voor een deel. -/
@[artikel "2:4" 4]
def art2_4_teVorderenVan (verbondenen : List Nat) (persoon schuld : Nat) : Nat :=
  if verbondenen.contains persoon then schuld else 0

/-- Art. 2:4 lid 4, eerste zin, en lid 5: het vermogen "wordt vereffend als dat van een ontbonden rechtspersoon
in de voorgewende rechtsvorm". Uitkomst: de rechtsvorm waarvan de regels gelden; `none` als er niets te
vereffenen is, omdat de rechter inbreng toestond of de rechtsvorm geen rechtspersoon is. -/
@[artikel "2:4" 4, artikel "2:4" 5]
def art2_4_vereffendAls (voorgewend : Rechtsvorm) (inbrengToegestaan : Bool) : Option Rechtsvorm :=
  if art2_3_rechtspersoon voorgewend && !inbrengToegestaan then some voorgewend else none

/-- **Wie doet alsof er een bv is, wordt afgewikkeld als een bv**, en elke verbonden bestuurder kan voor de hele
schuld worden aangesproken. Mag het vermogen in de opvolger, dan is er geen vereffening. -/
theorem art2_4_voorgewend (s : Nat) :
    art2_4_vereffendAls .beslotenVennootschap (art2_4_vereffening false true true true true false).2 = some .beslotenVennootschap ∧
    art2_4_vereffendAls .beslotenVennootschap (art2_4_vereffening false true true true true true).2 = none ∧
    art2_4_vereffendAls .personenvennootschap false = none ∧
    art2_4_teVorderenVan (art2_4_verbondenen [1, 2] [3] [4]) 1 s = s ∧
    art2_4_teVorderenVan (art2_4_verbondenen [1, 2] [3] [4]) 2 s = s ∧
    art2_4_teVorderenVan (art2_4_verbondenen [1, 2] [3] [4]) 3 s = 0 := by
  simp [art2_4_vereffendAls, art2_4_vereffening, art2_3_rechtspersoon, art2_4_teVorderenVan, art2_4_verbondenen]

/-- Een opvolger kan het vermogen alleen met toestemming van de rechter inbrengen.
Voor schulden gaan bestuurders die optraden toen de schuld opeisbaar werd voor. -/
theorem art2_4_inbrengEnSchulden :
    art2_4_vereffening false true true true true false = (true, false) ∧
    art2_4_vereffening false true true true true true = (false, true) ∧
    art2_4_verbondenen [1, 2] [3] [4] = [1, 2] ∧
    art2_4_verbondenen [] [3] [4] = [3] ∧ art2_4_verbondenen [] [] [4] = [4] := by decide

/-- Art. 2:5: een rechtspersoon neemt op gelijke voet deel aan het vermogensrecht,
behalve waar de wet een uitzondering maakt. -/
@[artikel "2:5"]
def SoortRechtspersoon.gelijkgesteldInVermogensrecht (s : SoortRechtspersoon) (wettelijkeUitzondering : Bool) : Bool :=
  s.rechtspersoonlijkheid && !wettelijkeUitzondering

/-- De gemeente en de stichting kunnen allebei op gelijke voet deelnemen aan het
vermogensrecht. Een wettelijke uitzondering gaat voor. -/
theorem art2_5_gemeenteEnStichting :
    SoortRechtspersoon.staatProvincieGemeenteOfWaterschap.gelijkgesteldInVermogensrecht false = true ∧
    (SoortRechtspersoon.privaatrechtelijk .stichting).gelijkgesteldInVermogensrecht false = true ∧
    (SoortRechtspersoon.privaatrechtelijk .stichting).gelijkgesteldInVermogensrecht true = false := by decide

/-- Art. 2:6 lid 1 en 2: een te publiceren wijziging of ontbinding, dan wel een
wettelijk toegelaten beroep op een statutaire vertegenwoordigingsbeperking, werkt
tegen een reeds bekende wederpartij. Is die onkundig, dan is tijdige volledige
openbaarmaking vereist. Bij statutenwijziging hoort de openbaarmaking van de gewijzigde
statuten bij die volledige openbaarmaking. Volgens lid 2, tweede zin, geldt hetzelfde voor een
beperking bij "anderen dan bestuurders" met statutaire bevoegdheid (zie `Ondertekenaar.bindt`). -/
@[artikel "2:6" 1, artikel "2:6" 2]
def art2_6_tegenwerpelijk (beroepWettelijkToegelaten wederpartijWist : Bool)
    (volledigOpenbaarOp : Option Dag) (dag : Dag) : Bool :=
  beroepWettelijkToegelaten && (wederpartijWist || volledigOpenbaarOp.any (· ≤ dag))

/-- Art. 2:6 lid 3: tegen een onkundige wederpartij kan de rechtspersoon een onjuistheid
of onvolledigheid in het register niet inroepen. Lid 5 zondert ingeschreven uitspraken
in het faillissements- of surseanceregister uit. -/
@[artikel "2:6" 3, artikel "2:6" 5]
def art2_6_registergebrekInroepbaar (wederpartijWist ingeschrevenInsolventieUitspraak : Bool) : Bool :=
  wederpartijWist || ingeschrevenInsolventieUitspraak

/-- Waarmee de rechtspersoon wil bewijzen dat de wederpartij de fout in het register kende. -/
@[artikel "2:6" 3]
inductive Bekendheidsbewijs where
  /-- "Juiste en volledige inschrijving elders" -/
  | juistElders
  /-- "openbaarmaking van de statuten" -/
  | statutenOpenbaar
  /-- Iets anders, zoals een brief aan de wederpartij; of dat overtuigt, is een oordeel. -/
  | ander (overtuigt : Bool)
  deriving DecidableEq, Repr

/-- Art. 2:6 lid 3, tweede zin: staat vast dat de wederpartij niet onkundig was? Inschrijving elders of
openbaarmaking van de statuten is "op zichzelf niet voldoende bewijs". -/
@[artikel "2:6" 3]
def art2_6_kennisBewezen (bewijs : List Bekendheidsbewijs) : Bool := bewijs.contains (.ander true)

/-- **Een fout in het register herstel je niet door naar de statuten te wijzen.** Alleen met ander, overtuigend
bewijs kan de rechtspersoon de fout inroepen. -/
theorem art2_6_lid3_bewijs :
    art2_6_registergebrekInroepbaar (art2_6_kennisBewezen [.juistElders, .statutenOpenbaar]) false = false ∧
    art2_6_registergebrekInroepbaar (art2_6_kennisBewezen [.statutenOpenbaar, .ander false]) false = false ∧
    art2_6_registergebrekInroepbaar (art2_6_kennisBewezen [.statutenOpenbaar, .ander true]) false = true := by decide

/-- Art. 2:6 lid 4 en 5: de onkundige wederpartij kan onbekendheid slechts inroepen
voor zover de wet dat toelaat, de voorgeschreven openbaarmaking niet geheel is
voltooid, de verplichte mededeling ontbreekt of de registeruitzondering geldt. -/
@[artikel "2:6" 4, artikel "2:6" 5]
def art2_6_onbekendheidInroepbaar (wederpartijWist wettelijkeUitzondering alleWijzenOpenbaar
    voorgeschrevenMededelingGedaan ingeschrevenInsolventieUitspraak : Bool) : Bool :=
  !wederpartijWist && (wettelijkeUitzondering || !alleWijzenOpenbaar ||
    !voorgeschrevenMededelingGedaan || ingeschrevenInsolventieUitspraak)

/-- Openbaarmaking na de handeling helpt tegenover een onkundige wederpartij niet.
Volledige publicatie zonder de verplichte mededeling sluit het beroep op onbekendheid
evenmin uit. -/
theorem art2_6_publicatieEnMededeling (d : Dag) :
    art2_6_tegenwerpelijk true false (some (d + 1)) d = false ∧
    art2_6_tegenwerpelijk true false (some d) d = true ∧
    art2_6_registergebrekInroepbaar false false = false ∧
    art2_6_onbekendheidInroepbaar false false true false false = true ∧
    art2_6_onbekendheidInroepbaar false false true true false = false := by
  simp [art2_6_tegenwerpelijk, art2_6_registergebrekInroepbaar, art2_6_onbekendheidInroepbaar]

/-- Art. 2:7: doeloverschrijding is een grond voor vernietigbaarheid wanneer de
wederpartij daarmee bekend was of dit zonder eigen onderzoek moest weten. -/
@[artikel "2:7"]
def art2_7_geldigheid (doelOverschreden wist moestWetenZonderOnderzoek : Bool) : Geldigheid :=
  if doelOverschreden && (wist || moestWetenZonderOnderzoek) then .vernietigbaar else .geldig

/-- Art. 2:7: alleen de rechtspersoon zelf kan op deze grond vernietiging inroepen. -/
@[artikel "2:7"]
def art2_7_magVernietigen (isRechtspersoonZelf : Bool) (gebrek : Geldigheid) : Bool :=
  isRechtspersoonZelf && gebrek == .vernietigbaar

/-- Bij doeloverschrijding die de wederpartij zonder onderzoek had moeten kennen
kan de rechtspersoon vernietigen. De wederpartij kan dat zelf niet. -/
theorem art2_7_alleenRechtspersoon :
    art2_7_geldigheid true false false = .geldig ∧
    art2_7_magVernietigen true (art2_7_geldigheid true false true) = true ∧
    art2_7_magVernietigen false (art2_7_geldigheid true false true) = false := by decide

/-- Art. 2:8 lid 1: in hun onderlinge verhouding moeten de rechtspersoon en de bij
zijn organisatie betrokken personen zich naar redelijkheid en billijkheid gedragen. -/
@[artikel "2:8" 1]
def art2_8_gedragNageleefd (interneVerhouding gedragRedelijkEnBillijk : Bool) : Bool :=
  !interneVerhouding || gedragRedelijkEnBillijk

/-- Art. 2:8 lid 2: een interne regel blijft buiten toepassing voor zover toepassing
naar maatstaven van redelijkheid en billijkheid onaanvaardbaar zou zijn. -/
@[artikel "2:8" 2]
def art2_8_regelToepasselijk (regelGeldt interneVerhouding onaanvaardbaar : Bool) : Bool :=
  regelGeldt && !(interneVerhouding && onaanvaardbaar)

/-- Onredelijk gedrag kan lid 1 schenden terwijl de regel volgens lid 2 blijft gelden.
Voor het terzijde stellen van de regel is onaanvaardbaarheid vereist. -/
theorem art2_8_verschillendeMaatstaven :
    art2_8_gedragNageleefd true false = false ∧
    art2_8_regelToepasselijk true true false = true ∧
    art2_8_regelToepasselijk true true true = false := by decide

/-- Aan wie een bestuurstaak is overgelaten. -/
@[artikel "2:9" 1]
inductive Taaktoedeling where
  | niet
  /-- Aan een of meer andere bestuurders. `geregeld`: "bij of krachtens de wet of de statuten". -/
  | andereBestuurder (geregeld : Bool)
  /-- Aan iemand die geen bestuurder is, zoals een boekhouder. -/
  | nietBestuurder
  deriving DecidableEq, Repr

/-- Art. 2:9 lid 1 en lid 2, eerste zin: "alle bestuurstaken die niet bij of krachtens de wet of de statuten aan een
of meer andere bestuurders zijn toebedeeld" behoren tot de taak van de bestuurder, en hij moet ze behoorlijk
vervullen. Voor "de algemene gang van zaken" blijft elke bestuurder verantwoordelijk, hoe de taken ook zijn verdeeld. -/
@[artikel "2:9" 1, artikel "2:9" 2]
def art2_9_taakNageleefd (algemeneGangVanZaken : Bool) (toedeling : Taaktoedeling) (behoorlijkVervuld : Bool) : Bool :=
  (!algemeneGangVanZaken && toedeling == .andereBestuurder true) || behoorlijkVervuld

/-- Art. 2:9 lid 2: een bestuurder is voor het geheel aansprakelijk bij onbehoorlijk
bestuur. Hij ontkomt daaraan alleen als hem geen ernstig verwijt treft, mede gelet op
de taakverdeling, én hij niet nalatig was bij het afwenden van de gevolgen. -/
@[artikel "2:9" 2]
def art2_9_aansprakelijk (onbehoorlijkBestuur ernstigVerwijt nalatigBijAfwenden : Bool) : Bool :=
  onbehoorlijkBestuur && (ernstigVerwijt || nalatigBijAfwenden)

/-- Een taakverdeling volgens de statuten kan van de eigen uitvoering ontslaan. Een mondelinge afspraak met een
medebestuurder of een boekhouder kan dat niet, en de algemene gang van zaken blijft van iedereen. De
verantwoordelijkheid voor onbehoorlijk bestuur blijft bij nalaten om de gevolgen af te wenden. -/
theorem art2_9_taakverdeling :
    art2_9_taakNageleefd false (.andereBestuurder true) false = true ∧
    art2_9_taakNageleefd false (.andereBestuurder false) false = false ∧
    art2_9_taakNageleefd false .nietBestuurder false = false ∧ art2_9_taakNageleefd false .niet false = false ∧
    art2_9_taakNageleefd true (.andereBestuurder true) false = false ∧
    art2_9_taakNageleefd true .niet true = true ∧
    art2_9_aansprakelijk true false true = true ∧ art2_9_aansprakelijk true false false = false ∧
    art2_9_aansprakelijk false true true = false := by decide

/-- Art. 2:11: de aansprakelijkheid van een rechtspersoon als bestuurder rust tevens
hoofdelijk op wie bestuurder van die rechtspersoon was toen die aansprakelijkheid ontstond.
De laatste bestuursdag telt mee. -/
@[artikel "2:11"]
def art2_11_hoofdelijkeAansprakelijkheid (rechtspersoonAansprakelijk : Bool)
    (ontstaan begonnen : Dag) (laatsteBestuursdag : Option Dag) : Bool :=
  rechtspersoonAansprakelijk && decide (begonnen ≤ ontstaan) && laatsteBestuursdag.all (ontstaan ≤ ·)

/-- Een bestuurder volgt de aansprakelijkheid van de besturende rechtspersoon uit
art. 2:9 alleen als zijn bestuursperiode de ontstaansdag omvat. -/
theorem art2_11_bestuursperiode (d : Dag) :
    art2_11_hoofdelijkeAansprakelijkheid (art2_9_aansprakelijk true true false) d d (some d) = true ∧
    art2_11_hoofdelijkeAansprakelijkheid (art2_9_aansprakelijk true true false) d (d + 1) none = false ∧
    art2_11_hoofdelijkeAansprakelijkheid (art2_9_aansprakelijk true true false) (d + 1) d (some d) = false ∧
    art2_11_hoofdelijkeAansprakelijkheid (art2_9_aansprakelijk true false false) d d none = false := by
  simp [art2_11_hoofdelijkeAansprakelijkheid, art2_9_aansprakelijk]

/-- **Een bestaande rechtspersoon, of een vermogen dat er niet is, krijgt geen vereffenaar volgens art. 2:4 lid 3.** Titel 1 geldt voor een vereniging
gewoon, ook als niemand haar statuten of verhoudingen heeft bekeken. -/
theorem art2_4_geenBoedel (a b : Bool) :
    art2_4_vereffening true true true false false false = (false, false) ∧ art2_4_vereffening false false true false false false = (false, false) ∧
    (SoortRechtspersoon.privaatrechtelijk .vereniging).titel1Geldt 8 a b = true := ⟨rfl, rfl, rfl⟩

/-- **Wie van niets wist, kan zich daarop beroepen zodra één van de redenen van art. 2:6 lid 4 en 5 er is.** Is alles volledig openbaar en meegedeeld, dan
niet. -/
theorem art2_6_eenReden : art2_6_onbekendheidInroepbaar false true true true false = true ∧ art2_6_onbekendheidInroepbaar false false false true false = true ∧
    art2_6_onbekendheidInroepbaar false false true true true = true ∧ art2_6_onbekendheidInroepbaar false false true true false = false ∧
    art2_6_onbekendheidInroepbaar true true false false true = false := by decide

end Wetgeving.BurgerlijkWetboek
