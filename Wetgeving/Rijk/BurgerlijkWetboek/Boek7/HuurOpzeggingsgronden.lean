import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Medehuur

/-!
# Burgerlijk Wetboek Boek 7, titel 4, afdeling 5: de gronden om een woning op te zeggen (art. 7:274–7:274g)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

De verhuurder van woonruimte kan alleen op de negen gronden van art. 7:274 lid 1 van een huurder af. Wat de rechter moet wegen (dringend, passend, redelijk, zwaarder), is invoer. De procedure staat in `HuurEindeWoonruimte.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Woningen voor bijzondere groepen (art. 7:274a–7:274g) -/

/-- De groepen waarvoor woonruimte bestemd kan zijn en die na elkaar kunnen huren (art. 7:274c–7:274f). -/
@[artikel "7:274c" 5, artikel "7:274d" 5, artikel "7:274e" 5, artikel "7:274f" 5]
inductive Huurdoelgroep where
  | jongere | student | promovendus | grootGezin
  deriving DecidableEq, Repr

/-- De feiten over iemand die een woning voor een doelgroep zoekt (art. 7:274c lid 2, 7:274d lid 2, 7:274e lid 2 en 7:274f lid 2). -/
@[artikel "7:274c" 2, artikel "7:274d" 2, artikel "7:274e" 2, artikel "7:274f" 2]
structure Woningzoekende where
  geboren : Datum
  /-- Ingeschreven aan een instelling van art. 1.1.1 WEB, of een universiteit of hogeschool van art. 1.2 onder a en b WHW. -/
  ingeschrevenStudent : Bool := false
  /-- Hij bereidt een promotie voor (art. 7.18 WHW). -/
  bereidtPromotieVoor : Bool := false
  personenInHuishouden : Nat := 1
  deriving DecidableEq, Repr

/-- Art. 7:274c–7:274f lid 2: hoort deze persoon op dag `d` bij de groep? Een jongere is nog geen 28, een groot gezin telt ten minste acht personen. -/
@[artikel "7:274c" 2, artikel "7:274d" 2, artikel "7:274e" 2, artikel "7:274f" 2]
def Woningzoekende.hoortBij (w : Woningzoekende) (d : Datum) : Huurdoelgroep → Bool
  | .jongere => !Datum.leeftijdBereikt w.geboren d 28
  | .student => w.ingeschrevenStudent
  | .promovendus => w.bereidtPromotieVoor
  | .grootGezin => decide (8 ≤ w.personenInHuishouden)

vereist WetEducatieEnBeroepsonderwijs art "1.1.1" voor Woningzoekende.hoortBij omdat "aan welke instelling een mbo-student staat ingeschreven"
vereist WetHogerOnderwijsEnWetenschappelijkOnderzoek art "1.2" voor Woningzoekende.hoortBij omdat "aan welke universiteit of hogeschool een student staat ingeschreven"
vereist WetHogerOnderwijsEnWetenschappelijkOnderzoek art "7.18" voor Woningzoekende.hoortBij omdat "de promotie waarop een promovendus zich voorbereidt"

/-- Art. 7:274c–7:274f lid 5: mag in het contract staan dat de woning daarna naar deze groep gaat? Jongere, student en promovendus zijn onderling gelijkgesteld; een groot gezin alleen aan een groot gezin. -/
@[artikel "7:274c" 5, artikel "7:274d" 5, artikel "7:274e" 5, artikel "7:274f" 5]
def Huurdoelgroep.gelijkgesteld (huidig volgend : Huurdoelgroep) : Bool := (huidig == .grootGezin) == (volgend == .grootGezin)

/-- Een campuscontract en verwante contracten (art. 7:274c–7:274f lid 3–5). -/
@[artikel "7:274c" 3, artikel "7:274d" 3, artikel "7:274e" 3, artikel "7:274f" 3]
structure Doelgroepcontract where
  groep : Huurdoelgroep
  /-- Lid 3: de woonruimte is volgens het contract voor deze groep bestemd. -/
  bestemd : Bool := true
  /-- Lid 5: volgens het contract gaat zij daarna naar iemand uit deze groep; `none`: dat staat er niet in. -/
  daarnaNaar : Option Huurdoelgroep
  ingegaan : Dag
  /-- Art. 7:274c lid 4: de vijf jaar is met zoveel maanden verlengd, voordat zij om was. -/
  verlengdMaanden : Nat := 0
  /-- Lid 4 van 7:274d–7:274f: de dag van het schriftelijke verzoek om een bewijs van inschrijving, een verklaring van de instelling of gegevens uit de basisregistratie. -/
  bewijsGevraagd : Option Dag := none
  /-- De dag van het vorige verzoek; de verhuurder kan het "jaarlijks" doen. -/
  vorigVerzoek : Option Dag := none
  /-- De dag waarop de huurder dat bewijs gaf. -/
  bewijsGegeven : Option Dag := none
  /-- Art. 7:274f lid 4: zoveel personen van een groot gezin staan volgens dat bewijs op het adres ingeschreven. -/
  ingeschreven : Nat := 8
  /-- Art. 7:274d lid 4: het bewijs van een student gaat over het lopende studiejaar. -/
  lopendStudiejaar : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:274d–7:274f lid 4: gaf de huurder na het verzoek van dag `gevraagd` en uiterlijk op dag `tot` een goed bewijs? Wat hij al eerder gaf, is geen antwoord op dat verzoek. Bij een student moet het over het lopende studiejaar gaan. Bij een groot gezin moeten daaruit ten minste vijf personen op het adres blijken. -/
@[artikel "7:274d" 4, artikel "7:274e" 4, artikel "7:274f" 4]
def Doelgroepcontract.bewijsVoldoende (c : Doelgroepcontract) (gevraagd tot : Dag) : Bool := c.bewijsGegeven.any (fun b => decide (gevraagd ≤ b) && decide (b ≤ tot)) && (c.groep != .student || c.lopendStudiejaar) && (c.groep != .grootGezin || decide (5 ≤ c.ingeschreven))

/-- Art. 7:274d–7:274f lid 4: liet de huurder op dag `d` na het bewijs binnen drie maanden te geven? De verhuurder kan het verzoek "jaarlijks" doen. Leeskeuze: een verzoek binnen een jaar na het vorige telt niet. Andere lezing: een keer per kalenderjaar of studiejaar. -/
@[artikel "7:274d" 4, artikel "7:274e" 4, artikel "7:274f" 4]
def Doelgroepcontract.bewijsNagelaten (c : Doelgroepcontract) (d : Dag) : Bool :=
  c.bewijsGevraagd.any fun g => let uiterlijk := huurtermijnNa g (.maanden 3); decide (uiterlijk < d) && c.vorigVerzoek.all (fun v => decide (naMaandenVanaf v 12 ≤ g)) && !c.bewijsVoldoende g uiterlijk

/-- Art. 7:274c lid 4: is de termijn van vijf jaar, met hoogstens twee jaar verlenging, op dag `d` verstreken? -/
@[artikel "7:274c" 4]
def Doelgroepcontract.jongerentermijnOm (c : Doelgroepcontract) (d : Dag) : Bool := decide (naMaandenVanaf c.ingegaan (60 + min c.verlengdMaanden 24) ≤ d)

/-- Art. 7:274c–7:274f lid 3 tot en met 5: maken het contract en de huurder het op dag `d` mogelijk om de woning voor deze groep terug te vragen? Voor wie zij daarna is, staat in `Eigengebruik.erkend`. -/
@[artikel "7:274c" 1, artikel "7:274c" 3, artikel "7:274d" 1, artikel "7:274d" 3, artikel "7:274e" 1, artikel "7:274e" 3, artikel "7:274f" 1, artikel "7:274f" 3]
def Doelgroepcontract.voldoet (c : Doelgroepcontract) (d : Dag) : Bool :=
  c.bestemd && c.daarnaNaar.any c.groep.gelijkgesteld && if c.groep == .jongere then c.jongerentermijnOm d else c.bewijsNagelaten d

/-- **Een afgestudeerde moet zijn studentenkamer uit als hij geen bewijs van inschrijving meer kan geven, een jongere na vijf jaar.** Gevraagd op 2 maart 2026: vanaf 3 juni kan de verhuurder opzeggen. Staat niet in het contract dat er weer een student komt, dan nooit. -/
theorem art7_274d_afgestudeerd : let c : Doelgroepcontract := { groep := .student, daarnaNaar := some .student, ingegaan := Datum.nr ⟨2021, 9, 1⟩, bewijsGevraagd := some (Datum.nr ⟨2026, 3, 2⟩) }; let juni := Datum.nr ⟨2026, 6, 3⟩
    c.voldoet juni = true ∧ c.voldoet (juni - 1) = false ∧ Doelgroepcontract.voldoet { c with bewijsGegeven := some (juni - 1) } juni = false ∧ Doelgroepcontract.voldoet { c with bewijsGegeven := some juni } juni = true ∧ Doelgroepcontract.voldoet { c with bewijsGevraagd := none } juni = false ∧
    Doelgroepcontract.voldoet { c with daarnaNaar := none } juni = false ∧ Doelgroepcontract.voldoet { c with daarnaNaar := some .promovendus } juni = true ∧ Doelgroepcontract.voldoet { c with daarnaNaar := some .grootGezin } juni = false ∧ Doelgroepcontract.voldoet { c with bestemd := false } juni = false ∧
    Doelgroepcontract.voldoet { c with groep := .grootGezin, daarnaNaar := some .grootGezin } juni = true := by decide +kernel

/-- **Een groot gezin bewijst dat het er nog woont met vijf inschrijvingen, en hoeft dat maar eens per jaar** (art. 7:274f lid 4). Vier inschrijvingen zijn geen bewijs; een verzoek een maand na het vorige telt niet. Een student hoeft alleen zijn eigen inschrijving te laten zien. -/
theorem art7_274f_vijf : let g := Datum.nr ⟨2026, 3, 2⟩; let c : Doelgroepcontract := { groep := .grootGezin, daarnaNaar := some .grootGezin, ingegaan := Datum.nr ⟨2021, 9, 1⟩, bewijsGevraagd := some g, bewijsGegeven := some g, ingeschreven := 5 }; let juni := Datum.nr ⟨2026, 6, 3⟩
    c.voldoet juni = false ∧ Doelgroepcontract.voldoet { c with ingeschreven := 4 } juni = true ∧ Doelgroepcontract.voldoet { c with bewijsGegeven := none, vorigVerzoek := some (Datum.nr ⟨2025, 3, 2⟩) } juni = true ∧ Doelgroepcontract.voldoet { c with bewijsGegeven := none, vorigVerzoek := some (Datum.nr ⟨2025, 3, 3⟩) } juni = false ∧
    Doelgroepcontract.voldoet { c with groep := .student, daarnaNaar := some .student, ingeschreven := 1 } juni = false := by decide +kernel

/-- **Het bewijs van vijf jaar geleden helpt een afgestudeerde niet** (art. 7:274d lid 4). Gevraagd op 2 maart 2026: een bewijs van september 2021 of van de dag voor het verzoek is geen antwoord, en een nieuw papier over een vorig studiejaar ook niet. Bij een promovendus noemt de wet geen studiejaar. -/
theorem art7_274d_oudBewijs : let v := Datum.nr ⟨2026, 3, 2⟩; let juni := Datum.nr ⟨2026, 6, 3⟩; let c (b : Dag) (lopend : Bool) : Doelgroepcontract := { groep := .student, daarnaNaar := some .student, ingegaan := Datum.nr ⟨2021, 9, 1⟩, bewijsGevraagd := some v, bewijsGegeven := some b, lopendStudiejaar := lopend }
    (c (Datum.nr ⟨2021, 9, 1⟩) true).bewijsNagelaten juni = true ∧ (c (v - 1) true).bewijsNagelaten juni = true ∧ (c v true).bewijsNagelaten juni = false ∧ (c v false).bewijsNagelaten juni = true ∧
    Doelgroepcontract.bewijsNagelaten { c v false with groep := .promovendus } juni = false := by decide +kernel

/-- **Een jongerencontract kan na vijf jaar eindigen, ook als de huurder nog geen 28 is**, en met verlenging na hoogstens zeven. Of hij bewijs gaf, maakt daar niet uit. -/
theorem art7_274c_vijfJaar : let c : Doelgroepcontract := { groep := .jongere, daarnaNaar := some .student, ingegaan := Datum.nr ⟨2021, 9, 1⟩ }; let vijf := Datum.nr ⟨2026, 9, 1⟩; let zeven := Datum.nr ⟨2028, 9, 1⟩
    c.voldoet vijf = true ∧ c.voldoet (vijf - 1) = false ∧ Doelgroepcontract.voldoet { c with verlengdMaanden := 24 } (zeven - 1) = false ∧ Doelgroepcontract.voldoet { c with verlengdMaanden := 24 } zeven = true ∧ Doelgroepcontract.voldoet { c with verlengdMaanden := 36 } zeven = true ∧
    Woningzoekende.hoortBij { geboren := ⟨1998, 3, 2⟩ } ⟨2026, 3, 1⟩ .jongere = true ∧ Woningzoekende.hoortBij { geboren := ⟨1998, 3, 1⟩ } ⟨2026, 3, 1⟩ .jongere = false ∧ Woningzoekende.hoortBij { geboren := ⟨1980, 1, 1⟩, personenInHuishouden := 8 } ⟨2026, 3, 1⟩ .grootGezin = true ∧
    Woningzoekende.hoortBij { geboren := ⟨1980, 1, 1⟩, personenInHuishouden := 7 } ⟨2026, 3, 1⟩ .grootGezin = false ∧ Woningzoekende.hoortBij { geboren := ⟨1980, 1, 1⟩, ingeschrevenStudent := true } ⟨2026, 3, 1⟩ .student = true ∧
    Woningzoekende.hoortBij { geboren := ⟨2000, 1, 1⟩ } ⟨2026, 3, 1⟩ .promovendus = false := by decide +kernel

/-- Art. 7:274a lid 2 en 7:255 lid 3: iemand die door ziekte of gebrek aantoonbare beperkingen ondervindt. -/
@[artikel "7:274a" 2, artikel "7:255" 3]
def gehandicapteInHuurrecht (ziekteOfGebrek aantoonbareBeperkingen : Bool) : Bool := ziekteOfGebrek && aantoonbareBeperkingen

/-- Waarvoor de verhuurder de woning zelf wil gebruiken (art. 7:274 lid 1 onder c, lid 3, en 7:274a–7:274g). -/
@[artikel "7:274" 3, artikel "7:274a" 1, artikel "7:274b", artikel "7:274g"]
inductive Eigengebruik where
  /-- Hij wil er zelf wonen, of haar voor iets anders gebruiken. -/
  | zelf (omTeWonen : Bool)
  /-- Verkopen: dat valt er uitdrukkelijk niet onder. -/
  | vervreemding
  /-- Art. 7:274 lid 3: renovatie. `kanMetHuurder`: zij is ook mogelijk zonder de huur te beëindigen. -/
  | renovatie (kanMetHuurder : Bool)
  /-- Art. 7:274a: verhuren aan een gehandicapte (`aanGehandicapte`). `daarvoorGebouwd`: bij de bouw ingericht en bestemd; `aangepastMetSteun`: later aangepast met geldelijke steun op grond van een wettelijke regeling. -/
  | gehandicaptenwoning (aanGehandicapte daarvoorGebouwd aangepastMetSteun : Bool)
  /-- Art. 7:274b: verhuren aan een oudere (`aanOudere`; de wet noemt geen leeftijd), in een complex dat bij de bouw voor ouderen was bestemd. -/
  | ouderenwoning (aanOudere complexVoorOuderen : Bool)
  /-- Art. 7:274c–7:274f: verhuren aan `nieuw`, na het contract `c` met de huidige huurder. -/
  | doelgroep (c : Doelgroepcontract) (nieuw : Woningzoekende)
  /-- Art. 7:274g: verhuren aan familie. `verwantschap`: de band met de verhuurder, door bloed of aanverwantschap (art. 1:3); `bedongenTot`: de laatste dag van de termijn uit het uitdrukkelijke beding; opzeggen kan "na afloop van" die termijn, dus vanaf de dag erna. -/
  | familie (verwantschap : Option Verwantschap) (bedongenTot : Option Dag)
  deriving DecidableEq, Repr

/-- Art. 7:274 lid 1 onder c, lid 3, en 7:274a–7:274g: telt dit op dag `d` als eigen gebruik? Voor ouderen en gehandicapten moet het een zelfstandige woning zijn. De nieuwe bewoner moet zelf bij de groep van het contract horen. Leeskeuze: een gelijkgestelde groep is niet genoeg, want lid 5 stelt alleen "voor de toepassing van de eerste volzin" gelijk, dus voor wat er in het contract staat. Andere lezing: wie volgens dat contract mag volgen,
telt ook hier. -/
@[artikel "7:274" 3, artikel "7:274a" 1, artikel "7:274b", artikel "7:274c" 1, artikel "7:274d" 1, artikel "7:274e" 1, artikel "7:274f" 1, artikel "7:274g"]
def Eigengebruik.erkend (e : Eigengebruik) (v : Verhuurobject) (d : Dag) : Bool := match e with
  | .zelf _ => true
  | .vervreemding => false
  | .renovatie kan => !kan
  | .gehandicaptenwoning persoon gebouwd aangepast => v.zelfstandigeWoning && persoon && (gebouwd || aangepast)
  | .ouderenwoning persoon complex => v.zelfstandigeWoning && persoon && complex
  | .doelgroep c nieuw => c.voldoet d && nieuw.hoortBij (Kalender.datumVan d) c.groep
  | .familie verwantschap tot => verwantschap.any (·.totEnMet 1) && tot.any (· < d)

/-- **Voor je dochter kun je de huur opzeggen, voor je broer niet**, en alleen als dat van tevoren in het contract stond en de afgesproken termijn voorbij is. Verkopen is nooit eigen gebruik; renoveren alleen als het niet met de huurder erin kan. -/
theorem art7_274g_dochter (v : Verhuurobject) (d : Dag) : (Eigengebruik.familie (some ⟨0, 1⟩) (some d)).erkend v (d + 1) = true ∧ (Eigengebruik.familie (some ⟨1, 0⟩) (some d)).erkend v (d + 1) = true ∧ (Eigengebruik.familie (some ⟨1, 1⟩) (some d)).erkend v (d + 1) = false ∧ (Eigengebruik.familie (some ⟨0, 1⟩) none).erkend v d = false ∧
    (Eigengebruik.familie (some ⟨0, 1⟩) (some d)).erkend v d = false ∧ Eigengebruik.vervreemding.erkend v d = false ∧ (Eigengebruik.renovatie true).erkend v d = false ∧ (Eigengebruik.renovatie false).erkend v d = true := by
  simp [Eigengebruik.erkend, Verwantschap.totEnMet, Verwantschap.graad]

/-- **Een aangepaste woning kan voor iemand met een handicap worden vrijgemaakt, een aangepaste kamer niet.** -/
theorem art7_274a_aangepast (d : Dag) : let g := gehandicapteInHuurrecht
    (Eigengebruik.gehandicaptenwoning (g true true) false true).erkend voorbeeldHuis d = true ∧ (Eigengebruik.gehandicaptenwoning (g true true) true false).erkend voorbeeldHuis d = true ∧ (Eigengebruik.gehandicaptenwoning (g true true) false false).erkend voorbeeldHuis d = false ∧
    (Eigengebruik.gehandicaptenwoning (g true false) true true).erkend voorbeeldHuis d = false ∧ (Eigengebruik.gehandicaptenwoning (g false true) true true).erkend voorbeeldHuis d = false ∧ (Eigengebruik.gehandicaptenwoning (g true true) true true).erkend voorbeeldKamer d = false ∧
    (Eigengebruik.ouderenwoning true true).erkend voorbeeldHuis d = true ∧ (Eigengebruik.ouderenwoning true true).erkend voorbeeldKamer d = false ∧ (Eigengebruik.ouderenwoning true false).erkend voorbeeldHuis d = false ∧ (Eigengebruik.ouderenwoning false true).erkend voorbeeldHuis d = false := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **De jongerenwoning moet echt naar een jongere, en het grote huis naar een groot gezin** (art. 7:274b tot en met 7:274f lid 1 en 2). Wie haar aan iemand van 40 of aan een stel wil geven, heeft geen eigen gebruik, hoe goed het contract ook is. Het gaat om de dag van de opzegging. -/
theorem art7_274c_nieuweHuurder : let d := Datum.nr ⟨2026, 9, 1⟩; let c : Doelgroepcontract := { groep := .jongere, daarnaNaar := some .student, ingegaan := Datum.nr ⟨2021, 9, 1⟩ }; let g : Doelgroepcontract := { groep := .grootGezin, daarnaNaar := some .grootGezin, ingegaan := d - 900, bewijsGevraagd := some (d - 200) }
    let e (c : Doelgroepcontract) (w : Woningzoekende) := (Eigengebruik.doelgroep c w).erkend voorbeeldHuis d
    e c { geboren := ⟨2004, 1, 1⟩ } = true ∧ e c { geboren := ⟨1986, 1, 1⟩ } = false ∧ e c { geboren := ⟨1986, 1, 1⟩, ingeschrevenStudent := true } = false ∧ e { c with ingegaan := d } { geboren := ⟨2004, 1, 1⟩ } = false ∧
    e g { geboren := ⟨1986, 1, 1⟩, personenInHuishouden := 8 } = true ∧ e g { geboren := ⟨1986, 1, 1⟩, personenInHuishouden := 2 } = false ∧ e { g with groep := .student, daarnaNaar := some .student } { geboren := ⟨2004, 1, 1⟩ } = false ∧
    e { g with groep := .promovendus, daarnaNaar := some .student } { geboren := ⟨1986, 1, 1⟩, bereidtPromotieVoor := true } = true := by decide +kernel

/-- Art. 7:274 lid 1 onder c: heeft de huurder een contract voor jongeren, studenten of promovendi? Het moet de woonruimte voor die groep bestemmen (lid 3 van art. 7:274c–7:274e) en zeggen dat zij daarna weer naar zo iemand gaat (lid 5). Een groot gezin hoort er niet bij: de wet noemt "de artikelen 274c tot en met 274e", en het grote gezin staat in art. 7:274f.
Leeskeuze: het contract is genoeg. Andere lezing: ook lid 4 moet zijn vervuld, dus de vijf jaar moeten om zijn of de huurder moet het bewijs schuldig zijn gebleven. -/
@[artikel "7:274" 1, artikel "7:274c" 3, artikel "7:274d" 3, artikel "7:274e" 3]
def Doelgroepcontract.inCampuscontract (c : Doelgroepcontract) : Bool := c.bestemd && c.daarnaNaar.any c.groep.gelijkgesteld && c.groep != .grootGezin

/-- Art. 7:274 lid 1 onder c: moet de huurder andere passende woonruimte kunnen krijgen? Niet als hij een contract voor jongeren, studenten of promovendi heeft. De uitzondering hangt aan de huurder en niet aan het doel: zij geldt ook als de verhuurder wil renoveren of er zelf wil wonen. `contract`: het contract van de huidige huurder; bij `.doelgroep` staat het al in het doel. -/
@[artikel "7:274" 1]
def Eigengebruik.passendeWoonruimteNodig (e : Eigengebruik) (contract : Option Doelgroepcontract := none) : Bool := match e with
  | .doelgroep c _ => c.groep == .grootGezin
  | _ => !contract.any (·.inCampuscontract)

/-! ## De negen gronden (art. 7:274 lid 1, 2, 5 en 7) -/

/-- De verhuurder vraagt de woning terug voor eigen gebruik (onder c), met lid 5. -/
@[artikel "7:274" 1, artikel "7:274" 5]
structure Eigengebruikvordering where
  gebruik : Eigengebruik
  /-- Hij heeft haar zo dringend nodig dat verlenging, alle belangen afgewogen, niet van hem te vergen is. -/
  dringendNodig : Bool
  passendeWoonruimte : Bool
  /-- Lid 5 onder a: de vergunning van degene die er gaat wonen. -/
  stelsel : Huisvestingswet2014.Vergunningstelsel := {}
  /-- Lid 5 onder b: de verhuurder volgde een vorige verhuurder op en liet dat op deze dag schriftelijk weten; `some none`: nog niet. -/
  opvolging : Option (Option Dag) := none
  /-- Het contract van de huidige huurder, als het voor een doelgroep is (art. 7:274c–7:274f). -/
  contract : Option Doelgroepcontract := none
  deriving DecidableEq, Repr

/-- Art. 7:274 lid 5 onder a, slot: bestaat het eigen gebruik in bewoning, door de verhuurder of door wie hij erin laat? Renovatie (lid 3) is wel eigen gebruik, maar geen bewoning. Andere lezing: na de renovatie wordt er weer gewoond, dus telt zij als bewoning. -/
@[artikel "7:274" 5]
def Eigengebruik.bewoning : Eigengebruik → Bool
  | .zelf omTeWonen => omTeWonen
  | .renovatie _ | .vervreemding => false
  | .gehandicaptenwoning .. | .ouderenwoning .. | .doelgroep .. | .familie .. => true

/-- Art. 7:274 lid 5: houdt dit lid de vordering tegen? `op`: de dag van de opzegging. Voor "iets anders … dan bewoning" is geen huisvestingsvergunning nodig. Leeskeuze: een opzegging van vóór de kennisgeving van de opvolging is ook geblokkeerd, want anders loont het om niets te laten weten. Andere lezing: zij ligt niet "binnen drie jaar nadat" en is dus vrij. -/
@[artikel "7:274" 5]
def Eigengebruikvordering.geblokkeerd (e : Eigengebruikvordering) (op : Dag) : Bool :=
  (!e.stelsel.magBewonen && e.gebruik.bewoning) || e.opvolging.any fun k => k.all fun d => decide (op ≤ termijnEinde d 3)

/-- Tijdelijke verhuur van de eigen woning (onder b), met lid 2. -/
@[artikel "7:274" 1, artikel "7:274" 2]
structure Ontruimingsbeding where
  /-- Uitdrukkelijk afgesproken, ook met elke latere huurder. -/
  uitdrukkelijk : Bool := true
  /-- De dag waarop de afgesproken termijn afloopt. -/
  termijn : Dag
  /-- Een verlenging tot deze dag, met de dag waarop die werd afgesproken. Dat moet zijn gebeurd voordat de eerste termijn om was. -/
  verlenging : Option (Dag × Dag) := none
  /-- a of b: de verhuurder wil er zelf in, of een vorige huurder met dat recht laten terugkeren. -/
  zelfOfVorigeHuurder : Bool := true
  belangVervallen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:274 lid 2: tot wanneer de termijn loopt. -/
@[artikel "7:274" 2]
def Ontruimingsbeding.loopt (o : Ontruimingsbeding) : Dag := o.verlenging.elim o.termijn fun (tot, afgesproken) => if afgesproken < o.termijn then max o.termijn tot else o.termijn

/-- Verkoop door iemand die zijn eigen huis verhuurde (onder h), met lid 7. -/
@[artikel "7:274" 1, artikel "7:274" 7]
structure Verkoopopzegging where
  natuurlijkPersoon : Bool := true
  beroepOfBedrijf : Bool := false
  verhuurdeWoningen : Nat := 1
  /-- Zoveel maanden woonde hij er direct vóór de huur als eigenaar. -/
  maandenZelfBewoond : Nat
  ingegaan : Dag
  /-- Lid 7 onder d: de laatste dag van de termijn uit het uitdrukkelijke beding. -/
  bedongenTot : Option Dag
  /-- Lid 7 onder a: hij grondde al eens een vordering bij de rechter op dit onderdeel. Leeskeuze: een eerdere opzegging waarmee de huurder instemde, is nog geen vordering en telt niet. Andere lezing, naar de strekking (één keer): ook zo'n opzegging telt. -/
  eerderGebruikt : Bool := false
  /-- Lid 7 onder b: de dag waarop hij trouwde of een partnerschap aanging met degene met wie hij een huishouding voert. -/
  getrouwd : Option Dag
  deriving DecidableEq, Repr

/-- Art. 7:274 lid 1 onder h en lid 7: kan hij op dag `d` op deze grond opzeggen? Leeskeuzen:
* `d` is de dag van de opzegging, zoals in `Huurgrond.toewijsbaar`: onder d gaat over het opzeggen na afloop van de termijn, en hoe lang de procedure daarna duurt, mag niet uitmaken. Andere lezing, dichter bij de letter van onder c ("een vordering … is alleen toewijsbaar indien"): de twee jaar mogen nog niet om zijn op de dag van de vordering.
* Onder c: "niet meer dan twee jaren … verstreken" is tot en met de laatste dag van het tweede jaar, zoals bij art. 7:301 lid 2 en 7:308 lid 3. Andere lezing: op de eerste dag van het derde jaar zijn het er precies twee, en kan het nog.
* Onder b: "niet eerder dan drie maanden voor het eind" is zo geteld dat het eind uiterlijk valt op de laatste dag van de drie maanden na het huwelijk (`termijnEindeMaanden`). Andere lezing: van datum tot datum, vooruit vanaf het huwelijk; 28 februari plus drie maanden is dan 28 mei, en bij een eind op 31 mei is trouwen op 28 februari te vroeg.
* Onder b: het huwelijk mag na het eind van de termijn komen, maar moet er op de dag van de opzegging zijn. Andere lezing, naar de letter: de eis geldt voor de vordering, dus trouwen tussen de opzegging en de vordering is ook goed.
* Onder d: opzeggen kan "na afloop van" de termijn, dus pas na haar laatste dag (`bedongenTot`). -/
@[artikel "7:274" 1, artikel "7:274" 7]
def Verkoopopzegging.voldoet (v : Verkoopopzegging) (d : Dag) : Bool :=
  v.natuurlijkPersoon && !v.beroepOfBedrijf && decide (v.verhuurdeWoningen ≤ 1) && decide (24 ≤ v.maandenZelfBewoond) && !v.eerderGebruikt && decide (d < naMaandenVanaf v.ingegaan 24) &&
    v.bedongenTot.any fun t => decide (t < d) && v.getrouwd.any fun h => decide (t ≤ termijnEindeMaanden h 3) && decide (h ≤ d)

/-- De gronden van art. 7:274 lid 1. -/
@[artikel "7:274" 1]
inductive Huurgrond where
  /-- a: de huurder gedroeg zich niet als een goed huurder (art. 7:213). -/
  | slechtHuurderschap (h : Huurdersgedrag)
  /-- b. -/
  | tijdelijkeVerhuur (o : Ontruimingsbeding)
  /-- c. -/
  | eigenGebruik (e : Eigengebruikvordering)
  /-- d: een aanbod voor een nieuw contract geweigerd. `wijzigtServicekosten` telt alleen als onderafdeling 2 op de huur van toepassing is (`huurprijsregels`). -/
  | aanbodGeweigerd (redelijk wijzigtHuurprijs wijzigtServicekosten huurprijsregels : Bool)
  /-- e: een functie die het geldende omgevingsplan aan het verhuurde geeft. -/
  | omgevingsplan (functieToegedeeld wilVerwezenlijken : Bool)
  /-- f: een kamer in het huis van de verhuurder, en zijn belang weegt zwaarder. -/
  | hospita (inHuisVerhuurder belangZwaarder : Bool)
  /-- g: een tijdelijke omgevingsvergunning voor het gebouw, van zoveel jaar, die op `vervalt` afloopt; `inContract`: het schriftelijke contract noemt haar en haar duur. -/
  | tijdelijkeVergunning (jaren : Nat) (vervalt : Dag) (inContract : Bool)
  /-- h. -/
  | verkoop (v : Verkoopopzegging)
  /-- i: een wees die op grond van art. 54d Woningwet voortzette. `oudste`: de geboortedag van de oudste bewoner, ook als die is overleden. -/
  | wees (oudste : Datum) (passendeWoonruimte : Bool)
  /-- Iets anders, bijvoorbeeld "ik krijg er meer voor". -/
  | anders
  deriving DecidableEq, Repr

/-- Art. 7:271 lid 5 en 7:274 lid 1: noemt de wet deze grond? -/
@[artikel "7:271" 5, artikel "7:274" 1]
def Huurgrond.wettelijk (g : Huurgrond) : Bool := g != .anders

/-- Art. 7:274: kan de rechter de vordering op deze grond toewijzen? `op`: de dag van de opzegging, `tegen`: de dag waartegen, `d`: de dag van de uitspraak. Leeskeuze: of er eigen gebruik is, wordt gemeten op de dag van de opzegging; de vijf jaar van een jongerencontract (art. 7:274c lid 4) moeten dan dus al om zijn, en de twee jaar voor verkoop (lid 7 onder c) nog niet. Andere lezing: op de dag van de vordering of van de uitspraak. -/
@[artikel "7:274" 1, artikel "7:274" 2, artikel "7:274" 5, artikel "7:274" 7]
def Huurgrond.toewijsbaar (g : Huurgrond) (v : Verhuurobject) (op tegen d : Dag) : Bool := match g with
  | .slechtHuurderschap h => !h.goedHuurder
  | .tijdelijkeVerhuur o => o.uitdrukkelijk && o.zelfOfVorigeHuurder && !o.belangVervallen && decide (o.loopt ≤ d)
  | .eigenGebruik e => e.gebruik.erkend v op && e.dringendNodig && (!e.gebruik.passendeWoonruimteNodig e.contract || e.passendeWoonruimte) && !e.geblokkeerd op
  | .aanbodGeweigerd redelijk huurprijs service regels => redelijk && !huurprijs && !(regels && service)
  | .omgevingsplan toegedeeld wil => toegedeeld && wil
  | .hospita inHuis zwaarder => v.woonruimte && !v.zelfstandigeWoning && inHuis && zwaarder
  | .tijdelijkeVergunning jaren vervalt inContract => v.zelfstandigeWoning && decide (jaren ≤ 15) && tegen == vervalt && inContract
  | .verkoop h => h.voldoet op
  | .wees oudste passend => Datum.leeftijdBereikt oudste (Kalender.datumVan d) 28 && passend
  | .anders => false

vereist Woningwet art "54d" lid 8 voor Huurgrond.toewijsbaar omdat "de oudste bewoner die na het overlijden van de ouders de huur voortzet, en zijn jongere medehuurders"
vereist Omgevingswet art "5.36" lid 2 voor Huurgrond.toewijsbaar omdat "de omgevingsvergunning met een termijn"

/-- **"Ik kan er meer huur voor krijgen" en "ik wil verkopen" zijn geen gronden**, hoe dringend ook. Een belegger valt ook buiten de verkoopgrond. -/
theorem art7_274_geenGrond (v : Verhuurobject) (a b c : Dag) (e : Eigengebruikvordering) (h : Verkoopopzegging) (he : e.gebruik = .vervreemding) (hb : h.beroepOfBedrijf = true) : Huurgrond.anders.toewijsbaar v a b c = false ∧ (Huurgrond.eigenGebruik e).toewijsbaar v a b c = false ∧
    (Huurgrond.verkoop h).toewijsbaar v a b c = false ∧ (Huurgrond.aanbodGeweigerd true true false false).toewijsbaar v a b c = false := by
  simp [Huurgrond.toewijsbaar, he, Eigengebruik.erkend, Verkoopopzegging.voldoet, hb]

/-- **Zelf willen wonen is niet genoeg: het moet dringend zijn, en de huurder moet ergens anders terechtkunnen.** Bij een studentenkamer hoeft dat laatste niet. -/
theorem art7_274_eigenGebruik (d : Dag) : let e : Eigengebruikvordering := { gebruik := .zelf true, dringendNodig := true, passendeWoonruimte := true }; let g (e : Eigengebruikvordering) := (Huurgrond.eigenGebruik e).toewijsbaar voorbeeldHuis d d d
    g e = true ∧ g { e with dringendNodig := false } = false ∧ g { e with passendeWoonruimte := false } = false ∧ g { e with stelsel := { aangewezen := true } } = false ∧ g { e with stelsel := { aangewezen := true }, gebruik := .zelf false } = true ∧
    ∀ (c : Doelgroepcontract) (w : Woningzoekende), c.voldoet d = true → w.hoortBij (Kalender.datumVan d) c.groep = true → g { e with gebruik := .doelgroep c w, passendeWoonruimte := false } = (c.groep != .grootGezin) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro c w hc hw
  simp only [Huurgrond.toewijsbaar, Eigengebruik.erkend, hc, hw, Eigengebruik.passendeWoonruimteNodig, Eigengebruikvordering.geblokkeerd, Huisvestingswet2014.Vergunningstelsel.magBewonen]
  cases c.groep <;> rfl

/-- **Wie een studentenwoning huurt, moet er bij een sloop ook uit als hij niets anders kan vinden; een groot gezin niet** (art. 7:274 lid 1 onder c). Dat geldt ook als de verhuurder er zelf wil wonen. Staat niet in het contract dat de woning voor studenten is en blijft, dan heeft de huurder de gewone bescherming. -/
theorem art7_274_studentenwoning (d i : Dag) (g : Eigengebruik) (hg : g = .renovatie false ∨ g = .zelf true) : let c : Doelgroepcontract := { groep := .student, daarnaNaar := some .student, ingegaan := i }; let kan (c : Option Doelgroepcontract) := (Huurgrond.eigenGebruik { gebruik := g, dringendNodig := true, passendeWoonruimte := false, contract := c }).toewijsbaar voorbeeldHuis d d d
    kan (some c) = true ∧ kan (some { c with groep := .jongere }) = true ∧ kan (some { c with groep := .promovendus }) = true ∧ kan (some { c with groep := .grootGezin, daarnaNaar := some .grootGezin }) = false ∧ kan (some { c with bestemd := false }) = false ∧ kan (some { c with daarnaNaar := none }) = false ∧ kan none = false := by
  rcases hg with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Voor een ingrijpende renovatie heeft de verhuurder geen huisvestingsvergunning nodig, voor bewoning door wie dan ook wel** (art. 7:274 lid 5 onder a). Een vergunning haalt de blokkade weg. -/
theorem art7_274_lid5_renovatie (d : Dag) (k p q r : Bool) (c : Doelgroepcontract) (w : Woningzoekende) (f : Option Verwantschap) (t : Option Dag) : let e (g : Eigengebruik) (v : Bool) : Eigengebruikvordering := { gebruik := g, dringendNodig := true, passendeWoonruimte := true, stelsel := { aangewezen := true, vergunning := v } }
    (e (.renovatie k) false).geblokkeerd d = false ∧ (e (.zelf false) false).geblokkeerd d = false ∧ (e (.zelf true) false).geblokkeerd d = true ∧ (e (.zelf true) true).geblokkeerd d = false ∧ (e (.gehandicaptenwoning p q r) false).geblokkeerd d = true ∧ (e (.ouderenwoning p q) false).geblokkeerd d = true ∧
    (e (.doelgroep c w) false).geblokkeerd d = true ∧ (e (.familie f t) false).geblokkeerd d = true ∧ (e .vervreemding false).geblokkeerd d = false := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Een jongerencontract opzeggen vóór de vijf jaar om zijn, is te vroeg, ook als de rechter pas daarna beslist** (art. 7:274c lid 4, gekozen lezing). -/
theorem art7_274c_teVroegOpgezegd : let vijf := Datum.nr ⟨2026, 9, 1⟩; let c : Doelgroepcontract := { groep := .jongere, daarnaNaar := some .jongere, ingegaan := Datum.nr ⟨2021, 9, 1⟩ }
    let g (op : Dag) := (Huurgrond.eigenGebruik { gebruik := .doelgroep c { geboren := ⟨2006, 1, 1⟩ }, dringendNodig := true, passendeWoonruimte := false }).toewijsbaar voorbeeldKamer op (vijf + 200) (vijf + 400)
    g vijf = true ∧ g (vijf - 1) = false := by simp only [Huurgrond.toewijsbaar]; decide +kernel

/-- **Wie een verhuurd huis koopt om er te wonen, moet drie jaar wachten met opzeggen**, vanaf de brief waarin hij zich als verhuurder voorstelt. Stuurt hij die niet, dan begint de wachttijd niet. -/
theorem art7_274_koper : let k := Datum.nr ⟨2023, 3, 1⟩; let e (o : Option (Option Dag)) : Eigengebruikvordering := { gebruik := .zelf true, dringendNodig := true, passendeWoonruimte := true, opvolging := o }; let drie := Datum.nr ⟨2026, 3, 1⟩
    (e (some (some k))).geblokkeerd drie = true ∧ (e (some (some k))).geblokkeerd (drie + 1) = false ∧ (e (some none)).geblokkeerd (drie + 1) = true ∧ (e none).geblokkeerd k = false := by decide +kernel

/-- **Rond 29 februari scheelt het een dag.** Stelde de nieuwe eigenaar zich op 28 februari 2025 voor, dan is opzeggen op 29 februari 2028 nog te vroeg (art. 7:274 lid 5 onder b). Een jongere die op 29 februari 2024 introk, heeft op 28 februari 2029 vijf jaar vol (art. 7:274c lid 4), en opzeggen voor verkoop na een huwelijk kan bij zo'n huur tot en met 28 februari 2026 (art. 7:274 lid 7 onder c). -/
theorem art7_274_schrikkeldag : let s := Datum.nr ⟨2024, 2, 29⟩; let e : Eigengebruikvordering := { gebruik := .zelf true, dringendNodig := true, passendeWoonruimte := true, opvolging := some (some (Datum.nr ⟨2025, 2, 28⟩)) }; let m28 := Datum.nr ⟨2028, 3, 1⟩; let m29 := Datum.nr ⟨2029, 3, 1⟩; let m26 := Datum.nr ⟨2026, 3, 1⟩
    let c : Doelgroepcontract := { groep := .jongere, daarnaNaar := some .jongere, ingegaan := s }; let v : Verkoopopzegging := { maandenZelfBewoond := 24, ingegaan := s, bedongenTot := some (m26 - 28), getrouwd := some (m26 - 28) }
    e.geblokkeerd (m28 - 1) = true ∧ e.geblokkeerd m28 = false ∧ c.jongerentermijnOm (m29 - 1) = false ∧ c.jongerentermijnOm m29 = true ∧ v.voldoet (m26 - 1) = true ∧ v.voldoet m26 = false := by decide +kernel

/-- **Een jaar naar het buitenland en daarna je huis terug: dat kan met een beding vooraf.** Wordt de termijn verlengd, dan moet dat voor de afloop zijn afgesproken. Wil je er toch niet meer in, dan vervalt de grond. -/
theorem art7_274_buitenland (v : Verhuurobject) (a b : Dag) : let t := Datum.nr ⟨2026, 9, 1⟩; let o : Ontruimingsbeding := { termijn := t }; let g (o : Ontruimingsbeding) (d : Dag) := (Huurgrond.tijdelijkeVerhuur o).toewijsbaar v a b d
    g o t = true ∧ g o (t - 1) = false ∧ g { o with verlenging := some (t + 100, t - 1) } (t + 99) = false ∧ g { o with verlenging := some (t + 100, t) } (t + 99) = true ∧ g { o with belangVervallen := true } t = false ∧ g { o with zelfOfVorigeHuurder := false } t = false ∧
    g { o with uitdrukkelijk := false } t = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Huurgrond.toewijsbaar] <;> decide +kernel

/-- **Samenwonen en trouwen, en dan je oude huis leeg verkopen: dat kan binnen twee jaar na het begin van de huur, en maar één keer via de rechter.** Wie langer verhuurt, twee woningen verhuurt of er zelf nog geen twee jaar woonde, kan het niet. -/
theorem art7_274_verkoop : let i := Datum.nr ⟨2025, 3, 1⟩; let v : Verkoopopzegging := { maandenZelfBewoond := 24, ingegaan := i, bedongenTot := some (Datum.nr ⟨2026, 9, 1⟩), getrouwd := some (Datum.nr ⟨2026, 6, 1⟩) }; let d := Datum.nr ⟨2027, 2, 28⟩
    v.voldoet d = true ∧ v.voldoet (d + 1) = false ∧ v.voldoet (Datum.nr ⟨2026, 8, 31⟩) = false ∧ Verkoopopzegging.voldoet { v with getrouwd := some (Datum.nr ⟨2026, 5, 31⟩) } d = false ∧ Verkoopopzegging.voldoet { v with getrouwd := none } d = false ∧
    Verkoopopzegging.voldoet { v with verhuurdeWoningen := 2 } d = false ∧ Verkoopopzegging.voldoet { v with maandenZelfBewoond := 23 } d = false ∧ Verkoopopzegging.voldoet { v with eerderGebruikt := true } d = false ∧ Verkoopopzegging.voldoet { v with bedongenTot := none } d = false ∧
    Verkoopopzegging.voldoet { v with natuurlijkPersoon := false } d = false := by decide +kernel

/-- **Trouwen op de dag van de opzegging is vroeg genoeg, een dag later niet** (art. 7:274 lid 7 onder b, gekozen lezing), en twee weken later ook niet. En de afgesproken termijn moet voorbij zijn: op haar laatste dag is opzeggen te vroeg (onder d). -/
theorem art7_274_trouwdag : let d := Datum.nr ⟨2026, 9, 1⟩; let v : Verkoopopzegging := { maandenZelfBewoond := 24, ingegaan := Datum.nr ⟨2025, 3, 1⟩, bedongenTot := some (d - 1), getrouwd := some d }
    v.voldoet d = true ∧ Verkoopopzegging.voldoet { v with getrouwd := some (d + 1) } d = false ∧ Verkoopopzegging.voldoet { v with getrouwd := some (d + 14) } d = false ∧ Verkoopopzegging.voldoet { v with bedongenTot := some d } d = false ∧ Verkoopopzegging.voldoet { v with bedongenTot := some d } (d + 1) = true := by decide +kernel

/-- **Wie zijn huis na een huwelijk wil verkopen, moet binnen twee jaar na de ingang opzeggen; de rechtszaak mag langer duren** (art. 7:274 lid 7 onder c, gekozen lezing). Ingang 1 maart 2025: opzeggen kan tot en met 28 februari 2027, ook als de rechter pas in november beslist. -/
theorem art7_274_verkoopPeildag (v : Verhuurobject) : let k : Verkoopopzegging := { maandenZelfBewoond := 24, ingegaan := Datum.nr ⟨2025, 3, 1⟩, bedongenTot := some (Datum.nr ⟨2026, 9, 1⟩), getrouwd := some (Datum.nr ⟨2026, 8, 1⟩) }; let m := Datum.nr ⟨2027, 3, 1⟩; let g (op : Dag) := (Huurgrond.verkoop k).toewijsbaar v op (Datum.nr ⟨2027, 7, 1⟩) (Datum.nr ⟨2027, 11, 1⟩)
    g (m - 1) = true ∧ g m = false := by simp only [Huurgrond.toewijsbaar]; decide +kernel

/-- **Trouwen op 28 februari is vroeg genoeg als de termijn op 31 mei afloopt** (art. 7:274 lid 7 onder b, gekozen lezing): drie maanden na 28 februari eindigen op 31 mei. Een dag eerder is te vroeg. -/
theorem art7_274_trouwenFebruari : let v (h : Dag) : Verkoopopzegging := { maandenZelfBewoond := 24, ingegaan := Datum.nr ⟨2026, 3, 1⟩, bedongenTot := some (Datum.nr ⟨2027, 5, 31⟩), getrouwd := some h }; let f := Datum.nr ⟨2027, 2, 28⟩; let d := Datum.nr ⟨2027, 6, 1⟩
    (v f).voldoet d = true ∧ (v (f - 1)).voldoet d = false := by decide +kernel

/-- **De overige gronden op een rij.** Een tijdelijke flat mag leeg op de dag dat de vergunning vervalt, als het contract dat zei en zij hoogstens vijftien jaar gold. Een hospita heeft alleen een zwaarder belang nodig. Een wees kan blijven tot 28. -/
theorem art7_274_overig (a d : Dag) : (Huurgrond.tijdelijkeVergunning 15 d true).toewijsbaar voorbeeldHuis a d d = true ∧ (Huurgrond.tijdelijkeVergunning 16 d true).toewijsbaar voorbeeldHuis a d d = false ∧ (Huurgrond.tijdelijkeVergunning 15 d false).toewijsbaar voorbeeldHuis a d d = false ∧
    (Huurgrond.tijdelijkeVergunning 15 (d + 1) true).toewijsbaar voorbeeldHuis a d d = false ∧ (Huurgrond.hospita true true).toewijsbaar voorbeeldKamer a d d = true ∧ (Huurgrond.hospita true true).toewijsbaar voorbeeldHuis a d d = false ∧ (Huurgrond.hospita true false).toewijsbaar voorbeeldKamer a d d = false ∧
    (Huurgrond.hospita false true).toewijsbaar voorbeeldKamer a d d = false ∧ (Huurgrond.omgevingsplan true true).toewijsbaar voorbeeldHuis a d d = true ∧ (Huurgrond.omgevingsplan false true).toewijsbaar voorbeeldHuis a d d = false ∧ (Huurgrond.omgevingsplan true false).toewijsbaar voorbeeldHuis a d d = false ∧
    (Huurgrond.aanbodGeweigerd true false true true).toewijsbaar voorbeeldHuis a d d = false ∧ (Huurgrond.aanbodGeweigerd true false true false).toewijsbaar voorbeeldHuis a d d = true ∧ (Huurgrond.aanbodGeweigerd false false false true).toewijsbaar voorbeeldHuis a d d = false ∧
    (Huurgrond.wees ⟨1998, 3, 1⟩ true).toewijsbaar voorbeeldHuis a a (Datum.nr ⟨2026, 3, 1⟩) = true ∧ (Huurgrond.wees ⟨1998, 3, 2⟩ true).toewijsbaar voorbeeldHuis a a (Datum.nr ⟨2026, 3, 1⟩) = false ∧ (Huurgrond.wees ⟨1998, 3, 1⟩ false).toewijsbaar voorbeeldHuis a a (Datum.nr ⟨2026, 3, 1⟩) = false := by
  refine ⟨?_, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp only [Huurgrond.toewijsbaar]; decide +kernel, by simp only [Huurgrond.toewijsbaar]; decide +kernel, by simp [Huurgrond.toewijsbaar]⟩
  · simp [Huurgrond.toewijsbaar]; decide
  · simp [Huurgrond.toewijsbaar]
  · simp [Huurgrond.toewijsbaar]

/-! ## Nog een kans, en passende woonruimte (art. 7:274 lid 4 en 6 en 7:280) -/

/-- Waarom de huurder dreigt te worden ontruimd. -/
@[artikel "7:274" 6, artikel "7:280", artikel "7:298"]
inductive Ontruimingsgrond where
  /-- Opzegging van woonruimte. -/
  | opzegging (g : Huurgrond)
  /-- Ontbinding wegens tekortschieten (art. 7:231) van woonruimte. -/
  | ontbinding
  /-- Opzegging van bedrijfsruimte omdat een redelijk aanbod werd geweigerd (art. 7:296 lid 4 onder c). -/
  | bedrijfsaanbod
  deriving DecidableEq, Repr

/-- Art. 7:274 lid 6, 7:280 en 7:298: tot en met welke dag de rechter de huurder nog de tijd kan geven, hoogstens een maand; `none`: geen extra kans. `bepaald`: de termijn die de rechter stelt. -/
@[artikel "7:274" 6, artikel "7:280", artikel "7:298"]
def Ontruimingsgrond.laatsteKans (o : Ontruimingsgrond) (uitspraak bepaald : Dag) : Option Dag :=
  let maand := some (min bepaald (termijnEindeMaanden uitspraak 1))
  match o with
    | .opzegging (.slechtHuurderschap _) | .opzegging (.aanbodGeweigerd ..) | .ontbinding | .bedrijfsaanbod => maand
    | .opzegging _ => none

/-- **De rechter kan een huurder met achterstand nog een maand geven om te betalen, niet langer.** Bij eigen gebruik van de verhuurder valt er niets goed te maken. -/
theorem art7_280_maand (e : Eigengebruikvordering) (h : Huurdersgedrag) (d b : Dag) : let u := Datum.nr ⟨2026, 3, 31⟩
    Ontruimingsgrond.ontbinding.laatsteKans u (u + 90) = some (Datum.nr ⟨2026, 4, 30⟩) ∧ Ontruimingsgrond.ontbinding.laatsteKans u (u + 14) = some (u + 14) ∧ (Ontruimingsgrond.opzegging (.slechtHuurderschap h)).laatsteKans d b = Ontruimingsgrond.ontbinding.laatsteKans d b ∧
    (Ontruimingsgrond.opzegging (.eigenGebruik e)).laatsteKans d b = none ∧ Ontruimingsgrond.bedrijfsaanbod.laatsteKans d b = Ontruimingsgrond.ontbinding.laatsteKans d b := by
  refine ⟨by decide +kernel, by decide +kernel, rfl, rfl, rfl⟩

/-- **Gevraagd op 28 februari 2027: de student heeft tot en met 31 mei voor zijn bewijs** (art. 7:274d lid 4). En wie op 28 februari van de rechter nog een maand krijgt, heeft tot en met 31 maart (art. 7:274 lid 6). -/
theorem art7_274_eindeFebruari : let f := Datum.nr ⟨2027, 2, 28⟩; let c : Doelgroepcontract := { groep := .student, daarnaNaar := some .student, ingegaan := Datum.nr ⟨2021, 9, 1⟩, bewijsGevraagd := some f }; let mei := Datum.nr ⟨2027, 5, 31⟩
    c.bewijsNagelaten mei = false ∧ c.bewijsNagelaten (mei + 1) = true ∧ Ontruimingsgrond.ontbinding.laatsteKans f (f + 90) = some (Datum.nr ⟨2027, 3, 31⟩) := by decide +kernel

/-- Art. 7:274 lid 4: waarmee de rechter vergelijkt als hij kijkt of andere woonruimte passend is: de huur daarvan, zonder de huurtoeslag die de huurder kan krijgen. -/
@[artikel "7:274" 4]
def art7_274_vergelijkhuur (huurAndereWoning huurtoeslag : Nat) (huurtoeslagMeegeteld : Bool := false) : Nat := if huurtoeslagMeegeteld then huurAndereWoning - huurtoeslag else huurAndereWoning

/-- **"Met huurtoeslag kunt u die duurdere woning best betalen" is geen argument.** -/
theorem art7_274_huurtoeslag (h t : Nat) : art7_274_vergelijkhuur h t = h ∧ art7_274_vergelijkhuur h t true ≤ art7_274_vergelijkhuur h t := by
  refine ⟨rfl, ?_⟩; simp [art7_274_vergelijkhuur]

/-- Een vriend is geen familie: zonder verwantschap helpt het beding niet. En op de dag na de afgesproken termijn kan de verhuurder al opzeggen om te verkopen. -/
theorem art7_274g_vriend (v : Verhuurobject) (t : Option Dag) (d : Dag) : (Eigengebruik.familie none t).erkend v d = false ∧
    Verkoopopzegging.voldoet { maandenZelfBewoond := 24, ingegaan := Datum.nr ⟨2025, 3, 1⟩, bedongenTot := some (Datum.nr ⟨2026, 8, 31⟩), getrouwd := some (Datum.nr ⟨2026, 8, 1⟩) } (Datum.nr ⟨2026, 9, 1⟩) = true := ⟨rfl, by decide +kernel⟩

end Wetgeving.BurgerlijkWetboek
