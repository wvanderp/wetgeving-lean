import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.BvOprichting
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.FusieVennootschap

/-!
# Burgerlijk Wetboek Boek 2, titel 7 afdeling 3: fusie van nv en bv, besluit, uitstappen en akte (art. 2:330–2:331 en 2:333a lid 2)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

Vervolg op `FusieVennootschap.lean`. Hier staat ook welke aandelen door een verzoek om schadeloosstelling vervallen (`Fusie.vervallenDoor330a`, dat `Fusie.fusiebelang` invult voor art. 2:311 lid 2), en
`FusieVennootschapstraject.akteMag` is de weg naar de akte met alle eisen van afdeling 3 erbij. Wat `Titel7` of `titel7` heet, kan splitsing (afdeling 5) ook gebruiken.

Gekozen lezingen, één plek. De andere lezing staat erbij.
- Art. 2:330 lid 2: een "goedkeurend besluit" van een groep is invoer met alleen zijn dag. Welke meerderheid de groep nodig heeft, zegt het artikel niet.
- Art. 2:330 lid 3: "de algemene vergaderingen waarin tot fusie wordt besloten" is ook die van een vereniging, coöperatie of onderlinge die met een nv of bv fuseert; de afdeling geldt voor de hele fusie (art. 2:324).
  Andere lezing: het artikel gaat alleen over vennootschappen.
- Art. 2:330a lid 1: "de vennootschap" bij wie het verzoek wordt gedaan, is die waarin hij zijn aandelen heeft: zij roept hem ook op voor de vergadering en is partij bij de overeenkomst van lid 2. Andere lezing: de
  verkrijgende vennootschap, of de groepsmaatschappij, want art. 2:333a lid 3 spreekt van verplichtingen van die twee uit dit lid.
- Art. 2:330a lid 1: heeft de vennootschap niets meegedeeld, of niet op de wijze van een oproeping, dan loopt de maand niet. Andere lezing: elke mededeling die aankomt, telt.
- Art. 2:330a lid 1 en 3: zolang een houder nog om schadeloosstelling kan vragen, mag de akte niet: de notaris passeert haar niet "voordat de schadeloosstelling is betaald", en wat er te betalen is, staat pas vast als iedereen die het kan heeft gevraagd of
  zijn maand voorbij liet gaan. Zonder mededeling begint die maand niet. Dat is ook zo als de verkrijger de schadeloosstelling moet voldoen: dat besluit maakt alleen de betaling vooraf overbodig. Andere lezing: lid 3 houdt de akte alleen tegen
  voor een schadeloosstelling waarom al is gevraagd; wie daarna nog binnen zijn maand vraagt, krijgt dan wel geld maar heeft zijn nieuwe aandelen al.
- Art. 2:330a lid 2, tweede volzin: het bericht van de deskundigen ligt op het kantoor van elke fuserende rechtspersoon, ook van een groepsmaatschappij die de aandelen toekent, zoals art. 2:314 lid 2 dat voor de andere stukken vraagt; zo ligt ook het
  verslag van elke accountant bij iedereen. De aandeelhouders van de verkrijger hebben er ook belang bij: hun vennootschap kan de schadeloosstelling moeten voldoen (lid 3). Art. 2:314 lid 5 noemt dit lid niet,
  dus na een wijziging van het voorstel hoeft het bericht niet opnieuw. Andere lezing: alleen bij de vennootschap van wie eruit stapt, want het bericht gaat over zijn aandelen.
- Art. 2:330a lid 3: een aandeel vervalt alleen als het verzoek er is voordat de fusie van kracht wordt. Andere lezing: een tijdig verzoek daarna werkt terug.
- Art. 2:331: ook voor een bestuursbesluit gelden de maand van art. 2:317 lid 2 en het verbod van lid 1 om van het voorstel af te wijken, want die gaan over elk "besluit tot fusie". Andere
  lezing: uit "De artikelen 317 en 330 zijn dan van toepassing" (lid 3) volgt dat zij bij een bestuursbesluit helemaal niet gelden.
- Art. 2:331 met 2:317 lid 3 en 2:330 lid 2: besluit het bestuur, dan hoeft niemand dat besluit goed te keuren, en noemt het voorstel daarvoor geen goedkeurder (art. 2:312 lid 2 onder i). Art. 2:317 lid 3 gaat over een besluit "op dezelfde wijze als
  een besluit tot wijziging van de statuten", en art. 2:330 lid 2 vraagt de goedkeuring "naast het besluit tot fusie van de algemene vergadering". Moet de vergadering toch besluiten (art. 2:331 lid 3), dan
  gelden die eisen wel. Andere lezing: een
  goedkeuring die de statuten eisen, of die van een groep aandeelhouders aan wier rechten de fusie afbreuk doet, blijft ook bij een bestuursbesluit nodig.
- Art. 2:331 lid 2 en 3: "de aankondiging" is die van de vennootschap zelf. Andere lezing: de laatste van alle partijen, zoals in art. 2:317 lid 2. Is het voorstel gewijzigd, dan telt haar laatste aankondiging, en moet een
  eerder verzoek opnieuw worden gedaan. Andere lezing: een eerder verzoek blijft staan.
- Art. 2:331 lid 4: voor de dochter die verdwijnt, gelden lid 2 en 3 niet; die gaan over "Dit besluit" van lid 1, en haar enige aandeelhouder is de verkrijger. Andere lezing: wel.
- Art. 2:24d lid 1 met 2:118 lid 7 en 2:228 lid 6: heeft een vruchtgebruiker of pandhouder stemrecht voor een aandeel van de vennootschap zelf of haar dochter, en was zijn recht er eerder, dan kan er voor dat aandeel worden gestemd en telt het
  mee. Is de vennootschap of haar dochter zelf de vruchtgebruiker of pandhouder met stemrecht, dan kan niemand voor het aandeel stemmen en telt het niet mee. Andere lezing: alleen de eerste zin van die leden bepaalt of een aandeel meetelt.
- Art. 2:331 lid 3: is niet bekend hoeveel kapitaal er is of hoeveel de verzoeker daarvan heeft, dan is niet uit te sluiten dat hij een twintigste heeft, en gaat de vergadering voor. Andere lezing: wie het verzoek doet, moet dat aantonen.
- Art. 2:333a lid 2: "een andere groepsmaatschappij" is er één. Andere lezing: meer dan een mag ook. Aandelen "verschaft" wie ze voor eigen
  rekening heeft (zoals in art. 2:24c). Andere lezing: wie op naam aandeelhouder is.
- Art. 2:333a lid 3: als fuserende rechtspersoon mag ook de groepsmaatschappij niet failliet zijn, geen surseance hebben en na ontbinding niets hebben uitgekeerd (art. 2:310 lid 5 en 6). Andere lezing: lid 3 somt de artikelen
  op die voor haar gelden, en art. 2:310 staat daar niet bij.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Welke aandelen tellen (art. 2:24d) -/

/-- De vruchtgebruiker of pandhouder die voor deze aandelen het stemrecht heeft, als die er is. Een pandhouder die alleen mag zeggen hoe de aandeelhouder stemt, heeft het niet. -/
@[artikel "2:118" 7, artikel "2:228" 6]
def Belang.stemtVoorHouder (b : Belang) : Option Nat := b.vruchtgebruiker.or (match b.houding with
  | .verpand pandhouder .stemrecht _ _ => some pandhouder
  | _ => none)

/-- Art. 2:24d met 2:118 lid 7 en 2:228 lid 6: of voor deze aandelen kan worden gestemd. Voor een aandeel "dat toebehoort aan de vennootschap of aan een dochtermaatschappij" kan dat niet; dat volgt uit wie de houder is. Het kan wel als
een ander er als vruchtgebruiker of pandhouder voor stemt en zijn recht "was gevestigd voordat het aandeel aan de vennootschap of een dochtermaatschappij daarvan toebehoorde" (tweede zin). De vennootschap en haar dochter stemmen ook zelf niet als
vruchtgebruiker of pandhouder (derde zin). Andere stemloosheid, zoals omdat zij de certificaten heeft, staat in `Belang.stemrecht`. -/
@[artikel "2:24d" 1, artikel "2:118" 7, artikel "2:228" 6]
def Concern.stemrechtVoorTelling (c : Concern) (b : Belang) : StemrechtVoorTelling :=
  let eigen (n : Nat) := n == b.van || (c.dochters b.van).contains n
  let kanStemmen := match b.stemtVoorHouder with
    | some ander => !eigen ander && (!eigen b.houder || b.beperktRechtEerder)
    | none => !eigen b.houder
  if kanStemmen then b.stemrecht else .wettelijkStemloos

/-- Art. 2:24d: het geplaatste kapitaal van rechtspersoon `n` voor artikel `voor`, zonder de aandelen die niet meetellen. `none`: dat is niet bekend. Dat is zo als haar kapitaal niet in `c` staat (nul is niet opgegeven: een nv of bv zonder
geplaatst kapitaal is er niet), als de houders samen meer hebben dan dat, of als niet is opgegeven hoe groot een belang is dat niet meetelt. -/
@[artikel "2:24d" 1, artikel "2:24d" 2]
def Concern.tellendKapitaal (c : Concern) (voor : String) (n : Nat) : Option Nat :=
  let met : Concern := { c with belangen := c.belangen.map fun b => { b with stemrecht := c.stemrechtVoorTelling b } }; let bs := met.belangen.filter (·.van == n)
  (c.vennootschappen.find? (·.nr == n)).bind fun v =>
    if v.kapitaal == 0 || decide (v.kapitaal < (bs.map (·.kapitaal)).sum) || bs.any (fun b => !b.stemrecht.teltMee voor && b.kapitaal == 0) then none else some (met.geplaatstVoor voor v)

/-- **Koopt een bv een aandeel dat al aan een bank was verpand, dan blijft de bank ervoor stemmen, en telt het aandeel gewoon mee.** Is het pand pas daarna gevestigd, of stemt de bank er niet voor, dan telt het niet mee: 12 van de 100 vallen
weg. Voor vruchtgebruik en voor aandelen van een dochter geldt hetzelfde. Heeft de bv zelf het pandrecht met stemrecht op vijf aandelen van een ander, dan kan niemand daarvoor stemmen.
Heeft één houder alle honderd, dan is dat het hele kapitaal; 101 van de 100 kan niet. -/
theorem art2_228_lid6_eerderPand (l e : Bool) : let c (b : Belang) : Concern := ⟨[⟨1, 100, 0, 0, 100⟩, ⟨3, 100, 0, 0, 100⟩], [{ houder := 1, van := 3, stemmen := 60 }, b]⟩; let telt (b : Belang) := (c b).tellendKapitaal "330 lid 1" 1
    let eigen (houder : Nat) : Belang := { houder, van := 1, kapitaal := 12 }; let pand (houder : Nat) (stemt eerder : Bool) : Belang := { eigen houder with houding := .verpand 7 (if stemt then .stemrecht else .geen) l e, beperktRechtEerder := eerder }
    let gebruik (houder : Nat) (eerder : Bool) : Belang := { eigen houder with vruchtgebruiker := some 7, beperktRechtEerder := eerder }
    telt (eigen 1) = some 88 ∧ telt (pand 1 true true) = some 100 ∧ telt (pand 1 true false) = some 88 ∧ telt (pand 1 false true) = some 88 ∧ telt (pand 3 true true) = some 100 ∧ telt (pand 3 true false) = some 88 ∧
    telt (gebruik 1 true) = some 100 ∧ telt (gebruik 1 false) = some 88 ∧ telt (gebruik 9 false) = some 100 ∧
    telt { houder := 9, van := 1, kapitaal := 5, houding := .verpand 1 .stemrecht l e } = some 95 ∧ telt { houder := 9, van := 1, kapitaal := 5, houding := .verpand 1 .geen l e } = some 100 ∧ telt { houder := 9, van := 1, kapitaal := 5, vruchtgebruiker := some 3 } = some 95 ∧
    telt { houder := 9, van := 1, kapitaal := 100 } = some 100 ∧ telt { houder := 9, van := 1, kapitaal := 101 } = none ∧
    telt { pand 1 true true with stemrecht := .statutairStemloosBv } = some 88 := by cases l <;> cases e <;> decide

/-- **Een bank die de aandeelhouder mag vertellen hoe hij stemt, heeft zelf nog geen stemrecht.** Koopt een bv een aandeel dat zo is verpand, dan kan niemand ervoor stemmen en telt het niet mee. Kreeg de bank bij de vestiging het stemrecht, dan
telt het wel mee. Voor de vraag of de bank een dochter heeft, maakt het geen verschil. Heeft de bv zelf alleen zo'n afspraak over aandelen van een ander, dan stemt die ander, en tellen zij gewoon mee. -/
theorem art2_24d_pandZonderStemrecht (l e : Bool) : let c (b : Belang) : Concern := ⟨[⟨1, 100, 0, 0, 100⟩], [b]⟩; let telt (houder pandhouder : Nat) (z : Pandzeggenschap) := (c { houder, van := 1, kapitaal := 12, houding := .verpand pandhouder z l e, beperktRechtEerder := true }).tellendKapitaal "330 lid 1" 1
    let z (s : Stemrechtafspraak) : Pandzeggenschap := if art2_198_pandhouderStemt s true then .stemrecht else .afspraak
    telt 1 7 (z { bepaald := true, vrijOverdraagbaar := true }) = some 100 ∧ telt 1 7 (z { vrijOverdraagbaar := true, bepaald := false }) = some 88 ∧ telt 1 7 .geen = some 88 ∧ telt 9 1 .stemrecht = some 88 ∧ telt 9 1 .afspraak = some 100 ∧
    (Aandeelhouding.verpand 7 .afspraak l e).stemmenBij 1 = (Aandeelhouding.verpand 7 .stemrecht l e).stemmenBij 1 := by cases l <;> cases e <;> decide

/-- Hoe een besluit van één vennootschap ervoor staat: wat buiten het besluit zelf vastligt. -/
@[artikel "2:317" 1, artikel "2:331" 2, artikel "2:331" 3]
structure Titel7Besluitstand where
  /-- De vennootschap die besluit. -/
  nummer : Nat
  /-- Wie haar aandelen heeft, en haar kapitaal. -/
  concern : Concern
  /-- De inhoud van het voorstel, voor alle partijen hetzelfde. -/
  voorstel : List String
  /-- De dag waarop zij zelf aankondigde, en de dag waarop alle partijen dat hadden gedaan. -/
  eigenAankondiging : Option Dag
  aangekondigd : Option Dag
  deriving DecidableEq, Repr

/-- Art. 2:330 lid 1 met 2:24d lid 1: de stemming, met als geplaatst kapitaal alleen de aandelen die meetellen. Is dat kapitaal niet bekend, dan geldt wat bij de stemming is opgegeven. -/
@[artikel "2:330" 1, artikel "2:24d" 1]
def Titel7Besluitstand.stemming (s : Titel7Besluitstand) (x : Stemming) : Stemming := { x with geplaatst := (s.concern.tellendKapitaal "330 lid 1" s.nummer).getD x.geplaatst }

/-- De dag van de laatste aankondiging van partij `n` (art. 2:314 lid 3 en 5). -/
@[artikel "2:331" 2, artikel "2:331" 3, artikel "2:314" 3]
def titel7EigenAankondiging (rondes : List (List Titel7Ronde)) (n : Nat) : Option Dag := ((rondes.getLast?.bind (titel7RondeVan · n)).bind (·.aankondiging)).map (·.op)

/-! ## Het besluit van de algemene vergadering (art. 2:330) -/

/-- Art. 2:330 lid 1, eerste volzin: "een meerderheid van ten minste twee derden …, indien minder dan de helft van het geplaatste kapitaal ter vergadering is vertegenwoordigd". -/
@[artikel "2:330" 1]
def titel7TweeDerdenBijLageOpkomst (s : Stemming) : Bool := decide (s.geplaatst ≤ 2 * s.vertegenwoordigd) || s.tweeDerden

/-- **Samen met de volstrekte meerderheid die altijd geldt, is dit dezelfde eis als bij een kapitaalvermindering van een nv** (art. 2:99 lid 6 met 2:120 lid 1). -/
theorem art2_330_lid1_alsVermindering (s : Stemming) : (s.volstrekt && titel7TweeDerdenBijLageOpkomst s) = s.zwaarderBijLageOpkomst := by
  simp only [Stemming.volstrekt, titel7TweeDerdenBijLageOpkomst, Stemming.zwaarderBijLageOpkomst, Stemming.tweeDerden]
  rw [Bool.eq_iff_iff]
  split <;> simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] <;> omega

-- Art. 2:330 lid 1, tweede volzin: bij een icbe "mag de vereiste meerderheid niet meer dan drie vierden bedragen", zoals art. 2:317 lid 6.
attribute [artikel "2:330" 1] art2_317_lid6_plafond

/-- Houders van aandelen "van een zelfde soort of aanduiding". -/
@[artikel "2:330" 2, artikel "2:330" 3]
structure Titel7Soortgroep where
  /-- De fusie "afbreuk doet" aan hun rechten. -/
  afbreuk : Bool := true
  /-- De dag van hun "goedkeurend besluit". -/
  goedgekeurdOp : Option Dag := none
  /-- De notulen van die vergadering zijn een notariële akte. -/
  notulenNotarieel : Bool
  deriving DecidableEq, Repr

/-- Voor voorbeelden: een benadeelde groep die op deze dag goedkeurde, met notariële notulen. -/
def fusieSoortgroep (goedgekeurdOp : Option Dag) : Titel7Soortgroep := { goedgekeurdOp, notulenNotarieel := true }

/-- Art. 2:330 lid 2: de groep staat niet in de weg: haar rechten lijden niet, of zij keurde goed: "voorafgaand of gelijktijdig", en pas "na verloop van een maand na de dag waarop alle"
partijen hebben aangekondigd. -/
@[artikel "2:330" 2]
def Titel7Soortgroep.akkoord (g : Titel7Soortgroep) (aangekondigd : Option Dag) (besluitOp : Dag) : Bool :=
  !g.afbreuk || g.goedgekeurdOp.any fun d => decide (d ≤ besluitOp) && titel7BesluitKan aangekondigd d

/-- Art. 2:330 lid 2 en 2:333h lid 1: de verkrijger is "een vennootschap naar het recht van een andere lidstaat van de Europese Unie of de Europese Economische Ruimte". -/
@[artikel "2:330" 2, artikel "2:333h" 1]
def fusieNaarAndereLidstaat : Titel7Vennootschap → Bool
  | .buitenlandseKapitaalvennootschap euOfEer | .buitenlandseCooperatie euOfEer => euOfEer
  | .nederlands _ | .europeseCooperatie => false

/-- Art. 2:330 lid 2, derde volzin: bij een fusie als bedoeld in art. 2:333h vraagt art. 2:226 lid 2 (vergaderen buiten Nederland) geen instemming. Andere instemming die de wet vraagt, blijft nodig
(art. 2:317 lid 3). Art. 2:231 lid 4 is er nooit een: tweede volzin. -/
@[artikel "2:330" 2]
def titel7Instemmingen (zonder226 : Bool) (l : List Wijzigingsonderwerp) : List Wijzigingsonderwerp := l.filter fun
  | .plaatsBuitenNederland _ => !zonder226
  | _ => true

/-- Wat er naast het besluit van de algemene vergadering is. -/
@[artikel "2:330" 2, artikel "2:330" 3]
structure Titel7Vergaderweg where
  /-- Elke groep houders van aandelen van een zelfde soort of aanduiding. Leeg: er is maar één soort. -/
  groepen : List Titel7Soortgroep
  /-- De notulen van de algemene vergadering zijn een notariële akte. -/
  notulenNotarieel : Bool
  deriving DecidableEq, Repr

/-- Voor voorbeelden: één soort aandelen en notariële notulen. -/
def fusieVergaderweg : Titel7Vergaderweg := { groepen := [], notulenNotarieel := true }

/-- Art. 2:330 lid 3: de notulen van elke vergadering die besluit of goedkeurt, "worden opgemaakt bij notariële akte". -/
@[artikel "2:330" 3]
def Titel7Vergaderweg.notulenInOrde (w : Titel7Vergaderweg) : Bool := w.notulenNotarieel && w.groepen.all fun g => !g.afbreuk || g.notulenNotarieel

/-- Art. 2:317 en 2:330 lid 1 en 2: de algemene vergadering van een nv of bv besloot goed: volgens art. 2:317, "in elk geval" met twee derden bij een lage opkomst, en met goedkeuring van elke benadeelde
groep. -/
@[artikel "2:330" 1, artikel "2:330" 2]
def titel7VergaderingBesloot (b : Titel7Besluit) (w : Titel7Vergaderweg) (aangekondigd : Option Dag) (icbe : Bool := false) (zonder226 : Bool := false) : Bool :=
  { b with instemmingen := titel7Instemmingen zonder226 b.instemmingen }.inOrde aangekondigd (art2_317_lid6_plafond icbe) && titel7TweeDerdenBijLageOpkomst b.stemming &&
    w.groepen.all (·.akkoord aangekondigd b.op)

/-- Een bv besluit op 2 oktober 2026: 6 van de 9 stemmen zijn voor, en 50 van de 100 aan kapitaal is er. -/
def fusieBvBesluit : Titel7Besluit := { titel7Ledenbesluit with vorm := .beslotenVennootschap, stemming := { voor := 6, uitgebracht := 9, vertegenwoordigd := 50, geplaatst := 100 } }

/-- **Het besluit uit het voorbeeld zit precies op beide grenzen: twee derde van de stemmen, en de helft van het kapitaal.** Met één stem minder is het goed zolang die helft er is. Is er ook één aandeel minder in de zaal, dan niet meer. -/
theorem art2_330_lid1_voorbeeldOpDeGrens : let b := fusieBvBesluit; let x := b.stemming; let ok (x : Stemming) := titel7VergaderingBesloot { b with stemming := x } fusieVergaderweg (some (Datum.nr ⟨2026, 9, 1⟩))
    ok x = true ∧ ok { x with vertegenwoordigd := x.vertegenwoordigd - 1 } = true ∧ ok { x with voor := x.voor - 1 } = true ∧ ok { x with voor := x.voor - 1, vertegenwoordigd := x.vertegenwoordigd - 1 } = false ∧
    ok { x with voor := x.voor - 1, vertegenwoordigd := 49 } = false := by decide +kernel

/-- **Komt minder dan de helft van het kapitaal opdagen, dan is twee derde van de stemmen nodig.** De statuten kunnen dat niet verlagen. Is precies de helft er, dan is meer dan de helft van
de stemmen genoeg. Eisen de statuten meer, dan geldt dat ook bij een volle zaal. -/
theorem art2_330_lid1_opkomst : let d := some (Datum.nr ⟨2026, 9, 1⟩); let b := fusieBvBesluit; let s (voor er : Nat) : Titel7Besluit := { b with stemming := { voor, uitgebracht := 9, vertegenwoordigd := er, geplaatst := 100 } }
    let ok (b : Titel7Besluit) := titel7VergaderingBesloot b fusieVergaderweg d
    ok (s 5 50) = true ∧ ok (s 5 49) = false ∧ ok (s 6 49) = true ∧ ok (s 4 50) = false ∧ (s 5 49).inOrde d = true ∧
    ok { s 5 49 with eigen := { meerderheid := some ⟨1, 2, false⟩ } } = false ∧ ok { s 6 90 with algemeneEis := some ⟨3, 4, false⟩ } = false ∧ ok { s 5 49 with vorm := .naamlozeVennootschap } = false ∧
    titel7VergaderingBesloot b fusieVergaderweg (some (Datum.nr ⟨2026, 9, 2⟩)) = false := by decide +kernel

/-- **Een beleggingsfonds hoeft nooit meer dan drie vierden van de stemmen te halen**, ook niet als zijn statuten vier vijfden eisen. De twee derden bij een lage opkomst blijven staan. -/
theorem art2_330_lid1_icbe : let d := some (Datum.nr ⟨2026, 9, 1⟩); let b (voor er : Nat) (eis : Titel7Meerderheid) : Titel7Besluit := { fusieBvBesluit with stemming := { voor, uitgebracht := 20, vertegenwoordigd := er, geplaatst := 100 }, algemeneEis := some eis }
    titel7VergaderingBesloot (b 15 80 ⟨4, 5, false⟩) fusieVergaderweg d true = true ∧ titel7VergaderingBesloot (b 15 80 ⟨4, 5, false⟩) fusieVergaderweg d = false ∧ titel7VergaderingBesloot (b 14 80 ⟨4, 5, false⟩) fusieVergaderweg d true = false ∧
    titel7VergaderingBesloot (b 13 40 ⟨1, 2, false⟩) fusieVergaderweg d true = false ∧ titel7VergaderingBesloot (b 14 40 ⟨1, 2, false⟩) fusieVergaderweg d true = true := by decide +kernel

/-- **Gaan de preferente houders erop achteruit, dan moeten zij zelf ja zeggen, voor of op de dag van het fusiebesluit en niet binnen de maand.** Voor een groep die niets verliest, hoeft dat
niet. Na een aankondiging op 31 januari 2028 kan de goedkeuring vanaf 1 maart. -/
theorem art2_330_lid2_groep : let d := some (Datum.nr ⟨2026, 9, 1⟩); let b := { fusieBvBesluit with op := Datum.nr ⟨2026, 10, 9⟩ }; let g (op : Dag) : Titel7Soortgroep := fusieSoortgroep (some op); let ok (gs : List Titel7Soortgroep) := titel7VergaderingBesloot b { fusieVergaderweg with groepen := gs } d
    ok [g (Datum.nr ⟨2026, 10, 9⟩)] = true ∧ ok [g (Datum.nr ⟨2026, 10, 10⟩)] = false ∧ ok [g (Datum.nr ⟨2026, 10, 2⟩)] = true ∧ ok [g (Datum.nr ⟨2026, 10, 1⟩)] = false ∧ ok [fusieSoortgroep none] = false ∧ ok [{ fusieSoortgroep none with afbreuk := false }] = true ∧
    ok [g (Datum.nr ⟨2026, 10, 9⟩), fusieSoortgroep none] = false ∧ (g (Datum.nr ⟨2028, 2, 29⟩)).akkoord (some (Datum.nr ⟨2028, 1, 31⟩)) (Datum.nr ⟨2028, 6, 1⟩) = false ∧
    (g (Datum.nr ⟨2028, 3, 1⟩)).akkoord (some (Datum.nr ⟨2028, 1, 31⟩)) (Datum.nr ⟨2028, 6, 1⟩) = true := by decide +kernel

/-- **Bij een fusie helpt een voorbehoud in de statuten niet.** Bij een gewone statutenwijziging hoeft een benadeelde groep niet te stemmen als de wijziging bij de uitgifte al was voorbehouden
(art. 2:231 lid 4, hier `true`); dat artikel geldt bij een fusie niet, en art. 2:330 lid 2 kent die uitweg niet. Een nv heeft bij een statutenwijziging helemaal geen groepsstemming, bij een fusie wel. -/
theorem art2_330_lid2_zonder231 : let d := some (Datum.nr ⟨2026, 9, 1⟩); let b := fusieBvBesluit; let w : StatutenwijzigingBv := { akte := { besluit := { stemming := b.stemming } } }
    { w with benadeeldeGroepen := [true] }.werkt = true ∧ titel7VergaderingBesloot b { fusieVergaderweg with groepen := [fusieSoortgroep none] } d = false ∧
    Statutenwijziging.aangenomen { stemming := b.stemming } = true ∧ titel7VergaderingBesloot { b with vorm := .naamlozeVennootschap } { fusieVergaderweg with groepen := [fusieSoortgroep none] } d = false := by decide +kernel

/-- **Gaat een bv op in een Belgische vennootschap, dan hoeft niet iedereen het eens te zijn met vergaderen in België.** Bij een Nederlandse verkrijger, en bij een Zwitserse, blijft art. 2:226 lid 2
gewoon staan. Andere instemming die de wet vraagt, blijft ook dan nodig. -/
theorem art2_330_lid2_belgie : let d := some (Datum.nr ⟨2026, 9, 1⟩); let b (o : Wijzigingsonderwerp) : Titel7Besluit := { fusieBvBesluit with instemmingen := [o] }
    let ok (o : Wijzigingsonderwerp) (v : Titel7Vennootschap) := titel7VergaderingBesloot (b o) fusieVergaderweg d false (fusieNaarAndereLidstaat v)
    ok (.plaatsBuitenNederland false) (.buitenlandseKapitaalvennootschap true) = true ∧ ok (.plaatsBuitenNederland false) (.buitenlandseCooperatie true) = true ∧ ok (.plaatsBuitenNederland false) (.nederlands .beslotenVennootschap) = false ∧
    ok (.plaatsBuitenNederland false) (.buitenlandseKapitaalvennootschap false) = false ∧ ok (.plaatsBuitenNederland false) .europeseCooperatie = false ∧ ok (.andereInstemming false) (.buitenlandseKapitaalvennootschap true) = false := by decide +kernel

/-- **De notaris schrijft de notulen**, ook die van de groep die goedkeurt. Een groep die niet hoefde te stemmen, heeft geen notulen nodig. -/
theorem art2_330_lid3_notulen : fusieVergaderweg.notulenInOrde = true ∧ { fusieVergaderweg with notulenNotarieel := false }.notulenInOrde = false ∧
    { fusieVergaderweg with groepen := [{ notulenNotarieel := false }] }.notulenInOrde = false ∧ { fusieVergaderweg with groepen := [{ afbreuk := false, notulenNotarieel := false }] }.notulenInOrde = true := by decide

/-! ## Het besluit van het bestuur (art. 2:331) -/

/-- Een verzoek aan de vennootschap "de algemene vergadering bijeen te roepen om over de fusie te besluiten". -/
@[artikel "2:331" 3]
structure Titel7Bijeenroepingsverzoek where
  /-- De aandeelhouder die het verzoek deed. Hoeveel kapitaal hij vertegenwoordigt, volgt uit zijn aandelen. -/
  door : Nat
  op : Dag
  aanBestuur : Bool
  deriving DecidableEq, Repr

/-- Een bestuursbesluit tot fusie of splitsing. -/
@[artikel "2:331" 1, artikel "2:331" 2, artikel "2:331" 3]
structure Titel7Bestuursbesluit where
  op : Dag
  /-- De statuten bepalen dat het bestuur dit niet kan. -/
  statutenSluitenUit : Bool
  /-- In haar aankondiging staat "het voornemen hiertoe". -/
  voornemenVermeld : Bool
  verzoeken : List Titel7Bijeenroepingsverzoek
  /-- "een zoveel geringer bedrag als in de statuten is bepaald". `none`: de statuten bepalen dat niet. -/
  statutenDrempel : Option Nat
  /-- Wat er is besloten, om met het voorstel te vergelijken. -/
  inhoud : List String
  deriving DecidableEq, Repr

/-- Voor voorbeelden: een bestuursbesluit tot "fusie", met het voornemen in de aankondiging, zonder verzoeken en zonder eigen regels in de statuten. -/
def fusieBestuursbesluit (op : Dag) : Titel7Bestuursbesluit := { op, statutenSluitenUit := false, voornemenVermeld := true, verzoeken := [], statutenDrempel := none, inhoud := ["fusie"] }

/-- Art. 2:331 lid 3: aandeelhouders "die tezamen ten minste een twintigste van het geplaatste kapitaal vertegenwoordigen", of het lagere bedrag uit de statuten, vroegen "binnen een maand na de aankondiging" om een vergadering. Aandelen waarvoor geen stem kan worden uitgebracht, tellen aan geen van beide kanten mee; art. 2:24d lid 2 noemt dit artikel niet, dus ook statutair stemloze niet. Wie geen aandeelhouder is, telt nooit, tenzij
helemaal niet bekend is wie de aandelen heeft. Is niet bekend hoeveel een verzoeker heeft of hoe groot het kapitaal is, dan is niet uit te sluiten dat het een twintigste is, en telt zijn verzoek. -/
@[artikel "2:331" 3, artikel "2:24d" 1]
def Titel7Bestuursbesluit.vergaderingVerzocht (b : Titel7Bestuursbesluit) (s : Titel7Besluitstand) : Bool :=
  let tijdig := b.verzoeken.filter fun v => v.aanBestuur && s.eigenAankondiging.any fun a => binnenTermijn a (.maanden 1) (some v.op)
  let aandelen := s.concern.belangen.filter (·.van == s.nummer)
  let samen := (aandelen.filter fun x => tijdig.any (·.door == x.houder) && (s.concern.stemrechtVoorTelling x).teltMee "331 lid 3").map (·.kapitaal)
  if aandelen.isEmpty then !tijdig.isEmpty
  else !samen.isEmpty && (samen.contains 0 || match s.concern.tellendKapitaal "331 lid 3" s.nummer with
    | none => true
    | some geplaatst => decide (geplaatst ≤ 20 * samen.sum) || b.statutenDrempel.any (· ≤ samen.sum))

/-- Waarom het bestuur misschien zelf kan besluiten. -/
@[artikel "2:331" 1, artikel "2:331" 4]
inductive Titel7Bestuursrol where
  /-- Lid 1: een verkrijgende vennootschap; lid 2 en 3 gelden. -/
  | verkrijgend
  /-- Lid 4: een verdwijnende vennootschap waarvan de verkrijgende vennootschap alle aandelen houdt. -/
  | volleDochter
  | geen
  deriving DecidableEq, Repr

/-- Art. 2:331 lid 1, 2 en 4: de rol van partij `p` in deze fusie. Een nieuw opgerichte verkrijger besluit niet. -/
@[artikel "2:331" 1, artikel "2:331" 4]
def Fusie.bestuursrol (f : Fusie) (p : Fusiepartij) : Titel7Bestuursrol :=
  if !p.vennootschap then .geen else if f.verkrijger == .partij p.nummer then .verkrijgend else if f.eigenDochter p then .volleDochter else .geen

/-- Art. 2:331 lid 1–4: het bestuur kan dit besluit nemen, "Tenzij de statuten anders bepalen". -/
@[artikel "2:331" 1, artikel "2:331" 2, artikel "2:331" 3, artikel "2:331" 4]
def Titel7Bestuursbesluit.kan (b : Titel7Bestuursbesluit) (rol : Titel7Bestuursrol) (s : Titel7Besluitstand) : Bool := !b.statutenSluitenUit && match rol with
  | .verkrijgend => s.eigenAankondiging.isSome && b.voornemenVermeld && !b.vergaderingVerzocht s
  | .volleDochter => true
  | .geen => false

/-- Art. 2:331 met 2:317 lid 1, tweede zin, en lid 2: het bestuur besloot goed: het kon, de maand na de laatste aankondiging was voorbij, en het week niet van het voorstel af. Een leeg voorstel is geen voorstel. -/
@[artikel "2:331" 1, artikel "2:331" 4, artikel "2:317" 2]
def titel7BestuurBesloot (b : Titel7Bestuursbesluit) (rol : Titel7Bestuursrol) (s : Titel7Besluitstand) : Bool := b.kan rol s && titel7BesluitKan s.aangekondigd b.op && !s.voorstel.isEmpty && b.inhoud == s.voorstel

/-- **Het bestuur van de verkrijger kan de fusie zelf afdoen, tenzij vijf procent van het kapitaal op tijd om een vergadering vraagt.** Na een aankondiging op 1 september 2026 kan dat tot en met
1 oktober. Kleine aandeelhouders mogen samen tellen, en de statuten kunnen de drempel verlagen, maar niet verhogen. Stond het plan niet in de aankondiging, dan kan het bestuur niet besluiten. Persoon 2 heeft hier 2 van de
100 aandelen, persoon 3 drie, enzovoort. -/
theorem art2_331_lid1_3_twintigste : let d := Datum.nr ⟨2026, 9, 1⟩; let eind := Datum.nr ⟨2026, 10, 1⟩; let b := fusieBestuursbesluit (eind + 1)
    let s : Titel7Besluitstand := { nummer := 1, voorstel := ["fusie"], concern := ⟨[⟨1, 100, 0, 0, 100⟩], [1, 2, 3, 4, 5].map fun n => { houder := n + 10, van := 1, kapitaal := n }⟩, eigenAankondiging := some d, aangekondigd := some d }
    let met (vs : List Titel7Bijeenroepingsverzoek) := { b with verzoeken := vs }.kan .verkrijgend s
    met [] = true ∧ met [⟨15, eind, true⟩] = false ∧ met [⟨14, eind, true⟩] = true ∧ met [⟨12, d, true⟩, ⟨13, eind, true⟩] = false ∧ met [⟨15, eind + 1, true⟩] = true ∧ met [⟨15, d - 1, true⟩] = true ∧
    met [⟨15, eind, false⟩] = true ∧ met [⟨99, d, true⟩] = true ∧ { b with verzoeken := [⟨12, d, true⟩], statutenDrempel := some 2 }.kan .verkrijgend s = false ∧ { b with verzoeken := [⟨11, d, true⟩], statutenDrempel := some 2 }.kan .verkrijgend s = true ∧
    { b with verzoeken := [⟨15, d, true⟩], statutenDrempel := some 10 }.kan .verkrijgend s = false ∧ { b with statutenDrempel := some 0 }.kan .verkrijgend s = true ∧
    { b with voornemenVermeld := false }.kan .verkrijgend s = false ∧ { b with statutenSluitenUit := true }.kan .verkrijgend s = false ∧ b.kan .verkrijgend { s with eigenAankondiging := none } = false ∧
    { b with verzoeken := [⟨14, d, true⟩] }.kan .verkrijgend { s with concern := ⟨[], []⟩ } = false := by decide +kernel

/-- **Eigen aandelen van de bv maken het voor kleine aandeelhouders niet moeilijker.** Van de 120 aandelen heeft de bv er 12 zelf en haar dochter 8. Vijf aandelen zijn dan een twintigste van de 100 die meetellen. Wie alleen
stemloze aandelen heeft, kan niet om de vergadering vragen, ook al heeft hij er zes, en die zes tellen dan ook niet in het geheel. -/
theorem art2_331_lid3_stemloos : let d := Datum.nr ⟨2026, 9, 1⟩; let v (n : Nat) : Titel7Bestuursbesluit := { fusieBestuursbesluit (d + 40) with verzoeken := [⟨n, d, true⟩] }
    let s (kapitaal : Nat) (stem : StemrechtVoorTelling) (dochter : Nat) : Titel7Besluitstand := { nummer := 1, voorstel := ["fusie"], eigenAankondiging := some d, aangekondigd := some d, concern := ⟨[⟨1, 100, 0, 0, kapitaal⟩, ⟨3, 100, 0, 0, 0⟩],
      [{ houder := 1, van := 1, kapitaal := 12 }, { houder := 3, van := 1, kapitaal := 8 }, { houder := 15, van := 1, kapitaal := 5 }, { houder := 16, van := 1, kapitaal := 6, stemrecht := stem }, { houder := 1, van := 3, stemmen := dochter }]⟩ }
    (v 15).vergaderingVerzocht (s 120 .stemgerechtigd 60) = true ∧ (v 15).vergaderingVerzocht (s 121 .stemgerechtigd 60) = false ∧ (v 15).vergaderingVerzocht (s 120 .stemgerechtigd 50) = false ∧
    (v 15).vergaderingVerzocht (s 126 .statutairStemloosBv 60) = true ∧ (v 16).vergaderingVerzocht (s 120 .statutairStemloosBv 60) = false ∧ (v 16).vergaderingVerzocht (s 120 .stemgerechtigd 60) = true ∧
    (v 3).vergaderingVerzocht (s 120 .stemgerechtigd 60) = false ∧ (v 1).vergaderingVerzocht (s 120 .stemgerechtigd 60) = false := by decide +kernel

/-- **Vraagt de enige aandeelhouder om een vergadering, dan komt die er, ook als niemand opschreef hoeveel aandelen hij heeft.** Hetzelfde geldt als het kapitaal van de bv niet is opgegeven, of niet hoeveel aandelen zij zelf heeft. Een
buitenstaander kan het nooit vragen, ook niet als het kapitaal onbekend is. Is alles bekend, dan beslist de twintigste. -/
theorem art2_331_lid3_onbekend : let d := Datum.nr ⟨2026, 9, 1⟩; let b (houder kapitaal : Nat) : Belang := { houder, van := 1, kapitaal }
    let vraagt (wie : Nat) (kapitaal : Nat) (bs : List Belang) := { fusieBestuursbesluit (d + 40) with verzoeken := [⟨wie, d, true⟩] }.vergaderingVerzocht { nummer := 1, voorstel := ["fusie"], eigenAankondiging := some d, aangekondigd := some d, concern := ⟨[⟨1, 100, 0, 0, kapitaal⟩], bs⟩ }
    vraagt 8 100 [b 8 0] = true ∧ vraagt 99 100 [b 8 0] = false ∧ vraagt 8 0 [b 8 1] = true ∧ vraagt 99 0 [b 8 1] = false ∧ vraagt 8 100 [b 8 1] = false ∧ vraagt 8 100 [b 8 1, b 1 0] = true ∧ vraagt 8 100 [b 8 1, b 1 10] = false ∧
    vraagt 8 100 [b 8 1, b 7 200] = true ∧ vraagt 8 100 [{ b 8 0 with stemrecht := .statutairStemloosBv }, b 7 50] = false ∧ vraagt 8 0 [] = true := by decide +kernel

/-- **Ook die maand kan langer duren door het weekend of korter zijn door februari.** Na 31 januari 2028 is 29 februari de laatste dag voor het verzoek. Is 1 november 2026 een zondag, dan kan het
maandag 2 november nog. Het bestuur kan pas besluiten als die dag voorbij is, en alleen over het voorstel zoals het er ligt. Zolang de vennootschap
niets aankondigde, loopt er geen maand en is een verzoek niet "na de aankondiging" gedaan; het bestuur kan dan ook niet zelf besluiten. -/
theorem art2_331_lid3_maand : let b (v op : Dag) : Titel7Bestuursbesluit := { fusieBestuursbesluit op with verzoeken := [⟨8, v, true⟩] }; let jan := Datum.nr ⟨2028, 1, 31⟩; let okt := Datum.nr ⟨2026, 10, 1⟩
    let s (a : Dag) : Titel7Besluitstand := { nummer := 1, voorstel := ["fusie"], concern := ⟨[⟨1, 100, 0, 0, 100⟩], [{ houder := 8, van := 1, kapitaal := 5 }]⟩, eigenAankondiging := some a, aangekondigd := some a }; let z (op : Dag) := { b okt op with verzoeken := [] }
    (b (Datum.nr ⟨2028, 2, 29⟩) jan).vergaderingVerzocht (s jan) = true ∧ (b (Datum.nr ⟨2028, 3, 1⟩) jan).vergaderingVerzocht (s jan) = false ∧
    (b (Datum.nr ⟨2028, 2, 29⟩) jan).vergaderingVerzocht { s jan with eigenAankondiging := none } = false ∧ (b (Datum.nr ⟨2028, 2, 29⟩) jan).kan .verkrijgend { s jan with eigenAankondiging := none } = false ∧
    (b (Datum.nr ⟨2026, 11, 2⟩) okt).vergaderingVerzocht (s okt) = true ∧ (b (Datum.nr ⟨2026, 11, 3⟩) okt).vergaderingVerzocht (s okt) = false ∧
    titel7BestuurBesloot (z (Datum.nr ⟨2026, 11, 2⟩)) .verkrijgend (s okt) = false ∧ titel7BestuurBesloot (z (Datum.nr ⟨2026, 11, 3⟩)) .verkrijgend (s okt) = true ∧
    titel7BestuurBesloot { z (Datum.nr ⟨2026, 11, 3⟩) with inhoud := ["iets anders"] } .verkrijgend (s okt) = false ∧ titel7BestuurBesloot { z (Datum.nr ⟨2026, 11, 3⟩) with inhoud := ["plan A"] } .verkrijgend { s okt with voorstel := ["plan A"] } = true ∧
    titel7BestuurBesloot (z (Datum.nr ⟨2026, 11, 3⟩)) .verkrijgend { s okt with voorstel := ["plan A"] } = false ∧
    titel7BestuurBesloot (z (Datum.nr ⟨2026, 11, 3⟩)) .verkrijgend { s okt with aangekondigd := some (okt + 5) } = false ∧
    titel7BestuurBesloot { z (Datum.nr ⟨2026, 11, 3⟩) with inhoud := [] } .verkrijgend { s okt with voorstel := [] } = false := by decide +kernel

/-- **Een moeder kan haar volle dochter overnemen zonder dat er een aandeelhouder aan te pas komt.** Het bestuur van de dochter besluit ook, en hoeft dat plan niet aan te kondigen; alleen de statuten
kunnen dat verbieden. Heeft een ander ook aandelen in de dochter, of is de moeder een stichting, dan kan het bestuur van de dochter het niet. Een vereniging als dochter stemt altijd zelf. -/
theorem art2_331_lid4_dochter : let p (n : Nat) (v : Rechtsvorm) (h : List Nat) : Fusiepartij := fusiePartij n v h; let bv := Rechtsvorm.beslotenVennootschap
    let rol (a b : Fusiepartij) (q : Fusiepartij) := ({ partijen := [a, b], verkrijger := .partij 1 } : Fusie).bestuursrol q; let b : Titel7Bestuursbesluit := { fusieBestuursbesluit 1 with voornemenVermeld := false, verzoeken := [⟨8, 0, true⟩] }; let s : Titel7Besluitstand := { nummer := 2, concern := ⟨[], []⟩, voorstel := ["fusie"], eigenAankondiging := some 0, aangekondigd := some 0 }
    rol (p 1 bv [8]) (p 2 bv [1]) (p 1 bv [8]) = .verkrijgend ∧ rol (p 1 bv [8]) (p 2 bv [1]) (p 2 bv [1]) = .volleDochter ∧ rol (p 1 bv [8]) (p 2 bv [1, 9]) (p 2 bv [1, 9]) = .geen ∧
    rol (p 1 .stichting []) (p 2 bv [1]) (p 2 bv [1]) = .geen ∧ rol (p 1 .stichting []) (p 2 bv [1]) (p 1 .stichting []) = .geen ∧ rol (p 1 bv [8]) (p 2 .vereniging [1]) (p 2 .vereniging [1]) = .geen ∧
    ({ partijen := [p 1 bv [8], p 2 bv [9]], verkrijger := .nieuw 3 bv } : Fusie).bestuursrol (p 1 bv [8]) = .geen ∧
    b.kan .volleDochter s = true ∧ b.kan .verkrijgend s = false ∧ { b with statutenSluitenUit := true }.kan .volleDochter s = false ∧ b.kan .geen s = false := by decide +kernel

/-- Hoe een nv of bv besluit. Bij `vergadering` hoort een `Titel7Besluit`. -/
@[artikel "2:330" 1, artikel "2:331" 1]
inductive Titel7Besluitweg where
  | vergadering (w : Titel7Vergaderweg)
  | bestuur (b : Titel7Bestuursbesluit)
  deriving DecidableEq, Repr

/-- Art. 2:317, 2:330 en 2:331: deze nv of bv besloot op dag `op` of eerder goed, over het voorstel dat voor alle partijen hetzelfde is (art. 2:317 lid 1, slotzin). Is er meer kapitaal vertegenwoordigd dan er is, dan klopt de opgave niet. Kan het bestuur niet zelf besluiten, dan blijft alleen
de vergadering over: "De artikelen 317 en 330 zijn dan van toepassing" (art. 2:331 lid 3). `vergadering`: wat het besluit van de vergadering moet halen; over de grens is dat `grensVergaderingBesloot` (art. 2:333gb). -/
@[artikel "2:317" 1, artikel "2:330" 1, artikel "2:330" 2, artikel "2:330" 3, artikel "2:331" 3]
def titel7VennootschapBesloot (vorm : Rechtsvorm) (b : Titel7Besluit) (weg : Titel7Besluitweg) (rol : Titel7Bestuursrol) (s : Titel7Besluitstand) (icbe : Bool) (op : Dag)
    (vergadering : Titel7Besluit → Titel7Vergaderweg → Bool := fun b w => titel7VergaderingBesloot b w s.aangekondigd icbe) : Bool := match weg with
  | .vergadering w => b.vorm == vorm && b.voorstel == s.voorstel && decide (b.op ≤ op) && decide (b.stemming.vertegenwoordigd ≤ (s.stemming b.stemming).geplaatst) &&
      vergadering { b with stemming := s.stemming b.stemming } w && w.notulenInOrde
  | .bestuur d => decide (d.op ≤ op) && titel7BestuurBesloot d rol s

/-- **Of de helft van het kapitaal er is, hangt niet af van aandelen die toch niet kunnen stemmen.** Van de 100 aandelen heeft de bv er 20 zelf. Zijn er 40 in de vergadering, dan is dat de helft, en is een gewone
meerderheid genoeg. Heeft een buitenstaander die 20, dan zijn er twee derden nodig. -/
theorem art2_330_lid1_eigenAandelen : let twee := Datum.nr ⟨2026, 10, 2⟩; let b : Titel7Besluit := { fusieBvBesluit with stemming := { voor := 5, uitgebracht := 9, vertegenwoordigd := 40, geplaatst := 100 } }
    let s (houder : Nat) : Titel7Besluitstand := { nummer := 1, concern := ⟨[⟨1, 100, 0, 0, 100⟩], [{ houder, van := 1, kapitaal := 20 }]⟩, voorstel := ["fusie"], eigenAankondiging := none, aangekondigd := some (Datum.nr ⟨2026, 9, 1⟩) }
    let ok (b : Titel7Besluit) (h : Nat) := titel7VennootschapBesloot .beslotenVennootschap b (.vergadering fusieVergaderweg) .geen (s h) false twee
    ok b 1 = true ∧ ok b 7 = false ∧ ok { b with stemming := { b.stemming with vertegenwoordigd := 39 } } 1 = false ∧ ok { b with voorstel := ["plan B"], inhoud := ["plan B"] } 1 = false := by decide +kernel

/-- **Is niet opgegeven hoe groot het kapitaal is, dan telt dat niet als nul.** Dan geldt wat bij de stemming is opgegeven: 40 van de 100 is minder dan de helft, en vijf van de negen stemmen is geen twee derde. Staat er een kapitaal van 80, dan is
40 wel de helft. Een kapitaal dat kleiner is dan wat de houders samen hebben, telt ook niet. Zijn er meer aandelen in de zaal dan er zijn, dan is er geen goed besluit; zijn ze er allemaal, dan wel. -/
theorem art2_330_lid1_kapitaalOnbekend : let twee := Datum.nr ⟨2026, 10, 2⟩; let b (er geplaatst : Nat) : Titel7Besluit := { fusieBvBesluit with stemming := { voor := 5, uitgebracht := 9, vertegenwoordigd := er, geplaatst } }
    let met (houder kapitaal : Nat) (b : Titel7Besluit) := titel7VennootschapBesloot .beslotenVennootschap b (.vergadering fusieVergaderweg) .geen { nummer := 1, concern := ⟨[⟨1, 100, 0, 0, kapitaal⟩], [{ houder := 8, van := 1, kapitaal := houder }]⟩, voorstel := ["fusie"], eigenAankondiging := none, aangekondigd := some (Datum.nr ⟨2026, 9, 1⟩) } false twee; let ok := met 60
    ok 0 (b 40 100) = false ∧ ok 0 (b 50 100) = true ∧ ok 80 (b 40 100) = true ∧ ok 59 (b 40 100) = false ∧ ok 0 (b 40 1) = false ∧ ok 100 (b 100 100) = true ∧ ok 100 (b 101 100) = false ∧ met 0 0 (b 40 100) = false ∧ met 0 0 (b 50 100) = true ∧ met 0 80 (b 40 100) = true := by decide +kernel

/-! ## Schadeloosstelling (art. 2:330a) -/

/-- Een aandeelhouder die geld vraagt in plaats van nieuwe aandelen. -/
@[artikel "2:330a" 1]
structure Titel7Uittreder where
  houder : Nat
  /-- De vennootschap waarin hij deze aandelen heeft, met hun soort en aanduiding. Heeft hij zulke aandelen niet, dan telt dit niet (`Titel7Uittreder.betreft`). -/
  vennootschap : Nat
  soort : Titel7Aandeelsoort
  aanduiding : String
  /-- "De aandelen waarop het verzoek betrekking heeft": hoeveel. -/
  aantal : Nat
  /-- De vennootschap aan wie hij het verzoek deed. -/
  aan : Nat
  /-- Wat hem is betaald. -/
  betaald : Nat := 0
  stemdeTegen : Bool
  schriftelijk : Bool
  /-- De dag waarop de vennootschap hem meedeelde dat hij dit kan vragen, en hoe. -/
  meegedeeldOp : Option Dag
  middelen : List Oproepmiddel
  notering : Notering
  statutenGeenEmail : Bool
  /-- De dag van zijn verzoek. `none`: hij vroeg (nog) niets. -/
  gevraagdOp : Option Dag
  deriving DecidableEq, Repr

/-- Voor voorbeelden: persoon 9 met 10 aandelen in vennootschap 2, die per brief bericht kreeg en schriftelijk aan haar vroeg. -/
def fusieUittreder (soort : Titel7Aandeelsoort) (meegedeeldOp gevraagdOp : Option Dag) : Titel7Uittreder :=
  { houder := 9, vennootschap := 2, soort, aanduiding := "", aantal := 10, aan := 2, stemdeTegen := false, schriftelijk := true, meegedeeldOp, middelen := [.brief], notering := .geen, statutenGeenEmail := false, gevraagdOp }

/-- Art. 2:330a lid 3: dit zijn aandelen "waarop het verzoek betrekking heeft": van dezelfde houder, in dezelfde vennootschap, van dezelfde soort en aanduiding. -/
@[artikel "2:330a" 1, artikel "2:330a" 3]
def Titel7Uittreder.betreft (u : Titel7Uittreder) (b : Belang) : Bool := u.houder == b.houder && u.vennootschap == b.van && u.soort == b.titel7Soort && u.aanduiding == b.aanduiding

/-- Art. 2:330a lid 1, derde volzin: de mededeling telt: zij ging "op dezelfde wijze als de oproeping tot een algemene vergadering". Die wijze is die van de bv (art. 2:223), want alleen een bv kent
deze aandelen. -/
@[artikel "2:330a" 1, artikel "2:223" 1, artikel "2:223" 2]
def Titel7Uittreder.termijnVanaf (u : Titel7Uittreder) : Option Dag := if art2_223_goedOpgeroepen u.notering u.statutenGeenEmail none u.middelen then u.meegedeeldOp else none

/-- Art. 2:330a lid 1: hij vroeg geldig om schadeloosstelling: hij kan het, deed het schriftelijk en "aan de vennootschap" waarin hij de aandelen heeft, en "binnen één maand nadat" de vennootschap het hem had meegedeeld. -/
@[artikel "2:330a" 1]
def Titel7Uittreder.verzoekGeldig (u : Titel7Uittreder) (toekenner : Rechtsvorm) : Bool :=
  u.soort.kanUittreden toekenner u.stemdeTegen && u.schriftelijk && u.aan == u.vennootschap && u.gevraagdOp.any fun g => u.termijnVanaf.all fun m => (AlgemeneTermijnenwet.einddag m (.maanden 1)).any (g ≤ ·)

/-- Art. 2:330a lid 1, tweede en derde volzin: zijn maand is op dag `op` voorbij. Zonder goede mededeling begint zij niet. -/
@[artikel "2:330a" 1]
def Titel7Uittreder.termijnVoorbij (u : Titel7Uittreder) (op : Dag) : Bool := u.termijnVanaf.any fun m => (AlgemeneTermijnenwet.einddag m (.maanden 1)).any (· < op)

/-- Art. 2:330a lid 3, tweede volzin: zijn aandelen "vervallen op het moment waarop de fusie van kracht wordt". -/
@[artikel "2:330a" 3]
def Titel7Uittreder.vervalt (u : Titel7Uittreder) (toekenner : Rechtsvorm) (vanKracht : Dag) : Bool := u.verzoekGeldig toekenner && u.gevraagdOp.any (· < vanKracht)

/-- **Na een brief van 1 september 2026 kan een stemloze aandeelhouder tot en met 1 oktober geld vragen; na een brief van 31 januari 2028 tot en met 29 februari.** Zonder brief, of met een advertentie in de
krant, loopt er geen termijn. Het moet op schrift, en aan zijn eigen vennootschap: een brief aan de verkrijger of aan een ander telt niet. Bij een fusie tot een bv kan het niet. -/
theorem art2_330a_lid1_maand : let d := Datum.nr ⟨2026, 9, 1⟩; let nv := Rechtsvorm.naamlozeVennootschap; let u (m g : Dag) : Titel7Uittreder := fusieUittreder .stemrechtloos (some m) (some g)
    (u d (Datum.nr ⟨2026, 10, 1⟩)).verzoekGeldig nv = true ∧ (u d (Datum.nr ⟨2026, 10, 2⟩)).verzoekGeldig nv = false ∧ (u (Datum.nr ⟨2028, 1, 31⟩) (Datum.nr ⟨2028, 2, 29⟩)).verzoekGeldig nv = true ∧
    (u (Datum.nr ⟨2028, 1, 31⟩) (Datum.nr ⟨2028, 3, 1⟩)).verzoekGeldig nv = false ∧ (u d d).verzoekGeldig .beslotenVennootschap = false ∧ { u d (d + 90) with meegedeeldOp := none }.verzoekGeldig nv = true ∧
    { u d (d + 90) with middelen := [.landelijkDagblad] }.verzoekGeldig nv = true ∧ { u d (d + 90) with middelen := [.email true true true] }.verzoekGeldig nv = false ∧
    { u d (d + 90) with middelen := [.email true true true], statutenGeenEmail := true }.verzoekGeldig nv = true ∧ { u d (d + 90) with notering := .gereglementeerdeMarkt }.verzoekGeldig nv = true ∧
    { u d d with schriftelijk := false }.verzoekGeldig nv = false ∧ { u d d with aan := 1 }.verzoekGeldig nv = false ∧ { u d d with aan := 7 }.verzoekGeldig nv = false ∧ { u d d with gevraagdOp := none }.verzoekGeldig nv = false ∧
    { u d d with soort := .winstrechtloos }.verzoekGeldig nv = false ∧ { u d d with soort := .winstrechtloos, stemdeTegen := true }.verzoekGeldig nv = true ∧
    (u d (d + 10)).vervalt nv (d + 11) = true ∧ (u d (d + 10)).vervalt nv (d + 10) = false ∧ (u d (d + 40)).vervalt nv (d + 90) = false ∧
    (u d d).termijnVoorbij (Datum.nr ⟨2026, 10, 1⟩) = false ∧ (u d d).termijnVoorbij (Datum.nr ⟨2026, 10, 2⟩) = true ∧ { u d d with meegedeeldOp := none }.termijnVoorbij (d + 900) = false ∧ { u d d with middelen := [.landelijkDagblad] }.termijnVoorbij (d + 900) = false := by decide +kernel

/-- **Bij een fusie tot nv moet wie geen winst krijgt tegenstemmen, bij een omzetting in een nv is niet instemmen genoeg** (art. 2:181 lid 3). -/
theorem art2_330a_naastOmzetting : let d := Datum.nr ⟨2026, 9, 1⟩; let nv := Rechtsvorm.naamlozeVennootschap; let u : Titel7Uittreder := fusieUittreder .winstrechtloos (some d) (some d)
    u.verzoekGeldig nv = false ∧ ({ besluit := d, meegedeeld := some d, gevraagd := some d, zonderStemOfWinst := true } : Omzettingshouder).schadeloosstelling nv = true := by decide +kernel

/-- Het bericht van de deskundigen over de waarde van deze aandelen. -/
@[artikel "2:330a" 2]
def Belang.deskundigenbericht (b : Belang) : Titel7Stuk := .deskundigenbericht b.van b.titel7Soort b.aanduiding

/-- Art. 2:330a lid 2, tweede volzin: op het bericht van de deskundigen (`stuk`) "artikel 314 lid 2 van toepassing is": het ligt op dag `op` op het kantoor van de partij met deze neerlegging. Zonder deskundigen is er geen bericht. -/
@[artikel "2:330a" 2, artikel "2:314" 2]
def Titel7Waardebepaling.berichtLigt (w : Titel7Waardebepaling) (stuk : Titel7Stuk) (n : Titel7Neerlegging) (op : Dag) : Bool := w.onafhankelijk.isEmpty || n.ligtOpKantoor stuk op

/-- **Onafhankelijke deskundigen bepalen wat de aandelen waard zijn, tenzij de statuten zelf een duidelijke rekenregel hebben.** Hun bericht ligt bij de andere stukken op kantoor, en hebben de
statuten eigen waarderingsregels, dan volgen zij die. -/
theorem art2_330a_lid2_bedrag : let d := Datum.nr ⟨2026, 9, 1⟩; let w := fusieDeskundigen 800; let s := Belang.deskundigenbericht (fusieAandelen 9 .stemrechtloos 10); let n : Titel7Neerlegging := { registerOp := d, bijRegister := [], kantoorOp := some d, opKantoor := [s], plaats := .kantoor }
    w.bedrag = some 800 ∧ { w with bedragDeskundigen := none }.bedrag = none ∧ ({ eigenBepalingenGevolgd := none } : Titel7Waardebepaling).bedrag = none ∧ { w with onafhankelijk := [true, false] }.bedrag = none ∧ { w with schriftelijkBericht := false }.bedrag = none ∧ { w with eigenBepalingenGevolgd := some false }.bedrag = none ∧
    { w with eigenBepalingenGevolgd := some true }.bedrag = some 800 ∧ { w with onafhankelijk := [] }.bedrag = none ∧ { w with onafhankelijk := [], maatstaf := some 750 }.bedrag = some 750 ∧ { w with maatstaf := some 750 }.bedrag = some 800 ∧
    w.berichtLigt s n d = true ∧ w.berichtLigt s { n with opKantoor := [] } d = false ∧ w.berichtLigt s { n with kantoorOp := none } d = false ∧ w.berichtLigt s { n with plaats := .elders } d = false ∧ { w with onafhankelijk := [] }.berichtLigt s { n with opKantoor := [] } d = true ∧
    w.berichtLigt (Belang.deskundigenbericht (fusieAandelen 9 .winstrechtloos 10)) n d = false ∧ (let later : Titel7Neerlegging := { n with opKantoor := [], aanvullingen := [⟨d + 9, [], [s]⟩] }; w.berichtLigt s later (d + 8) = false ∧ w.berichtLigt s later (d + 9) = true) := by decide +kernel

/-- **Het bedrag wordt bij een fusie net zo vastgesteld als bij een omzetting** (art. 2:181 lid 4). Noemen de deskundigen een bedrag, dan ligt hun bericht hier op kantoor, en gaat het daar met de oproeping mee. -/
theorem art2_330a_lid2_alsOmzetting (w : Titel7Waardebepaling) (s : Titel7Stuk) (n : Titel7Neerlegging) (op : Dag) (ho : w.onafhankelijk.all id = true) (hs : w.schriftelijkBericht = true) (hb : w.bedragDeskundigen.isSome = true) :
    (w.bedrag.isSome && w.berichtLigt s n op) = art2_181_lid4_bedrag true (!w.onafhankelijk.isEmpty) (n.ligtOpKantoor s op) w.eigenBepalingenGevolgd w.maatstaf.isSome := by
  simp only [Titel7Waardebepaling.bedrag, Titel7Waardebepaling.berichtLigt, art2_181_lid4_bedrag, ho, hs]
  cases w.onafhankelijk.isEmpty <;> cases n.ligtOpKantoor s op <;> cases w.eigenBepalingenGevolgd.getD true <;> simp [hb]

/-- De verzoeken die deze houder op dag `op` voor deze aandelen geldig had gedaan. -/
@[artikel "2:330a" 1, artikel "2:333a" 3]
def Fusie.geldigeVerzoeken (f : Fusie) (t : Fusietoekenning) (us : List Titel7Uittreder) (b : Belang) (op : Dag) : List Titel7Uittreder :=
  us.filter fun u => u.betreft b && (f.toekennersvorm t).any u.verzoekGeldig && u.gevraagdOp.any (· ≤ op)

/-- Art. 2:330a lid 3, tweede volzin: hoeveel van deze aandelen vervallen als de fusie op dag `vanKracht` iningaat: zoveel als waarom hij vroeg. Alleen aandelen waarvoor dat kan (`Fusie.uittreedbaar`). -/
@[artikel "2:330a" 3]
def Fusie.vervallenDoor330a (f : Fusie) (t : Fusietoekenning) (c : Concern) (us : List Titel7Uittreder) (vanKracht : Dag) (b : Belang) : Nat :=
  if f.afdeling3 t c .schadeloosstelling330a && (f.uittreedbaar t c).contains b then ((us.filter fun u => u.betreft b && (f.toekennersvorm t).any (u.vervalt · vanKracht)).map (·.aantal)).sum else 0

/-- Art. 2:330a lid 1 en 2: wat er op dag `op` aan schadeloosstelling verschuldigd is, met wat is betaald: één vordering per houder en soort aandelen in een verdwijnende vennootschap, van het aantal aandelen waarom hij vroeg maal het
vastgestelde bedrag per aandeel. Voor meer aandelen dan hij heeft, krijgt hij niets. `none`: het bedrag staat niet vast, omdat de waarde of zijn aantal aandelen niet bekend is. Is helemaal niet bekend wie de aandeelhouders van een bv zijn, dan blijft elk
geldig verzoek zo open. -/
@[artikel "2:330a" 1, artikel "2:330a" 2]
def Fusie.schadeloosstellingen (f : Fusie) (t : Fusietoekenning) (c : Concern) (a : Titel7Aandelenfeiten) (us : List Titel7Uittreder) (op : Dag) : List (Option Nat × Nat) :=
  ((titel7PerHouder (f.uittreedbaar t c)).filterMap fun b => match f.geldigeVerzoeken t us b op with
    | [] => none
    | vs => some ((titel7AantalVan (f.zelfdeAandelen t c b)).bind fun heeft => (((titel7GroepVan a.groepen b).bind (·.waarde)).bind (·.bedrag)).map (min heeft (vs.map (·.aantal)).sum * ·), (vs.map (·.betaald)).sum)) ++
  (us.filter fun u => f.verdwijnend.any (fun p => p.nummer == u.vennootschap && p.vorm == .beslotenVennootschap && p.houders.isEmpty) && (f.toekennersvorm t).any u.verzoekGeldig && u.gevraagdOp.any (· ≤ op)).map fun u => (none, u.betaald)

/-- **Wie geldig om geld vroeg, heeft een vordering, of iemand die nu opschrijft of niet.** Tien aandelen van 50 zijn 500. Een ongeldig verzoek, een verzoek van na de akte en aandelen in de verkrijger tellen niet. Is er per
aandeel niets vastgesteld, of is niet bekend hoeveel aandelen hij heeft, dan blijft de vordering open. Vraagt hij voor twaalf aandelen terwijl hij er tien heeft, dan krijgt hij er tien betaald. Heeft hij aandelen B, dan telt het bedrag van A niet.
Is van één van twee verdwijnende bv's niet bekend wie haar aandeelhouders zijn, dan blijft een verzoek aan die bv open. -/
theorem art2_330a_lid1_2_vordering : let d := Datum.nr ⟨2026, 9, 1⟩; let f : Fusie := { partijen := [fusiePartij 1 .naamlozeVennootschap [8], fusiePartij 2 .beslotenVennootschap [9]], verkrijger := .partij 1 }; let s := Titel7Aandeelsoort.stemrechtloos
    let u : Titel7Uittreder := { fusieUittreder s (some d) (some (d + 5)) with betaald := 30 }; let g := fusieAandelengroep; let tien := fusieAandelen 9 s 10
    let w (f : Fusie) (bs : List Belang) (gs : List Titel7Aandelengroep) (us : List Titel7Uittreder) (op : Dag) := f.schadeloosstellingen .verkrijger ⟨[], bs⟩ { fusieAandelenKaal with groepen := gs } us op; let v := w f [tien]
    v [g .winstrechtloos 7, g s 50] [u] (d + 5) = [(some 500, 30)] ∧ v [g s 50] [u] (d + 4) = [] ∧ v [g s 50] [{ u with aan := 1 }] (d + 5) = [] ∧
    v [g s 50] [{ u with vennootschap := 1, aan := 1 }] (d + 5) = [] ∧ v [] [u] (d + 5) = [(none, 30)] ∧ v [{ g s 50 with vennootschap := 3 }] [u] (d + 5) = [(none, 30)] ∧
    v [g s 50] [{ u with aantal := 12 }] (d + 5) = [(some 500, 30)] ∧ v [g s 50] [{ u with aantal := 4 }, { u with aantal := 3 }] (d + 5) = [(some 350, 60)] ∧ v [g s 50] [u, u] (d + 5) = [(some 500, 60)] ∧
    w f [{ tien with aantal := none }] [g s 50] [u] (d + 5) = [(none, 30)] ∧ v [g s 50] [{ u with houder := 7 }] (d + 5) = [] ∧ w f [fusieAandelen 9 .gewoon 10] [g s 50] [u] (d + 5) = [] ∧
    w f [fusieAandelen 9 s 10 "A", fusieAandelen 9 s 2 "B"] [fusieAandelengroep s 50 "A", fusieAandelengroep s 80 "B"] [{ u with aanduiding := "B" }] (d + 5) = [(some 160, 30)] ∧ w f [fusieAandelen 9 s 2 "B"] [fusieAandelengroep s 50 "A"] [{ u with aanduiding := "B" }] (d + 5) = [(none, 30)] ∧
    w { f with partijen := [fusiePartij 1 .naamlozeVennootschap [8], fusiePartij 2 .beslotenVennootschap []] } [] [g s 50] [u] (d + 5) = [(none, 30)] ∧
    w { f with partijen := [fusiePartij 1 .naamlozeVennootschap [8], fusiePartij 2 .beslotenVennootschap [], fusiePartij 3 .beslotenVennootschap [7]] } [] [g s 50] [u] (d + 5) = [(none, 30)] ∧
    w { f with verkrijger := .partij 2 } [tien] [g s 50] [u] (d + 5) = [] := by decide +kernel

/-- Art. 2:330a lid 1 en 3: niemand kan op dag `op` nog om schadeloosstelling vragen. Van alle aandelen waarvoor dat kan, vroeg de houder het al, is zijn maand na de mededeling voorbij, of heeft hij er geen recht op omdat hij niet tegenstemde.
Ontbreekt een houder in `us`, dan is hem niets meegedeeld. Van een verdwijnende bv moet bekend zijn wie de houders zijn. Van een nv niet: die heeft geen stemrechtloze of winstrechtloze aandelen, en kent haar houders op de beurs vaak niet. -/
@[artikel "2:330a" 1, artikel "2:330a" 3]
def Fusie.uittredenVoorbij (f : Fusie) (t : Fusietoekenning) (c : Concern) (us : List Titel7Uittreder) (op : Dag) : Bool :=
  ((f.toekennersvorm t).any (· == .beslotenVennootschap) || f.verdwijnend.all fun p => p.vorm != .beslotenVennootschap || !p.houders.isEmpty) && (f.uittreedbaar t c).all fun b =>
    (titel7AantalVan (f.zelfdeAandelen t c b)).any (· ≤ ((f.geldigeVerzoeken t us b op).map (·.aantal)).sum) ||
      us.any fun u => u.betreft b && ((f.toekennersvorm t).any (!u.soort.kanUittreden · u.stemdeTegen) || u.termijnVoorbij op)

/-- **Weet een stemloze aandeelhouder nog niet dat hij geld kan vragen, dan kan de akte nog niet.** Kreeg hij op 1 september 2026 bericht, dan is de weg vrij vanaf 2 oktober, of eerder als hij voor al zijn aandelen heeft gevraagd. Voor wie
aandelen zonder winstrecht heeft en niet tegenstemde, is er niets te wachten, maar dat moet wel vaststaan. Een gewone aandeelhouder en de verkrijger zelf krijgen geen bericht, en bij een verkrijgende bv niemand.
Vroeg hij voor tien van zijn elf aandelen, of is niet bekend hoeveel hij er heeft, dan is het nog niet voorbij. Van elke verdwijnende bv moeten de houders bekend zijn. -/
theorem art2_330a_lid1_mededeling : let d := Datum.nr ⟨2026, 9, 1⟩; let twee := Datum.nr ⟨2026, 10, 2⟩; let s := Titel7Aandeelsoort.stemrechtloos; let w := Titel7Aandeelsoort.winstrechtloos; let nv := Rechtsvorm.naamlozeVennootschap
    let f (v : Rechtsvorm) (h : List Nat) : Fusie := { partijen := [fusiePartij 1 v [8], fusiePartij 2 .beslotenVennootschap h], verkrijger := .partij 1 }; let u := fusieUittreder
    let klaar (b : Belang) (us : List Titel7Uittreder) (op : Dag) := (f nv [b.houder]).uittredenVoorbij .verkrijger ⟨[], [b]⟩ us op
    let tien := fusieAandelen 9 s 10
    klaar tien [] twee = false ∧ klaar tien [u s none none] twee = false ∧ klaar tien [u s (some d) none] twee = true ∧ klaar tien [u s (some d) none] (twee - 1) = false ∧ klaar tien [{ u s (some d) none with middelen := [.landelijkDagblad] }] twee = false ∧
    klaar tien [u s none (some d)] d = true ∧ klaar tien [{ u s (some d) (some d) with aantal := 9 }] (twee - 1) = false ∧ klaar tien [{ u s (some d) none with houder := 7 }] twee = false ∧ klaar tien [{ u s (some d) none with aanduiding := "B" }] twee = false ∧
    klaar (fusieAandelen 9 w 10) [u w none none] d = true ∧ klaar (fusieAandelen 9 w 10) [{ u w none none with stemdeTegen := true }] d = false ∧ klaar (fusieAandelen 9 w 10) [] d = false ∧
    klaar (fusieAandelen 9 .gewoon 10) [] d = true ∧ klaar (fusieAandelen 1 s 10) [] d = true ∧ (f .beslotenVennootschap [9]).uittredenVoorbij .verkrijger ⟨[], [tien]⟩ [] d = true ∧ (f .beslotenVennootschap []).uittredenVoorbij .verkrijger ⟨[], []⟩ [] d = true ∧
    klaar (fusieAandelen 9 s 11) [u s none (some d)] d = false ∧ klaar { tien with aantal := none } [u s none (some d)] d = false ∧
    (let drie (h : List Nat) : Fusie := { f nv [9] with partijen := (f nv [9]).partijen ++ [fusiePartij 3 .beslotenVennootschap h] }; (drie []).uittredenVoorbij .verkrijger ⟨[], []⟩ [] d = false ∧ (drie [7]).uittredenVoorbij .verkrijger ⟨[], []⟩ [] d = true) ∧
    (f nv []).uittredenVoorbij .verkrijger ⟨[], []⟩ [] d = false := by decide +kernel

/-- **Is niet bekend wat voor vennootschap de aandelen toekent, dan is geen verzoek om schadeloosstelling geldig, maar staat ook niet vast dat niemand nog kan vragen.** Art. 2:330a lid 1 geldt alleen als zij "geen besloten vennootschap" is. Hier verkrijgt
rechtspersoon 7, die geen partij is. Van bv 2 zijn de houders niet bekend. Is nv 1 de verkrijger, dan geldt het verzoek wel. -/
theorem art2_330a_lid1_toekennerOnbekendVerzoek : let d := Datum.nr ⟨2026, 9, 1⟩; let f (n : Nat) : Fusie := { partijen := [fusiePartij 1 .naamlozeVennootschap [8], fusiePartij 2 .beslotenVennootschap []], verkrijger := .partij n }; let u := fusieUittreder .stemrechtloos (some d) (some d)
    let na (n : Nat) := (((f n).geldigeVerzoeken .verkrijger [u] (fusieAandelen 9 .stemrechtloos 10) d).length, (f n).schadeloosstellingen .verkrijger ⟨[], []⟩ fusieAandelenKaal [u] d, (f n).uittredenVoorbij .verkrijger ⟨[], []⟩ [u] d)
    na 7 = (0, [], false) ∧ na 1 = (1, [(none, 0)], false) := by decide +kernel

/-- **Van een nv hoeft niemand te weten wie de aandeelhouders zijn, van een bv wel.** Een nv heeft geen stemrechtloze of winstrechtloze aandelen; wie daar toch geld voor vraagt, heeft geen vordering. Zijn de aandeelhouders van een verdwijnende bv niet
bekend, dan kan er nog iemand zijn die het niet weet. -/
theorem art2_330a_lid1_alleenBv : let d := Datum.nr ⟨2026, 9, 1⟩; let nv := Rechtsvorm.naamlozeVennootschap; let bv := Rechtsvorm.beslotenVennootschap
    let f (v : Rechtsvorm) (h : List Nat) : Fusie := { partijen := [fusiePartij 1 nv [], fusiePartij 2 v h], verkrijger := .partij 1 }; let u := fusieUittreder .stemrechtloos (some d) (some d); let tien := fusieAandelen 9 .stemrechtloos 10
    let eist (v : Rechtsvorm) := (f v []).schadeloosstellingen .verkrijger ⟨[], []⟩ fusieAandelenKaal [u] d
    (f nv []).uittredenVoorbij .verkrijger ⟨[], []⟩ [] d = true ∧ (f bv []).uittredenVoorbij .verkrijger ⟨[], []⟩ [] d = false ∧ eist nv = [] ∧ eist bv = [(none, 0)] ∧
    (f nv [9]).uittreedbaar .verkrijger ⟨[], [tien]⟩ = [] ∧ (f bv [9]).uittreedbaar .verkrijger ⟨[], [tien]⟩ = [tien] ∧
    (f nv [9]).bijzondereAandelen .verkrijger ⟨[], [tien]⟩ = false ∧ (f bv [9]).bijzondereAandelen .verkrijger ⟨[], [tien]⟩ = true := by decide +kernel

/-- Art. 2:330a lid 3, eerste volzin: de fuserende vennootschappen hebben allemaal "besloten dat de verkrijgende vennootschap de schadeloosstelling moet voldoen". -/
@[artikel "2:330a" 3]
def titel7VerkrijgerVoldoet (vennootschappen besloten : List Nat) : Bool := !vennootschappen.isEmpty && vennootschappen.all besloten.contains

/-- Art. 2:330a lid 3, eerste volzin: wie de schadeloosstelling betaalt: "de vennootschap" bij wie is verzocht, of na dat besluit de verkrijger. -/
@[artikel "2:330a" 3]
def titel7SchadeloosstellingVan (vennootschappen besloten : List Nat) (eigen verkrijger : Nat) : Nat := if titel7VerkrijgerVoldoet vennootschappen besloten then verkrijger else eigen

/-- Art. 2:330a lid 3, eerste volzin: de notaris mag wat dit betreft de akte passeren: alles is betaald, of de verkrijger moet het voldoen. Per vordering: het bedrag (`none`: niet vastgesteld) en wat is betaald. -/
@[artikel "2:330a" 3]
def titel7NotarisMagPasseren (vorderingen : List (Option Nat × Nat)) (vennootschappen besloten : List Nat) : Bool :=
  vorderingen.all (fun (bedrag, betaald) => bedrag.any (· ≤ betaald)) || titel7VerkrijgerVoldoet vennootschappen besloten

/-- **Eerst geld, dan de notaris**, tenzij alle fuserende vennootschappen afspreken dat de verkrijger betaalt. Eén vennootschap kan dat niet alleen beslissen. -/
theorem art2_330a_lid3_betaald : titel7NotarisMagPasseren [(some 500, 500), (some 80, 80)] [1, 2] [] = true ∧ titel7NotarisMagPasseren [(some 500, 500), (some 80, 79)] [1, 2] [] = false ∧ titel7NotarisMagPasseren [(some 500, 0)] [1, 2] [1] = false ∧
    titel7NotarisMagPasseren [(some 500, 0)] [1, 2] [1, 2] = true ∧ titel7NotarisMagPasseren [] [1, 2] [] = true ∧ titel7NotarisMagPasseren [(none, 900)] [1, 2] [] = false ∧ titel7NotarisMagPasseren [(some 500, 0)] [] [] = false ∧
    titel7SchadeloosstellingVan [1, 2] [1] 2 1 = 2 ∧ titel7SchadeloosstellingVan [1, 2] [1, 2] 2 1 = 1 := by decide

/-! ## Fuseren via een groepsmaatschappij (art. 2:333a lid 2) -/

/-- Van de groepsmaatschappij die de aandelen toekent: haar eigen besluit, en haar plaats in de groep. Wie zij is, staat in `Fusietoekenning.groepsmaatschappij`, en wie de aandelen in de verkrijger heeft in `Fusiepartij.houders`
en het `Concern`. -/
@[artikel "2:333a" 2]
structure Fusiemoeder where
  besluit : Titel7Besluit
  weg : Titel7Besluitweg
  icbe : Bool := false
  /-- De groep waar een rechtspersoon bij hoort (art. 2:24b). -/
  groepVan : Nat → Option Nat

/-- Art. 2:333a lid 2, eerste volzin: "de groepsmaatschappij alleen of samen met een andere groepsmaatschappij" verschaft "het gehele geplaatste kapitaal van de verkrijgende vennootschap". Eigen aandelen van de verkrijger
en aandelen bij haar dochter tellen niet mee (art. 2:24d lid 1), statutair stemloze aandelen wel (lid 2). -/
@[artikel "2:333a" 2, artikel "2:24b", artikel "2:24d" 1, artikel "2:24d" 2]
def Fusie.groepVerschaftAlles (f : Fusie) (t : Fusietoekenning) (c : Concern) (groepVan : Nat → Option Nat) (moeder : Nat) : Bool :=
  let v := f.verkrijger.nummer; let k := f.concern t c
  let wie := (k.belangen.filter fun b => b.van == v && (k.stemrechtVoorTelling b).teltMee "333a lid 2").map fun b => b.houding.kapitaalBij b.houder
  let inGroep (n : Nat) := n != v && art2_24b_groepsmaatschappijen (groepVan n) (groepVan v)
  inGroep moeder && wie.contains moeder && wie.any fun ander => inGroep ander && wie.all fun n => n == moeder || n == ander

/-- Art. 2:333a lid 1 en 2 met 2:310 lid 5 en 6: de fusie kan via deze groepsmaatschappij. Zij is een nv of bv, want men wordt er aandeelhouder van, zij is niet zelf een van de partijen ("naast"), en haar toestand staat niet
in de weg. -/
@[artikel "2:333a" 1, artikel "2:333a" 2, artikel "2:310" 5, artikel "2:310" 6]
def Fusie.viaGroepMag (f : Fusie) (t : Fusietoekenning) (c : Concern) (groepVan : Nat → Option Nat) : Bool := (f.groep t).any fun g =>
  g.vennootschap && !f.partijen.any (·.nummer == g.nummer) && !g.toestand.uitgekeerdNaOntbinding && !g.toestand.insolvent && f.groepVerschaftAlles t c groepVan g.nummer

/-- **Een moeder kan haar eigen aandelen geven als zij, zo nodig met één zuster, alle aandelen in de verkrijger heeft.** Zit er een buitenstaander in, of heeft alleen de zuster aandelen, dan
kan het niet. Zij moet een nv of bv zijn en mag niet failliet zijn. Neemt een vereniging haar eigen bv over, dan kan het ook niet, al is de moeder haar enige lid: art. 2:333 lid 3 zet dit artikel dan opzij. Bij een bv in dezelfde plaats kan het wel. -/
theorem art2_333a_lid2_moeder : let bv := Rechtsvorm.beslotenVennootschap; let groepVan (n : Nat) : Option Nat := if n == 9 then some 2 else if n == 8 then none else some 1
    let f (h : List Nat) : Fusie := { partijen := [fusiePartij 1 bv h, fusiePartij 2 bv [9]], verkrijger := .partij 1 }; let p : Fusiepartij := fusiePartij 5 bv [4]
    let ok (h : List Nat) := (f h).viaGroepMag (.groepsmaatschappij p) ⟨[], []⟩ groepVan; let met (p : Fusiepartij) := (f [5]).viaGroepMag (.groepsmaatschappij p) ⟨[], []⟩ groepVan
    ok [5] = true ∧ ok [5, 6] = true ∧ ok [5, 9] = false ∧ ok [5, 8] = false ∧ ok [6] = false ∧ ok [5, 6, 7] = false ∧ ok [] = false ∧
    (f [5]).viaGroepMag (.groepsmaatschappij p) ⟨[], []⟩ (fun _ => none) = false ∧ met { p with vorm := .naamlozeVennootschap } = true ∧ met { p with vorm := .stichting } = false ∧ met { p with toestand := { insolventie := .faillissement } } = false ∧
    met { p with toestand := { insolventie := .surseance } } = false ∧ met { p with toestand := { ontbonden := true } } = true ∧ met { p with toestand := { ontbonden := true, uitkeringUitVereffening := true } } = false ∧
    (f [2]).viaGroepMag (.groepsmaatschappij { p with nummer := 2 }) ⟨[], []⟩ groepVan = false ∧ (f [5]).viaGroepMag .verkrijger ⟨[], []⟩ groepVan = false ∧
    (let eigen (v : Rechtsvorm) : Fusie := { partijen := [fusiePartij 1 v [5], fusiePartij 2 bv [1]], verkrijger := .partij 1 }; let t := Fusietoekenning.groepsmaatschappij p
      (eigen bv).viaGroepMag t ⟨[], []⟩ groepVan = true ∧ (eigen .vereniging).viaGroepMag t ⟨[], []⟩ groepVan = false ∧ (eigen .vereniging).groepVerschaftAlles t ⟨[], []⟩ groepVan 5 = true) := by decide

/-- **Heeft de verkrijger een paar eigen aandelen, dan staat dat haar moeder niet in de weg.** Dat geldt ook voor aandelen bij een dochter van de verkrijger (60 van de 100 stemmen), maar niet bij een bedrijf dat net geen
dochter is. Statutair stemloze aandelen bij een ander tellen wel, en dan heeft de moeder niet alles. Wat een ander voor de moeder houdt, is van haar; wat zij voor een ander houdt, niet. -/
theorem art2_333a_lid2_stemloos (b : Bool) : let bv := Rechtsvorm.beslotenVennootschap; let f (h : List Nat) : Fusie := { partijen := [fusiePartij 1 bv h, fusiePartij 2 bv [9]], verkrijger := .partij 1 }
    let c (stemmen : Nat) (bs : List Belang) : Concern := ⟨[⟨3, 100, 0, 0, 0⟩], { houder := 1, van := 3, stemmen } :: bs⟩; let groepVan (n : Nat) : Option Nat := if n == 8 then none else some 1
    let ok (h : List Nat) (stemmen : Nat) (bs : List Belang) := (f h).viaGroepMag (fusieMoeder bv) (c stemmen bs) groepVan; let a (stem : StemrechtVoorTelling) : Belang := { houder := 8, van := 1, stemrecht := stem }
    ok [5, 1] 0 [] = true ∧ ok [5, 1, 6] 0 [] = true ∧ ok [5, 3, 6] 60 [] = true ∧ ok [5, 3, 6] 50 [] = false ∧ ok [1] 0 [] = false ∧
    ok [5, 8] 0 [a .wettelijkStemloos] = true ∧ ok [5, 8] 0 [a .statutairStemloosBv] = false ∧ ok [5, 8] 0 [a .stemgerechtigd] = false ∧
    ok [8] 0 [{ houder := 8, van := 1, houding := .voorRekeningVan 5 b }] = true ∧ ok [5] 0 [{ houder := 5, van := 1, houding := .voorRekeningVan 8 b }] = false ∧
    ok [5, 6] 0 [{ houder := 6, van := 1, houding := .voorRekeningVan 1 b }] = false := by cases b <;> decide

/-! ## Wat de fusie met de aandelen doet (art. 2:311 lid 2) -/

/-- **Wie in de verdwenen bv aandeelhouder was, wordt het in de bv die blijft of in haar moeder, als die de aandelen geeft.** Aandelen die de verkrijger al had, aandelen van wie geld vroeg, en
aandelen in een volle dochter verdwijnen gewoon. Vroeg hij maar voor een deel van zijn stemloze aandelen geld, of heeft hij ook gewone aandelen, dan wordt hij met de rest wel aandeelhouder. Zijn beide bv's van één persoon en komen er geen aandelen bij, dan houdt hij wat hij had. -/
theorem art2_311_lid2_metAfdeling3 : let nv (n h : Nat) : Fusiepartij := fusiePartij n .naamlozeVennootschap [h]; let bv (h : List Nat) : Fusiepartij := fusiePartij 2 .beslotenVennootschap h; let d := Datum.nr ⟨2026, 9, 1⟩; let s := Titel7Aandeelsoort.stemrechtloos
    let f (h : List Nat) : Fusie := { partijen := [nv 1 8, bv h], verkrijger := .partij 1 }; let u : Titel7Uittreder := { fusieUittreder s (some d) (some (d + 5)) with aantal := 3 }
    let bij (f : Fusie) (t : Fusietoekenning) (bs : List Belang) (b : Belang) (us : List Titel7Uittreder) := let c : Concern := ⟨[], b :: bs⟩; f.opvolging (f.fusiebelang t c [] (f.vervallenDoor330a t c us (d + 40)) b)
    let na (t : Fusietoekenning) (bs : List Belang) (h : List Nat) (houder : Nat) (hd : Aandeelhouding) (us : List Titel7Uittreder) := bij (f h) t bs { fusieAandelen houder s 3 with houding := hd } us
    let negen : List Belang := [{ houder := 9, van := 1 }]; let zusters : Fusie := { partijen := [nv 1 9, bv [9]], verkrijger := .partij 1 }; let z (t : Fusietoekenning) := bij zusters t [] (fusieAandelen 9 s 3) []; let moeder := fusieMoeder .naamlozeVennootschap
    na .verkrijger [] [9] 9 .eigenRekening [] = .lidOfAandeelhouderVan 1 ∧ na moeder [] [9] 9 .eigenRekening [] = .lidOfAandeelhouderVan 5 ∧
    na .verkrijger [] [1, 9] 1 .eigenRekening [] = .niets ∧ na .verkrijger [] [6, 9] 6 (.voorRekeningVan 1 true) [] = .niets ∧ na .verkrijger [] [1, 9] 9 .eigenRekening [] = .lidOfAandeelhouderVan 1 ∧
    na .verkrijger [] [9] 9 .eigenRekening [u] = .niets ∧ na .verkrijger [] [9] 9 .eigenRekening [{ u with gevraagdOp := some (d + 40) }] = .lidOfAandeelhouderVan 1 ∧ na .verkrijger [] [9] 9 .eigenRekening [{ u with aantal := 2 }] = .lidOfAandeelhouderVan 1 ∧
    bij (f [9]) .verkrijger [fusieAandelen 9 s 3] (fusieAandelen 9 .gewoon 3) [u] = .lidOfAandeelhouderVan 1 ∧
    na (fusieMoeder .beslotenVennootschap) [] [9] 9 .eigenRekening [u] = .lidOfAandeelhouderVan 5 ∧ na .geen negen [9] 9 .eigenRekening [] = .lidOfAandeelhouderVan 1 ∧ z .geen = .niets ∧ z .verkrijger = .lidOfAandeelhouderVan 1 ∧ na .verkrijger negen [9] 9 .eigenRekening [] = .lidOfAandeelhouderVan 1 ∧
    na .verkrijger [] [1] 1 .eigenRekening [] = .niets ∧ (zusters.uitkomst .geen ⟨[], []⟩ false).inEenHand333 = true ∧ ((f [9]).uitkomst .geen ⟨[], negen⟩ false).inEenHand333 = false := by decide +kernel

/-- **Geeft een groepsmaatschappij de aandelen, dan wordt niemand aandeelhouder van de verkrijger zelf** (art. 2:333a lid 1, tweede volzin), welke aandelen hij ook had. -/
theorem art2_333a_lid1_nietVanVerkrijger (f : Fusie) (t : Fusietoekenning) (g : Fusiepartij) (hg : f.groep t = some g) (c : Concern) (w : Bool)
    (b : Fusiebelang) (hb : b.uitkomst = f.uitkomst t c w) (n : Nat) (hn : f.opvolging b = .lidOfAandeelhouderVan n) : n = g.nummer := by
  have hg : b.uitkomst.groepsmaatschappij333a = some g.nummer := by rw [hb]; simp [Fusie.uitkomst, hg]
  simp only [Fusie.opvolging, hg, Option.getD_some] at hn
  split at hn
  · cases hn
  · split at hn
    · cases hn
    · split at hn
      · cases hn
      · injection hn with h; exact h.symm

/-- **Twee vreemde bv's kunnen niet afspreken dat de aandeelhouders van de ene niets krijgen.** Het kan wel als beide van dezelfde persoon zijn, als de verkrijger alles al had, als zij of een stroman voor haar de aandelen heeft, als iedereen
geld vroeg, of als niemand genoeg heeft voor één nieuw aandeel. Krijgt er één wel recht op aandelen, dan kan het niet. -/
theorem art2_311_lid2_geenToekenning : let d := Datum.nr ⟨2026, 9, 1⟩; let f (v : Rechtsvorm) (een twee : List Nat) : Fusie := { partijen := [fusiePartij 1 v een, fusiePartij 2 .beslotenVennootschap twee], verkrijger := .partij 1 }; let s := Titel7Aandeelsoort.stemrechtloos
    let bv := Rechtsvorm.beslotenVennootschap; let nv := Rechtsvorm.naamlozeVennootschap; let u := fusieUittreder s (some d) (some d); let stemloos := fusieAandelen 9 s 10
    let mag (f : Fusie) (bs : List Belang) (us : List Titel7Uittreder) (ruil : Option (Nat × Nat)) := f.toekenningMag .geen ⟨[], bs⟩ { fusieAandelenKaal with groepen := [{ vennootschap := 2, soort := .gewoon, ruil }] } (f.vervallenDoor330a .geen ⟨[], bs⟩ us (d + 40))
    mag (f bv [8] [9]) [] [] none = false ∧ mag (f bv [9] [9]) [] [] none = true ∧ mag (f bv [8] [1]) [] [] none = true ∧ mag (f bv [8] [1, 6]) [{ houder := 6, van := 2, houding := .voorRekeningVan 1 true }] [] none = true ∧
    mag (f bv [8] [1, 6]) [] [] none = false ∧ mag (f bv [8] []) [] [] none = false ∧ mag (f .stichting [] [1]) [] [] none = true ∧
    mag (f nv [8] [9]) [stemloos] [u] none = true ∧ mag (f nv [8] [9]) [stemloos] [{ u with aan := 1 }] none = false ∧ mag (f nv [8] [9]) [stemloos] [{ u with houder := 7 }] none = false ∧
    mag (f nv [8] [9]) [stemloos] [{ u with vennootschap := 1, aan := 1 }] none = false ∧ mag (f nv [8] [9]) [stemloos, { houder := 9, van := 2 }] [u] none = false ∧
    mag (f nv [8] [9, 7]) [stemloos] [u] none = false ∧ mag (f bv [8] [9]) [fusieAandelen 9 .gewoon 2] [] (some (1, 3)) = true ∧ mag (f bv [8] [9]) [fusieAandelen 9 .gewoon 3] [] (some (1, 3)) = false ∧ mag (f bv [8] [9]) [{ houder := 9, van := 2 }] [] (some (1, 3)) = false := by decide +kernel

/-- **Alleen de aandelen waarvoor iemand geld vroeg, vervallen.** Vraagt hij het voor 9 van zijn 10 stemloze aandelen, dan krijgt hij voor het tiende een nieuw aandeel. Zijn er twee oude aandelen nodig voor één nieuw, dan heeft hij aan dat ene te
weinig. Ook zijn gewone aandelen, en stemloze aandelen met een andere aanduiding, houden hun recht op nieuwe. Twee verzoeken samen tellen op. -/
theorem art2_330a_lid3_alleenGevraagde : let d := Datum.nr ⟨2026, 9, 1⟩; let f : Fusie := { partijen := [fusiePartij 1 .naamlozeVennootschap [8], fusiePartij 2 .beslotenVennootschap [9]], verkrijger := .partij 1 }; let s := Titel7Aandeelsoort.stemrechtloos
    let u (n : Nat) (a : String) : Titel7Uittreder := { fusieUittreder s (some d) (some d) with aantal := n, aanduiding := a }; let b (soort : Titel7Aandeelsoort) (n : Nat) (a : String) := fusieAandelen 9 soort n a
    let niemand (bs : List Belang) (us : List Titel7Uittreder) (ruil : Option (Nat × Nat)) := f.niemandKrijgtAandelen .verkrijger ⟨[], bs⟩ [{ vennootschap := 2, soort := s, aanduiding := "A", ruil }] (f.vervallenDoor330a .verkrijger ⟨[], bs⟩ us (d + 40))
    niemand [b s 10 "A"] [u 10 "A"] none = true ∧ niemand [b s 10 "A"] [u 9 "A"] none = false ∧ niemand [b s 10 "A"] [u 9 "A"] (some (1, 1)) = false ∧ niemand [b s 10 "A"] [u 9 "A"] (some (1, 2)) = true ∧ niemand [b s 10 "A"] [u 8 "A"] (some (1, 2)) = false ∧
    niemand [b s 10 "A"] [u 4 "A", u 6 "A"] none = true ∧ niemand [b s 10 "A", b .gewoon 1 "A"] [u 10 "A"] none = false ∧ niemand [b s 10 "A", b s 1 "B"] [u 11 "A"] none = false ∧ niemand [b s 10 "A", b s 1 "B"] [u 10 "A", u 1 "B"] none = true ∧
    niemand [{ b s 10 "A" with aantal := none }] [u 10 "A"] none = false := by decide +kernel

/-- **Wat iemand voor de verkrijger houdt, helpt hem niet aan een aandeel.** Er is één nieuw aandeel voor drie oude. Heeft 9 twee aandelen voor zichzelf en twee voor de verkrijger, dan vervallen die laatste (art. 2:325 lid 4), en heeft hij aan zijn eigen twee te
weinig. Houdt hij ze voor een buitenstaander, dan is hij aandeelhouder met vier, en krijgt hij er een. Met stemloze aandelen hoeft hij alleen voor zijn eigen twee geld te vragen; dan is er niets meer mee te delen, en krijgt hij er ook maar twee betaald. -/
theorem art2_311_lid2_voorVerkrijger (b : Bool) : let d := Datum.nr ⟨2026, 9, 1⟩; let s := Titel7Aandeelsoort.stemrechtloos; let f : Fusie := { partijen := [fusiePartij 1 .naamlozeVennootschap [8], fusiePartij 2 .beslotenVennootschap [9]], verkrijger := .partij 1 }
    let bezit (soort : Titel7Aandeelsoort) (eigen wie : Nat) : Concern := ⟨[], [fusieAandelen 9 soort eigen, { fusieAandelen 9 soort 2 with houding := .voorRekeningVan wie b }]⟩; let u (n : Nat) : Titel7Uittreder := { fusieUittreder s (some d) (some d) with aantal := n }
    let niemand (eigen wie : Nat) := f.niemandKrijgtAandelen .verkrijger (bezit .gewoon eigen wie) [{ vennootschap := 2, soort := .gewoon, ruil := some (1, 3) }] (fun _ => 0)
    let krijgt (n wie : Nat) := f.schadeloosstellingen .verkrijger (bezit s 2 wie) { fusieAandelenKaal with groepen := [fusieAandelengroep s 50] } [u n] d
    niemand 2 1 = true ∧ niemand 3 1 = false ∧ niemand 2 7 = false ∧ f.uittredenVoorbij .verkrijger (bezit s 2 1) [u 2] d = true ∧ f.uittredenVoorbij .verkrijger (bezit s 2 1) [u 1] d = false ∧ f.uittredenVoorbij .verkrijger (bezit s 2 7) [u 2] d = false ∧
    krijgt 4 1 = [(some 100, 0)] ∧ krijgt 4 7 = [(some 200, 0)] := by cases b <;> decide +kernel

/-- **Vraagt 9 op tijd geld voor zijn 10 stemloze aandelen, dan kent de verkrijger er geen 100 maar 90 toe.** Een ongeldig verzoek, een verzoek na de akte of een verzoek voor aandelen die hij voor de verkrijger houdt, verandert niets: daardoor vervalt er geen aandeel. -/
theorem art2_325_lid2_3_naVerzoek : let d := Datum.nr ⟨2026, 9, 1⟩; let s := Titel7Aandeelsoort.stemrechtloos; let f : Fusie := { partijen := [fusiePartij 1 .naamlozeVennootschap [8], fusiePartij 2 .beslotenVennootschap [9, 7]], verkrijger := .partij 1 }
    let a : Titel7Aandelenfeiten := { fusieAandelenKaal with nominaalToegekend := some 100, groepen := [{ vennootschap := 2, soort := s, ruil := some (1, 1), nominaalNieuw := some 1 }] }; let u := fusieUittreder s (some d) (some (d + 5))
    let na (tien : Belang) (u : Titel7Uittreder) := let c : Concern := ⟨[], [tien, fusieAandelen 7 .gewoon 90]⟩; f.toegekend .verkrijger c a (f.vervallenDoor330a .verkrijger c [u] (d + 40)); let tien := fusieAandelen 9 s 10
    na tien u = some 90 ∧ na tien { u with aantal := 3 } = some 97 ∧ na tien { u with aan := 1 } = some 100 ∧ na tien { u with meegedeeldOp := some (d + 35), gevraagdOp := some (d + 40) } = some 100 ∧ na { tien with houding := .voorRekeningVan 1 true } u = some 100 ∧
    (let weg (b : Belang) := f.vervallenDoor330a .verkrijger ⟨[], [b]⟩ [u] (d + 40) b; weg tien = 10 ∧ weg { tien with houding := .voorRekeningVan 1 true } = 0) := by decide +kernel

/-! ## De hele weg naar de akte (art. 2:318 met afdeling 3) -/

/-- De weg naar de akte als er een nv of bv meedoet. -/
@[artikel "2:324", artikel "2:330a" 3]
structure FusieVennootschapstraject where
  /-- Alles van afdeling 2, met per partij de toelichting en het besluit van haar vergadering. Ook de stukken van de accountants en het bericht van de deskundigen staan bij wat elke partij neerlegde. Kent een groepsmaatschappij de aandelen toe, dan staan zij ook in de rondes en bij wie het voorstel opstelde en tekende (als laatste). -/
  basis : Fusietraject
  aandelen : Titel7Aandelenfeiten
  /-- Wat het voorstel daarover vermeldt (art. 2:326). -/
  overAandelen : List Titel7Aandelenvermelding := []
  /-- Waar de aandelen en de certificaten van een vennootschap worden verhandeld. -/
  genoteerd : Nat → Notering × Notering := fun _ => (.geen, .geen)
  accountants : List Titel7Accountant := []
  vermogens : List Titel7EigenVermogen := []
  gedeeldeAccountant : Option Titel7Gedeeldeaccountant := none
  /-- Wie ermee instemde dat art. 2:328 lid 1, eerste volzin, en lid 2 niet gelden (lid 6). -/
  zonderAccountant : List Nat := []
  /-- Hoe elke nv of bv besluit; bij een andere partij of de notulen van haar vergadering notarieel zijn. -/
  weg : Nat → Titel7Besluitweg
  /-- De groepsmaatschappij, als die de aandelen toekent. -/
  moeder : Option Fusiemoeder := none
  /-- Alle houders van stemrechtloze en winstrechtloze aandelen: wanneer hun is meegedeeld dat zij schadeloosstelling kunnen vragen, en of zij dat deden. Welke verzoeken gelden en voor hoeveel, volgt daaruit (`Fusie.schadeloosstellingen`), en een
  houder die hier ontbreekt, houdt de akte tegen (`Fusie.uittredenVoorbij`). -/
  uittreders : List Titel7Uittreder := []
  /-- De vennootschappen die besloten dat de verkrijger die moet voldoen. -/
  verkrijgerVoldoet : List Nat := []

/-- Wie volgens de akte aandelen toekent: dat staat in het traject van afdeling 2. -/
@[artikel "2:333" 2, artikel "2:333a" 1]
def FusieVennootschapstraject.toekenning (t : FusieVennootschapstraject) : Fusietoekenning := t.basis.toekenning

/-- Wat de houders hebben, en wie hogerop de aandelen heeft: ook dat staat in het traject van afdeling 2. -/
@[artikel "2:333" 2]
def FusieVennootschapstraject.concern (t : FusieVennootschapstraject) : Concern := t.basis.concern

/-- Art. 2:333a lid 3: hetzelfde traject van afdeling 2, met de groepsmaatschappij als partij: pas als ook zij neerlegde en aankondigde, lopen de termijnen. -/
@[artikel "2:333a" 3, artikel "2:314" 3]
def FusieVennootschapstraject.metGroep (t : FusieVennootschapstraject) : Fusietraject := { t.basis with fusie := t.basis.fusie.metGroep t.toekenning }

/-- Wat voor het besluit van vennootschap `n` vastligt. -/
@[artikel "2:317" 1, artikel "2:331" 3]
def FusieVennootschapstraject.stand (t : FusieVennootschapstraject) (n : Nat) : Titel7Besluitstand :=
  { nummer := n, concern := t.basis.fusie.concern t.toekenning t.concern, voorstel := t.basis.voorstel.inhoud, eigenAankondiging := titel7EigenAankondiging t.basis.rondes n, aangekondigd := t.metGroep.aangekondigd }

/-- Art. 2:317, 2:330, 2:331 en 2:333 lid 3: deze partij besloot goed. Is zij geen nv of bv, dan geldt alleen afdeling 2, met notariële notulen van haar vergadering (art. 2:330 lid 3). Geldt van afdeling 3 alleen art. 2:329,
dan hoeft ook dat niet. -/
@[artikel "2:330" 1, artikel "2:330" 3, artikel "2:331" 1, artikel "2:331" 4, artikel "2:333" 3]
def FusieVennootschapstraject.besloten (t : FusieVennootschapstraject) (p : Fusiepartij) (op : Dag) : Bool :=
  let f := t.basis.fusie
  if f.afdeling3 t.toekenning t.concern .besluit330 then
    if p.vennootschap then titel7VennootschapBesloot p.vorm (t.basis.besluit p.nummer) (t.weg p.nummer) (f.bestuursrol p) (t.stand p.nummer) (t.basis.icbe p.nummer) op
    else t.metGroep.besloten p op && match t.weg p.nummer with
      | .vergadering w => w.notulenNotarieel
      | .bestuur _ => false
  else t.metGroep.besloten p op

/-- Art. 2:333a lid 2: kent een groepsmaatschappij de aandelen toe, dan kan dat en besloot zij er op dag `op` of eerder goed toe: art. 2:317 lid 1–4, 2:330 en 2:331 zijn "van overeenkomstige toepassing". Art. 2:317
lid 6 (een icbe) staat daar niet bij, maar art. 2:330 lid 1 zegt hetzelfde. -/
@[artikel "2:333a" 2, artikel "2:317" 1]
def FusieVennootschapstraject.groepInOrde (t : FusieVennootschapstraject) (op : Dag) : Bool := match t.toekenning.groep with
  | none => true
  | some g => t.moeder.any fun m => t.basis.fusie.viaGroepMag t.toekenning t.concern m.groepVan && titel7VennootschapBesloot g.vorm m.besluit m.weg .verkrijgend (t.stand g.nummer) m.icbe op

/-- Art. 2:313: het bestuur van partij `n` moet een toelichting geven. -/
@[artikel "2:313" 1]
def FusieVennootschapstraject.toelichtingNodig (t : FusieVennootschapstraject) (n : Nat) : Bool :=
  (t.basis.fusie.fuserend t.toekenning).any fun p => p.nummer == n && t.basis.fusie.toelichtingNodig t.toekenning t.concern p t.basis.zonderToelichting

/-- Art. 2:313 en 2:327: elk bestuur dat een toelichting moet geven, deed dat volledig. Of zij bij de stukken ligt, zegt `Fusietraject.stukkenLiggen`. -/
@[artikel "2:313" 1, artikel "2:327"]
def FusieVennootschapstraject.toelichtingenInOrde (t : FusieVennootschapstraject) : Bool := (t.basis.fusie.fuserend t.toekenning).all fun p =>
  t.basis.fusie.toelichtingMetRuil t.toekenning t.concern p (t.basis.toelichting p.nummer) t.basis.zonderToelichting

/-- Art. 2:312 lid 2 onder i met 2:330 lid 2 en 2:333a lid 2: iemand moet het besluit van een van de partijen of van de groepsmaatschappij goedkeuren: wie de statuten of de wet daarvoor aanwijzen (`Fusietraject.goedkeuringNodig`), of een groep
aandeelhouders aan wier rechten de fusie afbreuk doet. Besluit het bestuur zelf (art. 2:331), dan is er geen besluit van de vergadering om goed te keuren; dat is een gekozen lezing (kop van dit bestand). -/
@[artikel "2:312" 2, artikel "2:330" 2, artikel "2:333a" 2]
def FusieVennootschapstraject.goedkeuringNodig (t : FusieVennootschapstraject) : Bool :=
  let f := t.basis.fusie
  f.partijen.any (fun p => if f.afdeling3 t.toekenning t.concern .besluit330 && p.vennootschap then match t.weg p.nummer with
      | .vergadering w => t.basis.goedkeuringNodig p || w.groepen.any (·.afbreuk)
      | .bestuur _ => false
    else t.basis.goedkeuringNodig p) ||
  ((f.groep t.toekenning).isSome && t.moeder.any fun m => match m.weg with
    | .vergadering w => !m.besluit.vereisteGoedkeuringen.isEmpty || w.groepen.any (·.afbreuk)
    | .bestuur _ => false)

/-- Art. 2:312, 2:326 en 2:330a lid 2: het voorstel heeft een inhoud en is in orde, en het bericht van de deskundigen over de schadeloosstelling die erin staat, ligt op dag `op` op het kantoor van elke
fuserende rechtspersoon, behalve een stichting (art. 2:314 lid 6). In welke ronde het is neergelegd, maakt niet uit: art. 2:330a lid 2 noemt art. 2:314 lid 5 niet. -/
@[artikel "2:312" 1, artikel "2:326", artikel "2:330a" 2, artikel "2:314" 2]
def FusieVennootschapstraject.voorstelInOrde (t : FusieVennootschapstraject) (op : Dag) : Bool :=
  let f := t.basis.fusie; let v := t.basis.voorstel
  !v.inhoud.isEmpty && f.voorstelMetAandelen t.toekenning t.concern { t.basis.voorstelfeiten with goedkeuringNodig := t.goedkeuringNodig } t.aandelen v.opgesteldDoor v.vermeldingen t.overAandelen v.ondertekening &&
    (!f.afdeling3 t.toekenning t.concern .voorstel326 || (f.uittreedbaar t.toekenning t.concern).all fun b => ((titel7GroepVan t.aandelen.groepen b).bind (·.waarde)).any fun w =>
      (f.fuserend t.toekenning).all fun p => p.vorm == .stichting || t.basis.rondes.any fun ps => (titel7RondeVan ps p.nummer).any fun r => w.berichtLigt b.deskundigenbericht r.neerlegging op)

/-- Art. 2:328 lid 5: de stukken van de accountants liggen op dag `op` bij elke fuserende rechtspersoon. Per stuk: elk stuk in een van de rondes, en na een wijziging van het voorstel de verklaringen in de laatste ronde opnieuw.
Een verslag hoeft niet opnieuw, want daarvoor geldt art. 2:314 lid 5 niet. -/
@[artikel "2:328" 5, artikel "2:314" 5]
def FusieVennootschapstraject.accountantsstukkenLiggen (t : FusieVennootschapstraject) (op : Dag) : Bool :=
  let f := t.basis.fusie; let rondes := t.basis.rondes
  let nodig := titel7Accountantsstukken ((f.vennootschappen t.toekenning).map fun n => (n, t.toelichtingNodig n)) (f.zonderRuilonderzoek t.toekenning t.zonderAccountant) (f.dekkingsverklaringNodig t.toekenning)
  (f.fuserend t.toekenning).all fun p =>
    let ligt (s : Titel7Accountantsstuk) (ps : List Titel7Ronde) := (titel7RondeVan ps p.nummer).any (s.ligt · p.vorm op f.blad)
    (nodig false).all (rondes.any <| ligt ·) && (nodig true).all (rondes.getLast?.any <| ligt ·)

/-- Art. 2:328: de accountants deden wat nodig is, mochten worden aangewezen, en hun stukken liggen er. Niet in de gevallen van art. 2:333. -/
@[artikel "2:328" 1, artikel "2:328" 2, artikel "2:328" 3, artikel "2:328" 5, artikel "2:333" 1]
def FusieVennootschapstraject.accountantsInOrde (t : FusieVennootschapstraject) (op : Dag) : Bool :=
  let f := t.basis.fusie
  !f.afdeling3 t.toekenning t.concern .accountant328 || (f.accountantInOrde t.toekenning t.concern t.aandelen t.accountants t.vermogens ((t.basis.rondes.getLastD []).map (·.cijfers)) t.zonderAccountant t.toelichtingNodig &&
    titel7ZelfdeAccountantMag f.partijvormen t.accountants t.gedeeldeAccountant && t.accountantsstukkenLiggen op)

/-- Art. 2:325 lid 1–3 en 2:311 lid 2: koersafspraken, bijbetaling en intrekking mogen, en wie aandelen moet krijgen, krijgt ze. Aandelen waarvoor schadeloosstelling is gevraagd, vervallen en tellen dan niet
meer. -/
@[artikel "2:325" 1, artikel "2:325" 2, artikel "2:325" 3, artikel "2:311" 2]
def FusieVennootschapstraject.ruilInOrde (t : FusieVennootschapstraject) (op : Dag) : Bool :=
  let f := t.basis.fusie; let vervallen := f.vervallenDoor330a t.toekenning t.concern t.uittreders (titel7VanKracht op)
  !f.afdeling3 t.toekenning t.concern .ruilverhouding325 || (f.ruilMag t.toekenning t.concern t.aandelen vervallen t.genoteerd (titel7VanKracht op) && f.toekenningMag t.toekenning t.concern t.aandelen vervallen)

/-- Art. 2:330a lid 1 en 3: niemand kan nog om schadeloosstelling vragen, en elke schadeloosstelling waarom geldig is gevraagd, is betaald, of de verkrijger moet haar voldoen. -/
@[artikel "2:330a" 1, artikel "2:330a" 3]
def FusieVennootschapstraject.schadeloosgesteld (t : FusieVennootschapstraject) (op : Dag) : Bool :=
  let f := t.basis.fusie
  !f.afdeling3 t.toekenning t.concern .schadeloosstelling330a ||
    (f.uittredenVoorbij t.toekenning t.concern t.uittreders op && titel7NotarisMagPasseren (f.schadeloosstellingen t.toekenning t.concern t.aandelen t.uittreders op) (f.vennootschappen t.toekenning) t.verkrijgerVoldoet)

/-- Art. 2:318 lid 1 en 2 met afdeling 3: de akte mag op deze dag worden verleden. Van afdeling 2: de fusie is toegestaan (art. 2:310), het voorstel, de toelichtingen en de stukken zijn in orde (art. 2:312, 2:313 en 2:314 lid 1–3 en 5, ook bij een groepsmaatschappij), elke partij besloot
goed (art. 2:317), en verzet en termijn staan niet in de weg (art. 2:316 en 2:318 lid 1). Van afdeling 3: alles wat art. 2:333 niet uitschakelt. Niet erin zitten het advies van de werknemers (art. 2:314 lid 4, `Fusie.adviesinzage`) en het inlichten over
nieuws (art. 2:315, `Fusie.inTeLichten`): die moeten apart worden gecontroleerd. -/
@[artikel "2:318" 1, artikel "2:318" 2, artikel "2:330a" 3, artikel "2:333a" 2]
def FusieVennootschapstraject.akteMag (t : FusieVennootschapstraject) (op : Dag) : Bool :=
  t.basis.fusie.toegestaan && t.groepInOrde op && t.voorstelInOrde op && t.metGroep.stukkenLiggen t.toelichtingNodig op && t.toelichtingenInOrde && t.accountantsInOrde op && t.ruilInOrde op && t.basis.fusie.partijen.all (t.besloten · op) && t.schadeloosgesteld op &&
    titel7AkteMag t.metGroep.aangekondigd t.basis.verzetten op

/-- Een volledige toelichting, met één methode. -/
def fusieToelichting : Fusietoelichting :=
  { schriftelijk := true, onderdelen := [.redenen, .gevolgenWerkzaamheden, .juridisch, .economisch, .sociaal], methoden := ["beurswaarde"], bijzondereMoeilijkheden := some false, overRuil := titel7Ruilmededelingen ["beurswaarde"] false }

/-- **De toelichting uit het voorbeeld is volledig zolang er geen bijzondere moeilijkheden waren.** Waren die er wel, dan moest zij die noemen (art. 2:327 onder e), en dat doet zij niet. -/
theorem art2_327_voorbeeldtoelichting : let x := fusieToelichting; let f := fusieVoorbeeld
    f.partijen.all (fun p => f.toelichtingMetRuil .verkrijger ⟨[], []⟩ p x [] && !f.toelichtingMetRuil .verkrijger ⟨[], []⟩ p { x with bijzondereMoeilijkheden := some true } []) = true := by decide

/-- Een ronde van één partij waarin ook de stukken van de accountants van deze partijen liggen. -/
def fusieAccountantsronde (accountantsVan : List Nat) (r : Titel7Ronde) : Titel7Ronde :=
  r.metStukken (accountantsVan.map fun n => .accountant (.verklaring n)) (accountantsVan.flatMap fun n => [.accountant (.verklaring n), .accountant (.verslag n)])

/-- Bv 1 neemt bv 2 over, met alles wat afdeling 3 vraagt. De accountants zijn 71 en 72. -/
def fusieVennootschapsvoorbeeld : FusieVennootschapstraject :=
  { basis := { fusieVoorbeeldtraject with toelichting := fun _ => fusieToelichting, rondes := fusieVoorbeeldtraject.rondes.map (·.map (fusieAccountantsronde [1, 2])) }
    aandelen := { fusieAandelenKaal with nominaalToegekend := some 10000 }
    overAandelen := [.ruilverhouding, .winstVanaf 1, .winstMate 1]
    weg := fun _ => .vergadering fusieVergaderweg
    accountants := [fusieAccountant 1 71, fusieAccountant 2 72] }

/-- Bv 1 neemt bv 2 over en haar moeder, bv 5, geeft de aandelen. -/
def fusieGroepstraject : FusieVennootschapstraject :=
  let ronde (n : Nat) := fusieAccountantsronde [1, 2, 5] ((titel7Voorbeeldronde n (Datum.nr ⟨2026, 9, 1⟩)).metStukken [] [.toelichting 5])
  let handtekening : Titel7Ondertekening := ⟨[4], [(4, .gezet)], none⟩
  { fusieVennootschapsvoorbeeld with
    basis := { fusieVoorbeeldtraject with
      fusie := fusieGroepsvoorbeeld
      toekenning := fusieMoeder .beslotenVennootschap
      toelichting := fun _ => fusieToelichting
      voorstel := { voordeelToegekend := false, raadNaFusie := false, inhoud := ["fusie"], opgesteldDoor := [1, 2, 5], vermeldingen := .rechtsvormNaamEnZetel 5 :: fusieVoorbeeld.vermeldingen fusieVoorstelKaal, ondertekening := [handtekening, handtekening, handtekening] }
      rondes := [[ronde 1, ronde 2, ronde 5]] }
    overAandelen := [.ruilverhouding, .winstVanaf 5, .winstMate 5, .statutenNu 5, .statutenNaFusie 5, .bestuurNaFusie 5, .goodwill 5, .uitkeerbareReserves 5]
    accountants := [fusieAccountant 1 71, fusieAccountant 2 72, fusieAccountant 5 75]
    moeder := some { besluit := fusieBvBesluit, weg := .vergadering fusieVergaderweg, groepVan := fun _ => some 1 } }

/-- **In de voorbeelden heeft elke partij een eigen accountant.** Ook als de twee partijen nv's waren, was er dus geen goedkeuring van de ondernemingskamer nodig (art. 2:328 lid 3). Met één accountant voor allebei wel. -/
theorem art2_328_lid3_voorbeelden : let mag := (titel7ZelfdeAccountantMag [(1, .naamlozeVennootschap), (2, .naamlozeVennootschap)] · none)
    mag fusieVennootschapsvoorbeeld.accountants = true ∧ mag fusieGroepstraject.accountants = true ∧ mag (fusieGroepstraject.accountants.map ({ · with persoon := 71 })) = false := by decide

/-- Hetzelfde traject, maar elke partij heeft vastgestelde jaarcijfers tot en met 30 juni 2026. -/
def Fusietraject.metJaarcijfers (t : Fusietraject) : Fusietraject := { t with rondes := t.rondes.map fun (ps : List Titel7Ronde) => ps.map fun (r : Titel7Ronde) =>
  { r with cijfers := { r.cijfers with stand := { r.cijfers.stand with eindeLaatsteVastgesteld := some (Datum.nr ⟨2026, 6, 30⟩) } } } }

/-- **Een bv neemt haar volle dochter over met twee bestuursbesluiten, en een maand en een dag na de aankondiging kan de notaris de akte maken.** Vraagt vijf procent op tijd om een vergadering, dan moet die
er komen, met een besluit dat aan art. 2:317 en 2:330 voldoet. Is de dochter niet helemaal van de verkrijger, dan moet de vergadering van de dochter zelf besluiten. -/
theorem art2_331_heleWeg : let twee := Datum.nr ⟨2026, 10, 2⟩; let p (n h : Nat) : Fusiepartij := fusiePartij n .beslotenVennootschap [h]; let b := fusieBestuursbesluit twee
    let v := fusieVennootschapsvoorbeeld; let t (h : Nat) (a d : Titel7Besluitweg) : FusieVennootschapstraject := { v with basis := { v.basis with fusie := { partijen := [p 1 8, p 2 h], verkrijger := .partij 1 }, concern := ⟨[⟨1, 100, 0, 0, 100⟩], [{ houder := 8, van := 1, kapitaal := 5 }]⟩, voorstel := { v.basis.voorstel with vermeldingen := .goedkeurders :: v.basis.voorstel.vermeldingen } }, weg := fun n => if n == 1 then a else d }
    let gestuit (d : Dag) : Titel7Besluitweg := .bestuur { b with verzoeken := [⟨8, d, true⟩] }
    (t 1 (.bestuur b) (.bestuur b)).akteMag twee = true ∧ (t 1 (.bestuur b) (.bestuur b)).akteMag (twee - 1) = false ∧ (t 1 (gestuit (twee - 1)) (.bestuur b)).akteMag twee = false ∧ (t 1 (gestuit twee) (.bestuur b)).akteMag twee = true ∧
    (t 1 (.vergadering fusieVergaderweg) (.bestuur b)).akteMag twee = true ∧ { t 1 (gestuit (twee - 1)) (.bestuur b) with basis.concern := ⟨[⟨1, 100, 0, 0, 100⟩], []⟩ }.akteMag twee = false ∧
    (t 9 (.bestuur b) (.bestuur b)).akteMag twee = false ∧ (t 9 (.bestuur b) (.vergadering fusieVergaderweg)).akteMag twee = true ∧ (t 1 (.bestuur { b with op := twee + 1 }) (.bestuur b)).akteMag twee = false ∧
    (t 9 (.vergadering { fusieVergaderweg with notulenNotarieel := false }) (.vergadering fusieVergaderweg)).akteMag twee = false ∧ (t 9 (.vergadering { fusieVergaderweg with groepen := [fusieSoortgroep none] }) (.vergadering fusieVergaderweg)).akteMag twee = false := by decide +kernel

/-- **Vergeet een van de partijen iets uit afdeling 3, dan kan de akte niet.** Dat geldt voor de ruilverhouding in het voorstel, de toelichting en de mededelingen daarin, de accountant, zijn stukken, de bijbetaling, de prijs op de
beurs en de intrekking van aandelen. Legt een partij op kantoor niets neer, dan ook niet. Ook een gebrek in het voorstel van afdeling 2 telt. Neemt een bv haar volle dochter over, dan zijn accountant en ruilverhouding niet nodig, maar een toelichting van de moeder wel. -/
theorem art2_318_lid2_afdeling3 : let twee := Datum.nr ⟨2026, 10, 2⟩; let t := fusieVennootschapsvoorbeeld; let b := t.basis; let kaal (b : Fusietraject) : Fusietraject := { b with rondes := fusieVoorbeeldtraject.rondes }
    let p (n h : Nat) : Fusiepartij := fusiePartij n .beslotenVennootschap [h]; let dochter : FusieVennootschapstraject := { t with basis := { b with fusie := { partijen := [p 1 8, p 2 1], verkrijger := .partij 1 } } }
    let k := fusieAandelenKaal; let a (a : Titel7Aandelenfeiten) (over : List Titel7Aandelenvermelding) : FusieVennootschapstraject := { t with aandelen := { a with nominaalToegekend := some 10000 }, overAandelen := over ++ t.overAandelen }
    let koers (n : Nat) : Titel7Aandelenfeiten := { k with koersen := [{ vennootschap := n, van := .aandelen, markt := .gereglementeerdeMarkt, tijdstippen := [twee], inVoorstelBepaald := true }] }; let beurs (t : FusieVennootschapstraject) := { t with genoteerd := fun _ => (.gereglementeerdeMarkt, .geen) }
    t.akteMag twee = true ∧ { t with aandelen := k }.akteMag twee = false ∧ { t with aandelen := { k with nominaalToegekend := some 0 } }.akteMag twee = false ∧ { t with basis := { b with rondes := b.rondes.map fun (ps : List Titel7Ronde) => ps.map fun (r : Titel7Ronde) => if r.cijfers.partij == 2 then { r with neerlegging := { r.neerlegging with opKantoor := [] } } else r } }.akteMag twee = false ∧
    { t with overAandelen := t.overAandelen.drop 1 }.akteMag twee = false ∧ { t with basis := { b with voorstel := { b.voorstel with vermeldingen := b.voorstel.vermeldingen.drop 1 } } }.akteMag twee = false ∧
    { t with basis := { t.basis with toelichting := fun n => if n == 2 then {} else fusieToelichting } }.akteMag twee = false ∧ { t with basis := { t.basis with toelichting := fun _ => { fusieToelichting with overRuil := [] } } }.akteMag twee = false ∧
    { t with basis := { t.basis with toelichting := fun _ => {}, zonderToelichting := [8, 9] } }.akteMag twee = true ∧ { t with basis := { t.basis with toelichting := fun _ => {}, zonderToelichting := [8] } }.akteMag twee = false ∧
    { t with accountants := t.accountants.take 1 }.akteMag twee = false ∧ { t with basis := kaal b }.akteMag twee = false ∧ { t with basis := kaal b, accountants := [], zonderAccountant := [8, 9] }.akteMag twee = true ∧
    { t with basis := kaal b, accountants := [], zonderAccountant := [9] }.akteMag twee = false ∧
    (a { k with geld := 1000 } [.betalingen 1000]).akteMag twee = true ∧ (a { k with geld := 1001 } [.betalingen 1001]).akteMag twee = false ∧ (a { k with geld := 1000 } [.betalingen 1000, .betalingen 900]).akteMag twee = false ∧ (a { k with intrekking := some { bijAkte := true, inKapitaalVan := 1, ingetrokken := [(1, 1, 1)] } } [.intrekking 1]).akteMag twee = false ∧
    (beurs (a (koers 2) [])).akteMag twee = true ∧ (beurs (a (koers 7) [])).akteMag twee = false ∧ (a (koers 2) []).akteMag twee = false ∧
    { dochter with basis := kaal dochter.basis, overAandelen := [], accountants := [] }.akteMag twee = true ∧ { dochter with basis := { dochter.basis with toelichting := fun n => if n == 1 then {} else fusieToelichting } }.akteMag twee = false ∧
    { dochter with basis := { dochter.basis with toelichting := fun n => if n == 2 then {} else fusieToelichting } }.akteMag twee = true := by decide +kernel

/-- **Neemt een bv haar volle dochter over, dan moet alleen haar eigen bestuur de fusie uitleggen.** Bij twee vreemde bv's moeten beide besturen dat, en wie geen partij is nooit. Een moeder die de aandelen geeft, legt het ook uit. -/
theorem art2_313_lid1_3_wieLegtUit : let v := fusieVennootschapsvoorbeeld; let wie (t : FusieVennootschapstraject) := [1, 2, 5, 7].filter t.toelichtingNodig
    let dochter : FusieVennootschapstraject := { v with basis := { v.basis with fusie := { partijen := [fusiePartij 1 .beslotenVennootschap [8], fusiePartij 2 .beslotenVennootschap [1]], verkrijger := .partij 1 } } }
    wie dochter = [1] ∧ wie v = [1, 2] ∧ wie fusieGroepstraject = [1, 2, 5] := by decide +kernel

/-- **Een soort aandelen moet alleen goedkeuren als art. 2:330 geldt.** Neemt een stichting haar eigen bv over, dan geldt van afdeling 3 alleen de inzage (art. 2:333 lid 3), en hoeft een groep aandeelhouders van die bv niets goed te keuren. Gaat de bv op in een andere bv, dan wel.
Ontbreekt elk gegeven over het besluit van de moeder die de aandelen geeft, dan volgt daaruit geen goedkeurder; de akte kan dan niet, want haar besluit is er niet. -/
theorem art2_312_lid2_i_alleenMet330 : let v := fusieVennootschapsvoorbeeld; let w : Titel7Besluitweg := .vergadering { fusieVergaderweg with groepen := [fusieSoortgroep none] }
    let t (een : Rechtsvorm) : FusieVennootschapstraject := { v with weg := fun _ => w, basis := { v.basis with fusie := { partijen := [fusiePartij 1 een [8], fusiePartij 2 .beslotenVennootschap [1]], verkrijger := .partij 1 }, stichting := fun _ => { alleBepalingenWijzigbaar := true } } }
    let zonder : FusieVennootschapstraject := { fusieGroepstraject with moeder := none }
    (t .stichting).goedkeuringNodig = false ∧ (t .beslotenVennootschap).goedkeuringNodig = true ∧ zonder.goedkeuringNodig = false ∧ zonder.groepInOrde (Datum.nr ⟨2026, 10, 2⟩) = false := by decide +kernel

/-- **Doet de fusie afbreuk aan de rechten van een soort aandelen, dan noemt het voorstel dat de houders daarvan moeten goedkeuren** (art. 2:312 lid 2 onder i met 2:330 lid 2), ook als zij dat al deden. Dat geldt ook voor de moeder die de aandelen geeft, en
voor een goedkeuring die haar statuten eisen. Besluit het bestuur van de verkrijger zelf, dan is er niemand die zijn besluit moet goedkeuren. -/
theorem art2_312_lid2_i_groepen : let twee := Datum.nr ⟨2026, 10, 2⟩; let v := fusieVennootschapsvoorbeeld; let g := fusieGroepstraject; let w (afbreuk : Bool) : Titel7Besluitweg := .vergadering { fusieVergaderweg with groepen := [{ fusieSoortgroep (some twee) with afbreuk }] }
    let met (t : FusieVennootschapstraject) (ms : List Fusievermelding) := ({ t with basis := { t.basis with voorstel := { t.basis.voorstel with vermeldingen := ms ++ t.basis.voorstel.vermeldingen } } } : FusieVennootschapstraject).akteMag twee
    let moeder (weg : Titel7Besluitweg) (goedkeuringen : List Bool) : FusieVennootschapstraject := { g with moeder := some { besluit := { fusieBvBesluit with goedkeuringen }, weg, groepVan := fun _ => some 1 } }
    let statuten (weg : Titel7Besluitweg) : FusieVennootschapstraject := { v with basis := { v.basis with besluit := fun n => if n == 1 then { v.basis.besluit 1 with goedkeuringen := [true] } else v.basis.besluit n }, weg := fun n => if n == 1 then weg else w false }
    met { v with weg := fun _ => w true } [] = false ∧ met { v with weg := fun _ => w true } [.goedkeurders] = true ∧ met { v with weg := fun _ => w false } [] = true ∧
    met (moeder (w false) []) [] = true ∧ met (moeder (w true) []) [] = false ∧ met (moeder (w true) []) [.goedkeurders] = true ∧ met (moeder (w false) [true]) [] = false ∧ met (moeder (w false) [true]) [.goedkeurders] = true ∧
    met (statuten (w false)) [] = false ∧ met (statuten (w false)) [.goedkeurders] = true ∧ met (statuten (.bestuur (fusieBestuursbesluit twee))) [] = true := by decide +kernel

/-- **Ligt een toelichting niet bij de stukken, dan telt zij niet.** En wijzigt het voorstel, dan moeten de verklaringen van de accountants opnieuw worden neergelegd, maar hun verslagen niet: art. 2:328 lid 5 noemt daarvoor alleen
art. 2:314 lid 2 en 3. Lagen in de eerste ronde alleen de verslagen en in de tweede alleen de verklaringen, dan is alles er. Andersom niet: dan horen de verklaringen nog bij het oude voorstel. -/
theorem art2_328_lid5_gewijzigdVoorstel : let een := Datum.nr ⟨2026, 9, 1⟩; let twintig := Datum.nr ⟨2026, 9, 20⟩; let laat := Datum.nr ⟨2026, 10, 21⟩; let v := fusieVennootschapsvoorbeeld; let r := titel7Voorbeeldronde; let e (n : Nat) := fusieAccountantsronde [1, 2] (r n een)
    let na (eerste : List Titel7Ronde) (tweede : List Titel7Accountantsstuk) : FusieVennootschapstraject := { v with basis := { v.basis with rondes := [eerste, [1, 2].map fun n => let s := tweede.map .accountant; (r n twintig).metStukken s s], besluit := fun n => { v.basis.besluit n with op := laat } } }
    let t := na [e 1, e 2]; (t [.verklaring 1, .verklaring 2]).akteMag laat = true ∧ (t []).akteMag laat = false ∧ (t [.verklaring 1]).akteMag laat = false ∧
    (na [r 1 een, r 2 een] [.verklaring 1, .verklaring 2]).akteMag laat = false ∧
    (let los (s : List Titel7Accountantsstuk) := na ([1, 2].map fun n => let s := s.map .accountant; (r n een).metStukken s s); let verklaringen : List Titel7Accountantsstuk := [.verklaring 1, .verklaring 2]; let verslagen : List Titel7Accountantsstuk := [.verslag 1, .verslag 2]
      (los verslagen verklaringen).akteMag laat = true ∧ (los [.verslag 1] verklaringen).akteMag laat = false ∧ (los verklaringen verslagen).akteMag laat = false) ∧
    { v with basis := { v.basis with rondes := [[e 1, { e 2 with neerlegging := { (e 2).neerlegging with opKantoor := (e 2).neerlegging.opKantoor.filter (· != Titel7Stuk.toelichting 2) } }]] } }.akteMag (Datum.nr ⟨2026, 10, 2⟩) = false := by decide +kernel

/-- **Ieder bestuur en iedere vergadering besluit over hetzelfde voorstel.** Besluit de verkrijger bij bestuursbesluit over plan B terwijl plan A is neergelegd, dan kan de akte niet; dat geldt ook voor de moeder die de aandelen geeft. -/
theorem art2_317_lid1_zelfdeVoorstelBestuur : let twee := Datum.nr ⟨2026, 10, 2⟩; let plan (t : FusieVennootschapstraject) : FusieVennootschapstraject := { t with basis := { t.basis with voorstel := { t.basis.voorstel with inhoud := ["A"] }, besluit := fun n => { t.basis.besluit n with voorstel := ["A"], inhoud := ["A"] } } }
    let bestuur (i : String) : FusieVennootschapstraject := { plan fusieVennootschapsvoorbeeld with weg := fun n => if n == 1 then .bestuur { fusieBestuursbesluit twee with inhoud := [i] } else .vergadering fusieVergaderweg }
    let moeder (i : String) : FusieVennootschapstraject := { plan fusieGroepstraject with moeder := some { besluit := { fusieBvBesluit with voorstel := [i], inhoud := [i] }, weg := .vergadering fusieVergaderweg, groepVan := fun _ => some 1 } }
    let moederbestuur (i : String) : FusieVennootschapstraject := { plan fusieGroepstraject with moeder := some { besluit := fusieBvBesluit, weg := .bestuur { fusieBestuursbesluit twee with inhoud := [i] }, groepVan := fun _ => some 1 } }
    (bestuur "A").akteMag twee = true ∧ (bestuur "B").akteMag twee = false ∧ (moeder "A").akteMag twee = true ∧ (moeder "B").akteMag twee = false ∧ (moederbestuur "A").akteMag twee = true ∧ (moederbestuur "B").akteMag twee = false := by decide +kernel

/-- **Legt de moeder die de aandelen geeft helemaal niets neer, dan ontbreken ook bij haar de stukken van de accountants.** Dat de andere twee alles neerlegden, is niet genoeg. -/
theorem art2_328_lid5_moederZonderRonde : let g := fusieGroepstraject; let twee := Datum.nr ⟨2026, 10, 2⟩
    g.accountantsstukkenLiggen twee = true ∧ { g with basis := { g.basis with rondes := g.basis.rondes.map fun (ps : List Titel7Ronde) => ps.take 2 } }.accountantsstukkenLiggen twee = false := by decide +kernel

/-- **Geeft een moeder de aandelen, dan telt alles wat zij zelf moet doen mee.** Zonder haar besluit, haar aankondiging, haar toelichting of haar accountant kan de akte niet. Kondigt zij negen dagen later aan dan de anderen, dan begint de
maand pas dan, ook voor een schuldeiser die in verzet wil. Heeft zij niet alle aandelen in de verkrijger of is zij failliet, dan kan het niet. -/
theorem art2_333a_heleWeg : let twee := Datum.nr ⟨2026, 10, 2⟩; let g := fusieGroepstraject; let b := g.basis; let r := b.rondes.headD []; let m : Fusiemoeder := { besluit := fusieBvBesluit, weg := .vergadering fusieVergaderweg, groepVan := fun _ => some 1 }
    let laag : Stemming := { voor := 5, uitgebracht := 9, vertegenwoordigd := 40, geplaatst := 100 }; let p : Fusiepartij := fusiePartij 5 .beslotenVennootschap [4]; let tien := Datum.nr ⟨2026, 9, 10⟩
    let later (op : Dag) : FusieVennootschapstraject := { g with basis := { b with rondes := [r.map fun (x : Titel7Ronde) => if x.cijfers.partij == 5 then { x with aankondiging := some (titel7Goedeaankondiging tien) } else x], besluit := fun n => { b.besluit n with op } }, moeder := some { m with besluit := { fusieBvBesluit with op } } }
    g.akteMag twee = true ∧ { g with moeder := none }.akteMag twee = false ∧ { g with moeder := some { m with besluit := { fusieBvBesluit with stemming := laag } } }.akteMag twee = false ∧
    { g with moeder := some { m with besluit := { fusieBvBesluit with op := twee + 1 } } }.akteMag twee = false ∧ { g with moeder := some { m with besluit := { fusieBvBesluit with vorm := .naamlozeVennootschap } } }.akteMag twee = false ∧
    { g with moeder := some { m with weg := .bestuur (fusieBestuursbesluit twee) } }.akteMag twee = true ∧ { g with moeder := some { m with weg := .bestuur { fusieBestuursbesluit twee with verzoeken := [⟨4, twee - 1, true⟩] } } }.akteMag twee = false ∧
    { g with moeder := some { m with weg := .vergadering { fusieVergaderweg with notulenNotarieel := false } } }.akteMag twee = false ∧ { g with moeder := some { m with groepVan := fun _ => none } }.akteMag twee = false ∧
    { g with basis := { b with rondes := [r.take 2] } }.akteMag twee = false ∧ { g with basis := { b with rondes := [r.map fun (x : Titel7Ronde) => if x.cijfers.partij == 5 then { x with aankondiging := none } else x] } }.akteMag twee = false ∧
    (later twee).akteMag twee = false ∧ (later (Datum.nr ⟨2026, 10, 12⟩)).akteMag (Datum.nr ⟨2026, 10, 12⟩) = false ∧ (later (Datum.nr ⟨2026, 10, 13⟩)).akteMag (Datum.nr ⟨2026, 10, 13⟩) = true ∧
    (let l := later (Datum.nr ⟨2026, 10, 13⟩); { l with basis := { l.basis with verzetten := [{ ingediend := Datum.nr ⟨2026, 10, 9⟩ }] } }.akteMag (Datum.nr ⟨2026, 10, 13⟩)) = false ∧
    { g with basis := { g.basis with toelichting := fun n => if n == 5 then {} else fusieToelichting } }.akteMag twee = false ∧ { g with accountants := g.accountants.take 2 }.akteMag twee = false ∧
    { g with basis := { b with fusie := fusieVoorbeeld } }.akteMag twee = false ∧ { g with basis.toekenning := .groepsmaatschappij { p with toestand := { insolventie := .faillissement } } }.akteMag twee = false := by decide +kernel

/-- **De notaris wacht tot wie eruit stapt is betaald, ook als niemand het verzoek heeft doorgegeven.** Aandeelhouder 9 heeft 10 stemloze aandelen van 50 euro in een bv die in een nv opgaat, en vroeg op tijd om geld. Met 499 euro kan de
akte niet, met 500 wel, of als beide vennootschappen besloten dat de nv het betaalt. Een brief aan de nv in plaats van aan zijn bv telt niet. Vroeg hij niets, dan moet hem wel zijn verteld dat het kan, en moet zijn maand voorbij zijn, ook als de nv zou
betalen. Het bericht van de deskundigen moet bij allebei de vennootschappen op kantoor liggen; ligt het maar bij één van de twee, dan kan de akte niet. Legt
de tweede het later neer, dan kan de akte vanaf die dag. -/
theorem art2_330a_heleWeg : let twee := Datum.nr ⟨2026, 10, 2⟩; let een := Datum.nr ⟨2026, 9, 1⟩; let v := fusieVennootschapsvoorbeeld; let nv := Rechtsvorm.naamlozeVennootschap; let s := Titel7Aandeelsoort.stemrechtloos
    let bij (ns : List Nat) (r : Titel7Ronde) : Titel7Ronde := if ns.contains r.cijfers.partij then r.metStukken [] [.deskundigenbericht 2 s ""] else r
    let metBericht (ns : List Nat) (us : List Titel7Uittreder) (w : Titel7Waardebepaling) (vermogen : Int) : FusieVennootschapstraject := { v with
      basis := { v.basis.metJaarcijfers with rondes := v.basis.metJaarcijfers.rondes.map (·.map (bij ns)), fusie := { partijen := [fusiePartij 1 nv [8], fusiePartij 2 .beslotenVennootschap [9, 7]], verkrijger := .partij 1 }, besluit := fun n => { fusieBvBesluit with vorm := if n == 1 then nv else .beslotenVennootschap }, concern := ⟨[], [fusieAandelen 9 s 10, fusieAandelen 7 .gewoon 90]⟩ }
      aandelen := { v.aandelen with groepen := [{ vennootschap := 2, soort := s, waarde := some w, ruil := some (1, 1), nominaalNieuw := some 1 }] }, uittreders := us
      overAandelen := v.overAandelen ++ [.gevolgenStemOfWinstrechtloos, .schadeloosstelling 2 s "" (some 50), .schadeloosstellingHoogstens (some 500)]
      accountants := v.accountants.map fun c => { c with verklaartDekking := true }, vermogens := [{ partij := 2, bedrag := vermogen, naarDag := Datum.nr ⟨2026, 6, 30⟩, aanvaardbareMethode := true }] }
    let t := metBericht [1, 2]; let u := fusieUittreder s (some een) (some (een + 9)); let stil := fusieUittreder s (some een) none; let w := fusieDeskundigen 50; let ok (u : Titel7Uittreder) := (t [u] w 10500).akteMag twee; let allen (t : FusieVennootschapstraject) := ({ t with verkrijgerVoldoet := [1, 2] } : FusieVennootschapstraject).akteMag twee
    let later (d : Dag) : FusieVennootschapstraject := let x := metBericht [1] [stil] w 10500; { x with basis := { x.basis with rondes := x.basis.rondes.map (·.map fun (r : Titel7Ronde) =>
      if r.cijfers.partij == 2 then { r with neerlegging := { r.neerlegging with aanvullingen := [⟨d, [], [.deskundigenbericht 2 s ""]⟩] } } else r) } }
    (later (een + 20)).akteMag twee = true ∧ (later (twee + 1)).akteMag twee = false ∧ (later (twee + 1)).akteMag (twee + 1) = true ∧
    ok stil = true ∧ (t [] w 10500).akteMag twee = false ∧ ok { stil with meegedeeldOp := none } = false ∧ ok { stil with meegedeeldOp := some (een + 1) } = false ∧ allen (t [{ stil with meegedeeldOp := some (een + 1) }] w 10500) = false ∧
    ok u = false ∧ ok { u with betaald := 499 } = false ∧ ok { u with betaald := 500 } = true ∧ ok { u with aan := 1 } = true ∧ ok { u with aantal := 4, betaald := 200 } = true ∧
    allen (t [u] w 10500) = true ∧ { t [u] w 10500 with verkrijgerVoldoet := [1] }.akteMag twee = false ∧
    (t [stil] w 10499).akteMag twee = false ∧ (metBericht [] [stil] w 10500).akteMag twee = false ∧ (metBericht [1] [stil] w 10500).akteMag twee = false ∧ (metBericht [2] [stil] w 10500).akteMag twee = false ∧ (t [stil] (fusieDeskundigen 51) 10510).akteMag twee = false := by decide +kernel

/-- **Een beurs-nv kan een andere beurs-nv overnemen zonder dat iemand alle aandeelhouders kent.** Verdwijnt er een bv, dan moet wel bekend zijn wie haar aandeelhouders zijn: er kan iemand met stemloze aandelen bij zitten. -/
theorem art2_330a_lid1_beursNv : let twee := Datum.nr ⟨2026, 10, 2⟩; let v := fusieVennootschapsvoorbeeld; let nv := Rechtsvorm.naamlozeVennootschap
    let t (vorm : Rechtsvorm) (houders : List Nat) : FusieVennootschapstraject := { v with
      basis := { v.basis.metJaarcijfers with fusie := { partijen := [fusiePartij 1 nv [], fusiePartij 2 vorm houders], verkrijger := .partij 1 }, besluit := fun n => { fusieBvBesluit with vorm := if n == 1 then nv else vorm } }
      genoteerd := fun _ => (.gereglementeerdeMarkt, .geen), accountants := v.accountants.map fun c => { c with verklaartDekking := true }, vermogens := [{ partij := 2, bedrag := 10000, naarDag := Datum.nr ⟨2026, 6, 30⟩, aanvaardbareMethode := true }] }
    (t nv []).akteMag twee = true ∧ (t .beslotenVennootschap []).akteMag twee = false ∧ (t .beslotenVennootschap [9]).akteMag twee = true := by decide +kernel

/-- **Ook een stuk van de accountant mag later worden aangevuld**, net als een vergeten toelichting (`art2_318_lid2_aanvulling`). Legt bv 2 de verklaringen en verslagen pas op 21 september neer, dan kan de akte gewoon op 2 oktober; komen zij op 3 oktober, dan
vanaf die dag. Alleen op kantoor is niet genoeg: de verklaringen horen ook bij het register. -/
theorem art2_328_lid5_aanvulling : let een := Datum.nr ⟨2026, 9, 1⟩; let twee := Datum.nr ⟨2026, 10, 2⟩; let v := fusieVennootschapsvoorbeeld; let r := titel7Voorbeeldronde 2 een; let register : List Titel7Stuk := [1, 2].map (.accountant <| .verklaring ·)
    let met (as : List Titel7Aanvulling) : FusieVennootschapstraject := { v with basis := { v.basis with rondes := [[fusieAccountantsronde [1, 2] (titel7Voorbeeldronde 1 een), { r with neerlegging := { r.neerlegging with aanvullingen := as } }]] } }
    let later (d : Dag) := met [⟨d, register, register ++ [1, 2].map (.accountant <| .verslag ·)⟩]
    (met []).akteMag twee = false ∧ (later (een + 20)).akteMag twee = true ∧ (later twee).akteMag twee = true ∧ (later (twee + 1)).akteMag twee = false ∧ (later (twee + 1)).akteMag (twee + 1) = true ∧
    (met [⟨een + 20, [], register ++ [1, 2].map (.accountant <| .verslag ·)⟩]).akteMag twee = false ∧ (met [⟨een + 20, register, register⟩]).akteMag twee = false := by decide +kernel

/-- **Geeft een moeder-nv de aandelen, dan ligt het bericht van de deskundigen ook bij haar op kantoor.** Ligt het alleen bij de twee partijen, dan is het niet genoeg, ook niet als de moeder helemaal niets neerlegde. Werd het in een eerdere ronde neergelegd en is het voorstel daarna gewijzigd, dan hoeft
het niet opnieuw: art. 2:330a lid 2 noemt alleen art. 2:314 lid 2. -/
theorem art2_330a_lid2_berichtBijMoeder : let g := fusieGroepstraject; let s := Titel7Aandeelsoort.stemrechtloos; let twee := Datum.nr ⟨2026, 10, 2⟩
    let t (ns : List Nat) (opnieuw : Bool) : FusieVennootschapstraject := let bij := g.basis.rondes.map (·.map fun (r : Titel7Ronde) => if ns.contains r.cijfers.partij then r.metStukken [] [.deskundigenbericht 2 s ""] else r)
      { g with basis := { g.basis with toekenning := fusieMoeder .naamlozeVennootschap, concern := ⟨[], [fusieAandelen 9 s 10]⟩, rondes := if opnieuw then bij ++ g.basis.rondes else bij }
               aandelen := { g.aandelen with groepen := [{ vennootschap := 2, soort := s, waarde := some (fusieDeskundigen 50) }] }
               overAandelen := g.overAandelen ++ [.gevolgenStemOfWinstrechtloos, .schadeloosstelling 2 s "" (some 50), .schadeloosstellingHoogstens (some 500)] }
    (t [1, 2, 5] false).voorstelInOrde twee = true ∧ (t [1, 2] false).voorstelInOrde twee = false ∧ (t [2] false).voorstelInOrde twee = false ∧ (let x := t [1, 2, 5] false; { x with basis := { x.basis with rondes := x.basis.rondes.map fun (ps : List Titel7Ronde) => ps.take 2 } }.voorstelInOrde twee) = false ∧ (t [1, 2, 5] true).voorstelInOrde twee = true := by decide +kernel

/-- **Twee vreemde bv's kunnen niet fuseren zonder dat iemand aandelen krijgt; twee bv's van dezelfde persoon wel.** Twee nv's met dezelfde accountant hebben de voorzitter van de ondernemingskamer nodig. -/
theorem art2_333_lid2_heleWeg : let twee := Datum.nr ⟨2026, 10, 2⟩; let v := fusieVennootschapsvoorbeeld; let p (n h : Nat) : Fusiepartij := fusiePartij n .beslotenVennootschap [h]
    let t (een ander : Nat) : FusieVennootschapstraject := { v with basis := { v.basis with fusie := { partijen := [p 1 een, p 2 ander], verkrijger := .partij 1 }, toekenning := .geen } }
    let nvs (tweede : Nat) (g : Option Titel7Gedeeldeaccountant) : FusieVennootschapstraject := { v with
      basis := { v.basis.metJaarcijfers with fusie := { fusieVoorbeeld with partijen := fusieVoorbeeld.partijen.map fun p => { p with vorm := .naamlozeVennootschap } }, besluit := fun _ => { fusieBvBesluit with vorm := .naamlozeVennootschap } }
      accountants := [fusieAccountant 1 71, fusieAccountant 2 tweede].map fun c => { c with verklaartDekking := true }, vermogens := [{ partij := 2, bedrag := 10000, naarDag := Datum.nr ⟨2026, 6, 30⟩, aanvaardbareMethode := true }], gedeeldeAccountant := g }
    (t 8 9).akteMag twee = false ∧ (t 9 9).akteMag twee = true ∧ (t 8 1).akteMag twee = true ∧
    (nvs 72 none).akteMag twee = true ∧ (nvs 71 none).akteMag twee = false ∧ (nvs 71 (some ⟨[1, 2], some .ondernemingskamer⟩)).akteMag twee = true := by decide +kernel

/-- **Fuseert een bv met een vereniging waarvan zij het enige lid is, dan schrijft de notaris ook de notulen van de vereniging.** Neemt een stichting haar eigen bv over, dan hoeft dat niet. Zo'n stichting heeft voor haar bv ook geen
twee derden nodig, want van afdeling 3 geldt dan alleen de inzage; gaat dezelfde bv op in een andere bv, dan wel. Neemt een vereniging haar eigen bv over,
dan kan ook een groepsmaatschappij de aandelen niet geven, al is die het enige lid van de vereniging: dezelfde fusie kan zonder haar wel. -/
theorem art2_333_heleWeg : let twee := Datum.nr ⟨2026, 10, 2⟩; let laag : Stemming := { voor := 5, uitgebracht := 9, vertegenwoordigd := 40, geplaatst := 100 }; let v := fusieVennootschapsvoorbeeld
    let t (een ander : Rechtsvorm) (s : Stemming) (notarieel : Bool) : FusieVennootschapstraject := { v with
      basis := { v.basis with
        fusie := { partijen := [fusiePartij 1 een [8], fusiePartij 2 ander [1]], verkrijger := .partij 1 }, stichting := fun _ => { alleBepalingenWijzigbaar := true }
        besluit := fun n => if n == 1 then { fusieBvBesluit with vorm := een, door := if een == .stichting then .bestuur else .algemeneVergadering } else { fusieBvBesluit with vorm := ander, stemming := s } }
      weg := fun n => .vergadering { fusieVergaderweg with notulenNotarieel := n == 1 || notarieel } }
    let bv := Rechtsvorm.beslotenVennootschap; let goed := fusieBvBesluit.stemming
    (t .stichting bv laag false).akteMag twee = true ∧ (t bv bv laag false).akteMag twee = false ∧ (t bv bv laag true).akteMag twee = false ∧ (t bv bv goed true).akteMag twee = true ∧
    (t bv .vereniging goed true).akteMag twee = true ∧ (t bv .vereniging goed false).akteMag twee = false ∧ { t bv .vereniging goed true with weg := fun n => if n == 1 then .vergadering fusieVergaderweg else .bestuur (fusieBestuursbesluit twee) }.akteMag twee = false ∧
    (let zuster (x : FusieVennootschapstraject) : FusieVennootschapstraject := { x with basis.toekenning := fusieMoeder bv, moeder := fusieGroepstraject.moeder }; let x := t .vereniging bv laag false
      let lid : FusieVennootschapstraject := { x with basis := { x.basis with fusie := { x.basis.fusie with partijen := [fusiePartij 1 .vereniging [5], fusiePartij 2 bv [1]] } } }
      lid.akteMag twee = true ∧ (zuster lid).akteMag twee = false ∧ lid.basis.fusie.groepVerschaftAlles (fusieMoeder bv) ⟨[], []⟩ (fun _ => some 1) 5 = true) := by decide +kernel

/-! ## Vernietiging na een besluit van het bestuur (art. 2:323 lid 1 met 2:331) -/

/-- Art. 2:323 lid 1 onder c met 2:331: wie moest besluiten: het bestuur als dat deze weg koos en zelf kon besluiten, en anders `gewoon`, het orgaan van art. 2:317 lid 1. -/
@[artikel "2:323" 1, artikel "2:331" 1, artikel "2:331" 3]
def Titel7Besluitweg.beslisser (weg : Titel7Besluitweg) (gewoon : Ontbindingsorgaan) (rol : Titel7Bestuursrol) (s : Titel7Besluitstand) : Ontbindingsorgaan := match weg with
  | .vergadering _ => gewoon
  | .bestuur d => if d.kan rol s then .bestuur else gewoon

/-- Het besluit dat langs deze weg is genomen, zonder gebreken: door wie en wanneer. `b`: het besluit van de vergadering. -/
@[artikel "2:323" 1, artikel "2:331" 1]
def Titel7Besluitweg.beoordeeld (weg : Titel7Besluitweg) (van : Nat) (b : Titel7Besluit) : Titel7BeoordeeldBesluit := match weg with
  | .vergadering _ => ⟨van, b.door, {}, false, b.op⟩
  | .bestuur d => ⟨van, .bestuur, {}, false, d.op⟩

/-- Art. 2:330 en 2:331 gelden voor het besluit van deze partij: zij is een nv of bv en art. 2:333 lid 3 zet die artikelen niet opzij. -/
@[artikel "2:331" 1, artikel "2:333" 3]
def FusieVennootschapstraject.metWeg (t : FusieVennootschapstraject) (p : Fusiepartij) : Bool := t.basis.fusie.afdeling3 t.toekenning t.concern .besluit330 && p.vennootschap

/-- Art. 2:323 lid 1: alle fuserende rechtspersonen van dit traject, met wie er moest besluiten. Ook een groepsmaatschappij die de aandelen toekent, is er een (art. 2:333a lid 3). -/
@[artikel "2:323" 1, artikel "2:331" 1, artikel "2:333a" 3]
def FusieVennootschapstraject.gefuseerden (t : FusieVennootschapstraject) : List Titel7Gefuseerde :=
  let f := t.basis.fusie
  f.partijen.map (fun p => let x := t.basis.gefuseerde p; if t.metWeg p then { x with beslisser := (t.weg p.nummer).beslisser x.beslisser (f.bestuursrol p) (t.stand p.nummer) } else x) ++
    (f.groep t.toekenning).toList.map fun g => { nummer := g.nummer, vorm := g.vorm, toestand := g.toestand, beslisser := t.moeder.elim .algemeneVergadering fun m => m.weg.beslisser .algemeneVergadering .verkrijgend (t.stand g.nummer) }

/-- Art. 2:323 lid 1 onder c: de besluiten die in dit traject zijn genomen. Een gebrek dat niet uit het traject volgt, zoals strijd met een reglement, stelt de rechter vast en staat hier niet in. -/
@[artikel "2:323" 1, artikel "2:331" 1, artikel "2:333a" 2]
def FusieVennootschapstraject.besluiten (t : FusieVennootschapstraject) : List Titel7BeoordeeldBesluit :=
  let f := t.basis.fusie
  f.partijen.map (fun p => let b := t.basis.besluit p.nummer; if t.metWeg p then (t.weg p.nummer).beoordeeld p.nummer b else ⟨p.nummer, b.door, {}, false, b.op⟩) ++
    (f.groep t.toekenning).toList.flatMap fun g => t.moeder.toList.map fun m => m.weg.beoordeeld g.nummer m.besluit

/-- Besloot deze vennootschap goed (`titel7VennootschapBesloot`), dan deed het orgaan dat volgens `Titel7Besluitweg.beslisser` moest besluiten dat, op tijd voor de akte. -/
theorem art2_331_besluitDoorBeslisser (vorm : Rechtsvorm) (hv : titel7NvOfBv vorm = true) (b : Titel7Besluit) (weg : Titel7Besluitweg) (rol : Titel7Bestuursrol) (s : Titel7Besluitstand) (icbe : Bool) (op : Dag) (van : Nat) (m : Option Ontbindingsorgaan)
    (h : titel7VennootschapBesloot vorm b weg rol s icbe op = true) : (weg.beoordeeld van b).door = weg.beslisser (titel7Beslisser vorm m) rol s ∧ (weg.beoordeeld van b).op ≤ op := by
  have hs : vorm ≠ .stichting := by rintro rfl; exact absurd hv (by decide)
  cases weg with
  | vergadering w =>
    simp only [titel7VennootschapBesloot, titel7VergaderingBesloot, Titel7Besluit.inOrde, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨hvorm, _⟩, hop⟩, _⟩, ⟨⟨⟨⟨⟨hd, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h
    exact ⟨by simp [Titel7Besluitweg.beoordeeld, Titel7Besluitweg.beslisser, hd, hvorm, titel7Beslisser, hs], hop⟩
  | bestuur d =>
    simp only [titel7VennootschapBesloot, titel7BestuurBesloot, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨by simp [Titel7Besluitweg.beoordeeld, Titel7Besluitweg.beslisser, h.2.1.1.1], h.1⟩

/-- **Mocht de akte volgens alle eisen van afdeling 2 en 3 worden verleden, dan is er geen grond van art. 2:323 lid 1 die uit die weg volgt**, ook niet als het bestuur zelf besloot of een moeder de aandelen gaf. Over blijven alleen een gebrek in de akte zelf en in de
verklaring van de notaris. Een gebrek in een besluit dat niet uit het traject blijkt, staat niet in `FusieVennootschapstraject.besluiten`. -/
theorem art2_323_lid1_naGeldigeWegAfdeling3 (t : FusieVennootschapstraject) (v : Titel7Totstandkoming) (h : t.akteMag v.akteOp = true) (ha : v.aangekondigd = t.metGroep.aangekondigd) (hm : v.verzetmaanden = 1)
    (hv : v.verzetten = t.basis.verzetten) (ht : v.partijen = t.gefuseerden) (hb : v.besluiten = t.besluiten) (g : Titel7Vernietigingsgrond) (hg : g ∈ v.gronden) : g = .geenAuthentiekeAkte ∨ g = .geenNotarisverklaring := by
  simp only [FusieVennootschapstraject.akteMag, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨htoe, hgroep⟩, _⟩, _⟩, _⟩, _⟩, _⟩, hbes⟩, _⟩, hakte⟩ := h
  simp only [Fusie.toegestaan, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at htoe
  have hp := htoe.1.2
  -- De groepsmaatschappij: toestand, rechtsvorm en besluit.
  have hmoeder : ∀ q, t.basis.fusie.groep t.toekenning = some q → ∃ m, t.moeder = some m ∧ q.vennootschap = true ∧ q.toestand.uitgekeerdNaOntbinding = false ∧ q.toestand.insolvent = false ∧
      titel7VennootschapBesloot q.vorm m.besluit m.weg .verkrijgend (t.stand q.nummer) m.icbe v.akteOp = true := by
    intro q hq
    have hq' : t.toekenning.groep = some q := by
      simp only [Fusie.groep] at hq; split at hq
      · exact hq
      · cases hq
    simp only [FusieVennootschapstraject.groepInOrde, hq', Option.any_eq_true, Bool.and_eq_true, Fusie.viaGroepMag, hq, Option.some.injEq, Bool.not_eq_true'] at hgroep
    obtain ⟨m, hmm, ⟨q', rfl, ⟨⟨⟨h1, _⟩, h2⟩, h3⟩, _⟩, h4⟩ := hgroep
    exact ⟨m, hmm, h1, h2, h3, h4⟩
  have hgaaf : ∀ b ∈ t.besluiten, b.gebrekkig = false := by
    intro b hbm
    simp only [FusieVennootschapstraject.besluiten, List.mem_append, List.mem_map, List.mem_flatMap] at hbm
    rcases hbm with ⟨p, _, rfl⟩ | ⟨q, _, m, _, rfl⟩
    · split
      · cases t.weg p.nummer <;> rfl
      · rfl
    · cases m.weg <;> rfl
  -- Per gefuseerde rechtspersoon doet geen van de gronden zich voor.
  have hx : ∀ x ∈ v.partijen, x.toestand.uitgekeerdNaOntbinding = false ∧ x.toestand.insolvent = false ∧ x.besluitgebrek v.besluiten v.akteOp = false ∧
      (titel7RechtbankNodig x.vorm x.alleBepalingenWijzigbaar && !x.rechtbankGoedgekeurdOp.any (· ≤ v.akteOp)) = false := by
    rw [ht, hb]; intro x hx
    simp only [FusieVennootschapstraject.gefuseerden, List.mem_append, List.mem_map, Option.mem_toList] at hx
    rcases hx with ⟨p, hpm, rfl⟩ | ⟨q, hq, rfl⟩
    · have hbp := hbes p hpm
      have hmem : (if t.metWeg p then (t.weg p.nummer).beoordeeld p.nummer (t.basis.besluit p.nummer) else ⟨p.nummer, (t.basis.besluit p.nummer).door, {}, false, (t.basis.besluit p.nummer).op⟩) ∈ t.besluiten :=
        List.mem_append_left _ (List.mem_map.2 ⟨p, hpm, rfl⟩)
      cases hw : t.metWeg p with
      | true =>
        have hw' := hw
        simp only [FusieVennootschapstraject.metWeg, Bool.and_eq_true] at hw'
        simp only [FusieVennootschapstraject.besloten, hw'.1, hw'.2, ite_true] at hbp
        obtain ⟨hd, ho⟩ := art2_331_besluitDoorBeslisser _ hw'.2 _ _ _ _ _ _ p.nummer (t.basis.besluit p.nummer).magStatutenWijzigen hbp
        have hs : titel7RechtbankNodig p.vorm (t.basis.stichting p.nummer).alleBepalingenWijzigbaar = false := by
          have := hw'.2; revert this; simp only [Fusiepartij.vennootschap, titel7RechtbankNodig]; cases p.vorm <;> simp +decide
        simp only [hw, ite_true] at hmem
        refine ⟨(hp p hpm).1.2, (hp p hpm).2, art2_323_lid1_goedBesluit _ _ _ hgaaf _ hmem ?_ hd ho, ?_⟩
        · cases t.weg p.nummer <;> rfl
        · simp [Fusietraject.gefuseerde, hs]
      | false =>
        have hbp : t.metGroep.besloten p v.akteOp = true := by
          simp only [FusieVennootschapstraject.metWeg] at hw
          simp only [FusieVennootschapstraject.besloten] at hbp
          split at hbp
          · next h3 => simp only [h3, Bool.true_and] at hw; simp only [hw, Bool.false_eq_true, ite_false, Bool.and_eq_true] at hbp; exact hbp.1
          · exact hbp
        simp only [Fusietraject.besloten, FusieVennootschapstraject.metGroep, Titel7Besluit.inOrde, Bool.and_eq_true, beq_iff_eq] at hbp
        obtain ⟨⟨⟨⟨hvorm, ho⟩, _⟩, ⟨⟨⟨hd, _⟩, _⟩, _⟩, _⟩, hr⟩ := hbp
        simp only [hw, Bool.false_eq_true, ite_false] at hmem
        refine ⟨(hp p hpm).1.2, (hp p hpm).2, art2_323_lid1_goedBesluit _ _ _ hgaaf _ hmem rfl (by simp [Fusietraject.gefuseerde, hd, hvorm]) (of_decide_eq_true ho), ?_⟩
        revert hr
        cases hn : titel7RechtbankNodig p.vorm (t.basis.stichting p.nummer).alleBepalingenWijzigbaar <;> simp [Fusietraject.gefuseerde, Fusietraject.rechtbankGoedgekeurdOp, hn]
    · obtain ⟨m, hmm, h1, h2, h3, h4⟩ := hmoeder q hq
      obtain ⟨hd, ho⟩ := art2_331_besluitDoorBeslisser _ h1 _ _ _ _ _ _ q.nummer none h4
      have hs : q.vorm ≠ .stichting := by intro e; rw [Fusiepartij.vennootschap, e] at h1; exact absurd h1 (by decide)
      have hmem : m.weg.beoordeeld q.nummer m.besluit ∈ t.besluiten := by
        apply List.mem_append_right; simp only [List.mem_flatMap, List.mem_map, Option.mem_toList]; exact ⟨q, hq, m, hmm, rfl⟩
      refine ⟨h2, h3, art2_323_lid1_goedBesluit _ _ _ hgaaf _ hmem ?_ ?_ ho, by simp [titel7RechtbankNodig, hs]⟩
      · cases m.weg <;> rfl
      · simpa [hmm, titel7Beslisser, hs] using hd
  have h1 : v.partijen.any (·.toestand.uitgekeerdNaOntbinding) = false := by rw [List.any_eq_false]; intro x h; simp [(hx x h).1]
  have h2 : v.partijen.any (·.toestand.insolvent) = false := by rw [List.any_eq_false]; intro x h; simp [(hx x h).2.1]
  have h3 : v.partijen.any (·.besluitgebrek v.besluiten v.akteOp) = false := by rw [List.any_eq_false]; intro x h; simp [(hx x h).2.2.1]
  have h4 : (v.partijen.any fun p => titel7RechtbankNodig p.vorm p.alleBepalingenWijzigbaar && !p.rechtbankGoedgekeurdOp.any (· ≤ v.akteOp)) = false := by
    rw [List.any_eq_false]; intro x h; rw [(hx x h).2.2.2]; decide
  have h5 : (titel7VerzetVoorbij v.aangekondigd v.verzetten v.verzetmaanden).any (· ≤ v.akteOp) = true := by
    simp only [titel7AkteMag, Option.any_eq_true, Bool.and_eq_true] at hakte
    obtain ⟨a, hta, ⟨_, hz⟩, _⟩ := hakte
    rw [ha, hta, hv, hm]; simpa [Option.any_eq_true] using hz
  simp only [Titel7Totstandkoming.gronden, h1, h2, h3, h4, h5, List.filterMap_cons, List.filterMap_nil] at hg
  revert hg
  cases v.akte.ondertekend && v.doorNotarisOndertekend && v.akte.akte != some .authentiek <;> cases v.verklaring.volledig <;> simp <;> intro hg <;> simp_all

/-- **Besluit het bestuur van de verkrijger volgens de regels zelf, dan is de fusie niet te vernietigen omdat de algemene vergadering niet besloot.** Vroeg vijf procent van het kapitaal op tijd om een vergadering, dan kon het bestuur dat niet, en is er wel een grond. Dat is ook
zo als het bestuur van de andere bv besluit terwijl die geen volle dochter is. Een te laat besluit van een bestuur dat zelf mocht besluiten, valt buiten onderdeel c: dat noemt het bestuur alleen bij een stichting (`Titel7Gefuseerde.orgaanTelt`). Bij een
moeder die de aandelen geeft, telt haar besluit ook mee. -/
theorem art2_323_lid1_bestuursbesluit : let twee := Datum.nr ⟨2026, 10, 2⟩; let v := fusieVennootschapsvoorbeeld; let b := fusieBestuursbesluit twee; let verzoek : Titel7Bestuursbesluit := { b with verzoeken := [⟨8, twee - 1, true⟩] }; let av := Titel7Besluitweg.vergadering fusieVergaderweg
    let na (t : FusieVennootschapstraject) := ({ titel7Gaaf with partijen := t.gefuseerden, besluiten := t.besluiten } : Titel7Totstandkoming).gronden
    let t (een ander : Titel7Besluitweg) : FusieVennootschapstraject := { v with weg := fun n => if n == 1 then een else ander }; let moeder (weg : Titel7Besluitweg) : FusieVennootschapstraject := { fusieGroepstraject with moeder := fusieGroepstraject.moeder.map ({ · with weg }) }
    na (t av av) = [] ∧ na (t (.bestuur b) av) = [] ∧ na (t (.bestuur verzoek) av) = [.besluitgebrek] ∧ na (t av (.bestuur b)) = [.besluitgebrek] ∧ na (t (.bestuur { b with op := twee + 1 }) av) = [] ∧
    na (moeder av) = [] ∧ na (moeder (.bestuur b)) = [] ∧ na (moeder (.bestuur { b with voornemenVermeld := false })) = [.besluitgebrek] ∧ na { fusieGroepstraject with moeder := none } = [.besluitgebrek] := by decide +kernel

end Wetgeving.BurgerlijkWetboek
