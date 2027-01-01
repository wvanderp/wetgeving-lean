import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.BvOprichting
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.FusieVennootschap

/-!
# Burgerlijk Wetboek Boek 2, titel 7 afdeling 3: fusie van nv en bv, besluit, uitstappen en akte (art. 2:330–2:331 en 2:333a lid 2)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

Vervolg op `FusieVennootschap.lean`. Hier staat ook wat afdeling 3 aan de regels van afdeling 2 doorgeeft: `Fusie.uitkomst` vult `FusieBijzondereUitkomst` (art. 2:311 lid 2 en 2:313 lid 3), en
`FusieVennootschapstraject.akteMag` is de weg naar de akte met alle eisen van afdeling 3 erbij. Wat `Titel7` of `titel7` heet, kan splitsing (afdeling 5) ook gebruiken.

Gekozen lezingen, één plek. De andere lezing staat erbij.
- Art. 2:330 lid 2: een "goedkeurend besluit" van een groep is invoer met alleen zijn dag. Welke meerderheid de groep nodig heeft, zegt het artikel niet.
- Art. 2:330 lid 3: "de algemene vergaderingen waarin tot fusie wordt besloten" is ook die van een vereniging, coöperatie of onderlinge die met een nv of bv fuseert; de afdeling geldt voor de hele fusie (art. 2:324).
  Andere lezing: het artikel gaat alleen over vennootschappen.
- Art. 2:330a lid 1: "de vennootschap" bij wie het verzoek wordt gedaan, is die waarin hij zijn aandelen heeft: zij roept hem ook op voor de vergadering en is partij bij de overeenkomst van lid 2. Andere lezing: de
  verkrijgende vennootschap, of de groepsmaatschappij, want art. 2:333a lid 3 spreekt van verplichtingen van die twee uit dit lid.
- Art. 2:330a lid 1: heeft de vennootschap niets meegedeeld, of niet op de wijze van een oproeping, dan loopt de maand niet. Andere lezing: elke mededeling die aankomt, telt.
- Art. 2:330a lid 3: een aandeel vervalt alleen als het verzoek er is voordat de fusie van kracht wordt. Andere lezing: een tijdig verzoek daarna werkt terug.
- Art. 2:331: ook voor een bestuursbesluit gelden de maand van art. 2:317 lid 2 en het verbod van lid 1 om van het voorstel af te wijken, want die gaan over elk "besluit tot fusie". Andere
  lezing: uit "De artikelen 317 en 330 zijn dan van toepassing" (lid 3) volgt dat zij bij een bestuursbesluit helemaal niet gelden.
- Art. 2:331 lid 2 en 3: "de aankondiging" is die van de vennootschap zelf. Andere lezing: de laatste van alle partijen, zoals in art. 2:317 lid 2. Is het voorstel gewijzigd, dan telt haar laatste aankondiging, en moet een
  eerder verzoek opnieuw worden gedaan. Andere lezing: een eerder verzoek blijft staan.
- Art. 2:331 lid 4: voor de dochter die verdwijnt, gelden lid 2 en 3 niet; die gaan over "Dit besluit" van lid 1, en haar enige aandeelhouder is de verkrijger. Andere lezing: wel.
- Art. 2:333a lid 2: "een andere groepsmaatschappij" is er één. Andere lezing: meer dan een mag ook. Aandelen "verschaft" wie ze voor eigen
  rekening heeft (zoals in art. 2:24c). Andere lezing: wie op naam aandeelhouder is.
- Art. 2:333a lid 3: als fuserende rechtspersoon mag ook de groepsmaatschappij niet failliet zijn, geen surseance hebben en na ontbinding niets hebben uitgekeerd (art. 2:310 lid 5 en 6). Andere lezing: lid 3 somt de artikelen
  op die voor haar gelden, en art. 2:310 staat daar niet bij.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Welke aandelen tellen (art. 2:24d) -/

/-- Art. 2:24d met 2:118 lid 7 en 2:228 lid 6: of voor deze aandelen kan worden gestemd. Voor een aandeel "dat toebehoort aan de vennootschap of aan een dochtermaatschappij" kan dat nooit; dat volgt uit wie de houder is.
Andere stemloosheid, zoals omdat zij de certificaten heeft, staat in `Belang.stemrecht`. -/
@[artikel "2:24d" 1, artikel "2:118" 7, artikel "2:228" 6]
def Concern.stemrechtVoorTelling (c : Concern) (b : Belang) : StemrechtVoorTelling := if b.houder == b.van || (c.dochters b.van).contains b.houder then .wettelijkStemloos else b.stemrecht

/-- Art. 2:24d: het geplaatste kapitaal van rechtspersoon `n` voor artikel `voor`, zonder de aandelen die niet meetellen. `none`: haar kapitaal staat niet in `c`. -/
@[artikel "2:24d" 1, artikel "2:24d" 2]
def Concern.tellendKapitaal (c : Concern) (voor : String) (n : Nat) : Option Nat :=
  (c.vennootschappen.find? (·.nr == n)).map fun v => ({ c with belangen := c.belangen.map fun b => { b with stemrecht := c.stemrechtVoorTelling b } } : Concern).geplaatstVoor voor v

/-- Hoe een besluit van één vennootschap ervoor staat: wat buiten het besluit zelf vastligt. -/
@[artikel "2:317" 1, artikel "2:331" 2, artikel "2:331" 3]
structure Titel7Besluitstand where
  /-- De vennootschap die besluit. -/
  nummer : Nat
  /-- Wie haar aandelen heeft, en haar kapitaal. -/
  concern : Concern := ⟨[], []⟩
  /-- De inhoud van het voorstel, voor alle partijen hetzelfde. -/
  voorstel : List String := []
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
  notulenNotarieel : Bool := true
  deriving DecidableEq, Repr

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
  groepen : List Titel7Soortgroep := []
  /-- De notulen van de algemene vergadering zijn een notariële akte. -/
  notulenNotarieel : Bool := true
  deriving DecidableEq, Repr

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

/-- **Komt minder dan de helft van het kapitaal opdagen, dan is twee derde van de stemmen nodig.** De statuten kunnen dat niet verlagen. Is precies de helft er, dan is meer dan de helft van
de stemmen genoeg. Eisen de statuten meer, dan geldt dat ook bij een volle zaal. -/
theorem art2_330_lid1_opkomst : let d := some (Datum.nr ⟨2026, 9, 1⟩); let b := fusieBvBesluit; let s (voor er : Nat) : Titel7Besluit := { b with stemming := { voor, uitgebracht := 9, vertegenwoordigd := er, geplaatst := 100 } }
    let ok (b : Titel7Besluit) := titel7VergaderingBesloot b {} d
    ok (s 5 50) = true ∧ ok (s 5 49) = false ∧ ok (s 6 49) = true ∧ ok (s 4 50) = false ∧ (s 5 49).inOrde d = true ∧
    ok { s 5 49 with eigen := { meerderheid := some ⟨1, 2, false⟩ } } = false ∧ ok { s 6 90 with algemeneEis := some ⟨3, 4, false⟩ } = false ∧ ok { s 5 49 with vorm := .naamlozeVennootschap } = false ∧
    titel7VergaderingBesloot b {} (some (Datum.nr ⟨2026, 9, 2⟩)) = false := by decide +kernel

/-- **Een beleggingsfonds hoeft nooit meer dan drie vierden van de stemmen te halen**, ook niet als zijn statuten vier vijfden eisen. De twee derden bij een lage opkomst blijven staan. -/
theorem art2_330_lid1_icbe : let d := some (Datum.nr ⟨2026, 9, 1⟩); let b (voor er : Nat) (eis : Titel7Meerderheid) : Titel7Besluit := { fusieBvBesluit with stemming := { voor, uitgebracht := 20, vertegenwoordigd := er, geplaatst := 100 }, algemeneEis := some eis }
    titel7VergaderingBesloot (b 15 80 ⟨4, 5, false⟩) {} d true = true ∧ titel7VergaderingBesloot (b 15 80 ⟨4, 5, false⟩) {} d = false ∧ titel7VergaderingBesloot (b 14 80 ⟨4, 5, false⟩) {} d true = false ∧
    titel7VergaderingBesloot (b 13 40 ⟨1, 2, false⟩) {} d true = false ∧ titel7VergaderingBesloot (b 14 40 ⟨1, 2, false⟩) {} d true = true := by decide +kernel

/-- **Gaan de preferente houders erop achteruit, dan moeten zij zelf ja zeggen, voor of op de dag van het fusiebesluit en niet binnen de maand.** Voor een groep die niets verliest, hoeft dat
niet. Na een aankondiging op 31 januari 2028 kan de goedkeuring vanaf 1 maart. -/
theorem art2_330_lid2_groep : let d := some (Datum.nr ⟨2026, 9, 1⟩); let b := { fusieBvBesluit with op := Datum.nr ⟨2026, 10, 9⟩ }; let g (op : Dag) : Titel7Soortgroep := { goedgekeurdOp := some op }; let ok (gs : List Titel7Soortgroep) := titel7VergaderingBesloot b { groepen := gs } d
    ok [g (Datum.nr ⟨2026, 10, 9⟩)] = true ∧ ok [g (Datum.nr ⟨2026, 10, 10⟩)] = false ∧ ok [g (Datum.nr ⟨2026, 10, 2⟩)] = true ∧ ok [g (Datum.nr ⟨2026, 10, 1⟩)] = false ∧ ok [{}] = false ∧ ok [{ afbreuk := false }] = true ∧
    ok [g (Datum.nr ⟨2026, 10, 9⟩), {}] = false ∧ (g (Datum.nr ⟨2028, 2, 29⟩)).akkoord (some (Datum.nr ⟨2028, 1, 31⟩)) (Datum.nr ⟨2028, 6, 1⟩) = false ∧
    (g (Datum.nr ⟨2028, 3, 1⟩)).akkoord (some (Datum.nr ⟨2028, 1, 31⟩)) (Datum.nr ⟨2028, 6, 1⟩) = true := by decide +kernel

/-- **Bij een fusie helpt een voorbehoud in de statuten niet.** Bij een gewone statutenwijziging hoeft een benadeelde groep niet te stemmen als de wijziging bij de uitgifte al was voorbehouden
(art. 2:231 lid 4, hier `true`); dat artikel geldt bij een fusie niet, en art. 2:330 lid 2 kent die uitweg niet. Een nv heeft bij een statutenwijziging helemaal geen groepsstemming, bij een fusie wel. -/
theorem art2_330_lid2_zonder231 : let d := some (Datum.nr ⟨2026, 9, 1⟩); let b := fusieBvBesluit; let w : StatutenwijzigingBv := { akte := { besluit := { stemming := b.stemming } } }
    { w with benadeeldeGroepen := [true] }.werkt = true ∧ titel7VergaderingBesloot b { groepen := [{}] } d = false ∧
    Statutenwijziging.aangenomen { stemming := b.stemming } = true ∧ titel7VergaderingBesloot { b with vorm := .naamlozeVennootschap } { groepen := [{}] } d = false := by decide +kernel

/-- **Gaat een bv op in een Belgische vennootschap, dan hoeft niet iedereen het eens te zijn met vergaderen in België.** Bij een Nederlandse verkrijger, en bij een Zwitserse, blijft art. 2:226 lid 2
gewoon staan. Andere instemming die de wet vraagt, blijft ook dan nodig. -/
theorem art2_330_lid2_belgie : let d := some (Datum.nr ⟨2026, 9, 1⟩); let b (o : Wijzigingsonderwerp) : Titel7Besluit := { fusieBvBesluit with instemmingen := [o] }
    let ok (o : Wijzigingsonderwerp) (v : Titel7Vennootschap) := titel7VergaderingBesloot (b o) {} d false (fusieNaarAndereLidstaat v)
    ok (.plaatsBuitenNederland false) (.buitenlandseKapitaalvennootschap true) = true ∧ ok (.plaatsBuitenNederland false) (.buitenlandseCooperatie true) = true ∧ ok (.plaatsBuitenNederland false) (.nederlands .beslotenVennootschap) = false ∧
    ok (.plaatsBuitenNederland false) (.buitenlandseKapitaalvennootschap false) = false ∧ ok (.plaatsBuitenNederland false) .europeseCooperatie = false ∧ ok (.andereInstemming false) (.buitenlandseKapitaalvennootschap true) = false := by decide +kernel

/-- **De notaris schrijft de notulen**, ook die van de groep die goedkeurt. Een groep die niet hoefde te stemmen, heeft geen notulen nodig. -/
theorem art2_330_lid3_notulen : ({} : Titel7Vergaderweg).notulenInOrde = true ∧ ({ notulenNotarieel := false } : Titel7Vergaderweg).notulenInOrde = false ∧
    ({ groepen := [{ notulenNotarieel := false }] } : Titel7Vergaderweg).notulenInOrde = false ∧ ({ groepen := [{ afbreuk := false, notulenNotarieel := false }] } : Titel7Vergaderweg).notulenInOrde = true := by decide

/-! ## Het besluit van het bestuur (art. 2:331) -/

/-- Een verzoek aan de vennootschap "de algemene vergadering bijeen te roepen om over de fusie te besluiten". -/
@[artikel "2:331" 3]
structure Titel7Bijeenroepingsverzoek where
  /-- De aandeelhouder die het verzoek deed. Hoeveel kapitaal hij vertegenwoordigt, volgt uit zijn aandelen. -/
  door : Nat
  op : Dag
  aanBestuur : Bool := true
  deriving DecidableEq, Repr

/-- Een bestuursbesluit tot fusie of splitsing. -/
@[artikel "2:331" 1, artikel "2:331" 2, artikel "2:331" 3]
structure Titel7Bestuursbesluit where
  op : Dag
  /-- De statuten bepalen dat het bestuur dit niet kan. -/
  statutenSluitenUit : Bool := false
  /-- In haar aankondiging staat "het voornemen hiertoe". -/
  voornemenVermeld : Bool := true
  verzoeken : List Titel7Bijeenroepingsverzoek := []
  /-- "een zoveel geringer bedrag als in de statuten is bepaald". -/
  statutenDrempel : Option Nat := none
  /-- Wat er is besloten, om met het voorstel te vergelijken. -/
  inhoud : List String := []
  deriving DecidableEq, Repr

/-- Art. 2:331 lid 3: aandeelhouders "die tezamen ten minste een twintigste van het geplaatste kapitaal vertegenwoordigen", of het lagere bedrag uit de statuten, vroegen "binnen een maand na de
aankondiging" om een vergadering. Aandelen waarvoor geen stem kan worden uitgebracht, tellen aan geen van beide kanten mee; art. 2:24d lid 2 noemt dit artikel niet, dus ook statutair stemloze niet. Is het kapitaal niet
bekend, dan is niet uit te sluiten dat het een twintigste is, en telt elk tijdig verzoek. -/
@[artikel "2:331" 3, artikel "2:24d" 1]
def Titel7Bestuursbesluit.vergaderingVerzocht (b : Titel7Bestuursbesluit) (s : Titel7Besluitstand) : Bool :=
  let tijdig := b.verzoeken.filter fun v => v.aanBestuur && s.eigenAankondiging.any fun a => binnenTermijn a (.maanden 1) (some v.op)
  let samen := ((s.concern.belangen.filter fun x => x.van == s.nummer && tijdig.any (·.door == x.houder) && (s.concern.stemrechtVoorTelling x).teltMee "331 lid 3").map (·.kapitaal)).sum
  match s.concern.tellendKapitaal "331 lid 3" s.nummer with
  | none => !tijdig.isEmpty
  | some geplaatst => decide (0 < samen) && (decide (geplaatst ≤ 20 * samen) || b.statutenDrempel.any (· ≤ samen))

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

/-- Art. 2:331 met 2:317 lid 1, tweede zin, en lid 2: het bestuur besloot goed: het kon, de maand na de laatste aankondiging was voorbij, en het week niet van het voorstel af. -/
@[artikel "2:331" 1, artikel "2:331" 4, artikel "2:317" 2]
def titel7BestuurBesloot (b : Titel7Bestuursbesluit) (rol : Titel7Bestuursrol) (s : Titel7Besluitstand) : Bool := b.kan rol s && titel7BesluitKan s.aangekondigd b.op && b.inhoud == s.voorstel

/-- **Het bestuur van de verkrijger kan de fusie zelf afdoen, tenzij vijf procent van het kapitaal op tijd om een vergadering vraagt.** Na een aankondiging op 1 september 2026 kan dat tot en met
1 oktober. Kleine aandeelhouders mogen samen tellen, en de statuten kunnen de drempel verlagen, maar niet verhogen. Stond het plan niet in de aankondiging, dan kan het bestuur niet besluiten. Persoon 2 heeft hier 2 van de
100 aandelen, persoon 3 drie, enzovoort. -/
theorem art2_331_lid1_3_twintigste : let d := Datum.nr ⟨2026, 9, 1⟩; let eind := Datum.nr ⟨2026, 10, 1⟩; let b : Titel7Bestuursbesluit := { op := eind + 1 }
    let s : Titel7Besluitstand := { nummer := 1, concern := ⟨[⟨1, 100, 0, 0, 100⟩], [1, 2, 3, 4, 5].map fun n => { houder := n + 10, van := 1, kapitaal := n }⟩, eigenAankondiging := some d, aangekondigd := some d }
    let met (vs : List Titel7Bijeenroepingsverzoek) := { b with verzoeken := vs }.kan .verkrijgend s
    met [] = true ∧ met [⟨15, eind, true⟩] = false ∧ met [⟨14, eind, true⟩] = true ∧ met [⟨12, d, true⟩, ⟨13, eind, true⟩] = false ∧ met [⟨15, eind + 1, true⟩] = true ∧ met [⟨15, d - 1, true⟩] = true ∧
    met [⟨15, eind, false⟩] = true ∧ met [⟨99, d, true⟩] = true ∧ { b with verzoeken := [⟨12, d, true⟩], statutenDrempel := some 2 }.kan .verkrijgend s = false ∧ { b with verzoeken := [⟨11, d, true⟩], statutenDrempel := some 2 }.kan .verkrijgend s = true ∧
    { b with verzoeken := [⟨15, d, true⟩], statutenDrempel := some 10 }.kan .verkrijgend s = false ∧ { b with statutenDrempel := some 0 }.kan .verkrijgend s = true ∧
    { b with voornemenVermeld := false }.kan .verkrijgend s = false ∧ { b with statutenSluitenUit := true }.kan .verkrijgend s = false ∧ b.kan .verkrijgend { s with eigenAankondiging := none } = false ∧
    { b with verzoeken := [⟨14, d, true⟩] }.kan .verkrijgend { s with concern := ⟨[], []⟩ } = false := by decide +kernel

/-- **Eigen aandelen van de bv maken het voor kleine aandeelhouders niet moeilijker.** Van de 120 aandelen heeft de bv er 12 zelf en haar dochter 8. Vijf aandelen zijn dan een twintigste van de 100 die meetellen. Wie alleen
stemloze aandelen heeft, kan niet om de vergadering vragen, ook al heeft hij er zes, en die zes tellen dan ook niet in het geheel. -/
theorem art2_331_lid3_stemloos : let d := Datum.nr ⟨2026, 9, 1⟩; let v (n : Nat) : Titel7Bestuursbesluit := { op := d + 40, verzoeken := [⟨n, d, true⟩] }
    let s (kapitaal : Nat) (stem : StemrechtVoorTelling) (dochter : Nat) : Titel7Besluitstand := { nummer := 1, eigenAankondiging := some d, aangekondigd := some d, concern := ⟨[⟨1, 100, 0, 0, kapitaal⟩, ⟨3, 100, 0, 0, 0⟩],
      [{ houder := 1, van := 1, kapitaal := 12 }, { houder := 3, van := 1, kapitaal := 8 }, { houder := 15, van := 1, kapitaal := 5 }, { houder := 16, van := 1, kapitaal := 6, stemrecht := stem }, { houder := 1, van := 3, stemmen := dochter }]⟩ }
    (v 15).vergaderingVerzocht (s 120 .stemgerechtigd 60) = true ∧ (v 15).vergaderingVerzocht (s 121 .stemgerechtigd 60) = false ∧ (v 15).vergaderingVerzocht (s 120 .stemgerechtigd 50) = false ∧
    (v 15).vergaderingVerzocht (s 126 .statutairStemloosBv 60) = true ∧ (v 16).vergaderingVerzocht (s 120 .statutairStemloosBv 60) = false ∧ (v 16).vergaderingVerzocht (s 120 .stemgerechtigd 60) = true ∧
    (v 3).vergaderingVerzocht (s 120 .stemgerechtigd 60) = false ∧ (v 1).vergaderingVerzocht (s 120 .stemgerechtigd 60) = false := by decide +kernel

/-- **Ook die maand kan langer duren door het weekend of korter zijn door februari.** Na 31 januari 2028 is 29 februari de laatste dag voor het verzoek. Is 1 november 2026 een zondag, dan kan het
maandag 2 november nog. Het bestuur kan pas besluiten als die dag voorbij is, en alleen over het voorstel zoals het er ligt. -/
theorem art2_331_lid3_maand : let b (v op : Dag) : Titel7Bestuursbesluit := { op, verzoeken := [⟨8, v, true⟩] }; let jan := Datum.nr ⟨2028, 1, 31⟩; let okt := Datum.nr ⟨2026, 10, 1⟩
    let s (a : Dag) : Titel7Besluitstand := { nummer := 1, concern := ⟨[⟨1, 100, 0, 0, 100⟩], [{ houder := 8, van := 1, kapitaal := 5 }]⟩, eigenAankondiging := some a, aangekondigd := some a }; let z (op : Dag) := { b okt op with verzoeken := [] }
    (b (Datum.nr ⟨2028, 2, 29⟩) jan).vergaderingVerzocht (s jan) = true ∧ (b (Datum.nr ⟨2028, 3, 1⟩) jan).vergaderingVerzocht (s jan) = false ∧
    (b (Datum.nr ⟨2026, 11, 2⟩) okt).vergaderingVerzocht (s okt) = true ∧ (b (Datum.nr ⟨2026, 11, 3⟩) okt).vergaderingVerzocht (s okt) = false ∧
    titel7BestuurBesloot (z (Datum.nr ⟨2026, 11, 2⟩)) .verkrijgend (s okt) = false ∧ titel7BestuurBesloot (z (Datum.nr ⟨2026, 11, 3⟩)) .verkrijgend (s okt) = true ∧
    titel7BestuurBesloot { z (Datum.nr ⟨2026, 11, 3⟩) with inhoud := ["iets anders"] } .verkrijgend (s okt) = false ∧ titel7BestuurBesloot { z (Datum.nr ⟨2026, 11, 3⟩) with inhoud := ["plan A"] } .verkrijgend { s okt with voorstel := ["plan A"] } = true ∧
    titel7BestuurBesloot (z (Datum.nr ⟨2026, 11, 3⟩)) .verkrijgend { s okt with voorstel := ["plan A"] } = false ∧
    titel7BestuurBesloot (z (Datum.nr ⟨2026, 11, 3⟩)) .verkrijgend { s okt with aangekondigd := some (okt + 5) } = false := by decide +kernel

/-- **Een moeder kan haar volle dochter overnemen zonder dat er een aandeelhouder aan te pas komt.** Het bestuur van de dochter besluit ook, en hoeft dat plan niet aan te kondigen; alleen de statuten
kunnen dat verbieden. Heeft een ander ook aandelen in de dochter, of is de moeder een stichting, dan kan het bestuur van de dochter het niet. Een vereniging als dochter stemt altijd zelf. -/
theorem art2_331_lid4_dochter : let p (n : Nat) (v : Rechtsvorm) (h : List Nat) : Fusiepartij := { nummer := n, vorm := v, houders := h }; let bv := Rechtsvorm.beslotenVennootschap
    let rol (a b : Fusiepartij) (q : Fusiepartij) := ({ partijen := [a, b], verkrijger := .partij 1 } : Fusie).bestuursrol q; let b : Titel7Bestuursbesluit := { op := 1, voornemenVermeld := false, verzoeken := [⟨8, 0, true⟩] }; let s : Titel7Besluitstand := { nummer := 2, eigenAankondiging := some 0, aangekondigd := some 0 }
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

/-- Art. 2:317, 2:330 en 2:331: deze nv of bv besloot op dag `op` of eerder goed, over het voorstel dat voor alle partijen hetzelfde is (art. 2:317 lid 1, slotzin). Kan het bestuur niet zelf besluiten, dan blijft alleen
de vergadering over: "De artikelen 317 en 330 zijn dan van toepassing" (art. 2:331 lid 3). -/
@[artikel "2:317" 1, artikel "2:330" 1, artikel "2:330" 2, artikel "2:330" 3, artikel "2:331" 3]
def titel7VennootschapBesloot (vorm : Rechtsvorm) (b : Titel7Besluit) (weg : Titel7Besluitweg) (rol : Titel7Bestuursrol) (s : Titel7Besluitstand) (icbe : Bool) (op : Dag) : Bool := match weg with
  | .vergadering w => b.vorm == vorm && b.voorstel == s.voorstel && decide (b.op ≤ op) && titel7VergaderingBesloot { b with stemming := s.stemming b.stemming } w s.aangekondigd icbe && w.notulenInOrde
  | .bestuur d => decide (d.op ≤ op) && titel7BestuurBesloot d rol s

/-- **Of de helft van het kapitaal er is, hangt niet af van aandelen die toch niet kunnen stemmen.** Van de 100 aandelen heeft de bv er 20 zelf. Zijn er 40 in de vergadering, dan is dat de helft, en is een gewone
meerderheid genoeg. Heeft een buitenstaander die 20, dan zijn er twee derden nodig. -/
theorem art2_330_lid1_eigenAandelen : let twee := Datum.nr ⟨2026, 10, 2⟩; let b : Titel7Besluit := { fusieBvBesluit with stemming := { voor := 5, uitgebracht := 9, vertegenwoordigd := 40, geplaatst := 100 } }
    let s (houder : Nat) : Titel7Besluitstand := { nummer := 1, concern := ⟨[⟨1, 100, 0, 0, 100⟩], [{ houder, van := 1, kapitaal := 20 }]⟩, voorstel := ["fusie"], eigenAankondiging := none, aangekondigd := some (Datum.nr ⟨2026, 9, 1⟩) }
    let ok (b : Titel7Besluit) (h : Nat) := titel7VennootschapBesloot .beslotenVennootschap b (.vergadering {}) .geen (s h) false twee
    ok b 1 = true ∧ ok b 7 = false ∧ ok { b with stemming := { b.stemming with vertegenwoordigd := 39 } } 1 = false ∧ ok { b with voorstel := ["plan B"], inhoud := ["plan B"] } 1 = false := by decide +kernel

/-! ## Schadeloosstelling (art. 2:330a) -/

/-- Een aandeelhouder die geld vraagt in plaats van nieuwe aandelen. -/
@[artikel "2:330a" 1]
structure Titel7Uittreder where
  houder : Nat
  /-- De vennootschap waarin hij deze aandelen heeft, en hoeveel. -/
  vennootschap : Nat
  aantal : Nat := 1
  /-- De vennootschap aan wie hij het verzoek deed. -/
  aan : Nat
  /-- Wat hem is betaald. -/
  betaald : Nat := 0
  soort : Titel7Aandeelsoort
  stemdeTegen : Bool := false
  schriftelijk : Bool := true
  /-- De dag waarop de vennootschap hem meedeelde dat hij dit kan vragen, en hoe. -/
  meegedeeldOp : Option Dag
  middelen : List Oproepmiddel := [.brief]
  notering : Notering := .geen
  statutenGeenEmail : Bool := false
  gevraagdOp : Option Dag
  deriving DecidableEq, Repr

/-- Art. 2:330a lid 1, derde volzin: de mededeling telt: zij ging "op dezelfde wijze als de oproeping tot een algemene vergadering". Die wijze is die van de bv (art. 2:223), want alleen een bv kent
deze aandelen. -/
@[artikel "2:330a" 1, artikel "2:223" 1, artikel "2:223" 2]
def Titel7Uittreder.termijnVanaf (u : Titel7Uittreder) : Option Dag := if art2_223_goedOpgeroepen u.notering u.statutenGeenEmail none u.middelen then u.meegedeeldOp else none

/-- Art. 2:330a lid 1: hij vroeg geldig om schadeloosstelling: hij kan het, deed het schriftelijk en "aan de vennootschap" waarin hij de aandelen heeft, en "binnen één maand nadat" de vennootschap het hem had meegedeeld. -/
@[artikel "2:330a" 1]
def Titel7Uittreder.verzoekGeldig (u : Titel7Uittreder) (toekenner : Rechtsvorm) : Bool :=
  u.soort.kanUittreden toekenner u.stemdeTegen && u.schriftelijk && u.aan == u.vennootschap && u.gevraagdOp.any fun g => u.termijnVanaf.all fun m => (AlgemeneTermijnenwet.einddag m (.maanden 1)).any (g ≤ ·)

/-- Art. 2:330a lid 3, tweede volzin: zijn aandelen "vervallen op het moment waarop de fusie van kracht wordt". -/
@[artikel "2:330a" 3]
def Titel7Uittreder.vervalt (u : Titel7Uittreder) (toekenner : Rechtsvorm) (vanKracht : Dag) : Bool := u.verzoekGeldig toekenner && u.gevraagdOp.any (· < vanKracht)

/-- **Na een brief van 1 september 2026 kan een stemloze aandeelhouder tot en met 1 oktober geld vragen; na een brief van 31 januari 2028 tot en met 29 februari.** Zonder brief, of met een advertentie in de
krant, loopt er geen termijn. Het moet op schrift, en aan zijn eigen vennootschap: een brief aan de verkrijger of aan een ander telt niet. Bij een fusie tot een bv kan het niet. -/
theorem art2_330a_lid1_maand : let d := Datum.nr ⟨2026, 9, 1⟩; let nv := Rechtsvorm.naamlozeVennootschap; let u (m g : Dag) : Titel7Uittreder := { houder := 9, vennootschap := 2, aan := 2, soort := .stemrechtloos, meegedeeldOp := some m, gevraagdOp := some g }
    (u d (Datum.nr ⟨2026, 10, 1⟩)).verzoekGeldig nv = true ∧ (u d (Datum.nr ⟨2026, 10, 2⟩)).verzoekGeldig nv = false ∧ (u (Datum.nr ⟨2028, 1, 31⟩) (Datum.nr ⟨2028, 2, 29⟩)).verzoekGeldig nv = true ∧
    (u (Datum.nr ⟨2028, 1, 31⟩) (Datum.nr ⟨2028, 3, 1⟩)).verzoekGeldig nv = false ∧ (u d d).verzoekGeldig .beslotenVennootschap = false ∧ { u d (d + 90) with meegedeeldOp := none }.verzoekGeldig nv = true ∧
    { u d (d + 90) with middelen := [.landelijkDagblad] }.verzoekGeldig nv = true ∧ { u d (d + 90) with middelen := [.email true true true] }.verzoekGeldig nv = false ∧
    { u d (d + 90) with middelen := [.email true true true], statutenGeenEmail := true }.verzoekGeldig nv = true ∧ { u d (d + 90) with notering := .gereglementeerdeMarkt }.verzoekGeldig nv = true ∧
    { u d d with schriftelijk := false }.verzoekGeldig nv = false ∧ { u d d with aan := 1 }.verzoekGeldig nv = false ∧ { u d d with aan := 7 }.verzoekGeldig nv = false ∧ { u d d with gevraagdOp := none }.verzoekGeldig nv = false ∧
    { u d d with soort := .winstrechtloos }.verzoekGeldig nv = false ∧ { u d d with soort := .winstrechtloos, stemdeTegen := true }.verzoekGeldig nv = true ∧
    (u d (d + 10)).vervalt nv (d + 11) = true ∧ (u d (d + 10)).vervalt nv (d + 10) = false ∧ (u d (d + 40)).vervalt nv (d + 90) = false := by decide +kernel

/-- **Bij een fusie tot nv moet wie geen winst krijgt tegenstemmen, bij een omzetting in een nv is niet instemmen genoeg** (art. 2:181 lid 3). -/
theorem art2_330a_naastOmzetting : let d := Datum.nr ⟨2026, 9, 1⟩; let nv := Rechtsvorm.naamlozeVennootschap; let u : Titel7Uittreder := { houder := 9, vennootschap := 2, aan := 2, soort := .winstrechtloos, meegedeeldOp := some d, gevraagdOp := some d }
    u.verzoekGeldig nv = false ∧ ({ besluit := d, meegedeeld := some d, gevraagd := some d, zonderStemOfWinst := true } : Omzettingshouder).schadeloosstelling nv = true := by decide +kernel

/-- Art. 2:330a lid 2, tweede volzin: op het bericht van de deskundigen "artikel 314 lid 2 van toepassing is": het ligt bij de stukken van deze neerlegging op kantoor. Zonder deskundigen is er geen bericht. -/
@[artikel "2:330a" 2, artikel "2:314" 2]
def Titel7Waardebepaling.berichtLigt (w : Titel7Waardebepaling) (n : Titel7Neerlegging) : Bool := w.onafhankelijk.isEmpty || (n.kantoorGoed && w.berichtOpKantoor)

/-- **Onafhankelijke deskundigen bepalen wat de aandelen waard zijn, tenzij de statuten zelf een duidelijke rekenregel hebben.** Hun bericht ligt bij de andere stukken op kantoor, en hebben de
statuten eigen waarderingsregels, dan volgen zij die. -/
theorem art2_330a_lid2_bedrag : let d := Datum.nr ⟨2026, 9, 1⟩; let w : Titel7Waardebepaling := { bedragDeskundigen := 800 }; let n : Titel7Neerlegging := { registerOp := d, bijRegister := [], kantoorOp := some d, plaats := .kantoor }
    w.bedrag = some 800 ∧ { w with onafhankelijk := [true, false] }.bedrag = none ∧ { w with schriftelijkBericht := false }.bedrag = none ∧ { w with eigenBepalingenGevolgd := some false }.bedrag = none ∧
    { w with eigenBepalingenGevolgd := some true }.bedrag = some 800 ∧ { w with onafhankelijk := [] }.bedrag = none ∧ { w with onafhankelijk := [], maatstaf := some 750 }.bedrag = some 750 ∧ { w with maatstaf := some 750 }.bedrag = some 800 ∧
    w.berichtLigt n = true ∧ { w with berichtOpKantoor := false }.berichtLigt n = false ∧ w.berichtLigt { n with kantoorOp := none } = false ∧ { w with onafhankelijk := [], berichtOpKantoor := false }.berichtLigt n = true := by decide +kernel

/-- **Het bedrag wordt bij een fusie net zo vastgesteld als bij een omzetting** (art. 2:181 lid 4). Alleen ligt het bericht van de deskundigen hier op kantoor, en gaat het daar met de oproeping mee. -/
theorem art2_330a_lid2_alsOmzetting (w : Titel7Waardebepaling) (n : Titel7Neerlegging) (ho : w.onafhankelijk.all id = true) (hs : w.schriftelijkBericht = true) :
    (w.bedrag.isSome && w.berichtLigt n) = art2_181_lid4_bedrag true (!w.onafhankelijk.isEmpty) (n.kantoorGoed && w.berichtOpKantoor) w.eigenBepalingenGevolgd w.maatstaf.isSome := by
  simp only [Titel7Waardebepaling.bedrag, Titel7Waardebepaling.berichtLigt, art2_181_lid4_bedrag, ho, hs]
  cases w.onafhankelijk.isEmpty <;> cases n.kantoorGoed <;> cases w.berichtOpKantoor <;> cases w.eigenBepalingenGevolgd.getD true <;> simp

/-- Art. 2:330a lid 1 en 2: wat er op dag `op` aan schadeloosstelling verschuldigd is, met wat is betaald: één vordering voor elk geldig verzoek van een houder in een verdwijnende vennootschap, van zijn aantal aandelen maal het
vastgestelde bedrag per aandeel. `none`: dat bedrag staat niet vast. -/
@[artikel "2:330a" 1, artikel "2:330a" 2]
def Fusie.schadeloosstellingen (f : Fusie) (t : Fusietoekenning) (a : Titel7Aandelenfeiten) (us : List Titel7Uittreder) (op : Dag) : List (Option Nat × Nat) :=
  (us.filter fun u => f.verdwijnend.any (·.nummer == u.vennootschap) && (f.toekennersvorm t).any u.verzoekGeldig && u.gevraagdOp.any (· ≤ op)).map fun u =>
    (((a.groepen.find? fun g => g.vennootschap == u.vennootschap && g.soort == u.soort).bind (·.perAandeel)).map (u.aantal * ·), u.betaald)

/-- **Wie geldig om geld vroeg, heeft een vordering, of iemand die nu opschrijft of niet.** Tien aandelen van 50 zijn 500. Een ongeldig verzoek, een verzoek van na de akte en aandelen in de verkrijger tellen niet. Is er per
aandeel niets vastgesteld, dan blijft de vordering open. -/
theorem art2_330a_lid1_2_vordering : let d := Datum.nr ⟨2026, 9, 1⟩; let f : Fusie := { partijen := [{ nummer := 1, vorm := .naamlozeVennootschap, houders := [8] }, { nummer := 2, vorm := .beslotenVennootschap, houders := [9] }], verkrijger := .partij 1 }
    let u : Titel7Uittreder := { houder := 9, vennootschap := 2, aantal := 10, aan := 2, betaald := 30, soort := .stemrechtloos, meegedeeldOp := some d, gevraagdOp := some (d + 5) }; let g := fusieAandelengroep
    let v (gs : List Titel7Aandelengroep) (us : List Titel7Uittreder) (op : Dag) := f.schadeloosstellingen .verkrijger { groepen := gs } us op
    v [g .winstrechtloos 5 7, g .stemrechtloos 10 50] [u] (d + 5) = [(some 500, 30)] ∧ v [g .stemrechtloos 10 50] [u] (d + 4) = [] ∧ v [g .stemrechtloos 10 50] [{ u with aan := 1 }] (d + 5) = [] ∧
    v [g .stemrechtloos 10 50] [{ u with vennootschap := 1, aan := 1 }] (d + 5) = [] ∧ v [{ g .stemrechtloos 10 50 with waarde := none }] [u] (d + 5) = [(none, 30)] ∧ v [{ g .stemrechtloos 10 50 with vennootschap := 3 }] [u] (d + 5) = [(none, 30)] ∧
    ({ f with verkrijger := .partij 2 } : Fusie).schadeloosstellingen .verkrijger { groepen := [g .stemrechtloos 10 50] } [u] (d + 5) = [] := by decide +kernel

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
  weg : Titel7Besluitweg := .vergadering {}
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
kan het niet. Zij moet een nv of bv zijn en mag niet failliet zijn. -/
theorem art2_333a_lid2_moeder : let bv := Rechtsvorm.beslotenVennootschap; let groepVan (n : Nat) : Option Nat := if n == 9 then some 2 else if n == 8 then none else some 1
    let f (h : List Nat) : Fusie := { partijen := [{ nummer := 1, vorm := bv, houders := h }, { nummer := 2, vorm := bv, houders := [9] }], verkrijger := .partij 1 }; let p : Fusiepartij := { nummer := 5, vorm := bv, houders := [4] }
    let ok (h : List Nat) := (f h).viaGroepMag (.groepsmaatschappij p) ⟨[], []⟩ groepVan; let met (p : Fusiepartij) := (f [5]).viaGroepMag (.groepsmaatschappij p) ⟨[], []⟩ groepVan
    ok [5] = true ∧ ok [5, 6] = true ∧ ok [5, 9] = false ∧ ok [5, 8] = false ∧ ok [6] = false ∧ ok [5, 6, 7] = false ∧ ok [] = false ∧
    (f [5]).viaGroepMag (.groepsmaatschappij p) ⟨[], []⟩ (fun _ => none) = false ∧ met { p with vorm := .naamlozeVennootschap } = true ∧ met { p with vorm := .stichting } = false ∧ met { p with toestand := { insolventie := .faillissement } } = false ∧
    met { p with toestand := { insolventie := .surseance } } = false ∧ met { p with toestand := { ontbonden := true } } = true ∧ met { p with toestand := { ontbonden := true, uitkeringUitVereffening := true } } = false ∧
    (f [2]).viaGroepMag (.groepsmaatschappij { p with nummer := 2 }) ⟨[], []⟩ groepVan = false ∧ (f [5]).viaGroepMag .verkrijger ⟨[], []⟩ groepVan = false ∧
    { f [5] with partijen := [{ nummer := 1, vorm := .stichting }, { nummer := 2, vorm := bv, houders := [1] }] }.viaGroepMag (.groepsmaatschappij p) ⟨[], [{ houder := 5, van := 1 }]⟩ groepVan = false := by decide

/-- **Heeft de verkrijger een paar eigen aandelen, dan staat dat haar moeder niet in de weg.** Dat geldt ook voor aandelen bij een dochter van de verkrijger (60 van de 100 stemmen), maar niet bij een bedrijf dat net geen
dochter is. Statutair stemloze aandelen bij een ander tellen wel, en dan heeft de moeder niet alles. Wat een ander voor de moeder houdt, is van haar; wat zij voor een ander houdt, niet. -/
theorem art2_333a_lid2_stemloos (b : Bool) : let bv := Rechtsvorm.beslotenVennootschap; let f (h : List Nat) : Fusie := { partijen := [{ nummer := 1, vorm := bv, houders := h }, { nummer := 2, vorm := bv, houders := [9] }], verkrijger := .partij 1 }
    let c (stemmen : Nat) (bs : List Belang) : Concern := ⟨[⟨3, 100, 0, 0, 0⟩], { houder := 1, van := 3, stemmen } :: bs⟩; let groepVan (n : Nat) : Option Nat := if n == 8 then none else some 1
    let ok (h : List Nat) (stemmen : Nat) (bs : List Belang) := (f h).viaGroepMag (fusieMoeder bv) (c stemmen bs) groepVan; let a (stem : StemrechtVoorTelling) : Belang := { houder := 8, van := 1, stemrecht := stem }
    ok [5, 1] 0 [] = true ∧ ok [5, 1, 6] 0 [] = true ∧ ok [5, 3, 6] 60 [] = true ∧ ok [5, 3, 6] 50 [] = false ∧ ok [1] 0 [] = false ∧
    ok [5, 8] 0 [a .wettelijkStemloos] = true ∧ ok [5, 8] 0 [a .statutairStemloosBv] = false ∧ ok [5, 8] 0 [a .stemgerechtigd] = false ∧
    ok [8] 0 [{ houder := 8, van := 1, houding := .voorRekeningVan 5 b }] = true ∧ ok [5] 0 [{ houder := 5, van := 1, houding := .voorRekeningVan 8 b }] = false ∧
    ok [5, 6] 0 [{ houder := 6, van := 1, houding := .voorRekeningVan 1 b }] = false := by cases b <;> decide

/-! ## Wat de fusie met de aandelen doet (art. 2:311 lid 2) -/

/-- De uitkomst van art. 2:330a lid 3, 2:333 lid 2 en 2:333a lid 1 voor de aandelen van één houder in een verdwijnende vennootschap. Hiermee rekenen `Fusie.opvolging` (art. 2:311 lid 2) en
`art2_313_toelichtingNodig` (art. 2:313 lid 3). `uittreder`: zijn verzoek om schadeloosstelling. Dat zijn aandelen volgens art. 2:325 lid 4 vervallen, volgt daar uit wie hij is (`Fusie.vervaltDoor325`). Art. 2:333h lid 2 hoort bij
afdeling 3A. -/
@[artikel "2:311" 2, artikel "2:330a" 3, artikel "2:333" 2, artikel "2:333a" 1]
def Fusie.uitkomst (f : Fusie) (t : Fusietoekenning) (c : Concern) (uittreder : Option Titel7Uittreder) (vanKracht : Dag) : FusieBijzondereUitkomst :=
  { vervaltDoor330a := f.afdeling3 t c .schadeloosstelling330a && uittreder.any fun u => (f.toekennersvorm t).any (u.vervalt · vanKracht)
    inEenHand333 := f.inEenHand t c
    groepsmaatschappij333a := (f.groep t).map (·.nummer) }

/-- **Wie in de verdwenen bv aandeelhouder was, wordt het in de bv die blijft of in haar moeder, als die de aandelen geeft.** Aandelen die de verkrijger al had, aandelen van wie geld vroeg, en
aandelen in een volle dochter verdwijnen gewoon. Zijn beide bv's van één persoon en komen er geen aandelen bij, dan houdt hij wat hij had. -/
theorem art2_311_lid2_metAfdeling3 : let nv (n h : Nat) : Fusiepartij := { nummer := n, vorm := .naamlozeVennootschap, houders := [h] }; let bv (h : List Nat) : Fusiepartij := { nummer := 2, vorm := .beslotenVennootschap, houders := h }; let d := Datum.nr ⟨2026, 9, 1⟩
    let f (h : List Nat) : Fusie := { partijen := [nv 1 8, bv h], verkrijger := .partij 1 }; let u : Titel7Uittreder := { houder := 9, vennootschap := 2, aan := 2, soort := .stemrechtloos, meegedeeldOp := some d, gevraagdOp := some (d + 5) }
    let na (t : Fusietoekenning) (c : Concern) (h : List Nat) (houder : Nat) (hd : Aandeelhouding) (u : Option Titel7Uittreder) := (f h).opvolging { inRechtspersoon := 2, houder, houding := hd, aandelen := some (3, 1, 1), uitkomst := (f h).uitkomst t c u (d + 40) }
    let b : Concern := ⟨[], [{ houder := 9, van := 1 }, { houder := 9, van := 2 }]⟩; let l : Concern := ⟨[], []⟩; let zusters : Fusie := { partijen := [nv 1 9, bv [9]], verkrijger := .partij 1 }
    let z (t : Fusietoekenning) := zusters.opvolging { inRechtspersoon := 2, houder := 9, aandelen := some (3, 1, 1), uitkomst := zusters.uitkomst t l none (d + 40) }
    na .verkrijger l [9] 9 .eigenRekening none = .lidOfAandeelhouderVan 1 ∧ na (fusieMoeder .naamlozeVennootschap) l [9] 9 .eigenRekening none = .lidOfAandeelhouderVan 5 ∧
    na .verkrijger l [1, 9] 1 .eigenRekening none = .niets ∧ na .verkrijger l [6, 9] 6 (.voorRekeningVan 1 true) none = .niets ∧ na .verkrijger l [1, 9] 9 .eigenRekening none = .lidOfAandeelhouderVan 1 ∧
    na .verkrijger l [9] 9 .eigenRekening (some u) = .niets ∧ na .verkrijger l [9] 9 .eigenRekening (some { u with gevraagdOp := some (d + 40) }) = .lidOfAandeelhouderVan 1 ∧
    na (fusieMoeder .beslotenVennootschap) l [9] 9 .eigenRekening (some u) = .lidOfAandeelhouderVan 5 ∧ na .geen b [9] 9 .eigenRekening none = .lidOfAandeelhouderVan 1 ∧ z .geen = .niets ∧ z .verkrijger = .lidOfAandeelhouderVan 1 ∧ na .verkrijger b [9] 9 .eigenRekening none = .lidOfAandeelhouderVan 1 ∧
    na .verkrijger l [1] 1 .eigenRekening none = .niets ∧ (zusters.uitkomst .geen l none d).inEenHand333 = true ∧ ((f [9]).uitkomst .geen b none d).inEenHand333 = false := by decide +kernel

/-- **Geeft een groepsmaatschappij de aandelen, dan wordt niemand aandeelhouder van de verkrijger zelf** (art. 2:333a lid 1, tweede volzin), welke aandelen hij ook had. -/
theorem art2_333a_lid1_nietVanVerkrijger (f : Fusie) (t : Fusietoekenning) (g : Fusiepartij) (hg : f.groep t = some g) (c : Concern) (u : Option Titel7Uittreder) (d : Dag)
    (b : Fusiebelang) (hb : b.uitkomst = f.uitkomst t c u d) (n : Nat) (hn : f.opvolging b = .lidOfAandeelhouderVan n) : n = g.nummer := by
  have hg : b.uitkomst.groepsmaatschappij333a = some g.nummer := by rw [hb]; simp [Fusie.uitkomst, hg]
  simp only [Fusie.opvolging, hg, Option.getD_some] at hn
  split at hn
  · cases hn
  · split at hn
    · cases hn
    · injection hn with h; exact h.symm

/-- Art. 2:311 lid 2: er mogen "geen aandelen" worden toegekend: geen enkele houder in een verdwijnende partij wordt aandeelhouder. Dat kan alleen in de gevallen die dat lid noemt: de verkrijger heeft alles al, alles is van één
persoon, het aandeel is van of voor een fuserende vennootschap, de houder vroeg schadeloosstelling, of hij heeft te weinig voor één aandeel. `ruil`: per belang het aantal aandelen en de ruilverhouding, zoals in
`Fusiebelang.aandelen`. Wie de houders zijn, moet bekend zijn. -/
@[artikel "2:311" 2, artikel "2:333" 2]
def Fusie.geenToekenningMag (f : Fusie) (c : Concern) (us : List Titel7Uittreder) (ruil : Belang → Option (Nat × Nat × Nat)) (vanKracht : Dag) : Bool :=
  f.verdwijnend.all (!·.houders.isEmpty) && (f.alleBezit c).all fun b => !f.verdwijnend.any (·.nummer == b.van) ||
    f.opvolging { inRechtspersoon := b.van, houder := b.houder, houding := b.houding, aandelen := ruil b, uitkomst := f.uitkomst .geen c (us.find? fun u => u.houder == b.houder && u.vennootschap == b.van && (u.soort == .stemrechtloos) == (b.stemrecht == .statutairStemloosBv)) vanKracht } == .niets

/-- **Twee vreemde bv's kunnen niet afspreken dat de aandeelhouders van de ene niets krijgen.** Het kan wel als beide van dezelfde persoon zijn, als de verkrijger alles al had, als zij of een stroman voor haar de aandelen heeft, als iedereen
geld vroeg, of als niemand genoeg heeft voor één nieuw aandeel. Krijgt er één wel recht op aandelen, dan kan het niet. -/
theorem art2_311_lid2_geenToekenning : let d := Datum.nr ⟨2026, 9, 1⟩; let f (v : Rechtsvorm) (een twee : List Nat) : Fusie := { partijen := [{ nummer := 1, vorm := v, houders := een }, { nummer := 2, vorm := .beslotenVennootschap, houders := twee }], verkrijger := .partij 1 }
    let bv := Rechtsvorm.beslotenVennootschap; let nv := Rechtsvorm.naamlozeVennootschap; let l : Concern := ⟨[], []⟩; let u : Titel7Uittreder := { houder := 9, vennootschap := 2, aan := 2, soort := .stemrechtloos, meegedeeldOp := some d, gevraagdOp := some d }
    let mag (f : Fusie) (c : Concern) (us : List Titel7Uittreder) (ruil : Option (Nat × Nat × Nat)) := f.geenToekenningMag c us (fun _ => ruil) (d + 40); let stemloos : Belang := { houder := 9, van := 2, stemrecht := .statutairStemloosBv }
    mag (f bv [8] [9]) l [] none = false ∧ mag (f bv [9] [9]) l [] none = true ∧ mag (f bv [8] [1]) l [] none = true ∧ mag (f bv [8] [1, 6]) ⟨[], [{ houder := 6, van := 2, houding := .voorRekeningVan 1 true }]⟩ [] none = true ∧
    mag (f bv [8] [1, 6]) l [] none = false ∧ mag (f bv [8] []) l [] none = false ∧ mag (f .stichting [] [1]) l [] none = true ∧
    mag (f nv [8] [9]) ⟨[], [stemloos]⟩ [u] none = true ∧ mag (f nv [8] [9]) ⟨[], [stemloos]⟩ [{ u with aan := 1 }] none = false ∧ mag (f nv [8] [9]) ⟨[], [stemloos]⟩ [{ u with houder := 7 }] none = false ∧
    mag (f nv [8] [9]) ⟨[], [stemloos]⟩ [{ u with vennootschap := 1, aan := 1 }] none = false ∧ mag (f nv [8] [9]) ⟨[], [stemloos, { houder := 9, van := 2 }]⟩ [u] none = false ∧
    mag (f nv [8] [9, 7]) ⟨[], [stemloos]⟩ [u] none = false ∧ mag (f bv [8] [9]) l [] (some (2, 1, 3)) = true ∧ mag (f bv [8] [9]) l [] (some (3, 1, 3)) = false := by decide +kernel

/-! ## De hele weg naar de akte (art. 2:318 met afdeling 3) -/

/-- De weg naar de akte als er een nv of bv meedoet. -/
@[artikel "2:324", artikel "2:330a" 3]
structure FusieVennootschapstraject where
  /-- Alles van afdeling 2, met per partij de toelichting en het besluit van haar vergadering. Kent een groepsmaatschappij de aandelen toe, dan staan zij ook in de rondes en bij wie het voorstel opstelde en tekende (als laatste). -/
  basis : Fusietraject
  toekenning : Fusietoekenning := .verkrijger
  /-- Wat de houders van de partijen hebben en hoe, en wie hogerop de aandelen heeft (`Fusie.alleBezit`). -/
  concern : Concern := ⟨[], []⟩
  aandelen : Titel7Aandelenfeiten := {}
  /-- Wat het voorstel daarover vermeldt (art. 2:326). -/
  overAandelen : List Titel7Aandelenvermelding := []
  /-- Waar de aandelen en de certificaten van een vennootschap worden verhandeld. -/
  genoteerd : Nat → Notering × Notering := fun _ => (.geen, .geen)
  /-- Per belang het aantal aandelen en de ruilverhouding (art. 2:311 lid 2). -/
  ruil : Belang → Option (Nat × Nat × Nat) := fun _ => none
  accountants : List Titel7Accountant := []
  vermogens : List Titel7EigenVermogen := []
  gedeeldeAccountant : Option Titel7Gedeeldeaccountant := none
  /-- Wie ermee instemde dat art. 2:328 lid 1, eerste volzin, en lid 2 niet gelden (lid 6). -/
  zonderAccountant : List Nat := []
  /-- Welke accountantsstukken een partij in een ronde (de eerste is 0) bij het register en op kantoor neerlegde. -/
  accountantsstukken : Nat → Nat → List Titel7Accountantsstuk × List Titel7Accountantsstuk := fun _ _ => ([], [])
  /-- Hoe elke nv of bv besluit; bij een andere partij of de notulen van haar vergadering notarieel zijn. -/
  weg : Nat → Titel7Besluitweg := fun _ => .vergadering {}
  /-- De groepsmaatschappij, als die de aandelen toekent. -/
  moeder : Option Fusiemoeder := none
  /-- Alle verzoeken om schadeloosstelling. Welke gelden en voor hoeveel, volgt daaruit (`Fusie.schadeloosstellingen`). -/
  uittreders : List Titel7Uittreder := []
  /-- De vennootschappen die besloten dat de verkrijger die moet voldoen. -/
  verkrijgerVoldoet : List Nat := []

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
  (t.basis.fusie.fuserend t.toekenning).any fun p => p.nummer == n && t.basis.fusie.toelichtingNodig t.toekenning t.concern p (t.basis.toelichting n).bijzonderGerechtigden t.basis.zonderToelichting

/-- Art. 2:313, 2:327 en 2:314 lid 2: elk bestuur dat een toelichting moet geven, deed dat volledig, en zij ligt bij de stukken van de laatste ronde. -/
@[artikel "2:313" 1, artikel "2:327", artikel "2:314" 2]
def FusieVennootschapstraject.toelichtingenInOrde (t : FusieVennootschapstraject) : Bool := (t.basis.fusie.fuserend t.toekenning).all fun p =>
  t.basis.fusie.toelichtingMetRuil t.toekenning t.concern p (t.basis.toelichting p.nummer) t.basis.zonderToelichting &&
    (!t.toelichtingNodig p.nummer || (t.basis.rondes.getLast?.bind (titel7RondeVan · p.nummer)).any (·.cijfers.toelichting))

/-- Art. 2:312, 2:326 en 2:330a lid 2: het voorstel heeft een inhoud en is in orde, en het bericht van de deskundigen over de schadeloosstelling die erin staat, ligt op kantoor. -/
@[artikel "2:312" 1, artikel "2:326", artikel "2:330a" 2]
def FusieVennootschapstraject.voorstelInOrde (t : FusieVennootschapstraject) : Bool :=
  let f := t.basis.fusie; let v := t.basis.voorstel
  !v.inhoud.isEmpty && f.voorstelMetAandelen t.toekenning t.concern v.feiten t.aandelen v.opgesteldDoor v.vermeldingen t.overAandelen v.ondertekening &&
    (!f.afdeling3 t.toekenning t.concern .voorstel326 || (t.aandelen.groepen.filter fun g => (f.toekennersvorm t.toekenning).any (g.soort.kanUittreden · true)).all fun g => g.waarde.any fun w =>
      (t.basis.rondes.getLast?.bind (titel7RondeVan · g.vennootschap)).any fun r => w.berichtLigt r.neerlegging)

/-- Art. 2:328 lid 5: elke fuserende rechtspersoon legde de stukken van de accountants neer: in een van de rondes alles, en na een wijziging van het voorstel in de laatste ronde opnieuw de verklaringen. -/
@[artikel "2:328" 5, artikel "2:314" 5]
def FusieVennootschapstraject.accountantsstukkenLiggen (t : FusieVennootschapstraject) : Bool :=
  let f := t.basis.fusie; let rondes := t.basis.rondes
  let nodig := titel7Accountantsstukken ((f.vennootschappen t.toekenning).map fun n => (n, t.toelichtingNodig n)) (f.zonderRuilonderzoek t.toekenning t.zonderAccountant) (f.dekkingsverklaringNodig t.toekenning)
  (f.fuserend t.toekenning).all fun p =>
    let ligt (i : Nat) (gewijzigd : Bool) := (rondes[i]?.bind (titel7RondeVan · p.nummer)).any fun r =>
      titel7AccountantsstukkenNeergelegd (nodig gewijzigd) (t.accountantsstukken i p.nummer).1 (t.accountantsstukken i p.nummer).2 r.neerlegging p.vorm r.aankondiging
    (List.range rondes.length).any (ligt · false) && ligt (rondes.length - 1) true

/-- Art. 2:328: de accountants deden wat nodig is, mochten worden aangewezen, en hun stukken liggen er. Niet in de gevallen van art. 2:333. -/
@[artikel "2:328" 1, artikel "2:328" 2, artikel "2:328" 3, artikel "2:328" 5, artikel "2:333" 1]
def FusieVennootschapstraject.accountantsInOrde (t : FusieVennootschapstraject) : Bool :=
  let f := t.basis.fusie
  !f.afdeling3 t.toekenning t.concern .accountant328 || (f.accountantInOrde t.toekenning t.concern t.aandelen t.accountants t.vermogens t.zonderAccountant t.toelichtingNodig &&
    titel7ZelfdeAccountantMag f.partijvormen t.accountants t.gedeeldeAccountant && t.accountantsstukkenLiggen)

/-- Art. 2:325 lid 1–3 en 2:311 lid 2: koersafspraken, bijbetaling en intrekking mogen, en als niemand aandelen krijgt, mag dat ook. -/
@[artikel "2:325" 1, artikel "2:325" 2, artikel "2:325" 3, artikel "2:311" 2]
def FusieVennootschapstraject.ruilInOrde (t : FusieVennootschapstraject) (op : Dag) : Bool :=
  let f := t.basis.fusie
  !f.afdeling3 t.toekenning t.concern .ruilverhouding325 || (f.ruilMag t.toekenning t.concern t.aandelen t.genoteerd (titel7VanKracht op) &&
    (t.toekenning != .geen || f.geenToekenningMag t.concern t.uittreders t.ruil (titel7VanKracht op)))

/-- Art. 2:330a lid 3: elke schadeloosstelling waarom geldig is gevraagd, is betaald, of de verkrijger moet haar voldoen. -/
@[artikel "2:330a" 3]
def FusieVennootschapstraject.schadeloosgesteld (t : FusieVennootschapstraject) (op : Dag) : Bool :=
  let f := t.basis.fusie
  !f.afdeling3 t.toekenning t.concern .schadeloosstelling330a || titel7NotarisMagPasseren (f.schadeloosstellingen t.toekenning t.aandelen t.uittreders op) (f.vennootschappen t.toekenning) t.verkrijgerVoldoet

/-- Art. 2:318 lid 1 en 2 met afdeling 3: de akte mag op deze dag worden verleden: alles van afdeling 2, met alle stukken van art. 2:314 (ook bij een groepsmaatschappij) en de toelichting van art. 2:313, en alles van afdeling 3 dat art. 2:333 niet uitschakelt. -/
@[artikel "2:318" 1, artikel "2:318" 2, artikel "2:330a" 3, artikel "2:333a" 2]
def FusieVennootschapstraject.akteMag (t : FusieVennootschapstraject) (op : Dag) : Bool :=
  t.basis.fusie.toegestaan && t.groepInOrde op && t.voorstelInOrde && t.metGroep.stukkenLiggen && t.toelichtingenInOrde && t.accountantsInOrde && t.ruilInOrde op && t.basis.fusie.partijen.all (t.besloten · op) && t.schadeloosgesteld op &&
    titel7AkteMag t.metGroep.aangekondigd t.basis.verzetten op

/-- Een volledige toelichting, met één methode. -/
def fusieToelichting : Fusietoelichting :=
  { schriftelijk := true, onderdelen := [.redenen, .gevolgenWerkzaamheden, .juridisch, .economisch, .sociaal], methoden := ["beurswaarde"], overRuil := titel7Ruilmededelingen ["beurswaarde"] false }

/-- Bv 1 neemt bv 2 over, met alles wat afdeling 3 vraagt. De accountants zijn 71 en 72. -/
def fusieVennootschapsvoorbeeld : FusieVennootschapstraject :=
  { basis := { fusieVoorbeeldtraject with toelichting := fun _ => fusieToelichting }
    aandelen := { nominaalToegekend := 10000, nominaalGestort := 10000 }
    overAandelen := [.ruilverhouding, .winstVanaf 1, .winstMate 1]
    accountants := [{ partij := 1, persoon := 71 }, { partij := 2, persoon := 72 }]
    accountantsstukken := fun _ _ => ([.verklaring 1, .verklaring 2], [.verklaring 1, .verslag 1, .verklaring 2, .verslag 2]) }

/-- Bv 1 neemt bv 2 over en haar moeder, bv 5, geeft de aandelen. -/
def fusieGroepstraject : FusieVennootschapstraject :=
  let ronde (n : Nat) := let r := titel7Voorbeeldronde n (Datum.nr ⟨2026, 9, 1⟩); { r with neerlegging := { r.neerlegging with opKantoor := .toelichting 5 :: r.neerlegging.opKantoor } }
  let handtekening : Titel7Ondertekening := ⟨[4], [(4, .gezet)], none⟩
  { fusieVennootschapsvoorbeeld with
    basis := { fusieVoorbeeldtraject with
      fusie := fusieGroepsvoorbeeld
      toelichting := fun _ => fusieToelichting
      voorstel := { feiten := {}, inhoud := ["fusie"], opgesteldDoor := [1, 2, 5], vermeldingen := .rechtsvormNaamEnZetel 5 :: fusieVoorbeeld.vermeldingen {}, ondertekening := [handtekening, handtekening, handtekening] }
      rondes := [[ronde 1, ronde 2, ronde 5]] }
    toekenning := fusieMoeder .beslotenVennootschap
    overAandelen := [.ruilverhouding, .winstVanaf 5, .winstMate 5, .statutenNu 5, .statutenNaFusie 5, .bestuurNaFusie 5, .goodwill 5, .uitkeerbareReserves 5]
    accountants := [{ partij := 1, persoon := 71 }, { partij := 2, persoon := 72 }, { partij := 5, persoon := 75 }]
    accountantsstukken := fun _ _ => ([.verklaring 1, .verklaring 2, .verklaring 5], [.verklaring 1, .verslag 1, .verklaring 2, .verslag 2, .verklaring 5, .verslag 5])
    moeder := some { besluit := fusieBvBesluit, groepVan := fun _ => some 1 } }

/-- **Een bv neemt haar volle dochter over met twee bestuursbesluiten, en een maand en een dag na de aankondiging kan de notaris de akte maken.** Vraagt vijf procent op tijd om een vergadering, dan moet die
er komen, met een besluit dat aan art. 2:317 en 2:330 voldoet. Is de dochter niet helemaal van de verkrijger, dan moet de vergadering van de dochter zelf besluiten. -/
theorem art2_331_heleWeg : let twee := Datum.nr ⟨2026, 10, 2⟩; let p (n h : Nat) : Fusiepartij := { nummer := n, vorm := .beslotenVennootschap, houders := [h] }; let b : Titel7Bestuursbesluit := { op := twee, inhoud := ["fusie"] }
    let v := fusieVennootschapsvoorbeeld; let t (h : Nat) (a d : Titel7Besluitweg) : FusieVennootschapstraject := { v with basis := { v.basis with fusie := { partijen := [p 1 8, p 2 h], verkrijger := .partij 1 } }, weg := fun n => if n == 1 then a else d, concern := ⟨[⟨1, 100, 0, 0, 100⟩], [{ houder := 8, van := 1, kapitaal := 5 }]⟩ }
    let gestuit (d : Dag) : Titel7Besluitweg := .bestuur { b with verzoeken := [⟨8, d, true⟩] }
    (t 1 (.bestuur b) (.bestuur b)).akteMag twee = true ∧ (t 1 (.bestuur b) (.bestuur b)).akteMag (twee - 1) = false ∧ (t 1 (gestuit (twee - 1)) (.bestuur b)).akteMag twee = false ∧ (t 1 (gestuit twee) (.bestuur b)).akteMag twee = true ∧
    (t 1 (.vergadering {}) (.bestuur b)).akteMag twee = true ∧
    (t 9 (.bestuur b) (.bestuur b)).akteMag twee = false ∧ (t 9 (.bestuur b) (.vergadering {})).akteMag twee = true ∧ (t 1 (.bestuur { b with op := twee + 1 }) (.bestuur b)).akteMag twee = false ∧
    (t 9 (.vergadering { notulenNotarieel := false }) (.vergadering {})).akteMag twee = false ∧ (t 9 (.vergadering { groepen := [{}] }) (.vergadering {})).akteMag twee = false := by decide +kernel

/-- **Vergeet een van de partijen iets uit afdeling 3, dan kan de akte niet.** Dat geldt voor de ruilverhouding in het voorstel, de toelichting en de mededelingen daarin, de accountant, zijn stukken, de bijbetaling, de prijs op de
beurs en de intrekking van aandelen. Legt een partij op kantoor niets neer, dan ook niet. Ook een gebrek in het voorstel van afdeling 2 telt. Neemt een bv haar volle dochter over, dan zijn accountant en ruilverhouding niet nodig, maar een toelichting van de moeder wel. -/
theorem art2_318_lid2_afdeling3 : let twee := Datum.nr ⟨2026, 10, 2⟩; let t := fusieVennootschapsvoorbeeld; let zonderOnderzoek : Nat → Nat → List Titel7Accountantsstuk × List Titel7Accountantsstuk := fun _ _ => ([], []); let b := t.basis
    let p (n h : Nat) : Fusiepartij := { nummer := n, vorm := .beslotenVennootschap, houders := [h] }; let dochter : FusieVennootschapstraject := { t with basis := { b with fusie := { partijen := [p 1 8, p 2 1], verkrijger := .partij 1 } } }
    let a (a : Titel7Aandelenfeiten) : FusieVennootschapstraject := { t with aandelen := { a with nominaalToegekend := 10000 }, overAandelen := .betalingen 1000 :: .betalingen 1001 :: .intrekking 1 :: t.overAandelen }
    let koers (n : Nat) : Titel7Aandelenfeiten := { koersen := [{ vennootschap := n, markt := .gereglementeerdeMarkt, tijdstippen := [twee] }] }; let beurs (t : FusieVennootschapstraject) := { t with genoteerd := fun _ => (.gereglementeerdeMarkt, .geen) }
    t.akteMag twee = true ∧ { t with basis := { b with rondes := b.rondes.map fun (ps : List Titel7Ronde) => ps.map fun (r : Titel7Ronde) => if r.cijfers.partij == 2 then { r with neerlegging := { r.neerlegging with opKantoor := [] } } else r } }.akteMag twee = false ∧
    { t with overAandelen := t.overAandelen.drop 1 }.akteMag twee = false ∧ { t with basis := { b with voorstel := { b.voorstel with vermeldingen := b.voorstel.vermeldingen.drop 1 } } }.akteMag twee = false ∧
    { t with basis := { t.basis with toelichting := fun n => if n == 2 then {} else fusieToelichting } }.akteMag twee = false ∧ { t with basis := { t.basis with toelichting := fun _ => { fusieToelichting with overRuil := [] } } }.akteMag twee = false ∧
    { t with basis := { t.basis with toelichting := fun _ => {}, zonderToelichting := [8, 9] } }.akteMag twee = true ∧ { t with basis := { t.basis with toelichting := fun _ => {}, zonderToelichting := [8] } }.akteMag twee = false ∧
    { t with accountants := t.accountants.take 1 }.akteMag twee = false ∧ { t with accountantsstukken := zonderOnderzoek }.akteMag twee = false ∧ { t with accountants := [], accountantsstukken := zonderOnderzoek, zonderAccountant := [8, 9] }.akteMag twee = true ∧
    { t with accountants := [], accountantsstukken := zonderOnderzoek, zonderAccountant := [9] }.akteMag twee = false ∧
    (a { geld := 1000 }).akteMag twee = true ∧ (a { geld := 1001 }).akteMag twee = false ∧ (a { intrekking := some { inKapitaalVan := 1, ingetrokken := [(1, 1, 1)] } }).akteMag twee = false ∧
    (beurs (a (koers 2))).akteMag twee = true ∧ (beurs (a (koers 7))).akteMag twee = false ∧ (a (koers 2)).akteMag twee = false ∧
    { dochter with overAandelen := [], accountants := [], accountantsstukken := zonderOnderzoek }.akteMag twee = true ∧ { dochter with basis := { dochter.basis with toelichting := fun n => if n == 1 then {} else fusieToelichting } }.akteMag twee = false ∧
    { dochter with basis := { dochter.basis with toelichting := fun n => if n == 2 then {} else fusieToelichting } }.akteMag twee = true := by decide +kernel

/-- **Ligt een toelichting niet bij de stukken, dan telt zij niet.** En wijzigt het voorstel, dan moeten de verklaringen van de accountants opnieuw worden neergelegd, maar hun verslagen niet: art. 2:328 lid 5 noemt daarvoor alleen
art. 2:314 lid 2 en 3. -/
theorem art2_328_lid5_gewijzigdVoorstel : let een := Datum.nr ⟨2026, 9, 1⟩; let twintig := Datum.nr ⟨2026, 9, 20⟩; let laat := Datum.nr ⟨2026, 10, 21⟩; let v := fusieVennootschapsvoorbeeld; let r := titel7Voorbeeldronde; let stukken := v.accountantsstukken 0 0
    let t (tweede : List Titel7Accountantsstuk) : FusieVennootschapstraject := { v with basis := { v.basis with rondes := [[r 1 een, r 2 een], [r 1 twintig, r 2 twintig]], besluit := fun n => { v.basis.besluit n with op := laat } }, accountantsstukken := fun i _ => if i == 0 then stukken else (tweede, tweede) }
    (t [.verklaring 1, .verklaring 2]).akteMag laat = true ∧ (t []).akteMag laat = false ∧ (t [.verklaring 1]).akteMag laat = false ∧
    { t [.verklaring 1, .verklaring 2] with accountantsstukken := fun _ _ => ([.verklaring 1, .verklaring 2], [.verklaring 1, .verklaring 2]) }.akteMag laat = false ∧
    { v with basis := { v.basis with rondes := [[r 1 een, { r 2 een with cijfers := { (r 2 een).cijfers with toelichting := false } }]] } }.akteMag (Datum.nr ⟨2026, 10, 2⟩) = false := by decide +kernel

/-- **Ieder bestuur en iedere vergadering besluit over hetzelfde voorstel.** Besluit de verkrijger bij bestuursbesluit over plan B terwijl plan A is neergelegd, dan kan de akte niet; dat geldt ook voor de moeder die de aandelen geeft. -/
theorem art2_317_lid1_zelfdeVoorstelBestuur : let twee := Datum.nr ⟨2026, 10, 2⟩; let plan (t : FusieVennootschapstraject) : FusieVennootschapstraject := { t with basis := { t.basis with voorstel := { t.basis.voorstel with inhoud := ["A"] }, besluit := fun n => { t.basis.besluit n with voorstel := ["A"], inhoud := ["A"] } } }
    let bestuur (i : String) : FusieVennootschapstraject := { plan fusieVennootschapsvoorbeeld with weg := fun n => if n == 1 then .bestuur { op := twee, inhoud := [i] } else .vergadering {} }
    let moeder (i : String) : FusieVennootschapstraject := { plan fusieGroepstraject with moeder := some { besluit := { fusieBvBesluit with voorstel := [i], inhoud := [i] }, groepVan := fun _ => some 1 } }
    let moederbestuur (i : String) : FusieVennootschapstraject := { plan fusieGroepstraject with moeder := some { besluit := fusieBvBesluit, weg := .bestuur { op := twee, inhoud := [i] }, groepVan := fun _ => some 1 } }
    (bestuur "A").akteMag twee = true ∧ (bestuur "B").akteMag twee = false ∧ (moeder "A").akteMag twee = true ∧ (moeder "B").akteMag twee = false ∧ (moederbestuur "A").akteMag twee = true ∧ (moederbestuur "B").akteMag twee = false := by decide +kernel

/-- **Geeft een moeder de aandelen, dan telt alles wat zij zelf moet doen mee.** Zonder haar besluit, haar aankondiging, haar toelichting of haar accountant kan de akte niet. Kondigt zij negen dagen later aan dan de anderen, dan begint de
maand pas dan, ook voor een schuldeiser die in verzet wil. Heeft zij niet alle aandelen in de verkrijger of is zij failliet, dan kan het niet. -/
theorem art2_333a_heleWeg : let twee := Datum.nr ⟨2026, 10, 2⟩; let g := fusieGroepstraject; let b := g.basis; let r := b.rondes.headD []; let m : Fusiemoeder := { besluit := fusieBvBesluit, groepVan := fun _ => some 1 }
    let laag : Stemming := { voor := 5, uitgebracht := 9, vertegenwoordigd := 40, geplaatst := 100 }; let p : Fusiepartij := { nummer := 5, vorm := .beslotenVennootschap, houders := [4] }; let tien := Datum.nr ⟨2026, 9, 10⟩
    let later (op : Dag) : FusieVennootschapstraject := { g with basis := { b with rondes := [r.map fun (x : Titel7Ronde) => if x.cijfers.partij == 5 then { x with aankondiging := some (titel7Goedeaankondiging tien) } else x], besluit := fun n => { b.besluit n with op } }, moeder := some { m with besluit := { fusieBvBesluit with op } } }
    g.akteMag twee = true ∧ { g with moeder := none }.akteMag twee = false ∧ { g with moeder := some { m with besluit := { fusieBvBesluit with stemming := laag } } }.akteMag twee = false ∧
    { g with moeder := some { m with besluit := { fusieBvBesluit with op := twee + 1 } } }.akteMag twee = false ∧ { g with moeder := some { m with besluit := { fusieBvBesluit with vorm := .naamlozeVennootschap } } }.akteMag twee = false ∧
    { g with moeder := some { m with weg := .bestuur { op := twee, inhoud := ["fusie"] } } }.akteMag twee = true ∧ { g with moeder := some { m with weg := .bestuur { op := twee, inhoud := ["fusie"], verzoeken := [⟨4, twee - 1, true⟩] } } }.akteMag twee = false ∧
    { g with moeder := some { m with weg := .vergadering { notulenNotarieel := false } } }.akteMag twee = false ∧ { g with moeder := some { m with groepVan := fun _ => none } }.akteMag twee = false ∧
    { g with basis := { b with rondes := [r.take 2] } }.akteMag twee = false ∧ { g with basis := { b with rondes := [r.map fun (x : Titel7Ronde) => if x.cijfers.partij == 5 then { x with aankondiging := none } else x] } }.akteMag twee = false ∧
    (later twee).akteMag twee = false ∧ (later (Datum.nr ⟨2026, 10, 12⟩)).akteMag (Datum.nr ⟨2026, 10, 12⟩) = false ∧ (later (Datum.nr ⟨2026, 10, 13⟩)).akteMag (Datum.nr ⟨2026, 10, 13⟩) = true ∧
    (let l := later (Datum.nr ⟨2026, 10, 13⟩); { l with basis := { l.basis with verzetten := [{ ingediend := Datum.nr ⟨2026, 10, 9⟩ }] } }.akteMag (Datum.nr ⟨2026, 10, 13⟩)) = false ∧
    { g with basis := { g.basis with toelichting := fun n => if n == 5 then {} else fusieToelichting } }.akteMag twee = false ∧ { g with accountants := g.accountants.take 2 }.akteMag twee = false ∧
    { g with basis := { b with fusie := fusieVoorbeeld } }.akteMag twee = false ∧ { g with toekenning := .groepsmaatschappij { p with toestand := { insolventie := .faillissement } } }.akteMag twee = false := by decide +kernel

/-- **De notaris wacht tot wie eruit stapt is betaald, ook als niemand het verzoek heeft doorgegeven.** Aandeelhouder 9 heeft 10 stemloze aandelen van 50 euro in een bv die in een nv opgaat, en vroeg op tijd om geld. Met 499 euro kan de
akte niet, met 500 wel, of als beide vennootschappen besloten dat de nv het betaalt. Een brief aan de nv in plaats van aan zijn bv telt niet. Ligt het bericht van de deskundigen niet op kantoor, dan kan de akte niet. -/
theorem art2_330a_heleWeg : let twee := Datum.nr ⟨2026, 10, 2⟩; let een := Datum.nr ⟨2026, 9, 1⟩; let v := fusieVennootschapsvoorbeeld; let nv := Rechtsvorm.naamlozeVennootschap
    let u : Titel7Uittreder := { houder := 9, vennootschap := 2, aantal := 10, aan := 2, soort := .stemrechtloos, meegedeeldOp := some een, gevraagdOp := some (een + 9) }
    let t (us : List Titel7Uittreder) (w : Titel7Waardebepaling) (vermogen : Int) : FusieVennootschapstraject := { v with
      basis := { v.basis with fusie := { partijen := [{ nummer := 1, vorm := nv, houders := [8] }, { nummer := 2, vorm := .beslotenVennootschap, houders := [9] }], verkrijger := .partij 1 }, besluit := fun n => { fusieBvBesluit with vorm := if n == 1 then nv else .beslotenVennootschap } }
      aandelen := { v.aandelen with groepen := [{ vennootschap := 2, soort := .stemrechtloos, aantal := 10, waarde := some w }] }, uittreders := us
      overAandelen := v.overAandelen ++ [.gevolgenStemOfWinstrechtloos, .schadeloosstelling 2 .stemrechtloos (some 50), .schadeloosstellingHoogstens 500]
      accountants := v.accountants.map fun c => { c with verklaartDekking := true }, vermogens := [{ partij := 2, bedrag := vermogen, naarDag := een, cijfersPer := een }] }
    let ok (u : Titel7Uittreder) := (t [u] { bedragDeskundigen := 50 } 10500).akteMag twee
    (t [] { bedragDeskundigen := 50 } 10500).akteMag twee = true ∧ ok u = false ∧ ok { u with betaald := 499 } = false ∧ ok { u with betaald := 500 } = true ∧ ok { u with aan := 1 } = true ∧
    { t [u] { bedragDeskundigen := 50 } 10500 with verkrijgerVoldoet := [1, 2] }.akteMag twee = true ∧ { t [u] { bedragDeskundigen := 50 } 10500 with verkrijgerVoldoet := [1] }.akteMag twee = false ∧
    (t [] { bedragDeskundigen := 50 } 10499).akteMag twee = false ∧ (t [] { bedragDeskundigen := 50, berichtOpKantoor := false } 10500).akteMag twee = false ∧ (t [] { bedragDeskundigen := 51 } 10510).akteMag twee = false := by decide +kernel

/-- **Twee vreemde bv's kunnen niet fuseren zonder dat iemand aandelen krijgt; twee bv's van dezelfde persoon wel.** Twee nv's met dezelfde accountant hebben de voorzitter van de ondernemingskamer nodig. -/
theorem art2_333_lid2_heleWeg : let twee := Datum.nr ⟨2026, 10, 2⟩; let v := fusieVennootschapsvoorbeeld; let p (n h : Nat) : Fusiepartij := { nummer := n, vorm := .beslotenVennootschap, houders := [h] }
    let t (een ander : Nat) : FusieVennootschapstraject := { v with basis := { v.basis with fusie := { partijen := [p 1 een, p 2 ander], verkrijger := .partij 1 } }, toekenning := .geen }
    let nvs (tweede : Nat) (g : Option Titel7Gedeeldeaccountant) : FusieVennootschapstraject := { v with
      basis := { v.basis with fusie := { fusieVoorbeeld with partijen := fusieVoorbeeld.partijen.map fun p => { p with vorm := .naamlozeVennootschap } }, besluit := fun _ => { fusieBvBesluit with vorm := .naamlozeVennootschap } }
      accountants := [{ partij := 1, persoon := 71, verklaartDekking := true }, { partij := 2, persoon := tweede, verklaartDekking := true }], vermogens := [{ partij := 2, bedrag := 10000, naarDag := twee, cijfersPer := twee }], gedeeldeAccountant := g }
    (t 8 9).akteMag twee = false ∧ (t 9 9).akteMag twee = true ∧ (t 8 1).akteMag twee = true ∧
    (nvs 72 none).akteMag twee = true ∧ (nvs 71 none).akteMag twee = false ∧ (nvs 71 (some { verzoekers := [1, 2] })).akteMag twee = true := by decide +kernel

/-- **Fuseert een bv met een vereniging waarvan zij het enige lid is, dan schrijft de notaris ook de notulen van de vereniging.** Neemt een stichting haar eigen bv over, dan hoeft dat niet. Zo'n stichting heeft voor haar bv ook geen
twee derden nodig, want van afdeling 3 geldt dan alleen de inzage; gaat dezelfde bv op in een andere bv, dan wel. Een zuster kan de aandelen dan ook niet geven. -/
theorem art2_333_heleWeg : let twee := Datum.nr ⟨2026, 10, 2⟩; let laag : Stemming := { voor := 5, uitgebracht := 9, vertegenwoordigd := 40, geplaatst := 100 }; let v := fusieVennootschapsvoorbeeld
    let t (een ander : Rechtsvorm) (s : Stemming) (notarieel : Bool) : FusieVennootschapstraject := { v with
      basis := { v.basis with
        fusie := { partijen := [{ nummer := 1, vorm := een, houders := [8] }, { nummer := 2, vorm := ander, houders := [1] }], verkrijger := .partij 1 }, stichting := fun _ => { alleBepalingenWijzigbaar := true }
        besluit := fun n => if n == 1 then { fusieBvBesluit with vorm := een, door := if een == .stichting then .bestuur else .algemeneVergadering } else { fusieBvBesluit with vorm := ander, stemming := s } }
      weg := fun n => .vergadering { notulenNotarieel := n == 1 || notarieel } }
    let bv := Rechtsvorm.beslotenVennootschap; let goed := fusieBvBesluit.stemming
    (t .stichting bv laag false).akteMag twee = true ∧ (t bv bv laag false).akteMag twee = false ∧ (t bv bv laag true).akteMag twee = false ∧ (t bv bv goed true).akteMag twee = true ∧
    (t bv .vereniging goed true).akteMag twee = true ∧ (t bv .vereniging goed false).akteMag twee = false ∧ { t bv .vereniging goed true with weg := fun n => if n == 1 then .vergadering {} else .bestuur { op := twee, inhoud := ["fusie"] } }.akteMag twee = false ∧
    { fusieGroepstraject with basis := { (t .stichting bv goed true).basis with voorstel := fusieGroepstraject.basis.voorstel, rondes := fusieGroepstraject.basis.rondes } }.akteMag twee = false := by decide +kernel

end Wetgeving.BurgerlijkWetboek
