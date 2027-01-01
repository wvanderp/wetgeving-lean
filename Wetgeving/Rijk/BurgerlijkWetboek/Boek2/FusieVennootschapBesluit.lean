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
- Art. 2:330a lid 1: heeft de vennootschap niets meegedeeld, of niet op de wijze van een oproeping, dan loopt de maand niet. Andere lezing: elke mededeling die aankomt, telt.
- Art. 2:330a lid 3: een aandeel vervalt alleen als het verzoek er is voordat de fusie van kracht wordt. Andere lezing: een tijdig verzoek daarna werkt terug.
- Art. 2:331: ook voor een bestuursbesluit gelden de maand van art. 2:317 lid 2 en het verbod van lid 1 om van het voorstel af te wijken, want die gaan over elk "besluit tot fusie". Andere
  lezing: uit "De artikelen 317 en 330 zijn dan van toepassing" (lid 3) volgt dat zij bij een bestuursbesluit helemaal niet gelden.
- Art. 2:331 lid 2 en 3: "de aankondiging" is die van de vennootschap zelf. Andere lezing: de laatste van alle partijen, zoals in art. 2:317 lid 2.
- Art. 2:331 lid 4: voor de dochter die verdwijnt, gelden lid 2 en 3 niet; die gaan over "Dit besluit" van lid 1, en haar enige aandeelhouder is de verkrijger. Andere lezing: wel.
- Art. 2:333a lid 2: "een andere groepsmaatschappij" is er één. Andere lezing: meer dan een mag ook.
-/

namespace Wetgeving.BurgerlijkWetboek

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
  /-- Het geplaatste kapitaal dat deze aandeelhouder vertegenwoordigt. -/
  kapitaal : Nat
  op : Dag
  aanBestuur : Bool := true
  deriving DecidableEq, Repr

/-- Een bestuursbesluit tot fusie of splitsing. -/
@[artikel "2:331" 1, artikel "2:331" 2, artikel "2:331" 3]
structure Titel7Bestuursbesluit where
  op : Dag
  /-- De statuten bepalen dat het bestuur dit niet kan. -/
  statutenSluitenUit : Bool := false
  /-- De dag waarop de vennootschap zelf aankondigde dat het voorstel is neergelegd. -/
  aangekondigdOp : Option Dag
  /-- In die aankondiging staat "het voornemen hiertoe". -/
  voornemenVermeld : Bool := true
  verzoeken : List Titel7Bijeenroepingsverzoek := []
  geplaatst : Nat
  /-- "een zoveel geringer bedrag als in de statuten is bepaald". -/
  statutenDrempel : Option Nat := none
  voorstel : List String := []
  inhoud : List String := []
  deriving DecidableEq, Repr

/-- Art. 2:331 lid 3: aandeelhouders "die tezamen ten minste een twintigste van het geplaatste kapitaal vertegenwoordigen", of het lagere bedrag uit de statuten, vroegen "binnen een maand na de
aankondiging" om een vergadering. -/
@[artikel "2:331" 3]
def Titel7Bestuursbesluit.vergaderingVerzocht (b : Titel7Bestuursbesluit) : Bool :=
  let samen := ((b.verzoeken.filter fun v => v.aanBestuur && b.aangekondigdOp.any fun a => binnenTermijn a (.maanden 1) (some v.op)).map (·.kapitaal)).sum
  decide (0 < samen) && (decide (b.geplaatst ≤ 20 * samen) || b.statutenDrempel.any (· ≤ samen))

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
def Titel7Bestuursbesluit.kan (b : Titel7Bestuursbesluit) (rol : Titel7Bestuursrol) : Bool := !b.statutenSluitenUit && match rol with
  | .verkrijgend => b.aangekondigdOp.isSome && b.voornemenVermeld && !b.vergaderingVerzocht
  | .volleDochter => true
  | .geen => false

/-- Art. 2:331 met 2:317 lid 1, tweede zin, en lid 2: het bestuur besloot goed: het kon, de maand na de laatste aankondiging was voorbij, en het week niet van het voorstel af. -/
@[artikel "2:331" 1, artikel "2:331" 4, artikel "2:317" 2]
def titel7BestuurBesloot (b : Titel7Bestuursbesluit) (rol : Titel7Bestuursrol) (aangekondigd : Option Dag) : Bool := b.kan rol && titel7BesluitKan aangekondigd b.op && b.inhoud == b.voorstel

/-- **Het bestuur van de verkrijger kan de fusie zelf afdoen, tenzij vijf procent van het kapitaal op tijd om een vergadering vraagt.** Na een aankondiging op 1 september 2026 kan dat tot en met
1 oktober. Kleine aandeelhouders mogen samen tellen, en de statuten kunnen de drempel verlagen, maar niet verhogen. Stond het plan niet in de aankondiging, dan kan het bestuur niet besluiten. -/
theorem art2_331_lid1_3_twintigste : let d := Datum.nr ⟨2026, 9, 1⟩; let eind := Datum.nr ⟨2026, 10, 1⟩; let b : Titel7Bestuursbesluit := { op := eind + 1, aangekondigdOp := some d, geplaatst := 100 }
    let met (vs : List Titel7Bijeenroepingsverzoek) := { b with verzoeken := vs }.kan .verkrijgend
    met [] = true ∧ met [⟨5, eind, true⟩] = false ∧ met [⟨4, eind, true⟩] = true ∧ met [⟨2, d, true⟩, ⟨3, eind, true⟩] = false ∧ met [⟨5, eind + 1, true⟩] = true ∧ met [⟨5, d - 1, true⟩] = true ∧
    met [⟨5, eind, false⟩] = true ∧ { b with verzoeken := [⟨2, d, true⟩], statutenDrempel := some 2 }.kan .verkrijgend = false ∧ { b with verzoeken := [⟨1, d, true⟩], statutenDrempel := some 2 }.kan .verkrijgend = true ∧
    { b with verzoeken := [⟨5, d, true⟩], statutenDrempel := some 10 }.kan .verkrijgend = false ∧ { b with statutenDrempel := some 0 }.kan .verkrijgend = true ∧
    { b with voornemenVermeld := false }.kan .verkrijgend = false ∧ { b with statutenSluitenUit := true }.kan .verkrijgend = false ∧ { b with aangekondigdOp := none }.kan .verkrijgend = false := by decide +kernel

/-- **Ook die maand kan langer duren door het weekend of korter zijn door februari.** Na 31 januari 2028 is 29 februari de laatste dag voor het verzoek. Is 1 november 2026 een zondag, dan kan het
maandag 2 november nog. Het bestuur kan pas besluiten als die dag voorbij is. -/
theorem art2_331_lid3_maand : let b (a v op : Dag) : Titel7Bestuursbesluit := { op, aangekondigdOp := some a, geplaatst := 100, verzoeken := [⟨5, v, true⟩] }; let jan := Datum.nr ⟨2028, 1, 31⟩; let okt := Datum.nr ⟨2026, 10, 1⟩
    (b jan (Datum.nr ⟨2028, 2, 29⟩) jan).vergaderingVerzocht = true ∧ (b jan (Datum.nr ⟨2028, 3, 1⟩) jan).vergaderingVerzocht = false ∧
    (b okt (Datum.nr ⟨2026, 11, 2⟩) okt).vergaderingVerzocht = true ∧ (b okt (Datum.nr ⟨2026, 11, 3⟩) okt).vergaderingVerzocht = false ∧
    titel7BestuurBesloot { b okt okt (Datum.nr ⟨2026, 11, 2⟩) with verzoeken := [] } .verkrijgend (some okt) = false ∧ titel7BestuurBesloot { b okt okt (Datum.nr ⟨2026, 11, 3⟩) with verzoeken := [] } .verkrijgend (some okt) = true ∧
    titel7BestuurBesloot { b okt okt (Datum.nr ⟨2026, 11, 3⟩) with verzoeken := [], inhoud := ["iets anders"] } .verkrijgend (some okt) = false := by decide +kernel

/-- **Een moeder kan haar volle dochter overnemen zonder dat er een aandeelhouder aan te pas komt.** Het bestuur van de dochter besluit ook, en hoeft dat plan niet aan te kondigen; alleen de statuten
kunnen dat verbieden. Heeft een ander ook aandelen in de dochter, of is de moeder een stichting, dan kan het bestuur van de dochter het niet. Een vereniging als dochter stemt altijd zelf. -/
theorem art2_331_lid4_dochter : let p (n : Nat) (v : Rechtsvorm) (h : List Nat) : Fusiepartij := { nummer := n, vorm := v, houders := h }; let bv := Rechtsvorm.beslotenVennootschap
    let rol (a b : Fusiepartij) (q : Fusiepartij) := ({ partijen := [a, b], verkrijger := .partij 1 } : Fusie).bestuursrol q; let b : Titel7Bestuursbesluit := { op := 1, aangekondigdOp := some 0, geplaatst := 100, voornemenVermeld := false, verzoeken := [⟨100, 0, true⟩] }
    rol (p 1 bv [8]) (p 2 bv [1]) (p 1 bv [8]) = .verkrijgend ∧ rol (p 1 bv [8]) (p 2 bv [1]) (p 2 bv [1]) = .volleDochter ∧ rol (p 1 bv [8]) (p 2 bv [1, 9]) (p 2 bv [1, 9]) = .geen ∧
    rol (p 1 .stichting []) (p 2 bv [1]) (p 2 bv [1]) = .geen ∧ rol (p 1 .stichting []) (p 2 bv [1]) (p 1 .stichting []) = .geen ∧ rol (p 1 bv [8]) (p 2 .vereniging [1]) (p 2 .vereniging [1]) = .geen ∧
    ({ partijen := [p 1 bv [8], p 2 bv [9]], verkrijger := .nieuw 3 bv } : Fusie).bestuursrol (p 1 bv [8]) = .geen ∧
    b.kan .volleDochter = true ∧ b.kan .verkrijgend = false ∧ { b with statutenSluitenUit := true }.kan .volleDochter = false ∧ b.kan .geen = false := by decide +kernel

/-- Hoe een nv of bv besluit. Bij `vergadering` hoort een `Titel7Besluit`. -/
@[artikel "2:330" 1, artikel "2:331" 1]
inductive Titel7Besluitweg where
  | vergadering (w : Titel7Vergaderweg)
  | bestuur (b : Titel7Bestuursbesluit)
  deriving DecidableEq, Repr

/-- Art. 2:317, 2:330 en 2:331: deze nv of bv besloot op dag `op` of eerder goed. Kan het bestuur niet zelf besluiten, dan blijft alleen de vergadering over: "De artikelen 317 en 330 zijn dan van
toepassing" (art. 2:331 lid 3). -/
@[artikel "2:330" 1, artikel "2:330" 2, artikel "2:330" 3, artikel "2:331" 3]
def titel7VennootschapBesloot (vorm : Rechtsvorm) (b : Titel7Besluit) (weg : Titel7Besluitweg) (rol : Titel7Bestuursrol) (aangekondigd : Option Dag) (icbe : Bool) (op : Dag) : Bool := match weg with
  | .vergadering w => b.vorm == vorm && decide (b.op ≤ op) && titel7VergaderingBesloot b w aangekondigd icbe && w.notulenInOrde
  | .bestuur d => decide (d.op ≤ op) && titel7BestuurBesloot d rol aangekondigd

/-! ## Schadeloosstelling (art. 2:330a) -/

/-- Een aandeelhouder die geld vraagt in plaats van nieuwe aandelen. -/
@[artikel "2:330a" 1]
structure Titel7Uittreder where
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

/-- Art. 2:330a lid 1: hij vroeg geldig om schadeloosstelling: hij kan het, deed het schriftelijk, en "binnen één maand nadat" de vennootschap het hem had meegedeeld. -/
@[artikel "2:330a" 1]
def Titel7Uittreder.verzoekGeldig (u : Titel7Uittreder) (toekenner : Rechtsvorm) : Bool :=
  u.soort.kanUittreden toekenner u.stemdeTegen && u.schriftelijk && u.gevraagdOp.any fun g => u.termijnVanaf.all fun m => (AlgemeneTermijnenwet.einddag m (.maanden 1)).any (g ≤ ·)

/-- Art. 2:330a lid 3, tweede volzin: zijn aandelen "vervallen op het moment waarop de fusie van kracht wordt". -/
@[artikel "2:330a" 3]
def Titel7Uittreder.vervalt (u : Titel7Uittreder) (toekenner : Rechtsvorm) (vanKracht : Dag) : Bool := u.verzoekGeldig toekenner && u.gevraagdOp.any (· < vanKracht)

/-- **Na een brief van 1 september 2026 kan een stemloze aandeelhouder tot en met 1 oktober geld vragen; na een brief van 31 januari 2028 tot en met 29 februari.** Zonder brief, of met een advertentie in de
krant, loopt er geen termijn. Het moet op schrift. Bij een fusie tot een bv kan het niet. -/
theorem art2_330a_lid1_maand : let d := Datum.nr ⟨2026, 9, 1⟩; let nv := Rechtsvorm.naamlozeVennootschap; let u (m g : Dag) : Titel7Uittreder := { soort := .stemrechtloos, meegedeeldOp := some m, gevraagdOp := some g }
    (u d (Datum.nr ⟨2026, 10, 1⟩)).verzoekGeldig nv = true ∧ (u d (Datum.nr ⟨2026, 10, 2⟩)).verzoekGeldig nv = false ∧ (u (Datum.nr ⟨2028, 1, 31⟩) (Datum.nr ⟨2028, 2, 29⟩)).verzoekGeldig nv = true ∧
    (u (Datum.nr ⟨2028, 1, 31⟩) (Datum.nr ⟨2028, 3, 1⟩)).verzoekGeldig nv = false ∧ (u d d).verzoekGeldig .beslotenVennootschap = false ∧ { u d (d + 90) with meegedeeldOp := none }.verzoekGeldig nv = true ∧
    { u d (d + 90) with middelen := [.landelijkDagblad] }.verzoekGeldig nv = true ∧ { u d (d + 90) with middelen := [.email true true true] }.verzoekGeldig nv = false ∧
    { u d (d + 90) with middelen := [.email true true true], statutenGeenEmail := true }.verzoekGeldig nv = true ∧ { u d (d + 90) with notering := .gereglementeerdeMarkt }.verzoekGeldig nv = true ∧
    { u d d with schriftelijk := false }.verzoekGeldig nv = false ∧ { u d d with gevraagdOp := none }.verzoekGeldig nv = false ∧
    { u d d with soort := .winstrechtloos }.verzoekGeldig nv = false ∧ { u d d with soort := .winstrechtloos, stemdeTegen := true }.verzoekGeldig nv = true ∧
    (u d (d + 10)).vervalt nv (d + 11) = true ∧ (u d (d + 10)).vervalt nv (d + 10) = false ∧ (u d (d + 40)).vervalt nv (d + 90) = false := by decide +kernel

/-- **Bij een fusie tot nv moet wie geen winst krijgt tegenstemmen, bij een omzetting in een nv is niet instemmen genoeg** (art. 2:181 lid 3). -/
theorem art2_330a_naastOmzetting : let d := Datum.nr ⟨2026, 9, 1⟩; let nv := Rechtsvorm.naamlozeVennootschap; let u : Titel7Uittreder := { soort := .winstrechtloos, meegedeeldOp := some d, gevraagdOp := some d }
    u.verzoekGeldig nv = false ∧ ({ besluit := d, meegedeeld := some d, gevraagd := some d, zonderStemOfWinst := true } : Omzettingshouder).schadeloosstelling nv = true := by decide +kernel

/-- Hoe het bedrag van de schadeloosstelling tot stand kwam. -/
@[artikel "2:330a" 2]
structure Titel7Waardebepaling where
  /-- "een of meer onafhankelijke deskundigen": per deskundige of hij onafhankelijk is. Leeg: er zijn er geen benoemd. -/
  onafhankelijk : List Bool := [true]
  /-- Zij brachten schriftelijk bericht uit, en dat ligt op kantoor bij de stukken van deze neerlegging (art. 2:314 lid 2). -/
  schriftelijkBericht : Bool := true
  neerlegging : Titel7Neerlegging
  berichtOpKantoor : Bool := true
  /-- Statuten of een overeenkomst hebben eigen bepalingen over de waarde, en de deskundigen hielden zich daaraan. -/
  eigenBepalingenGevolgd : Option Bool := none
  bedragDeskundigen : Nat := 0
  /-- Het bedrag dat volgt uit "een duidelijke maatstaf" in statuten of overeenkomst. -/
  maatstaf : Option Nat := none
  deriving DecidableEq, Repr

/-- Art. 2:330a lid 2: het bedrag dat geldt. Deskundigen kunnen "achterwege blijven" als er een duidelijke maatstaf is. `none`: er is nog geen goed vastgesteld bedrag. -/
@[artikel "2:330a" 2]
def Titel7Waardebepaling.bedrag (w : Titel7Waardebepaling) : Option Nat :=
  if w.onafhankelijk.isEmpty then w.maatstaf
  else if w.onafhankelijk.all id && w.schriftelijkBericht && w.neerlegging.kantoorGoed && w.berichtOpKantoor && w.eigenBepalingenGevolgd.getD true then some w.bedragDeskundigen else none

/-- **Onafhankelijke deskundigen bepalen wat de aandelen waard zijn, tenzij de statuten zelf een duidelijke rekenregel hebben.** Hun bericht ligt bij de andere stukken op kantoor, en hebben de
statuten eigen waarderingsregels, dan volgen zij die. -/
theorem art2_330a_lid2_bedrag : let d := Datum.nr ⟨2026, 9, 1⟩; let w : Titel7Waardebepaling := { neerlegging := { registerOp := d, bijRegister := [], kantoorOp := some d }, bedragDeskundigen := 800 }
    w.bedrag = some 800 ∧ { w with onafhankelijk := [true, false] }.bedrag = none ∧ { w with schriftelijkBericht := false }.bedrag = none ∧ { w with berichtOpKantoor := false }.bedrag = none ∧
    { w with neerlegging := { w.neerlegging with kantoorOp := none } }.bedrag = none ∧ { w with eigenBepalingenGevolgd := some false }.bedrag = none ∧ { w with eigenBepalingenGevolgd := some true }.bedrag = some 800 ∧
    { w with onafhankelijk := [] }.bedrag = none ∧ { w with onafhankelijk := [], maatstaf := some 750 }.bedrag = some 750 ∧ { w with maatstaf := some 750 }.bedrag = some 800 := by decide +kernel

/-- **Het bedrag wordt bij een fusie net zo vastgesteld als bij een omzetting** (art. 2:181 lid 4). Alleen ligt het bericht van de deskundigen hier op kantoor, en gaat het daar met de oproeping mee. -/
theorem art2_330a_lid2_alsOmzetting (w : Titel7Waardebepaling) (ho : w.onafhankelijk.all id = true) (hs : w.schriftelijkBericht = true) :
    w.bedrag.isSome = art2_181_lid4_bedrag true (!w.onafhankelijk.isEmpty) (w.neerlegging.kantoorGoed && w.berichtOpKantoor) w.eigenBepalingenGevolgd w.maatstaf.isSome := by
  simp only [Titel7Waardebepaling.bedrag, art2_181_lid4_bedrag, ho, hs]
  cases w.onafhankelijk.isEmpty <;> cases w.neerlegging.kantoorGoed <;> cases w.berichtOpKantoor <;> cases w.eigenBepalingenGevolgd.getD true <;> simp

/-- Art. 2:330a lid 3, eerste volzin: de fuserende vennootschappen hebben allemaal "besloten dat de verkrijgende vennootschap de schadeloosstelling moet voldoen". -/
@[artikel "2:330a" 3]
def titel7VerkrijgerVoldoet (vennootschappen besloten : List Nat) : Bool := !vennootschappen.isEmpty && vennootschappen.all besloten.contains

/-- Art. 2:330a lid 3, eerste volzin: wie de schadeloosstelling betaalt: "de vennootschap" bij wie is verzocht, of na dat besluit de verkrijger. -/
@[artikel "2:330a" 3]
def titel7SchadeloosstellingVan (vennootschappen besloten : List Nat) (eigen verkrijger : Nat) : Nat := if titel7VerkrijgerVoldoet vennootschappen besloten then verkrijger else eigen

/-- Art. 2:330a lid 3, eerste volzin: de notaris mag wat dit betreft de akte passeren: alles is betaald, of de verkrijger moet het voldoen. Per vordering: het bedrag en wat is betaald. -/
@[artikel "2:330a" 3]
def titel7NotarisMagPasseren (vorderingen : List (Nat × Nat)) (vennootschappen besloten : List Nat) : Bool :=
  vorderingen.all (fun (bedrag, betaald) => decide (bedrag ≤ betaald)) || titel7VerkrijgerVoldoet vennootschappen besloten

/-- **Eerst geld, dan de notaris**, tenzij alle fuserende vennootschappen afspreken dat de verkrijger betaalt. Eén vennootschap kan dat niet alleen beslissen. -/
theorem art2_330a_lid3_betaald : titel7NotarisMagPasseren [(500, 500), (80, 80)] [1, 2] [] = true ∧ titel7NotarisMagPasseren [(500, 500), (80, 79)] [1, 2] [] = false ∧ titel7NotarisMagPasseren [(500, 0)] [1, 2] [1] = false ∧
    titel7NotarisMagPasseren [(500, 0)] [1, 2] [1, 2] = true ∧ titel7NotarisMagPasseren [] [1, 2] [] = true ∧ titel7NotarisMagPasseren [(500, 0)] [] [] = false ∧
    titel7SchadeloosstellingVan [1, 2] [1] 2 1 = 2 ∧ titel7SchadeloosstellingVan [1, 2] [1, 2] 2 1 = 1 := by decide

/-! ## Fuseren via een groepsmaatschappij (art. 2:333a lid 2) -/

/-- De groepsmaatschappij die de aandelen toekent: haar eigen besluit, en haar plaats in de groep. -/
@[artikel "2:333a" 2]
structure Fusiemoeder where
  besluit : Titel7Besluit
  weg : Titel7Besluitweg := .vergadering {}
  icbe : Bool := false
  /-- De groep waar een rechtspersoon bij hoort (art. 2:24b). -/
  groepVan : Nat → Option Nat
  /-- Per aandeelhouder het kapitaal dat hij in de verkrijgende vennootschap verschaft, en het hele geplaatste kapitaal. -/
  kapitaal : List (Nat × Nat)
  geplaatst : Nat

/-- Art. 2:333a lid 2, eerste volzin: "de groepsmaatschappij alleen of samen met een andere groepsmaatschappij" verschaft "het gehele geplaatste kapitaal van de verkrijgende vennootschap". -/
@[artikel "2:333a" 2, artikel "2:24b"]
def Fusiemoeder.verschaftAlles (m : Fusiemoeder) (moeder verkrijger : Nat) : Bool :=
  let van (n : Nat) := ((m.kapitaal.filter (·.1 == n)).map (·.2)).sum
  let inGroep (n : Nat) := n != verkrijger && art2_24b_groepsmaatschappijen (m.groepVan n) (m.groepVan verkrijger)
  inGroep moeder && decide (0 < van moeder) && (van moeder == m.geplaatst || m.kapitaal.any fun (n, _) => n != moeder && inGroep n && van moeder + van n == m.geplaatst)

/-- Art. 2:333a lid 2: de fusie via deze groepsmaatschappij kan, en zij besloot er op dag `op` of eerder goed toe: art. 2:317 lid 1–4, 2:330 en 2:331 zijn "van overeenkomstige toepassing". Art. 2:317
lid 6 (een icbe) staat daar niet bij, maar art. 2:330 lid 1 zegt hetzelfde. -/
@[artikel "2:333a" 2]
def Fusiemoeder.inOrde (m : Fusiemoeder) (moeder : Nat) (vorm : Rechtsvorm) (verkrijger : Nat) (aangekondigd : Option Dag) (op : Dag) : Bool :=
  titel7NvOfBv vorm && m.verschaftAlles moeder verkrijger && titel7VennootschapBesloot vorm m.besluit m.weg .verkrijgend aangekondigd m.icbe op

/-- **Een moeder kan haar eigen aandelen geven als zij, zo nodig met één zuster, alle aandelen in de verkrijger heeft.** Zit er een buitenstaander in, of heeft alleen de zuster aandelen, dan
kan het niet. De moeder besluit zelf ook, met haar vergadering of met haar bestuur. -/
theorem art2_333a_lid2_moeder : let d := some (Datum.nr ⟨2026, 9, 1⟩); let twee := Datum.nr ⟨2026, 10, 2⟩; let bv := Rechtsvorm.beslotenVennootschap
    let m : Fusiemoeder := { besluit := fusieBvBesluit, groepVan := fun n => if n == 9 then some 2 else if n == 8 then none else some 1, kapitaal := [(5, 100)], geplaatst := 100 }; let ok (m : Fusiemoeder) := m.inOrde 5 bv 1 d twee
    ok m = true ∧ ok { m with kapitaal := [(5, 60), (6, 40)] } = true ∧ ok { m with kapitaal := [(5, 60), (9, 40)] } = false ∧ ok { m with kapitaal := [(5, 60), (8, 40)] } = false ∧ ok { m with kapitaal := [(5, 99)] } = false ∧
    ok { m with kapitaal := [(6, 100)] } = false ∧ ok { m with kapitaal := [(5, 60), (6, 30), (7, 10)] } = false ∧ ok { m with kapitaal := [(5, 60), (1, 40)] } = false ∧ ok { m with kapitaal := [(5, 60), (5, 40)] } = true ∧
    ok { m with groepVan := fun _ => none } = false ∧ m.inOrde 5 .stichting 1 d twee = false ∧ m.inOrde 5 bv 1 d (twee - 1) = false ∧ m.inOrde 5 .naamlozeVennootschap 1 d twee = false ∧
    ok { m with besluit := { fusieBvBesluit with stemming := { voor := 5, uitgebracht := 9, vertegenwoordigd := 40, geplaatst := 100 } } } = false ∧
    ok { m with weg := .bestuur { op := twee, aangekondigdOp := d, geplaatst := 100 } } = true ∧ ok { m with weg := .bestuur { op := twee, aangekondigdOp := d, geplaatst := 100, verzoeken := [⟨5, twee - 1, true⟩] } } = false := by decide +kernel

/-! ## Wat de fusie met de aandelen doet (art. 2:311 lid 2) -/

/-- De uitkomst van art. 2:325 lid 4, 2:330a lid 3, 2:333 en 2:333a lid 1 voor de aandelen van één houder in een verdwijnende vennootschap. Hiermee rekenen `Fusie.opvolging` (art. 2:311 lid 2) en
`art2_313_toelichtingNodig` (art. 2:313 lid 3). `uittreder`: zijn verzoek om schadeloosstelling. Art. 2:333h lid 2 hoort bij afdeling 3A. -/
@[artikel "2:311" 2, artikel "2:325" 4, artikel "2:330a" 3, artikel "2:333" 1, artikel "2:333" 2, artikel "2:333a" 1]
def Fusie.uitkomst (f : Fusie) (t : Fusietoekenning) (bezit : List Titel7Aandeelbezit) (houder : Nat) (houding : Aandeelhouding) (uittreder : Option Titel7Uittreder) (vanKracht : Dag) :
    FusieBijzondereUitkomst :=
  { vervaltDoor325 := f.afdeling3 t bezit .ruilverhouding325 && titel7AandeelVervalt (f.vennootschappen t) houder houding
    vervaltDoor330a := f.afdeling3 t bezit .schadeloosstelling330a && uittreder.any fun u => (f.toekennersvorm t).any (u.vervalt · vanKracht)
    inEenHand333 := f.inEenHand t bezit
    groepsmaatschappij333a := t.groep }

/-- **Wie in de verdwenen bv aandeelhouder was, wordt het in de bv die blijft of in haar moeder, als die de aandelen geeft.** Aandelen die de verkrijger al had, aandelen van wie geld vroeg, en
aandelen in een volle dochter verdwijnen gewoon. Zijn beide bv's van één persoon en komen er geen aandelen bij, dan houdt hij wat hij had. -/
theorem art2_311_lid2_metAfdeling3 : let nv (n h : Nat) : Fusiepartij := { nummer := n, vorm := .naamlozeVennootschap, houders := [h] }; let bv (h : List Nat) : Fusiepartij := { nummer := 2, vorm := .beslotenVennootschap, houders := h }; let d := Datum.nr ⟨2026, 9, 1⟩
    let f (h : List Nat) : Fusie := { partijen := [nv 1 8, bv h], verkrijger := .partij 1 }; let u : Titel7Uittreder := { soort := .stemrechtloos, meegedeeldOp := some d, gevraagdOp := some (d + 5) }
    let na (t : Fusietoekenning) (bezit : List Titel7Aandeelbezit) (h : List Nat) (houder : Nat) (hd : Aandeelhouding) (u : Option Titel7Uittreder) := (f h).opvolging { inRechtspersoon := 2, aandelen := some (3, 1, 1), uitkomst := (f h).uitkomst t bezit houder hd u (d + 40) }
    let b : List Titel7Aandeelbezit := [⟨1, 9, none⟩, ⟨2, 9, none⟩]; let zusters : Fusie := { partijen := [nv 1 9, bv [9]], verkrijger := .partij 1 }
    let z (t : Fusietoekenning) := zusters.opvolging { inRechtspersoon := 2, aandelen := some (3, 1, 1), uitkomst := zusters.uitkomst t [] 9 .eigenRekening none (d + 40) }
    na .verkrijger [] [9] 9 .eigenRekening none = .lidOfAandeelhouderVan 1 ∧ na (.groepsmaatschappij 5 .naamlozeVennootschap) [] [9] 9 .eigenRekening none = .lidOfAandeelhouderVan 5 ∧
    na .verkrijger [] [1, 9] 1 .eigenRekening none = .niets ∧ na .verkrijger [] [6, 9] 6 (.voorRekeningVan 1 true) none = .niets ∧ na .verkrijger [] [1, 9] 9 .eigenRekening none = .lidOfAandeelhouderVan 1 ∧
    na .verkrijger [] [9] 9 .eigenRekening (some u) = .niets ∧ na .verkrijger [] [9] 9 .eigenRekening (some { u with gevraagdOp := some (d + 40) }) = .lidOfAandeelhouderVan 1 ∧
    na (.groepsmaatschappij 5 .beslotenVennootschap) [] [9] 9 .eigenRekening (some u) = .lidOfAandeelhouderVan 5 ∧ na .geen b [9] 9 .eigenRekening none = .lidOfAandeelhouderVan 1 ∧ z .geen = .niets ∧ z .verkrijger = .lidOfAandeelhouderVan 1 ∧ na .verkrijger b [9] 9 .eigenRekening none = .lidOfAandeelhouderVan 1 ∧
    na .verkrijger [] [1] 1 .eigenRekening none = .niets ∧ (zusters.uitkomst .geen [] 9 .eigenRekening none d).inEenHand333 = true ∧ ((f [9]).uitkomst .geen b 9 .eigenRekening none d).inEenHand333 = false := by decide +kernel

/-- **Geeft een groepsmaatschappij de aandelen, dan wordt niemand aandeelhouder van de verkrijger zelf** (art. 2:333a lid 1, tweede volzin), welke aandelen hij ook had. -/
theorem art2_333a_lid1_nietVanVerkrijger (f : Fusie) (g : Nat) (v : Rechtsvorm) (bezit : List Titel7Aandeelbezit) (houder : Nat) (h : Aandeelhouding) (u : Option Titel7Uittreder) (d : Dag)
    (b : Fusiebelang) (hb : b.uitkomst = f.uitkomst (.groepsmaatschappij g v) bezit houder h u d) (n : Nat) (hn : f.opvolging b = .lidOfAandeelhouderVan n) : n = g := by
  have hg : b.uitkomst.groepsmaatschappij333a = some g := by rw [hb]; rfl
  simp only [Fusie.opvolging, hg, Option.getD_some] at hn
  split at hn
  · cases hn
  · split at hn
    · cases hn
    · injection hn with h; exact h.symm

/-! ## De hele weg naar de akte (art. 2:318 met afdeling 3) -/

/-- De weg naar de akte als er een nv of bv meedoet. -/
@[artikel "2:324", artikel "2:330a" 3]
structure FusieVennootschapstraject where
  /-- Alles van afdeling 2, met per partij het besluit van haar vergadering. -/
  basis : Fusietraject
  toekenning : Fusietoekenning := .verkrijger
  bezit : List Titel7Aandeelbezit := []
  /-- Hoe elke nv of bv besluit. -/
  weg : Nat → Titel7Besluitweg := fun _ => .vergadering {}
  /-- De groepsmaatschappij, als die de aandelen toekent. -/
  moeder : Option Fusiemoeder := none
  /-- Geldige verzoeken om schadeloosstelling: het bedrag en wat is betaald. -/
  schadeloosstellingen : List (Nat × Nat) := []
  /-- De vennootschappen die besloten dat de verkrijger die moet voldoen. -/
  verkrijgerVoldoet : List Nat := []

/-- Art. 2:317, 2:330, 2:331 en 2:333 lid 3: deze partij besloot goed. Is zij geen nv of bv, of geldt alleen art. 2:329, dan telt alleen afdeling 2. -/
@[artikel "2:330" 1, artikel "2:331" 1, artikel "2:331" 4, artikel "2:333" 3]
def FusieVennootschapstraject.besloten (t : FusieVennootschapstraject) (p : Fusiepartij) (op : Dag) : Bool :=
  let f := t.basis.fusie
  if f.afdeling3 t.toekenning t.bezit .besluit330 && p.vennootschap then
    titel7VennootschapBesloot p.vorm (t.basis.besluit p.nummer) (t.weg p.nummer) (f.bestuursrol p) t.basis.aangekondigd (t.basis.icbe p.nummer) op
  else t.basis.besloten p op

/-- Art. 2:318 lid 1 met afdeling 3: de akte mag op deze dag worden verleden. -/
@[artikel "2:318" 1, artikel "2:330a" 3, artikel "2:333a" 2]
def FusieVennootschapstraject.akteMag (t : FusieVennootschapstraject) (op : Dag) : Bool :=
  let f := t.basis.fusie
  f.toegestaan && f.partijen.all (t.besloten · op) && titel7AkteMag t.basis.aangekondigd t.basis.verzetten op &&
    (!f.afdeling3 t.toekenning t.bezit .schadeloosstelling330a || titel7NotarisMagPasseren t.schadeloosstellingen (f.vennootschappen t.toekenning) t.verkrijgerVoldoet) &&
    match t.toekenning with
      | .groepsmaatschappij g vorm => t.moeder.any (·.inOrde g vorm f.verkrijger.nummer t.basis.aangekondigd op)
      | .verkrijger | .geen => true

/-- **Een bv neemt haar volle dochter over met twee bestuursbesluiten, en een maand en een dag na de aankondiging kan de notaris de akte maken.** Vraagt vijf procent op tijd om een vergadering, dan moet die
er komen, met een besluit dat aan art. 2:317 en 2:330 voldoet. Is de dochter niet helemaal van de verkrijger, dan moet de vergadering van de dochter zelf besluiten. -/
theorem art2_331_heleWeg : let twee := Datum.nr ⟨2026, 10, 2⟩; let p (n h : Nat) : Fusiepartij := { nummer := n, vorm := .beslotenVennootschap, houders := [h] }; let b : Titel7Bestuursbesluit := { op := twee, aangekondigdOp := some (Datum.nr ⟨2026, 9, 1⟩), geplaatst := 100 }
    let t (h : Nat) (a d : Titel7Besluitweg) : FusieVennootschapstraject := { basis := { fusieVoorbeeldtraject with fusie := { partijen := [p 1 8, p 2 h], verkrijger := .partij 1 } }, weg := fun n => if n == 1 then a else d }
    let gestuit : Titel7Besluitweg := .bestuur { b with verzoeken := [⟨5, twee - 1, true⟩] }
    (t 1 (.bestuur b) (.bestuur b)).akteMag twee = true ∧ (t 1 (.bestuur b) (.bestuur b)).akteMag (twee - 1) = false ∧ (t 1 gestuit (.bestuur b)).akteMag twee = false ∧ (t 1 (.vergadering {}) (.bestuur b)).akteMag twee = true ∧
    (t 9 (.bestuur b) (.bestuur b)).akteMag twee = false ∧ (t 9 (.bestuur b) (.vergadering {})).akteMag twee = true ∧ (t 1 (.bestuur { b with op := twee + 1 }) (.bestuur b)).akteMag twee = false ∧
    (t 9 (.vergadering { notulenNotarieel := false }) (.vergadering {})).akteMag twee = false ∧ (t 9 (.vergadering { groepen := [{}] }) (.vergadering {})).akteMag twee = false ∧
    { t 9 (.bestuur b) (.vergadering {}) with schadeloosstellingen := [(500, 0)] }.akteMag twee = false ∧ { t 9 (.bestuur b) (.vergadering {}) with schadeloosstellingen := [(500, 0)], verkrijgerVoldoet := [1, 2] }.akteMag twee = true := by decide +kernel

/-- **Neemt een stichting haar eigen bv over, dan heeft de bv geen twee derden en geen notariële notulen nodig**, want van afdeling 3 geldt dan alleen de inzage. Gaat dezelfde bv op in een andere bv, dan wel.
Geeft een moeder de aandelen, dan kan de akte niet zonder haar besluit. -/
theorem art2_333_heleWeg : let twee := Datum.nr ⟨2026, 10, 2⟩; let laag : Stemming := { voor := 5, uitgebracht := 9, vertegenwoordigd := 40, geplaatst := 100 }; let bv : Fusiepartij := { nummer := 2, vorm := .beslotenVennootschap, houders := [1] }
    let b (v : Rechtsvorm) (n : Nat) : Titel7Besluit := if n == 1 then { fusieBvBesluit with vorm := v, door := if v == .stichting then .bestuur else .algemeneVergadering } else { fusieBvBesluit with stemming := laag }
    let a (v : Rechtsvorm) : Fusietraject := { fusieVoorbeeldtraject with fusie := { partijen := [{ nummer := 1, vorm := v }, bv], verkrijger := .partij 1 }, stichting := fun _ => { alleBepalingenWijzigbaar := true }, besluit := b v }
    let t (v : Rechtsvorm) : FusieVennootschapstraject := { basis := a v, weg := fun n => .vergadering { notulenNotarieel := n == 1 } }
    let g : FusieVennootschapstraject := { basis := fusieVoorbeeldtraject, toekenning := .groepsmaatschappij 5 .beslotenVennootschap }; let m : Fusiemoeder := { besluit := fusieBvBesluit, groepVan := fun _ => some 1, kapitaal := [(5, 100)], geplaatst := 100 }
    (t .stichting).akteMag twee = true ∧ (t .beslotenVennootschap).akteMag twee = false ∧ { t .beslotenVennootschap with weg := fun _ => .vergadering {} }.akteMag twee = false ∧
    { t .stichting with schadeloosstellingen := [(500, 0)] }.akteMag twee = true ∧
    g.akteMag twee = false ∧ { g with moeder := some m }.akteMag twee = true ∧ { g with moeder := some { m with kapitaal := [(5, 50)] } }.akteMag twee = false := by decide +kernel

end Wetgeving.BurgerlijkWetboek
