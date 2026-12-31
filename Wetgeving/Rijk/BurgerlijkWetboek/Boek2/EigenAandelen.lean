import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Aandelen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Besluitvorming

/-!
# Burgerlijk Wetboek Boek 2, titel 4 afdeling 3: aandelen uitgeven en eigen aandelen (art. 2:95–2:98d)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

Kapitaal is het nominale bedrag in hele eurocenten.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Geen eigen aandelen nemen (art. 2:95) -/

/-- Wie een aandeel neemt bij de uitgifte. -/
@[artikel "2:95" 1, artikel "2:95" 3]
inductive Nemer where
  /-- De nv zelf, bij de oprichting of later. -/
  | vennootschap (bijOprichting : Bool)
  /-- Een ander in eigen naam, maar voor rekening van de nv. -/
  | stroman
  | ander
  deriving DecidableEq, Repr

/-- Van wie het aandeel daarna is, of wie moet volstorten. -/
@[artikel "2:95" 2, artikel "2:95" 3]
inductive Nemersgevolg where
  | bestuurders | oprichters
  /-- Wie het aandeel nam. -/
  | nemerZelf
  deriving DecidableEq, Repr

/-- Art. 2:95: neemt de nv eigen aandelen, dan gaan zij op dat moment over op de gezamenlijke bestuurders, of bij de oprichting op de oprichters, die elk hoofdelijk moeten volstorten met wettelijke rente. Een stroman heeft ze voor
eigen rekening. -/
@[artikel "2:95" 1, artikel "2:95" 2, artikel "2:95" 3]
def Nemer.gevolg : Nemer → Nemersgevolg
  | .vennootschap bijOprichting => if bijOprichting then .oprichters else .bestuurders
  | _ => .nemerZelf

/-- Een bedrag met de wettelijke rente tot de dag van betaling. Zo betalen bestuurders of oprichters, ieder voor het geheel: de volstorting sinds het nemen (art. 2:95 lid 2), de
prijs sinds de verkrijging (art. 2:98a lid 2 en 2:98d lid 2) en de waarde sinds het einde van de laatste dag van de drie jaren (art. 2:98a lid 3 en 2:98d lid 3). -/
@[artikel "2:95" 2, artikel "2:98a" 2, artikel "2:98a" 3, artikel "2:98d" 2, artikel "2:98d" 3]
def vergoedingMetRente (voet : Dag → Nat) (bedrag : Nat) (sinds betaaldOp : Dag) : Nat := bedrag + art6_119_rente voet bedrag sinds betaaldOp

/-- Art. 2:95 lid 2: wat bestuurders of oprichters ieder voor het geheel volstorten: het openstaande bedrag "met de wettelijke rente van dat tijdstip af". Wie het aandeel zelf heeft,
is alleen de volstorting schuldig. -/
@[artikel "2:95" 2, artikel "2:95" 3]
def Nemer.volstorting (n : Nemer) (voet : Dag → Nat) (openstaand : Nat) (genomen betaaldOp : Dag) : Nat :=
  if n.gevolg == .nemerZelf then openstaand else vergoedingMetRente voet openstaand genomen betaaldOp

/-- **Een nv die haar eigen aandelen neemt, bezorgt haar bestuurders een rekening**: ieder van hen moet het hele bedrag volstorten. Een stroman draait er zelf voor op. -/
theorem art2_95_bestuurders (b : Nat) : (Nemer.vennootschap false).gevolg = .bestuurders ∧ (Nemer.vennootschap true).gevolg = .oprichters ∧ Nemer.stroman.gevolg = .nemerZelf ∧
    VerdelingAansprakelijkheid.hoofdelijk.teVorderen b 3 = (b, 1) := ⟨rfl, rfl, rfl, rfl⟩

/-- **De bestuurders betalen de storting met rente, een stroman alleen de storting.** -/
theorem art2_95_rente : let van := Datum.nr ⟨2021, 1, 1⟩; let tot := Datum.nr ⟨2022, 1, 1⟩
    (Nemer.vennootschap false).volstorting (fun _ => 400) 10000 van tot = 10400 ∧ (Nemer.vennootschap true).volstorting (fun _ => 400) 10000 van tot = 10400 ∧
    Nemer.stroman.volstorting (fun _ => 400) 10000 van tot = 10000 := by decide +kernel

/-! ## Uitgifte (art. 2:96, 2:96b en 2:97) -/

/-- Waarom iemand aandelen krijgt, voor art. 2:96 lid 5 en 2:96a lid 8. -/
@[artikel "2:96" 5, artikel "2:96a" 8]
inductive Uitgiftesoort where
  | aandelen
  /-- Een recht om aandelen te nemen, zoals een optie. -/
  | optieVerlenen
  /-- Aandelen voor wie een eerder verkregen recht uitoefent. -/
  | optieUitoefenen
  deriving DecidableEq, Repr

/-- Art. 2:96 lid 5, 2:96a lid 8 en 2:96b: de regels over uitgifte en voorkeursrecht gelden: ook bij het verlenen van opties, niet bij het uitoefenen, en nooit voor een beleggingsmaatschappij met veranderlijk kapitaal. -/
@[artikel "2:96" 5, artikel "2:96a" 8, artikel "2:96b"]
def Uitgiftesoort.regelsGelden (u : Uitgiftesoort) (fonds : Option Beleggingsfonds) : Bool := u != .optieUitoefenen && !fonds.any (·.veranderlijkKapitaal)

/-- Waarop de aanwijzing van een ander orgaan berust. -/
@[artikel "2:96" 1, artikel "2:96" 2, artikel "2:96a" 6, artikel "2:96a" 7]
inductive Aanwijzingsgrond where
  | statuten
  /-- Een besluit van de algemene vergadering. `soortenAkkoord`: per soort aandelen "aan wier rechten de uitgifte afbreuk doet", of de houders het vooraf of tegelijk goedkeurden. -/
  | besluitAV (stemming : Stemming) (soortenAkkoord : List Bool)
  | anders
  deriving DecidableEq, Repr

/-- Een aanwijzing van een ander orgaan dan de algemene vergadering om aandelen uit te geven, of het voorkeursrecht te beperken. -/
@[artikel "2:96" 1, artikel "2:96a" 6]
structure Aanwijzing where
  orgaan : Vennootschapsorgaan
  grond : Aanwijzingsgrond := .statuten
  vanaf : Dag
  jaren : Nat
  /-- Hoeveel aandelen er mogen worden uitgegeven; `none`: niet bepaald. -/
  maximum : Option Nat
  /-- Bij de aanwijzing is bepaald dat zij kan worden ingetrokken. -/
  herroepelijk : Bool := false
  ingetrokken : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 2:96 lid 1 en 2:96a lid 6: de aanwijzing loopt op deze dag. Een verlenging is een nieuwe periode, en intrekken kan alleen als dat erbij is bepaald. Leeskeuze: het orgaan moet "voor een bepaalde duur van ten hoogste vijf
jaren" zijn aangewezen, dus een aanwijzing voor zes jaar is er geen. Bij de machtiging van art. 2:98 lid 4 staat dat zij "geldt voor ten hoogste vijf jaar"; die werkt wel, maar korter. -/
@[artikel "2:96" 1, artikel "2:96a" 6]
def Aanwijzing.geldt (a : Aanwijzing) (op : Dag) : Bool :=
  a.orgaan.orgaan && a.grond != .anders && decide (a.jaren ≤ 5) && decide (a.vanaf ≤ op ∧ op ≤ Kalender.jarenLater a.vanaf a.jaren) && !(a.herroepelijk && a.ingetrokken.any (· ≤ op))

/-- Art. 2:96 lid 1 en 2: het orgaan mag op grond van de aanwijzing in totaal zoveel aandelen uitgeven. Bij de aanwijzing "moet zijn bepaald hoeveel". Een aanwijzing door de vergadering vraagt de goedkeuring van elke benadeelde soort. -/
@[artikel "2:96" 1, artikel "2:96" 2]
def Aanwijzing.magUitgeven (a : Aanwijzing) (op : Dag) (totaal : Nat) : Bool :=
  a.geldt op && a.maximum.any (totaal ≤ ·) && match a.grond with
    | .besluitAV s akkoord => s.volstrekt && akkoord.all id
    | _ => true

/-- Art. 2:96a lid 6 en 7: het orgaan mag het voorkeursrecht beperken of uitsluiten. Een besluit van de vergadering "tot aanwijzing" vraagt twee derde van de stemmen als minder dan de helft van het kapitaal er is. -/
@[artikel "2:96a" 6, artikel "2:96a" 7]
def Aanwijzing.magVoorkeursrechtBeperken (a : Aanwijzing) (op : Dag) : Bool :=
  a.geldt op && match a.grond with
    | .besluitAV s _ => s.zwaarderBijLageOpkomst
    | _ => true

/-- Een besluit om aandelen uit te geven, of een recht om ze te nemen te verlenen. -/
@[artikel "2:96" 1, artikel "2:96" 2, artikel "2:96" 5, artikel "2:96b"]
structure Uitgiftebesluit where
  op : Dag
  door : Vennootschapsorgaan
  aantal : Nat
  soort : Uitgiftesoort := .aandelen
  /-- De nv is misschien een beleggingsmaatschappij met veranderlijk kapitaal. -/
  fonds : Option Beleggingsfonds := none
  /-- Wat op grond van dezelfde aanwijzing al is uitgegeven. -/
  alUitgegeven : Nat := 0
  aanwijzing : Option Aanwijzing := none
  /-- Lid 2: per soort aandelen waarvan de rechten achteruitgaan: de houders keurden het vooraf of tegelijk goed. -/
  benadeeldeSoortenAkkoord : List Bool := []
  deriving DecidableEq, Repr

/-- Art. 2:96 lid 1, 2 en 5 en 2:96b: het besluit is geldig: van de algemene vergadering, met instemming van de benadeelde soorten, of van een aangewezen orgaan binnen het maximum. Wie een eerder verkregen recht uitoefent, krijgt zijn aandelen
zonder zo'n besluit, en een beleggingsmaatschappij met veranderlijk kapitaal geeft vrij uit. -/
@[artikel "2:96" 1, artikel "2:96" 2, artikel "2:96" 5, artikel "2:96b"]
def Uitgiftebesluit.geldig (u : Uitgiftebesluit) : Bool :=
  !u.soort.regelsGelden u.fonds || if u.door == .algemeneVergadering then u.benadeeldeSoortenAkkoord.all id
    else u.aanwijzing.any fun a => a.orgaan == u.door && a.magUitgeven u.op (u.alUitgegeven + u.aantal)

/-- **Het bestuur kan pas aandelen uitgeven als de aandeelhouders hebben gezegd hoeveel, en niet langer dan vijf jaar.** Een aanwijzing zonder aantal is niets waard. De vergadering zelf heeft de instemming nodig van wie erop
achteruitgaat. -/
theorem art2_96_bestuur : let d := Datum.nr ⟨2026, 3, 1⟩
    let a : Aanwijzing := { orgaan := .bestuur, vanaf := d, jaren := 5, maximum := some 100 }
    let u : Uitgiftebesluit := { op := d, door := .bestuur, aantal := 60, alUitgegeven := 40, aanwijzing := some a }
    u.geldig = true ∧ ({ u with aantal := 61 } : Uitgiftebesluit).geldig = false ∧ ({ u with aanwijzing := none } : Uitgiftebesluit).geldig = false ∧ ({ u with aanwijzing := some { a with maximum := none } } : Uitgiftebesluit).geldig = false ∧
    ({ u with op := Datum.nr ⟨2031, 3, 1⟩ } : Uitgiftebesluit).geldig = true ∧ ({ u with op := Datum.nr ⟨2031, 3, 2⟩ } : Uitgiftebesluit).geldig = false ∧ ({ u with aanwijzing := some { a with jaren := 6 } } : Uitgiftebesluit).geldig = false ∧
    ({ u with op := d - 1 } : Uitgiftebesluit).geldig = false ∧ ({ u with door := .raadVanCommissarissen } : Uitgiftebesluit).geldig = false ∧
    ({ u with aanwijzing := some { a with ingetrokken := some d } } : Uitgiftebesluit).geldig = true ∧ ({ u with aanwijzing := some { a with ingetrokken := some d, herroepelijk := true } } : Uitgiftebesluit).geldig = false ∧
    ({ u with aanwijzing := some { a with herroepelijk := true } } : Uitgiftebesluit).geldig = true ∧ ({ a with orgaan := .buitenstaander } : Aanwijzing).geldt d = false ∧ ({ a with grond := .anders } : Aanwijzing).geldt d = false ∧
    ({ u with door := .algemeneVergadering, aantal := 999 } : Uitgiftebesluit).geldig = true ∧
    ({ u with door := .algemeneVergadering, benadeeldeSoortenAkkoord := [true, false] } : Uitgiftebesluit).geldig = false := by decide +kernel

/-- **Wat de vergadering niet zonder de benadeelde soort kan, kan zij ook niet via het bestuur.** Een aanwijzing door de vergadering vraagt hun goedkeuring en een gewone meerderheid; staat zij in de statuten, dan niet. Opties verlenen telt
als uitgeven, opties uitoefenen niet. -/
theorem art2_96_lid2_viaBestuur : let d := Datum.nr ⟨2026, 3, 1⟩; let s : Stemming := { voor := 6, uitgebracht := 10, vertegenwoordigd := 40, geplaatst := 100 }
    let u (g : Aanwijzingsgrond) : Uitgiftebesluit := { op := d, door := .bestuur, aantal := 10, aanwijzing := some { orgaan := .bestuur, grond := g, vanaf := d, jaren := 5, maximum := some 10 } }
    (u (.besluitAV s [])).geldig = true ∧ (u (.besluitAV s [true])).geldig = true ∧ (u (.besluitAV s [true, false])).geldig = false ∧ (u (.besluitAV { s with voor := 5 } [])).geldig = false ∧
    ({ u .anders with soort := .optieVerlenen } : Uitgiftebesluit).geldig = false ∧ ({ u .anders with soort := .optieUitoefenen } : Uitgiftebesluit).geldig = true ∧
    ({ u .anders with fonds := some {} } : Uitgiftebesluit).geldig = true ∧ ({ u .anders with fonds := some { inStatuten := false } } : Uitgiftebesluit).geldig = false := by decide +kernel

/-- Art. 2:96 lid 3 en 2:96a lid 7, tweede zin: de tekst van een besluit van de algemene vergadering (tot uitgifte, tot aanwijzing, of over het voorkeursrecht) ligt binnen acht dagen bij het handelsregister. Voor een besluit van een ander orgaan
geldt dat niet, en ook niet bij het uitoefenen van een eerder verkregen recht (art. 2:96 lid 5) of bij een beleggingsmaatschappij met veranderlijk kapitaal (art. 2:96b). -/
@[artikel "2:96" 3, artikel "2:96" 5, artikel "2:96a" 7, artikel "2:96b"]
def art2_96_lid3_neergelegd (soort : Uitgiftesoort) (fonds : Option Beleggingsfonds) (door : Vennootschapsorgaan) (besluit : Dag) (tekst : Option Dag) : Bool :=
  !soort.regelsGelden fonds || door != .algemeneVergadering || binnenTermijn besluit (.dagen 8) tekst

/-- Een uitgifte in een kwartaal: "aantal en soort" (art. 2:96 lid 4). -/
@[artikel "2:96" 4]
structure Kwartaaluitgifte where
  waarom : Uitgiftesoort := .aandelen
  aantal : Nat
  /-- De soort aandelen, als nummer. -/
  soort : Nat
  deriving DecidableEq, Repr

/-- Art. 2:96 lid 4: binnen acht dagen na het kwartaal is "elke uitgifte" opgegeven, met aantal en soort. Aandelen voor wie een eerder verkregen recht uitoefent, hoeven er niet bij (lid 5), en een beleggingsmaatschappij met veranderlijk kapitaal geeft
niets op (art. 2:96b). Zijn er twee gelijke uitgiften, dan staan zij er allebei in. `opgave`: de dag en wat er is opgegeven. -/
@[artikel "2:96" 4, artikel "2:96" 5, artikel "2:96b"]
def art2_96_lid4_opgegeven (fonds : Option Beleggingsfonds) (eindeKwartaal : Dag) (uitgiften : List Kwartaaluitgifte) (opgave : Option (Dag × List Kwartaaluitgifte)) : Bool :=
  let opTeGeven := uitgiften.filter (·.waarom.regelsGelden fonds)
  opTeGeven.isEmpty || opgave.any fun (dag, vermeld) => binnenTermijn eindeKwartaal (.dagen 8) (some dag) && opTeGeven.all fun u => decide (opTeGeven.count u ≤ vermeld.count u)

/-- **Geeft het bestuur uit, dan is er geen besluit van de vergadering om neer te leggen; wijst de vergadering alleen iemand aan, dan is er geen uitgifte om op te geven.** De opgave noemt elke uitgifte. -/
theorem art2_96_register : let d := Datum.nr ⟨2026, 9, 30⟩; let a : Kwartaaluitgifte := { aantal := 60, soort := 1 }; let b : Kwartaaluitgifte := { aantal := 5, soort := 2 }
    let tekst := art2_96_lid3_neergelegd .aandelen none; let opgave := art2_96_lid4_opgegeven none d
    tekst .algemeneVergadering d (some (d + 8)) = true ∧ tekst .algemeneVergadering d (some (d + 9)) = false ∧ tekst .algemeneVergadering d none = false ∧ tekst .bestuur d none = true ∧
    art2_96_lid3_neergelegd .optieVerlenen none .algemeneVergadering d none = false ∧ art2_96_lid3_neergelegd .optieUitoefenen none .algemeneVergadering d none = true ∧ art2_96_lid3_neergelegd .aandelen (some {}) .algemeneVergadering d none = true ∧
    opgave [] none = true ∧ opgave [a] none = false ∧ opgave [a, b] (some (d + 8, [b, a])) = true ∧ opgave [a, b] (some (d + 8, [a])) = false ∧ opgave [a, a] (some (d + 8, [a, b])) = false ∧ opgave [a, a] (some (d + 8, [a, b, a])) = true ∧ opgave [a] (some (d + 9, [a])) = false ∧
    opgave [{ a with waarom := .optieUitoefenen }] none = true ∧ opgave [{ a with waarom := .optieVerlenen }] none = false ∧ art2_96_lid4_opgegeven (some {}) d [a] none = true := by decide +kernel

/-- Art. 2:97: hoeveel er wordt geplaatst als minder is ingeschreven dan bekendgemaakt: alleen iets als de voorwaarden dat uitdrukkelijk bepalen. -/
@[artikel "2:97"]
def art2_97_geplaatst (bekendgemaakt ingeschreven : Nat) (ookLagerBepaald : Bool) : Nat := if bekendgemaakt ≤ ingeschreven then bekendgemaakt else if ookLagerBepaald then ingeschreven else 0

/-- **Mislukt een emissie, dan gaat zij helemaal niet door, tenzij het prospectus iets anders zei.** De aandeelhouders beslissen bij het geven van opties, niet als iemand ze gebruikt. Een beleggingsfonds geeft vrij uit. -/
theorem art2_97_mislukt :
    art2_97_geplaatst 100 90 false = 0 ∧ art2_97_geplaatst 100 90 true = 90 ∧ art2_97_geplaatst 100 130 false = 100 ∧ art2_97_geplaatst 100 100 false = 100 ∧
    Uitgiftesoort.optieVerlenen.regelsGelden none = true ∧ Uitgiftesoort.optieUitoefenen.regelsGelden none = false ∧ Uitgiftesoort.aandelen.regelsGelden none = true ∧
    Uitgiftesoort.aandelen.regelsGelden (some {}) = false ∧ Uitgiftesoort.aandelen.regelsGelden (some { vergunningBeheerder := false }) = true := by decide +kernel

/-! ## Voorkeursrecht (art. 2:96a) -/

/-- Een aandeelhouder bij een uitgifte. Heeft hij ook aandelen van de beperkte soorten van lid 2, dan staan die op een eigen regel. -/
@[artikel "2:96a" 1, artikel "2:96a" 2]
structure Voorkeurshouder where
  /-- Het gezamenlijke bedrag van zijn aandelen. -/
  bedrag : Nat
  /-- Lid 2: zijn aandelen delen niet of maar beperkt boven een percentage in de winst, of boven het nominale bedrag in het overschot na vereffening. -/
  beperktInWinstOfOverschot : Bool := false
  deriving DecidableEq, Repr

/-- De omstandigheden van de uitgifte. -/
@[artikel "2:96a" 1, artikel "2:96a" 2, artikel "2:96a" 3, artikel "2:96a" 6, artikel "2:96a" 8]
structure Voorkeursuitgifte where
  aantal : Nat
  soort : Uitgiftesoort := .aandelen
  fonds : Option Beleggingsfonds := none
  inNatura : Bool := false
  /-- Aan werknemers van de nv of een groepsmaatschappij. -/
  aanWerknemers : Bool := false
  /-- Lid 3: de nieuwe aandelen delen zelf beperkt in winst of overschot. -/
  beperkteSoort : Bool := false
  /-- Lid 1: de statuten geven ook bij inbreng anders dan in geld een voorkeursrecht. -/
  ruimerBijInbreng : Bool := false
  /-- Lid 2: de statuten geven ook houders van beperkte aandelen een voorkeursrecht. -/
  ruimerVoorBeperkten : Bool := false
  /-- Lid 3: de statuten geven ook op nieuwe beperkte aandelen een voorkeursrecht. -/
  ruimerOpBeperkteSoort : Bool := false
  /-- Lid 6: het voorkeursrecht geldt nog maar voor zoveel van de aandelen; `some 0`: uitgesloten. -/
  beperktTot : Option Nat := none
  deriving DecidableEq, Repr

/-- Art. 2:96a lid 1–3, 6 en 8 en 2:96b: hoeveel nieuwe aandelen elke houder mag nemen, naar evenredigheid. De statuten kunnen van lid 1 (natura), 2 en 3 elk apart afwijken, maar niet voor aandelen aan werknemers. -/
@[artikel "2:96a" 1, artikel "2:96a" 2, artikel "2:96a" 3, artikel "2:96a" 6, artikel "2:96a" 8, artikel "2:96b"]
def Voorkeursuitgifte.rechten (u : Voorkeursuitgifte) (houders : List Voorkeurshouder) : List Nat :=
  if !u.soort.regelsGelden u.fonds || u.aanWerknemers || (u.inNatura && !u.ruimerBijInbreng) || (u.beperkteSoort && !u.ruimerOpBeperkteSoort) then houders.map fun _ => 0
  else evenredig (min u.aantal (u.beperktTot.getD u.aantal)) (houders.map fun h => if h.beperktInWinstOfOverschot && !u.ruimerVoorBeperkten then 0 else h.bedrag)

/-- **Een aandeelhouder kan zijn deel van de nv houden als er nieuwe aandelen komen**, maar niet bij aandelen voor het personeel of voor een ingebracht bedrijf. Een houder van preferente aandelen doet niet mee, tenzij de statuten
het zeggen. -/
theorem art2_96a_deel : let u : Voorkeursuitgifte := { aantal := 100 }
    u.rechten [{ bedrag := 30 }, { bedrag := 70 }] = [30, 70] ∧ u.rechten [{ bedrag := 50 }, { bedrag := 50, beperktInWinstOfOverschot := true }] = [100, 0] ∧
    ({ u with ruimerVoorBeperkten := true } : Voorkeursuitgifte).rechten [{ bedrag := 50 }, { bedrag := 50, beperktInWinstOfOverschot := true }] = [50, 50] ∧
    ({ u with inNatura := true } : Voorkeursuitgifte).rechten [{ bedrag := 50 }] = [0] ∧ ({ u with inNatura := true, ruimerBijInbreng := true } : Voorkeursuitgifte).rechten [{ bedrag := 50 }] = [100] ∧
    ({ u with aanWerknemers := true, ruimerBijInbreng := true, ruimerVoorBeperkten := true, ruimerOpBeperkteSoort := true } : Voorkeursuitgifte).rechten [{ bedrag := 50 }] = [0] ∧ ({ u with beperkteSoort := true } : Voorkeursuitgifte).rechten [{ bedrag := 50 }] = [0] ∧
    ({ u with beperktTot := some 0 } : Voorkeursuitgifte).rechten [{ bedrag := 50 }] = [0] := by decide

/-- **De statuten kunnen één uitzondering schrappen en de andere laten staan, en een beperkt voorkeursrecht is nog geen uitgesloten voorkeursrecht.** Wie een optie uitoefent, hoeft de anderen niet voor te laten gaan. -/
theorem art2_96a_apart : let gewoon : Voorkeurshouder := { bedrag := 50 }; let pref : Voorkeurshouder := { bedrag := 50, beperktInWinstOfOverschot := true }; let u : Voorkeursuitgifte := { aantal := 100 }
    ({ u with inNatura := true, ruimerBijInbreng := true } : Voorkeursuitgifte).rechten [gewoon, pref] = [100, 0] ∧ ({ u with inNatura := true, ruimerVoorBeperkten := true, ruimerOpBeperkteSoort := true } : Voorkeursuitgifte).rechten [gewoon, pref] = [0, 0] ∧
    ({ u with beperkteSoort := true, ruimerOpBeperkteSoort := true } : Voorkeursuitgifte).rechten [gewoon, pref] = [100, 0] ∧ ({ u with beperkteSoort := true, ruimerBijInbreng := true, ruimerVoorBeperkten := true } : Voorkeursuitgifte).rechten [gewoon] = [0] ∧
    ({ u with beperktTot := some 50 } : Voorkeursuitgifte).rechten [gewoon, gewoon] = [25, 25] ∧ ({ u with beperktTot := some 500 } : Voorkeursuitgifte).rechten [gewoon] = [100] ∧
    ({ u with soort := .optieVerlenen } : Voorkeursuitgifte).rechten [gewoon] = [100] ∧ ({ u with soort := .optieUitoefenen } : Voorkeursuitgifte).rechten [gewoon] = [0] ∧ ({ u with fonds := some {} } : Voorkeursuitgifte).rechten [gewoon] = [0] := by decide

/-- Er worden nooit meer aandelen toegezegd dan er komen. -/
theorem art2_96a_nietMeer (u : Voorkeursuitgifte) (hs : List Voorkeurshouder) : (u.rechten hs).sum ≤ u.aantal := by
  unfold Voorkeursuitgifte.rechten
  split
  · have : ∀ l : List Voorkeurshouder, (l.map fun _ => 0).sum = 0 := by intro l; induction l <;> simp_all
    rw [this]; exact Nat.zero_le _
  · exact Nat.le_trans (evenredig_nietMeer _ _) (Nat.min_le_left _ _)

/-- Hoe de uitgifte met voorkeursrecht is aangekondigd (art. 2:96a lid 4). -/
@[artikel "2:96a" 4]
inductive Emissieaankondiging where
  | staatscourantEnDagblad (staatscourant dagblad : Option Dag)
  /-- Schriftelijk aan het adres dat de aandeelhouders opgaven. `alleOpNaam`: alle aandelen luiden op naam; `aanAllen`: alle aandeelhouders kregen haar. -/
  | brieven (alleOpNaam aanAllen : Bool) (verzonden : Dag)
  deriving DecidableEq, Repr

/-- Art. 2:96a lid 4 en 5: de aankondiging is goed en de laatste dag van het voorkeursrecht niet te vroeg. Zij noemt het tijdvak, en dat duurt ten minste twee weken na de Staatscourant of na het versturen van de brieven. Ook het landelijke dagblad
is verplicht; het telt niet voor de twee weken, maar komt natuurlijk niet pas na het tijdvak. Brieven kunnen alleen als alle aandelen op naam staan. Eindigen de twee weken in een weekend of op een feestdag, dan verlengt de Algemene termijnenwet ze. -/
@[artikel "2:96a" 4, artikel "2:96a" 5]
def Emissieaankondiging.genoegTijd (a : Emissieaankondiging) (tijdvakVermeld : Bool) (laatsteDag : Dag) : Bool := tijdvakVermeld && match a with
  | .staatscourantEnDagblad s d => d.any (· ≤ laatsteDag) && s.any fun s => (AlgemeneTermijnenwet.einddag s (.weken 2)).any (· ≤ laatsteDag)
  | .brieven opNaam aanAllen v => opNaam && aanAllen && (AlgemeneTermijnenwet.einddag v (.weken 2)).any (· ≤ laatsteDag)

/-- Art. 2:96a lid 6 en 7: het voorkeursrecht is geldig beperkt of uitgesloten: door de algemene vergadering met een schriftelijke toelichting van reden en koers en een zwaardere meerderheid bij lage opkomst, of door een orgaan dat zowel mag
uitgeven als het voorkeursrecht mag beperken. -/
@[artikel "2:96a" 6, artikel "2:96a" 7]
def art2_96a_lid6_uitgesloten (door : Vennootschapsorgaan) (toegelicht : Bool) (s : Stemming) (uitgifte beperking : Option Aanwijzing) (op : Dag) : Bool :=
  if door == .algemeneVergadering then toegelicht && s.zwaarderBijLageOpkomst
  else uitgifte.any (fun a => a.orgaan == door && a.magUitgeven op 0) && beperking.any fun a => a.orgaan == door && a.magVoorkeursrechtBeperken op

/-- **Het bestuur mag de oude aandeelhouders alleen passeren als het daar apart toestemming voor heeft.** De vergadering zelf moet uitleggen waarom, en bij een lege zaal met twee derde beslissen. Twee weken bedenktijd is het minimum, en een
brief volstaat niet als er toonderaandelen zijn. -/
theorem art2_96a_passeren : let d := Datum.nr ⟨2026, 9, 1⟩
    let a : Aanwijzing := { orgaan := .bestuur, vanaf := d, jaren := 2, maximum := some 10 }
    let s : Stemming := { voor := 6, uitgebracht := 10, vertegenwoordigd := 50, geplaatst := 100 }
    art2_96a_lid6_uitgesloten .bestuur false s (some a) none d = false ∧ art2_96a_lid6_uitgesloten .bestuur false s (some a) (some a) d = true ∧ art2_96a_lid6_uitgesloten .bestuur false s none (some a) d = false ∧
    art2_96a_lid6_uitgesloten .raadVanCommissarissen false s (some a) (some a) d = false ∧ art2_96a_lid6_uitgesloten .algemeneVergadering true s none none d = true ∧
    art2_96a_lid6_uitgesloten .bestuur true s (some a) (some { a with orgaan := .raadVanCommissarissen }) d = false ∧ art2_96a_lid6_uitgesloten .bestuur true s (some a) (some { a with jaren := 9 }) d = false ∧
    art2_96a_lid6_uitgesloten .bestuur true s (some { a with jaren := 9 }) (some a) d = false ∧
    art2_96a_lid6_uitgesloten .algemeneVergadering false s none none d = false ∧ art2_96a_lid6_uitgesloten .algemeneVergadering true { s with vertegenwoordigd := 49 } none none d = false ∧
    (Emissieaankondiging.staatscourantEnDagblad (some d) (some d)).genoegTijd true (d + 14) = true ∧ (Emissieaankondiging.staatscourantEnDagblad (some d) (some d)).genoegTijd true (d + 13) = false ∧
    (Emissieaankondiging.staatscourantEnDagblad (some d) none).genoegTijd true (d + 14) = false ∧ (Emissieaankondiging.staatscourantEnDagblad none (some d)).genoegTijd true (d + 14) = false ∧ (Emissieaankondiging.brieven false true d).genoegTijd true (d + 14) = false ∧
    (Emissieaankondiging.brieven true true d).genoegTijd true (d + 14) = true ∧ (Emissieaankondiging.brieven true true d).genoegTijd true (d + 13) = false := by decide +kernel

/-- **Een aanwijzing om het voorkeursrecht te passeren vraagt bij een lege zaal twee derde van de stemmen.** Zonder geldige aanwijzing om uit te geven, met een aantal (hoe klein ook), heeft het bestuur er niets aan. Een aankondiging zonder tijdvak, met een krant na
afloop of met een brief aan een deel van de aandeelhouders telt niet. -/
theorem art2_96a_lid7_aanwijzing : let d := Datum.nr ⟨2026, 9, 1⟩; let s : Stemming := { voor := 6, uitgebracht := 10, vertegenwoordigd := 40, geplaatst := 100 }
    let a : Aanwijzing := { orgaan := .bestuur, vanaf := d, jaren := 2, maximum := some 10 }; let mag (uitgifte beperking : Aanwijzing) := art2_96a_lid6_uitgesloten .bestuur true s (some uitgifte) (some beperking) d
    mag a { a with grond := .besluitAV s [] } = false ∧ mag a { a with grond := .besluitAV { s with voor := 7 } [] } = true ∧ mag { a with grond := .besluitAV s [] } a = true ∧
    mag { a with maximum := none } a = false ∧ mag { a with maximum := some 0 } a = true ∧ mag a { a with maximum := none } = true ∧ mag { a with grond := .besluitAV s [false] } a = false ∧
    (Emissieaankondiging.brieven true true d).genoegTijd false (d + 14) = false ∧ (Emissieaankondiging.brieven true false d).genoegTijd true (d + 14) = false ∧
    (Emissieaankondiging.staatscourantEnDagblad (some d) (some (d + 14))).genoegTijd true (d + 14) = true ∧ (Emissieaankondiging.staatscourantEnDagblad (some d) (some (d + 15))).genoegTijd true (d + 14) = false := by decide +kernel

/-! ## Eigen aandelen verkrijgen (art. 2:98 en 2:98a) -/

/-- Een machtiging van de algemene vergadering aan het bestuur om eigen aandelen te kopen, bekeken bij één verkrijging. -/
@[artikel "2:98" 4]
structure Inkoopmachtiging where
  verleend : Dag
  maanden : Nat
  /-- Het nominale bedrag dat mag worden verkregen, en wat het bestuur daarvan al gebruikte. -/
  maximum : Nat
  alVerkregen : Nat := 0
  /-- "hoe zij mogen worden verkregen"; `some b`: dat is bepaald, en deze verkrijging gaat al dan niet zo. -/
  volgensWijze : Option Bool := some true
  /-- "tussen welke grenzen de prijs moet liggen": de laagste en hoogste prijs, omgerekend naar de aandelen van deze verkrijging; `none`: niet bepaald. -/
  prijsgrenzen : Option (Nat × Nat)
  deriving DecidableEq, Repr

/-- Art. 2:98 lid 4: hoeveel maanden de machtiging hooguit duurt: vijf jaar, bij een notering in ruime zin achttien maanden. -/
@[artikel "2:98" 4]
def art2_98_maxMaanden (n : Notering) : Nat := if n.ruim then 18 else 60

/-- Aandelen om over te dragen aan werknemers van de nv of van een groepsmaatschappij (art. 2:98 lid 5). -/
@[artikel "2:98" 5]
structure Werknemersinkoop where
  statutenStaanToe : Bool := true
  /-- "krachtens een voor hen geldende regeling". -/
  volgensRegeling : Bool := true
  /-- "opgenomen in de prijscourant van een beurs". -/
  inPrijscourant : Bool := true
  deriving DecidableEq, Repr

/-- Art. 2:98 lid 5: de machtiging is niet vereist. -/
@[artikel "2:98" 5]
def Werknemersinkoop.zonderMachtiging (w : Werknemersinkoop) : Bool := w.statutenStaanToe && w.volgensRegeling && w.inPrijscourant

/-- Een financiële onderneming die aandelen in haar eigen kapitaal voor een ander verkrijgt (art. 2:98 lid 7). -/
@[artikel "2:98" 7]
structure Bankopdracht where
  /-- Zij mag volgens de Wet op het financieel toezicht in Nederland het bedrijf van bank uitoefenen. -/
  magBankZijn : Bool := true
  inOpdracht : Bool := true
  voorRekeningVanAnder : Bool := true
  deriving DecidableEq, Repr

/-- Art. 2:98 lid 7: lid 2 tot en met 4 gelden niet. -/
@[artikel "2:98" 7]
def Bankopdracht.vrijgesteld (b : Bankopdracht) : Bool := b.magBankZijn && b.inOpdracht && b.voorRekeningVanAnder

vereist WetOpHetFinancieelToezicht voor Bankopdracht.vrijgesteld omdat "art. 2:98 lid 7: een onderneming die het bedrijf van bank mag uitoefenen"

/-- De nv verkrijgt aandelen in haar eigen kapitaal, of certificaten daarvan (lid 9). -/
@[artikel "2:98" 1, artikel "2:98" 2, artikel "2:98" 5, artikel "2:98" 6, artikel "2:98" 7, artikel "2:98" 8, artikel "2:98" 9]
structure Inkoop where
  op : Dag
  volgestort : Bool := true
  omNiet : Bool := false
  prijs : Nat := 0
  nominaal : Nat
  /-- Nominaal bedrag dat de nv al houdt of in pand houdt, of dat dochters houden. -/
  alGehouden : Nat := 0
  /-- Daarvan: wat de nv niet "zelf houdt" (lid 8): in pand, of bij dochters. -/
  pandOfDochters : Nat := 0
  /-- Daarvan: wat een nv die bank is, "in de gewone uitoefening van haar bedrijf in pand" nam (art. 2:89a lid 2). -/
  inPandAlsBank : Nat := 0
  geplaatst : Nat
  notering : Notering := .geen
  machtiging : Option Inkoopmachtiging := none
  /-- De statuten sluiten verkrijging uit of beperken haar, en deze valt daarbuiten. -/
  statutenVerbieden : Bool := false
  /-- Lid 5: bestemd voor werknemers. -/
  voorWerknemers : Option Werknemersinkoop := none
  /-- Lid 6: onder algemene titel, zoals bij een fusie. -/
  algemeneTitel : Bool := false
  /-- Lid 7: door een bank voor een ander. -/
  bankVoorAnder : Option Bankopdracht := none
  /-- Lid 8: de nv is een beleggingsmaatschappij met veranderlijk kapitaal, met dit maatschappelijk kapitaal. -/
  fonds : Option (Beleggingsfonds × Nat) := none
  deriving DecidableEq, Repr

/-- De balans waarmee wordt gerekend (art. 2:98 lid 3 en 2:98c lid 3). -/
@[artikel "2:98" 3, artikel "2:98c" 3]
structure Toetsbalans where
  /-- Eigen vermogen, kapitaal en verplichte reserves "volgens de laatst vastgestelde balans". De reserve voor latere leningen (art. 2:98c lid 4) zit er dus niet in. -/
  stand : Vermogensstand
  /-- Wat na de balansdatum al verschuldigd werd: prijs van eigen aandelen en uitkeringen aan anderen, door de nv en haar dochters. -/
  sindsdien : Nat := 0
  /-- Leningen als bedoeld in art. 2:98c lid 2 van na de balansdatum. -/
  leningenSindsdien : Nat := 0
  /-- Het einde van elk afgesloten boekjaar waarover nog geen jaarrekening is vastgesteld. -/
  nietVastgesteld : List Dag := []
  deriving DecidableEq, Repr

/-- Art. 2:98 lid 3 en 2:98c lid 3, laatste zin: geen enkel boekjaar is "meer dan zes maanden verstreken zonder dat de jaarrekening is vastgesteld". Het oudste geeft dus de doorslag. Andere lezing: alleen het laatst afgesloten boekjaar telt. -/
@[artikel "2:98" 3, artikel "2:98c" 3]
def Toetsbalans.jaarrekeningOpTijd (t : Toetsbalans) (op : Dag) : Bool := t.nietVastgesteld.all fun e => decide (op ≤ maandenNaAfloop e 6)

/-- Art. 2:98 lid 3: de nv mag dit bedrag nu nog aan eigen aandelen besteden: na eerdere inkopen, leningen en uitkeringen is er genoeg vrij, en de jaarrekeningen zijn op tijd. -/
@[artikel "2:98" 3]
def Toetsbalans.laatToe (t : Toetsbalans) (bedrag : Nat) (op : Dag) : Bool :=
  decide (bedrag = 0 ∨ bedrag ≤ (t.stand.na (t.sindsdien + t.leningenSindsdien)).vrij) && t.jaarrekeningOpTijd op

/-- Art. 2:98 lid 4 en 5: voor welk nominaal bedrag deze verkrijging door de machtiging is gedekt ("indien en voor zover"): wat er van het maximum over is, als dag, wijze en prijs kloppen. Om niet en voor werknemers is geen machtiging nodig. Een machtiging
voor te lange tijd "geldt voor ten hoogste" vijf jaar of achttien maanden: zij werkt, maar niet langer. Andere lezing: zij is helemaal ongeldig. -/
@[artikel "2:98" 4, artikel "2:98" 5]
def Inkoop.gemachtigdTot (i : Inkoop) : Nat :=
  if i.omNiet || i.voorWerknemers.any (·.zonderMachtiging) then i.nominaal else match i.machtiging with
    | none => 0
    | some m =>
      if decide (m.verleend ≤ i.op ∧ i.op ≤ Kalender.maandenLater m.verleend (min m.maanden (art2_98_maxMaanden i.notering))) && m.volgensWijze == some true &&
          m.prijsgrenzen.any fun (laagste, hoogste) => decide (laagste ≤ i.prijs ∧ i.prijs ≤ hoogste)
      then min i.nominaal (m.maximum - m.alVerkregen) else 0

/-- Art. 2:98 lid 4 en 5: de hele verkrijging is gemachtigd, of dat hoeft niet. -/
@[artikel "2:98" 4, artikel "2:98" 5]
def Inkoop.gemachtigd (i : Inkoop) : Bool := decide (i.nominaal ≤ i.gemachtigdTot)

/-- Art. 2:98 lid 2: na de verkrijging is bij een genoteerde nv niet meer dan de helft van het kapitaal in eigen handen of bij dochters. Wat een bank in haar gewone bedrijf in pand nam, blijft
"buiten beschouwing" (art. 2:89a lid 2). -/
@[artikel "2:98" 2, artikel "2:89a" 2]
def Inkoop.binnenHelft (i : Inkoop) : Bool := !i.notering.ruim || decide (2 * (i.nominaal + (i.alGehouden - i.inPandAlsBank)) ≤ i.geplaatst)

/-- Art. 2:98 lid 8: de nv is een beleggingsmaatschappij met veranderlijk kapitaal. -/
@[artikel "2:98" 8]
def Inkoop.isFonds (i : Inkoop) : Bool := i.fonds.any (·.1.veranderlijkKapitaal)

/-- Art. 2:98 lid 8, tweede zin: na aftrek van "de aandelen die zij zelf houdt" (dus niet die van dochters of in pand) blijft ten minste een tiende van het maatschappelijke kapitaal uitstaan. Lid 6 en 7 zonderen hiervan niets uit. -/
@[artikel "2:98" 8]
def Inkoop.fondsHoudtTiende (i : Inkoop) : Bool :=
  !i.isFonds || i.fonds.all fun (_, maatschappelijk) => decide (maatschappelijk ≤ 10 * (i.geplaatst - (i.alGehouden - i.pandOfDochters) - i.nominaal))

/-- Art. 2:98 lid 6–8: "De leden 2-4 gelden niet": onder algemene titel, voor een bank die voor een ander koopt, en voor een beleggingsmaatschappij met veranderlijk kapitaal. -/
@[artikel "2:98" 6, artikel "2:98" 7, artikel "2:98" 8]
def Inkoop.vrijVanLid2Tot4 (i : Inkoop) : Bool := i.algemeneTitel || i.bankVoorAnder.any (·.vrijgesteld) || i.isFonds

/-- Art. 2:98 lid 2, 3 en 4, laatste zin: afgezien van de machtiging mag het: de statuten laten het toe, er is genoeg vrij vermogen, de jaarrekeningen zijn op tijd en de helft wordt niet overschreden. Leeskeuze: ook bij een verkrijging om niet geldt de eis
van een tijdige jaarrekening, want lid 3 spreekt van "verkrijging overeenkomstig lid 2", en die kan om niet zijn. Andere lezing: lid 3 gaat alleen over de vermogenstoets, dus niet over een verkrijging om niet. -/
@[artikel "2:98" 2, artikel "2:98" 3, artikel "2:98" 4]
def Inkoop.magAfgezienVanMachtiging (i : Inkoop) (t : Toetsbalans) : Bool := !i.statutenVerbieden && t.laatToe (if i.omNiet then 0 else i.prijs) i.op && i.binnenHelft

/-- Art. 2:98 lid 2–7 en 2:98a: voor welk nominaal bedrag de verkrijging "in strijd met de leden 2-4" is. Ontbreekt alleen een deel van de machtiging, dan is het alleen dat deel ("voor zover", lid 4). Lid 2 en 3 zeggen "slechts … indien" en "niet
toegestaan"; bij strijd daarmee is het de hele verkrijging. Andere lezing: ook een te ruime inkoop is helemaal in strijd met lid 4. -/
@[artikel "2:98" 2, artikel "2:98" 3, artikel "2:98" 4, artikel "2:98" 6, artikel "2:98" 7, artikel "2:98" 8, artikel "2:98a" 1, artikel "2:98a" 2]
def Inkoop.strijdigDeel (i : Inkoop) (t : Toetsbalans) : Nat :=
  if i.vrijVanLid2Tot4 then 0 else if i.magAfgezienVanMachtiging t then i.nominaal - i.gemachtigdTot else i.nominaal

/-- Art. 2:98 lid 2–8: de verkrijging is helemaal in orde met lid 2–4, of die leden gelden niet. -/
@[artikel "2:98" 2, artikel "2:98" 3, artikel "2:98" 4, artikel "2:98" 6, artikel "2:98" 7, artikel "2:98" 8]
def Inkoop.voldoetAanLid2Tot4 (i : Inkoop) (t : Toetsbalans) : Bool := i.vrijVanLid2Tot4 || (i.magAfgezienVanMachtiging t && i.gemachtigd)

/-- Art. 2:98: de verkrijging is in haar geheel toegestaan. Niet volgestorte aandelen kan de nv alleen onder algemene titel krijgen (lid 1 en 6). -/
@[artikel "2:98" 1, artikel "2:98" 2, artikel "2:98" 3, artikel "2:98" 4, artikel "2:98" 5, artikel "2:98" 6, artikel "2:98" 7, artikel "2:98" 8, artikel "2:98" 9]
def Inkoop.toegestaan (i : Inkoop) (t : Toetsbalans) : Bool := (i.volgestort || i.algemeneTitel) && i.voldoetAanLid2Tot4 t && i.fondsHoudtTiende

/-- Art. 2:98 lid 1–7: voor welk nominaal bedrag de nv niet mocht verkrijgen: alles als de aandelen niet zijn volgestort, en anders wat in strijd is met lid 2–4. -/
@[artikel "2:98" 1, artikel "2:98" 4, artikel "2:98" 6]
def Inkoop.verbodenDeel (i : Inkoop) (t : Toetsbalans) : Nat := if i.volgestort || i.algemeneTitel then i.strijdigDeel t else i.nominaal

/-- **Een deel is pas verboden als de verkrijging niet in orde is, en andersom.** Meer dan wat wordt verkregen, is het nooit. -/
theorem art2_98_strijdigDeel (i : Inkoop) (t : Toetsbalans) (h : 0 < i.nominaal) : (i.voldoetAanLid2Tot4 t = true ↔ i.strijdigDeel t = 0) ∧ i.verbodenDeel t ≤ i.nominaal := by
  unfold Inkoop.voldoetAanLid2Tot4 Inkoop.verbodenDeel Inkoop.strijdigDeel Inkoop.gemachtigd
  cases i.vrijVanLid2Tot4 <;> cases i.magAfgezienVanMachtiging t <;> cases (i.volgestort || i.algemeneTitel) <;> simp <;> omega

/-- **Een nv kan alleen eigen aandelen kopen met geld dat zij mag missen, en met toestemming van de aandeelhouders.** Die noemt een wijze en prijsgrenzen, en werkt niet voor of na haar looptijd (hoe lang die hooguit is: `art2_98_machtiging`). -/
theorem art2_98_inkoop : let d := Datum.nr ⟨2026, 9, 1⟩
    let t : Toetsbalans := { stand := ⟨1000, 500, 100⟩ }
    let m : Inkoopmachtiging := { verleend := d - 10, maanden := 60, maximum := 50, prijsgrenzen := some (0, 500) }
    let i : Inkoop := { op := d, prijs := 400, nominaal := 50, geplaatst := 500, machtiging := some m }
    i.toegestaan t = true ∧ ({ i with prijs := 401 } : Inkoop).toegestaan t = false ∧ i.toegestaan { t with sindsdien := 1 } = false ∧ ({ i with machtiging := none } : Inkoop).toegestaan t = false ∧ ({ i with nominaal := 51 } : Inkoop).toegestaan t = false ∧
    ({ i with machtiging := some { m with prijsgrenzen := none } } : Inkoop).toegestaan t = false ∧ ({ i with machtiging := some { m with volgensWijze := none } } : Inkoop).toegestaan t = false ∧
    ({ i with machtiging := some { m with verleend := d + 1 } } : Inkoop).toegestaan t = false ∧ ({ i with machtiging := some { m with verleend := Datum.nr ⟨2026, 7, 31⟩, maanden := 1 } } : Inkoop).toegestaan t = false ∧
    ({ i with volgestort := false } : Inkoop).toegestaan t = false ∧ ({ i with statutenVerbieden := true } : Inkoop).toegestaan t = false ∧ ({ i with machtiging := none, voorWerknemers := some {} } : Inkoop).toegestaan t = true ∧
    ({ i with prijs := 0, omNiet := true, machtiging := none } : Inkoop).toegestaan { stand := ⟨0, 500, 0⟩ } = true ∧ ({ i with volgestort := false, algemeneTitel := true, machtiging := none } : Inkoop).toegestaan t = true := by decide +kernel

/-- **Zes maanden na het boekjaar moet de jaarrekening er zijn, anders mag de nv geen aandelen terugkopen.** Een genoteerde nv mag nooit meer dan de helft van zichzelf bezitten, een beleggingsfonds koopt vrij terug zolang een tiende uitstaat. -/
theorem art2_98_grenzen : let e := Datum.nr ⟨2025, 12, 31⟩
    let t : Toetsbalans := { stand := ⟨1000, 500, 0⟩, nietVastgesteld := [e] }
    t.laatToe 1 (Datum.nr ⟨2026, 6, 30⟩) = true ∧ t.laatToe 1 (Datum.nr ⟨2026, 7, 1⟩) = false ∧
    Inkoop.binnenHelft { op := e, nominaal := 30, alGehouden := 20, geplaatst := 100, notering := .multilateraleHandelsfaciliteit } = true ∧ Inkoop.binnenHelft { op := e, nominaal := 31, alGehouden := 20, geplaatst := 100, notering := .multilateraleHandelsfaciliteit } = false ∧
    Inkoop.binnenHelft { op := e, nominaal := 31, alGehouden := 20, geplaatst := 100 } = true ∧
    Inkoop.toegestaan { op := e, nominaal := 60, alGehouden := 20, geplaatst := 100, prijs := 9999, fonds := some ({}, 200) } t = true ∧ Inkoop.toegestaan { op := e, nominaal := 61, alGehouden := 20, geplaatst := 100, fonds := some ({}, 200) } t = false ∧
    Inkoop.toegestaan { op := e, nominaal := 60, alGehouden := 20, geplaatst := 100, prijs := 9999, fonds := some ({ inStatuten := false }, 200) } t = false ∧
    Inkoop.toegestaan { op := e, nominaal := 60, geplaatst := 100, prijs := 9999, bankVoorAnder := some {} } t = true ∧ Inkoop.toegestaan { op := e, volgestort := false, nominaal := 60, geplaatst := 100, bankVoorAnder := some {} } t = false := by decide +kernel

/-- **De machtiging is op als zij op is, en de vergadering bepaalt ook hoe en voor welke prijs.** Van een ruimte voor 50 is na een inkoop van 10 nog 40 over. Een personeelsplan maakt alleen een machtiging overbodig, en alleen als de statuten het
toelaten, er een regeling is en de aandelen in een prijscourant staan. -/
theorem art2_98_lid4_opgebruikt : let d := Datum.nr ⟨2026, 9, 1⟩; let t : Toetsbalans := { stand := ⟨1000, 500, 100⟩ }
    let i (m : Inkoopmachtiging) : Inkoop := { op := d, prijs := 200, nominaal := 40, geplaatst := 500, machtiging := some m }; let m : Inkoopmachtiging := { verleend := d, maanden := 12, maximum := 50, prijsgrenzen := some (200, 200) }
    let w (p : Werknemersinkoop) : Inkoop := { op := d, prijs := 200, nominaal := 40, geplaatst := 500, voorWerknemers := some p }
    (i { m with alVerkregen := 10 }).toegestaan t = true ∧ (i { m with alVerkregen := 11 }).toegestaan t = false ∧ (i { m with prijsgrenzen := some (201, 300) }).toegestaan t = false ∧ (i { m with prijsgrenzen := some (100, 199) }).toegestaan t = false ∧
    (i { m with volgensWijze := some false }).toegestaan t = false ∧ (w {}).toegestaan t = true ∧ (w { statutenStaanToe := false }).toegestaan t = false ∧ (w { volgensRegeling := false }).toegestaan t = false ∧ (w { inPrijscourant := false }).toegestaan t = false := by decide +kernel

/-- **Ook een vergeten jaarrekening van twee jaar terug houdt de inkoop tegen.** Is die van 2024 nooit vastgesteld, dan helpt het niet dat voor 2025 nog tijd is. Leningen na de balansdatum gaan van de ruimte af. -/
theorem art2_98_lid3_oudsteJaar : let op := Datum.nr ⟨2026, 3, 1⟩; let v : Vermogensstand := ⟨1000, 500, 100⟩; let j24 := Datum.nr ⟨2024, 12, 31⟩; let j25 := Datum.nr ⟨2025, 12, 31⟩
    Toetsbalans.laatToe { stand := v, nietVastgesteld := [j25] } 400 op = true ∧ Toetsbalans.laatToe { stand := v, nietVastgesteld := [j24, j25] } 400 op = false ∧
    Toetsbalans.laatToe { stand := v, sindsdien := 100, leningenSindsdien := 100 } 200 op = true ∧ Toetsbalans.laatToe { stand := v, sindsdien := 100, leningenSindsdien := 100 } 201 op = false := by decide +kernel

/-- **Een beleggingsfonds telt alleen wat het zelf houdt, en moet ook na een fusie een tiende laten uitstaan.** Een bank is alleen vrij als zij voor een ander koopt, in diens opdracht. -/
theorem art2_98_lid7en8 : let t : Toetsbalans := { stand := ⟨0, 500, 0⟩ }; let f : Inkoop := { op := 0, nominaal := 61, alGehouden := 20, pandOfDochters := 20, geplaatst := 100, fonds := some ({}, 200) }
    let b (o : Bankopdracht) : Inkoop := { op := 0, nominaal := 10, geplaatst := 100, prijs := 50, bankVoorAnder := some o }
    f.toegestaan t = true ∧ ({ f with nominaal := 81 } : Inkoop).toegestaan t = false ∧ ({ f with nominaal := 81, algemeneTitel := true } : Inkoop).toegestaan t = false ∧ ({ f with nominaal := 80, algemeneTitel := true } : Inkoop).toegestaan t = true ∧
    ({ f with nominaal := 81, algemeneTitel := true, fonds := some ({ inStatuten := false }, 200) } : Inkoop).toegestaan t = true ∧ (b {}).toegestaan t = true ∧ (b { magBankZijn := false }).toegestaan t = false ∧
    (b { inOpdracht := false }).toegestaan t = false ∧ (b { voorRekeningVanAnder := false }).toegestaan t = false := by decide +kernel

/-- Wat er met de aandelen gebeurt als de nv ze niet had mogen verkrijgen (art. 2:98 lid 1, 2:98a lid 1 en 2 en 2:98b). -/
@[artikel "2:98" 1, artikel "2:98a" 1, artikel "2:98a" 2]
inductive GevolgVerbodenInkoop where
  /-- Art. 2:98 lid 1: het aandeel is niet volgestort; de verkrijging is nietig, wat voor aandeel het ook is. -/
  | nietVolgestortNietig
  /-- Art. 2:98a lid 1: de nv is geen eigenaar geworden. -/
  | nietig
  /-- Art. 2:98a lid 2: de aandelen zijn van de gezamenlijke bestuurders. -/
  | vanBestuurders
  deriving DecidableEq, Repr

/-- Art. 2:98a lid 1 en 2: bij strijd met art. 2:98 lid 2–4: aandelen op naam: nietig; aandelen aan toonder en certificaten: van de bestuurders. -/
@[artikel "2:98a" 1, artikel "2:98a" 2]
def art2_98a_gevolg (opNaam certificaat : Bool) : GevolgVerbodenInkoop := if opNaam && !certificaat then .nietig else .vanBestuurders

/-- Art. 2:98 lid 1 en 2:98a lid 1 en 2: het gevolg van deze verkrijging, en voor welk nominaal bedrag; `none`: alle aandelen zijn van de nv. Is alleen een deel in strijd met art. 2:98 lid 4, dan treft het gevolg dat deel. Voor een fonds dat onder het
tiende van art. 2:98 lid 8 zakt, noemt de wet geen gevolg. -/
@[artikel "2:98" 1, artikel "2:98" 4, artikel "2:98" 6, artikel "2:98a" 1, artikel "2:98a" 2]
def Inkoop.gevolg (i : Inkoop) (t : Toetsbalans) (opNaam certificaat : Bool) : Option (GevolgVerbodenInkoop × Nat) :=
  if i.verbodenDeel t = 0 then none
  else some (if i.volgestort || i.algemeneTitel then art2_98a_gevolg opNaam certificaat else .nietVolgestortNietig, i.verbodenDeel t)

/-- Art. 2:98a lid 1 en 2: wat iedere bestuurder voor het geheel betaalt: bij een nietige verkrijging de schade van een verkoper te goeder trouw (aan hem), en anders de prijs met wettelijke rente (aan de nv). Lid 1 gaat over "de nietigheid" wegens
strijd met art. 2:98 lid 2–4; voor niet volgestorte aandelen staat er geen eigen regel. `prijs` en `schadeVerkoper` horen bij het deel dat `Inkoop.gevolg` noemt. -/
@[artikel "2:98a" 1, artikel "2:98a" 2]
def GevolgVerbodenInkoop.bestuurdersBetalen (g : GevolgVerbodenInkoop) (verkoperTeGoederTrouw : Bool) (schadeVerkoper prijs : Nat) (voet : Dag → Nat) (verkregen betaaldOp : Dag) : Nat := match g with
  | .nietVolgestortNietig => 0
  | .nietig => if verkoperTeGoederTrouw then schadeVerkoper else 0
  | .vanBestuurders => vergoedingMetRente voet prijs verkregen betaaldOp

/-- Wat de nv te lang houdt (art. 2:98a lid 3), bekeken op het einde van de laatste dag van de drie jaren. -/
@[artikel "2:98a" 3]
structure EigenBezit where
  /-- De dag van omzetting in een nv, of van verkrijging om niet of onder algemene titel. -/
  sinds : Dag
  /-- Nominaal bedrag aan aandelen en certificaten dat de nv met haar dochters houdt en in pand heeft. -/
  gehouden : Nat
  geplaatst : Nat
  /-- Daarvan: wat de nv in pand heeft, en wat dochters houden. De rest houdt de nv zelf. -/
  inPand : Nat := 0
  bijDochters : Nat := 0
  /-- Daarvan: aandelen aan toonder die de nv om niet kreeg omdat het bewijs niet op tijd is ingeleverd (art. 2:82 lid 6). -/
  weesaandelen : Nat := 0
  /-- Van het pand: wat een nv die bank is, in de gewone uitoefening van haar bedrijf in pand nam (art. 2:89a lid 2). -/
  inPandAlsBank : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 2:98a lid 3: hoeveel er op deze dag van rechtswege op de bestuurders is overgegaan: na drie jaar wat de nv, haar dochters en het pand samen boven een tiende van het geplaatste kapitaal uitkomen, maar niet meer dan "de aandelen die de
vennootschap … houdt". Er telt niet mee wat de nv volgens art. 2:82 lid 6 om niet kreeg (art. 2:82 lid 7) en wat een bank in haar gewone bedrijf in pand nam (art. 2:89a lid 2). Andere
lezing van art. 2:82 lid 7: deze weesaandelen gaan zelf niet over, maar tellen wel mee voor de vraag of de nv boven een tiende zit. -/
@[artikel "2:98a" 3, artikel "2:82" 7, artikel "2:89a" 2]
def EigenBezit.naarBestuurders (e : EigenBezit) (op : Dag) : Nat :=
  if op ≤ Kalender.jarenLater e.sinds 3 then 0
  else min (e.gehouden - e.inPand - e.bijDochters - e.weesaandelen) (e.gehouden - e.weesaandelen - e.inPandAlsBank - e.geplaatst / 10)

/-- Eigen aandelen die de nv ook onder een tiende niet mag blijven houden (art. 2:98a lid 4 en 5). -/
@[artikel "2:98a" 4, artikel "2:98a" 5]
inductive TijdelijkEigenAandeel where
  /-- Lid 4: niet volgestort, verkregen onder algemene titel. -/
  | nietVolgestort
  /-- Lid 5: verkregen voor werknemers zonder machtiging van de vergadering. -/
  | voorWerknemers
  deriving DecidableEq, Repr

/-- Art. 2:98a lid 4 en 5: van deze aandelen gaat na drie jaar, of bij werknemersaandelen na een jaar, op de bestuurders over wat de nv er nog van heeft. `over`: het nominale bedrag van deze aandelen dat zij niet heeft vervreemd of ingetrokken. -/
@[artikel "2:98a" 4, artikel "2:98a" 5]
def TijdelijkEigenAandeel.naarBestuurders (a : TijdelijkEigenAandeel) (verkregen : Dag) (over : Nat) (op : Dag) : Nat :=
  if op ≤ Kalender.jarenLater verkregen (if a == .voorWerknemers then 1 else 3) then 0 else over

/-- Waar de aandelen terechtkomen die iemand in eigen naam, maar voor rekening van de nv verkreeg (art. 2:98b), in nominale bedragen. -/
@[artikel "2:98b"]
structure Stromanverdeling where
  /-- Hij moet ze "onverwijld tegen betaling" aan de nv overdragen. -/
  overdragenAanNv : Nat := 0
  /-- Zij zijn overgegaan op de gezamenlijke bestuurders, die de nv de prijs met rente vergoeden. -/
  vanBestuurders : Nat := 0
  /-- Zij blijven van hem: overdragen aan de nv zou nietig zijn. -/
  blijftVanHem : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 2:98b: aandelen op naam: art. 2:98a lid 2 "is van overeenkomstige toepassing". Leeskeuze: dat lid gaat over een verkrijging in strijd met art. 2:98 lid 2–4, dus alleen wat de nv daarom zelf niet had mogen verkrijgen, gaat op de bestuurders over; de
rest draagt hij over. Andere lezing: aandelen op naam gaan altijd over. Bij aandelen aan toonder draagt hij over, en geldt art. 2:98a lid 2 voor de nv zelf. Niet volgestorte aandelen kan hij niet overdragen, want verkrijging door de nv is dan nietig
(art. 2:98 lid 1), en art. 2:98a lid 2 noemt dat lid niet; zij blijven dus van hem. -/
@[artikel "2:98b", artikel "2:98" 1]
def Inkoop.viaStroman (i : Inkoop) (t : Toetsbalans) (opNaam : Bool) : Stromanverdeling :=
  if !i.volgestort then { blijftVanHem := i.nominaal }
  else if opNaam then { overdragenAanNv := i.nominaal - i.strijdigDeel t, vanBestuurders := i.strijdigDeel t } else { overdragenAanNv := i.nominaal }

/-- **Wat de nv niet mag houden, komt bij de bestuurders terecht.** Een kwart eigen aandelen uit een erfenis mag drie jaar blijven liggen; daarna moeten de bestuurders alles boven een tiende zelf betalen. Voor personeelsaandelen is de tijd een
jaar. -/
theorem art2_98a_drieJaar : let d := Datum.nr ⟨2023, 9, 1⟩; let e : EigenBezit := { sinds := d, gehouden := 250, geplaatst := 1000 }
    e.naarBestuurders (Datum.nr ⟨2026, 9, 1⟩) = 0 ∧ e.naarBestuurders (Datum.nr ⟨2026, 9, 2⟩) = 150 ∧ ({ e with gehouden := 100 } : EigenBezit).naarBestuurders (Datum.nr ⟨2030, 1, 1⟩) = 0 ∧
    TijdelijkEigenAandeel.nietVolgestort.naarBestuurders d 1 (Datum.nr ⟨2026, 9, 1⟩) = 0 ∧ TijdelijkEigenAandeel.nietVolgestort.naarBestuurders d 1 (Datum.nr ⟨2026, 9, 2⟩) = 1 ∧
    TijdelijkEigenAandeel.voorWerknemers.naarBestuurders d 25 (Datum.nr ⟨2024, 9, 1⟩) = 0 ∧ TijdelijkEigenAandeel.voorWerknemers.naarBestuurders d 25 (Datum.nr ⟨2024, 9, 2⟩) = 25 ∧
    art2_98a_gevolg true false = .nietig ∧ art2_98a_gevolg false false = .vanBestuurders ∧ art2_98a_gevolg true true = .vanBestuurders := by
  decide +kernel

/-- **De bestuurders krijgen alleen wat de nv zelf heeft.** Houdt de nv 50 en een dochter 200 van de 1000, dan is er 150 te veel, maar gaat er 50 over; pand gaat nooit over. Voor de dochter geldt art. 2:98d lid 3. -/
theorem art2_98a_alleenEigen : let e : EigenBezit := { sinds := Datum.nr ⟨2023, 9, 1⟩, gehouden := 250, geplaatst := 1000 }; let op := Datum.nr ⟨2026, 9, 2⟩
    ({ e with bijDochters := 200 } : EigenBezit).naarBestuurders op = 50 ∧ ({ e with inPand := 200 } : EigenBezit).naarBestuurders op = 50 ∧ ({ e with bijDochters := 100, inPand := 150 } : EigenBezit).naarBestuurders op = 0 ∧
    ({ e with bijDochters := 90 } : EigenBezit).naarBestuurders op = 150 ∧ ({ e with bijDochters := 100, weesaandelen := 100 } : EigenBezit).naarBestuurders op = 50 := by decide +kernel

/-- **Bij een verboden inkoop blijven aandelen op naam van de verkoper en worden toonderaandelen van de bestuurders.** Die betalen de prijs met rente, of de schade van een verkoper die te goeder trouw was. Een niet volgestort aandeel krijgt de nv nooit door
koop, ook niet via een stroman; daar noemt de wet niemand die betaalt. -/
theorem art2_98a_wieBetaalt (g : Bool) : let d := Datum.nr ⟨2021, 1, 1⟩; let later := Datum.nr ⟨2022, 1, 1⟩; let t : Toetsbalans := { stand := ⟨1000, 500, 100⟩ }
    let goed : Inkoop := { op := d, omNiet := true, nominaal := 10, geplaatst := 500 }; let fout : Inkoop := { goed with omNiet := false }; let leeg : Inkoop := { fout with volgestort := false }
    goed.gevolg t true false = none ∧ fout.gevolg t true false = some (.nietig, 10) ∧ fout.gevolg t false false = some (.vanBestuurders, 10) ∧ leeg.gevolg t false false = some (.nietVolgestortNietig, 10) ∧
    ({ leeg with algemeneTitel := true } : Inkoop).gevolg t false false = none ∧ goed.viaStroman t true = { overdragenAanNv := 10 } ∧ fout.viaStroman t true = { vanBestuurders := 10 } ∧ fout.viaStroman t false = { overdragenAanNv := 10 } ∧
    leeg.viaStroman t true = { blijftVanHem := 10 } ∧ ({ goed with volgestort := false } : Inkoop).viaStroman t false = { blijftVanHem := 10 } ∧
    GevolgVerbodenInkoop.nietig.bestuurdersBetalen true 70 10000 (fun _ => 400) d later = 70 ∧ GevolgVerbodenInkoop.nietig.bestuurdersBetalen false 70 10000 (fun _ => 400) d later = 0 ∧
    GevolgVerbodenInkoop.vanBestuurders.bestuurdersBetalen g 70 10000 (fun _ => 400) d later = 10400 ∧ GevolgVerbodenInkoop.nietVolgestortNietig.bestuurdersBetalen g 70 10000 (fun _ => 400) d later = 0 := by cases g <;> decide +kernel

/-- **Koopt het bestuur 60 met een machtiging voor 50, dan is alleen de laatste 10 verboden**, ook via een stroman of een dochter. Is er te weinig vrij vermogen of klopt de prijs niet, dan is het alles. -/
theorem art2_98_lid4_voorZover : let d := Datum.nr ⟨2026, 9, 1⟩; let t : Toetsbalans := { stand := ⟨1000, 500, 100⟩ }
    let m : Inkoopmachtiging := { verleend := d, maanden := 12, maximum := 50, prijsgrenzen := some (0, 500) }; let i : Inkoop := { op := d, prijs := 300, nominaal := 60, geplaatst := 500, machtiging := some m }
    i.toegestaan t = false ∧ i.gevolg t true false = some (.nietig, 10) ∧ i.gevolg t false false = some (.vanBestuurders, 10) ∧ ({ i with machtiging := some { m with alVerkregen := 20 } } : Inkoop).gevolg t true false = some (.nietig, 30) ∧
    ({ i with nominaal := 50 } : Inkoop).gevolg t true false = none ∧ ({ i with prijs := 401 } : Inkoop).gevolg t true false = some (.nietig, 60) ∧ ({ i with machtiging := some { m with prijsgrenzen := some (0, 299) } } : Inkoop).gevolg t true false = some (.nietig, 60) ∧
    ({ i with volgestort := false } : Inkoop).gevolg t true false = some (.nietVolgestortNietig, 60) ∧ i.viaStroman t true = { overdragenAanNv := 50, vanBestuurders := 10 } := by decide +kernel

/-- **Weesaandelen hoeft de nv niet na drie jaar aan haar bestuurders kwijt, en een bank telt haar pand niet mee.** De verkrijging om niet was op 1 januari 2021; de houder kon zich nog tot 2026 melden, dus
de aandelen moeten er in 2024 nog zijn. Bij een gewone schenking gaat het teveel wel over. -/
theorem art2_98a_weesaandelen : let e : EigenBezit := { sinds := art2_82_uiterlijkInleveren + 1, gehouden := 250, geplaatst := 1000 }
    let op := Datum.nr ⟨2024, 1, 2⟩
    ({} : Toonderstuk).stand op = .vanVennootschapTerugTeVragen ∧ e.naarBestuurders op = 150 ∧
    ({ e with weesaandelen := 250 } : EigenBezit).naarBestuurders op = 0 ∧ ({ e with weesaandelen := 100 } : EigenBezit).naarBestuurders op = 50 ∧
    ({ e with inPand := 150, inPandAlsBank := 150 } : EigenBezit).naarBestuurders op = 0 ∧ ({ e with inPand := 150, inPandAlsBank := 149 } : EigenBezit).naarBestuurders op = 1 ∧
    Inkoop.binnenHelft { op, nominaal := 20, alGehouden := 40, inPandAlsBank := 10, geplaatst := 100, notering := .gereglementeerdeMarkt } = true ∧
    Inkoop.binnenHelft { op, nominaal := 20, alGehouden := 40, inPandAlsBank := 9, geplaatst := 100, notering := .gereglementeerdeMarkt } = false := by decide +kernel

/-! ## Geen steun aan kopers van aandelen (art. 2:98c) -/

/-- Hoe de nv of een dochter iemand helpt om aandelen in de nv te nemen of te verkrijgen. -/
@[artikel "2:98c" 1, artikel "2:98c" 2]
inductive Aandelensteun where
  /-- Zekerheid, een koersgarantie, zich sterk maken of medeverbinden. -/
  | zekerheidOfGarantie
  | lening
  deriving DecidableEq, Repr

/-- Wat het rapport over de lening vermeldt (art. 2:98c lid 6). -/
@[artikel "2:98c" 6]
inductive Leningrapportage where
  | redenen | belangVanNv | voorwaarden
  /-- De koers waartegen de derde de aandelen neemt of verkrijgt. -/
  | koers
  /-- De risico's voor de liquiditeit en de solvabiliteit van de nv. -/
  | risicos
  deriving DecidableEq, Repr

/-- Art. 2:98c lid 6: het rapport vermeldt alles wat nodig is. -/
@[artikel "2:98c" 6]
def art2_98c_rapportCompleet (vermeld : List Leningrapportage) : Bool := [Leningrapportage.redenen, .belangVanNv, .voorwaarden, .koers, .risicos].all vermeld.contains

/-- Een lening aan iemand die aandelen in de nv wil nemen of verkrijgen. -/
@[artikel "2:98c" 2, artikel "2:98c" 5, artikel "2:98c" 6]
structure Aandelenlening where
  bedrag : Nat
  /-- a: rente en zekerheden zijn billijk naar de markt. -/
  marktvoorwaarden : Bool := true
  /-- c: de kredietwaardigheid is nauwgezet onderzocht, van iedere betrokken tegenpartij. -/
  kredietOnderzocht : Bool := true
  /-- d: het gaat om nieuwe aandelen of aandelen die de nv zelf houdt; `some b`: de prijs is al dan niet billijk. -/
  prijsBillijk : Option Bool := none
  /-- Lid 2 en 5: wanneer de algemene vergadering goedkeurde en wanneer het bestuur besloot. -/
  goedgekeurdOp : Option Dag
  beslotenOp : Option Dag
  stemming : Stemming
  /-- Lid 6: de oproeping vermeldt dat goedkeuring wordt gevraagd. -/
  vermeldBijOproeping : Bool := true
  /-- Lid 6: wat er staat in het rapport dat "gelijktijdig met de oproeping" op kantoor ligt voor houders van aandelen en van met medewerking uitgegeven certificaten; leeg als het er niet ligt. -/
  rapport : List Leningrapportage := [.redenen, .belangVanNv, .voorwaarden, .koers, .risicos]
  deriving DecidableEq, Repr

/-- Art. 2:98c lid 5: de algemene vergadering keurde goed: bij een beursvennootschap (gereglementeerde markt of multilaterale handelsfaciliteit) met 95 procent van de stemmen, anders met twee derde als minder dan de helft van het kapitaal er is. -/
@[artikel "2:98c" 5]
def art2_98c_goedgekeurd (n : Notering) (s : Stemming) : Bool :=
  if n == .gereglementeerdeMarkt || n == .multilateraleHandelsfaciliteit then decide (0 < s.uitgebracht ∧ 95 * s.uitgebracht ≤ 100 * s.voor) else s.zwaarderBijLageOpkomst

/-- Art. 2:98c lid 5: de goedkeuring is geldig, en ging vooraf aan het besluit van het bestuur; de lening volgt daarop. -/
@[artikel "2:98c" 2, artikel "2:98c" 5]
def Aandelenlening.vooraf (l : Aandelenlening) (n : Notering) (verstrekt : Dag) : Bool :=
  art2_98c_goedgekeurd n l.stemming && l.beslotenOp.any fun b => decide (b ≤ verstrekt) && l.goedgekeurdOp.any (· ≤ b)

/-- Wanneer art. 2:98c lid 1 tot en met 7 niet gelden (lid 8 en 9). -/
@[artikel "2:98c" 8, artikel "2:98c" 9]
inductive Steunuitzondering where
  /-- Lid 8: aandelen door of voor werknemers van de nv of een groepsmaatschappij. -/
  | werknemers
  /-- Lid 9: een financiële onderneming. `magBankZijn`: volgens de Wet op het financieel toezicht in Nederland. -/
  | bank (magBankZijn gewoneUitoefening : Bool)
  deriving DecidableEq, Repr

/-- Art. 2:98c lid 8 en 9: "De leden 1 tot en met 7 gelden niet". -/
@[artikel "2:98c" 8, artikel "2:98c" 9]
def Steunuitzondering.geldt : Steunuitzondering → Bool
  | .werknemers => true
  | .bank magBankZijn gewoneUitoefening => magBankZijn && gewoneUitoefening

vereist WetOpHetFinancieelToezicht voor Steunuitzondering.geldt omdat "art. 2:98c lid 9: een onderneming die het bedrijf van bank mag uitoefenen"

/-- Wie de steun geeft (art. 2:98c lid 1 en 2). -/
@[artikel "2:98c" 1, artikel "2:98c" 2]
inductive Steungever where
  | vennootschap | dochter
  /-- Bijvoorbeeld een grootaandeelhouder of een bank die niets met de nv heeft. -/
  | buitenstaander
  deriving DecidableEq, Repr

/-- Art. 2:98c lid 4: na de lening houdt de nv een niet-uitkeerbare reserve van hetzelfde bedrag aan; zo is het geld niet ook nog als dividend uit te keren. -/
@[artikel "2:98c" 4]
def art2_98c_lid4_reserve (v : Vermogensstand) (uitstaandeLeningen : Nat) : Vermogensstand := { v with verplichteReserves := v.verplichteReserves + uitstaandeLeningen }

/-- Art. 2:98c lid 4, 8 en 9: voor welk bedrag de reserve nodig is: alleen leningen als bedoeld in lid 2, dus niet die onder een uitzondering vallen. Elke lening is een bedrag met de uitzondering waarop een beroep wordt gedaan. -/
@[artikel "2:98c" 4, artikel "2:98c" 8, artikel "2:98c" 9]
def art2_98c_lid4_bedrag (leningen : List (Nat × Option Steunuitzondering)) : Nat := ((leningen.filter fun (_, u) => !u.any (·.geldt)).map (·.1)).sum

/-- Art. 2:98c lid 2 onder b en lid 3: het vermogen laat een lening van dit bedrag toe. Lid 3 noemt eerdere leningen niet, anders dan art. 2:98 lid 3; zij tellen mee door de reserve van lid 4, dus één keer. -/
@[artikel "2:98c" 2, artikel "2:98c" 3, artikel "2:98c" 4]
def Toetsbalans.laatLeningToe (t : Toetsbalans) (bedrag : Nat) (op : Dag) : Bool :=
  decide (bedrag = 0 ∨ bedrag ≤ ((art2_98c_lid4_reserve t.stand t.leningenSindsdien).na t.sindsdien).vrij) && t.jaarrekeningOpTijd op

/-- Art. 2:98c: de steun is toegestaan. Het verbod van lid 1 en de voorwaarden van lid 2 gelden ook voor dochters van de nv. Zekerheid en garanties mogen alleen onder een uitzondering, een lening ook als aan lid 2 tot en met 6 is voldaan. -/
@[artikel "2:98c" 1, artikel "2:98c" 2, artikel "2:98c" 3, artikel "2:98c" 5, artikel "2:98c" 6, artikel "2:98c" 8, artikel "2:98c" 9]
def Aandelensteun.toegestaan (a : Aandelensteun) (door : Steungever) (u : Option Steunuitzondering) (l : Aandelenlening) (t : Toetsbalans) (n : Notering) (op : Dag) : Bool :=
  door == .buitenstaander || u.any (·.geldt) || (a == .lening && l.marktvoorwaarden && l.kredietOnderzocht && l.prijsBillijk.getD true && t.laatLeningToe l.bedrag op &&
    l.vermeldBijOproeping && art2_98c_rapportCompleet l.rapport && l.vooraf n op)

/-- Art. 2:98c lid 7: het rapport ligt binnen acht dagen na de goedkeuring bij het handelsregister. Onder een uitzondering hoeft dat niet. -/
@[artikel "2:98c" 7, artikel "2:98c" 8, artikel "2:98c" 9]
def art2_98c_lid7_opTijd (u : Option Steunuitzondering) (goedgekeurd : Dag) (rapportNeergelegd : Option Dag) : Bool := u.any (·.geldt) || binnenTermijn goedgekeurd (.dagen 8) rapportNeergelegd

/-- **Een nv mag niet garant staan voor de bank van wie haar koopt, maar onder strenge voorwaarden wel zelf lenen.** Bij een beursfonds moeten bijna alle stemmen voor zijn. Een personeelsplan valt erbuiten. -/
theorem art2_98c_garantie : let d := Datum.nr ⟨2026, 9, 1⟩
    let t : Toetsbalans := { stand := ⟨1000, 500, 100⟩ }; let s : Stemming := { voor := 94, uitgebracht := 100, vertegenwoordigd := 80, geplaatst := 100 }
    let l : Aandelenlening := { bedrag := 400, goedgekeurdOp := some (d - 1), beslotenOp := some (d - 1), stemming := s }
    let mag (l : Aandelenlening) (n : Notering) := Aandelensteun.lening.toegestaan .vennootschap none l t n d
    mag l .geen = true ∧ Aandelensteun.zekerheidOfGarantie.toegestaan .vennootschap none l t .geen d = false ∧ Aandelensteun.zekerheidOfGarantie.toegestaan .vennootschap (some .werknemers) l t .geen d = true ∧
    mag l .gereglementeerdeMarkt = false ∧ mag { l with stemming := { s with voor := 95 } } .multilateraleHandelsfaciliteit = true ∧ mag l .multilateraleHandelsfaciliteit = false ∧ mag l .vergelijkbaarBuitenEU = true ∧
    mag { l with bedrag := 401 } .geen = false ∧ mag { l with marktvoorwaarden := false } .geen = false ∧ mag { l with kredietOnderzocht := false } .geen = false ∧ mag { l with prijsBillijk := some false } .geen = false ∧
    mag { l with beslotenOp := none } .geen = false ∧ mag { l with vermeldBijOproeping := false } .geen = false ∧ mag { l with stemming := { voor := 6, uitgebracht := 10, vertegenwoordigd := 40, geplaatst := 100 } } .geen = false ∧
    art2_98c_goedgekeurd .gereglementeerdeMarkt { voor := 0, uitgebracht := 0 } = false ∧ art2_98c_lid7_opTijd none d (some (d + 8)) = true ∧ art2_98c_lid7_opTijd none d (some (d + 9)) = false := by decide +kernel

/-- **Eerst de vergadering, dan het bestuur, dan het geld.** Goedkeuring achteraf telt niet, en een rapport waarin één van de vijf onderdelen ontbreekt ook niet. -/
theorem art2_98c_volgorde (x : Leningrapportage) : let d := Datum.nr ⟨2026, 9, 1⟩; let s : Stemming := { voor := 95, uitgebracht := 100, vertegenwoordigd := 80, geplaatst := 100 }
    let l (goedgekeurd besloten : Dag) : Aandelenlening := { bedrag := 1, goedgekeurdOp := some goedgekeurd, beslotenOp := some besloten, stemming := s }
    (l d d).vooraf .geen d = true ∧ (l (d + 1) d).vooraf .geen (d + 1) = false ∧ (l d (d + 1)).vooraf .geen d = false ∧ ({ l d d with goedgekeurdOp := none } : Aandelenlening).vooraf .geen d = false ∧
    Aandelensteun.lening.toegestaan .vennootschap none (l d d) { stand := ⟨1000, 500, 100⟩ } .geen d = true ∧
    Aandelensteun.lening.toegestaan .vennootschap none { l d d with rapport := [.redenen, .belangVanNv, .voorwaarden, .koers, .risicos].erase x } { stand := ⟨1000, 500, 100⟩ } .geen d = false := by
  cases x <;> decide +kernel

/-- **Een dochter mag niet wat de nv niet mag, een buitenstaander wel, en een bank alleen in haar gewone bedrijf.** Een lening onder een uitzondering vraagt ook geen reserve en geen rapport. -/
theorem art2_98c_wieEnWat : let d := Datum.nr ⟨2026, 9, 1⟩; let l : Aandelenlening := { bedrag := 1, goedgekeurdOp := none, beslotenOp := none, stemming := { voor := 0, uitgebracht := 0 } }
    let mag (a : Aandelensteun) (g : Steungever) (u : Option Steunuitzondering) := a.toegestaan g u l { stand := ⟨1000, 500, 100⟩ } .geen d
    mag .zekerheidOfGarantie .dochter none = false ∧ mag .lening .dochter none = false ∧ mag .zekerheidOfGarantie .buitenstaander none = true ∧ mag .lening .dochter (some .werknemers) = true ∧
    mag .lening .vennootschap (some (.bank true true)) = true ∧ mag .lening .vennootschap (some (.bank true false)) = false ∧ mag .lening .vennootschap (some (.bank false true)) = false ∧
    art2_98c_lid4_bedrag [(100, none), (30, some .werknemers), (20, some (.bank true true)), (5, some (.bank true false))] = 105 ∧
    art2_98c_lid7_opTijd (some .werknemers) d none = true ∧ art2_98c_lid7_opTijd (some (.bank true false)) d none = false := by decide +kernel

/-- **Uitgeleend geld is niet meer uit te keren**: de reserve van lid 4 verlaagt de vrije ruimte met precies het geleende bedrag. -/
theorem art2_98c_reserve (v : Vermogensstand) (l : Nat) : (art2_98c_lid4_reserve v l).vrij = v.vrij - l := by simp only [art2_98c_lid4_reserve, Vermogensstand.vrij]; omega

/-- **Een eerdere lening telt één keer, of de nv nu aandelen koopt of nog eens leent**: bij de inkoop door art. 2:98 lid 3, bij de lening door de reserve van art. 2:98c lid 4. -/
theorem art2_98c_evenveelRuimte (t : Toetsbalans) (b : Nat) (op : Dag) : t.laatLeningToe b op = t.laatToe b op := by
  have h : ((art2_98c_lid4_reserve t.stand t.leningenSindsdien).na t.sindsdien).vrij = (t.stand.na (t.sindsdien + t.leningenSindsdien)).vrij := by
    simp only [art2_98c_lid4_reserve, Vermogensstand.na, Vermogensstand.vrij]; omega
  simp only [Toetsbalans.laatLeningToe, Toetsbalans.laatToe, h]

/-! ## Dochters (art. 2:98d) -/

/-- Art. 2:98d lid 1: de verkrijging, bekeken "ingevolge de leden 1-6 van artikel 98". De vrijstellingen voor een bank (lid 7) en een beleggingsfonds (lid 8) helpen een dochter niet. -/
@[artikel "2:98d" 1]
def Inkoop.volgensLid1Tot6 (i : Inkoop) : Inkoop := { i with bankVoorAnder := none, fonds := none }

/-- Hoe een dochtermaatschappij aandelen of certificaten in de nv voor eigen rekening krijgt of laat verkrijgen. -/
@[artikel "2:98d" 1, artikel "2:98d" 4]
inductive Dochterverkrijging where
  /-- Bij een uitgifte. -/
  | nemen
  /-- Van een ander: dezelfde verkrijging, bekeken alsof de nv haar zelf deed, met de balans van de nv. -/
  | verkrijgen (alsDoorNv : Inkoop) (balans : Toetsbalans)
  deriving DecidableEq, Repr

/-- Art. 2:98d lid 1 en 4: de verkrijging mag in haar geheel. -/
@[artikel "2:98d" 1, artikel "2:98d" 4]
def Dochterverkrijging.toegestaan : Dochterverkrijging → Bool
  | .nemen => false
  | .verkrijgen i t => i.volgensLid1Tot6.toegestaan t

/-- Art. 2:98d lid 2 en 3: wat een bestuurder van de nv hoofdelijk aan de dochter vergoedt: het bedrag met wettelijke rente, "tegen overdracht" van de aandelen, tenzij hij bewijst dat het niet aan de nv is te wijten. -/
@[artikel "2:98d" 2, artikel "2:98d" 3]
def art2_98d_vergoeding (bedrag : Nat) (nietTeWijtenBewezen dochterDraagtOver : Bool) (voet : Dag → Nat) (sinds betaaldOp : Dag) : Nat :=
  if nietTeWijtenBewezen || !dochterDraagtOver then 0 else vergoedingMetRente voet bedrag sinds betaaldOp

/-- Art. 2:98d lid 2: welk bedrag wordt vergoed: de verkrijgingsprijs. Een dochter mag verkrijgen "voor zover" de nv dat zelf mag (lid 1); is maar een deel verboden, dan is het de prijs van dat deel. Andere lezing: de hele prijs. -/
@[artikel "2:98d" 1, artikel "2:98d" 2]
def Dochterverkrijging.teVergoeden (d : Dochterverkrijging) (prijs : Nat) : Nat := match d with
  | .nemen => prijs
  | .verkrijgen i t => prijs * i.volgensLid1Tot6.verbodenDeel t / i.nominaal

/-- Art. 2:98d lid 3: het nominale bedrag aan aandelen dat een dochter na drie jaar te veel houdt: wat de nv en haar dochters samen "voor eigen rekening houden" boven een tiende, hooguit wat deze dochter zelf houdt. Pand telt hier niet mee, anders dan
in art. 2:98a lid 3. `sinds`: de dag waarop zij dochter werd, de moeder een nv werd, of zij de aandelen om niet of onder algemene titel kreeg.Dit is per dochter een bovengrens: houden meer dochters te veel, dan zegt de wet niet
hoe het teveel over hen wordt verdeeld, en is de som van deze bedragen te hoog. -/
@[artikel "2:98d" 3]
def art2_98d_lid3_teVeel (e : EigenBezit) (vanDezeDochter : Nat) (op : Dag) : Nat :=
  if op ≤ Kalender.jarenLater e.sinds 3 then 0 else min vanDezeDochter (e.gehouden - e.inPand - e.geplaatst / 10)

/-- **Wat een nv zelf niet mag, mag haar dochter ook niet.** Nieuwe aandelen in de moeder nemen kan een dochter nooit. Ook de dochter van een beleggingsfonds of een bank moet zich aan de gewone grenzen houden. -/
theorem art2_98d_dochter : let i : Inkoop := { op := Datum.nr ⟨2026, 9, 1⟩, prijs := 401, nominaal := 10, geplaatst := 500, voorWerknemers := some {} }; let t : Toetsbalans := { stand := ⟨1000, 500, 100⟩ }
    let mag (i : Inkoop) := (Dochterverkrijging.verkrijgen i t).toegestaan
    Dochterverkrijging.nemen.toegestaan = false ∧ mag i = false ∧ mag { i with prijs := 400 } = true ∧ ({ i with fonds := some ({}, 500) } : Inkoop).toegestaan t = true ∧ mag { i with fonds := some ({}, 500) } = false ∧
    ({ i with bankVoorAnder := some {} } : Inkoop).toegestaan t = true ∧ mag { i with bankVoorAnder := some {} } = false ∧
    Dochterverkrijging.nemen.teVergoeden 100 = 100 ∧ (Dochterverkrijging.verkrijgen i t).teVergoeden 401 = 401 ∧ (Dochterverkrijging.verkrijgen { i with prijs := 400 } t).teVergoeden 400 = 0 ∧
    (Dochterverkrijging.verkrijgen { i with prijs := 300, nominaal := 60, voorWerknemers := none, machtiging := some { verleend := 0, maanden := 60, maximum := 50, prijsgrenzen := some (0, 500) }, op := 1 } t).teVergoeden 300 = 50 := by decide +kernel

/-- **Wat de nv in pand heeft, maakt het bezit van haar dochter niet te groot; bij de nv zelf telt dat pand wel.** De bestuurders van de nv betalen de dochter met rente, maar niet als de nv er niets aan kon doen of de dochter de aandelen houdt. -/
theorem art2_98d_lid3_pand : let e : EigenBezit := { sinds := Datum.nr ⟨2023, 9, 1⟩, gehouden := 250, geplaatst := 1000 }; let op := Datum.nr ⟨2026, 9, 2⟩; let van := Datum.nr ⟨2021, 1, 1⟩; let tot := Datum.nr ⟨2022, 1, 1⟩
    art2_98d_lid3_teVeel e 80 op = 80 ∧ art2_98d_lid3_teVeel e 200 op = 150 ∧ art2_98d_lid3_teVeel e 200 (op - 1) = 0 ∧
    art2_98d_lid3_teVeel { e with inPand := 100 } 150 op = 50 ∧ art2_98d_lid3_teVeel { e with inPand := 150 } 100 op = 0 ∧ ({ e with inPand := 150 } : EigenBezit).naarBestuurders op = 100 ∧
    art2_98d_vergoeding 10000 false true (fun _ => 400) van tot = 10400 ∧ art2_98d_vergoeding 10000 true true (fun _ => 400) van tot = 0 ∧ art2_98d_vergoeding 10000 false false (fun _ => 400) van tot = 0 := by decide +kernel

/-! ## Grenzen -/

/-- **Een machtiging werkt van de eerste tot en met de laatste dag, bij een beursfonds hooguit achttien maanden en anders hooguit vijf jaar**, ook als de vergadering haar voor langer gaf. Zonder vrije ruimte is ook een aankoop van één cent te veel.
Bij 94,9 procent van de stemmen kan een beursfonds een koper geen geld lenen; één aandeelhouder die alles heeft, kan alleen beslissen. -/
theorem art2_98_machtiging : let d := Datum.nr ⟨2026, 3, 1⟩
    let i (op : Dag) (n : Notering) (m : Nat) : Inkoop := { op := op, prijs := 1, nominaal := 1, geplaatst := 100, notering := n, machtiging := some { verleend := d, maanden := m, maximum := 1, prijsgrenzen := some (1, 1) } }
    (i d .geen 60).gemachtigd = true ∧ (i (Datum.nr ⟨2031, 3, 1⟩) .geen 60).gemachtigd = true ∧ (i (Datum.nr ⟨2031, 3, 1⟩) .geen 72).gemachtigd = true ∧ (i (Datum.nr ⟨2031, 3, 2⟩) .geen 72).gemachtigd = false ∧
    (i (Datum.nr ⟨2027, 9, 1⟩) .gereglementeerdeMarkt 60).gemachtigd = true ∧ (i (Datum.nr ⟨2027, 9, 2⟩) .gereglementeerdeMarkt 60).gemachtigd = false ∧ (i (Datum.nr ⟨2026, 4, 2⟩) .gereglementeerdeMarkt 1).gemachtigd = false ∧
    Toetsbalans.laatToe { stand := ⟨500, 500, 0⟩ } 1 d = false ∧ Toetsbalans.laatToe { stand := ⟨400, 500, 0⟩ } 0 d = true ∧ art2_98c_goedgekeurd .gereglementeerdeMarkt { voor := 949, uitgebracht := 1000 } = false ∧ art2_98c_goedgekeurd .gereglementeerdeMarkt { voor := 1, uitgebracht := 1 } = true := by
  decide +kernel

end Wetgeving.BurgerlijkWetboek
