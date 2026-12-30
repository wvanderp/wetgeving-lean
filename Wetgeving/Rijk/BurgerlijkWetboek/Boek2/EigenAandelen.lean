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

/-- **Een nv die haar eigen aandelen neemt, bezorgt haar bestuurders een rekening**: ieder van hen moet het hele bedrag volstorten. Een stroman draait er zelf voor op. -/
theorem art2_95_bestuurders (b : Nat) : (Nemer.vennootschap false).gevolg = .bestuurders ∧ (Nemer.vennootschap true).gevolg = .oprichters ∧ Nemer.stroman.gevolg = .nemerZelf ∧
    VerdelingAansprakelijkheid.hoofdelijk.teVorderen b 3 = (b, 1) := ⟨rfl, rfl, rfl, rfl⟩

/-! ## Uitgifte (art. 2:96, 2:96b en 2:97) -/

/-- Een aanwijzing van een ander orgaan dan de algemene vergadering om aandelen uit te geven, of het voorkeursrecht te beperken. -/
@[artikel "2:96" 1, artikel "2:96a" 6]
structure Aanwijzing where
  orgaan : Vennootschapsorgaan
  /-- Bij besluit van de algemene vergadering of bij de statuten. -/
  doorAVofStatuten : Bool := true
  vanaf : Dag
  jaren : Nat
  /-- Hoeveel aandelen er mogen worden uitgegeven; `none`: niet bepaald. -/
  maximum : Option Nat
  /-- Bij de aanwijzing is bepaald dat zij kan worden ingetrokken. -/
  herroepelijk : Bool := false
  ingetrokken : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 2:96 lid 1 en 2:96a lid 6: de aanwijzing werkt op deze dag. Zij duurt hooguit vijf jaar (een verlenging is een nieuwe periode) en is alleen in te trekken als dat erbij is bepaald. -/
@[artikel "2:96" 1, artikel "2:96a" 6]
def Aanwijzing.geldt (a : Aanwijzing) (op : Dag) : Bool :=
  a.orgaan.orgaan && a.doorAVofStatuten && decide (a.jaren ≤ 5) && decide (a.vanaf ≤ op ∧ op ≤ Kalender.jarenLater a.vanaf a.jaren) && !(a.herroepelijk && a.ingetrokken.any (· ≤ op))

/-- Een besluit om aandelen uit te geven. -/
@[artikel "2:96" 1, artikel "2:96" 2]
structure Uitgiftebesluit where
  op : Dag
  door : Vennootschapsorgaan
  aantal : Nat
  /-- Wat op grond van dezelfde aanwijzing al is uitgegeven. -/
  alUitgegeven : Nat := 0
  aanwijzing : Option Aanwijzing := none
  /-- Lid 2: per soort aandelen waarvan de rechten achteruitgaan: de houders keurden het vooraf of tegelijk goed. -/
  benadeeldeSoortenAkkoord : List Bool := []
  deriving DecidableEq, Repr

/-- Art. 2:96 lid 1 en 2: het besluit is geldig: van de algemene vergadering, met instemming van de benadeelde soorten, of van een aangewezen orgaan binnen het maximum. -/
@[artikel "2:96" 1, artikel "2:96" 2]
def Uitgiftebesluit.geldig (u : Uitgiftebesluit) : Bool :=
  if u.door == .algemeneVergadering then u.benadeeldeSoortenAkkoord.all id
  else u.aanwijzing.any fun a => a.orgaan == u.door && a.geldt u.op && a.maximum.any fun m => decide (u.alUitgegeven + u.aantal ≤ m)

/-- **Het bestuur kan pas aandelen uitgeven als de aandeelhouders hebben gezegd hoeveel, en niet langer dan vijf jaar.** Een aanwijzing zonder aantal is niets waard. De vergadering zelf heeft de instemming nodig van wie erop
achteruitgaat. -/
theorem art2_96_bestuur : let d := Datum.nr ⟨2026, 3, 1⟩
    let a : Aanwijzing := { orgaan := .bestuur, vanaf := d, jaren := 5, maximum := some 100 }
    let u : Uitgiftebesluit := { op := d, door := .bestuur, aantal := 60, alUitgegeven := 40, aanwijzing := some a }
    u.geldig = true ∧ ({ u with aantal := 61 } : Uitgiftebesluit).geldig = false ∧ ({ u with aanwijzing := none } : Uitgiftebesluit).geldig = false ∧ ({ u with aanwijzing := some { a with maximum := none } } : Uitgiftebesluit).geldig = false ∧
    ({ u with op := Datum.nr ⟨2031, 3, 1⟩ } : Uitgiftebesluit).geldig = true ∧ ({ u with op := Datum.nr ⟨2031, 3, 2⟩ } : Uitgiftebesluit).geldig = false ∧ ({ u with aanwijzing := some { a with jaren := 6 } } : Uitgiftebesluit).geldig = false ∧
    ({ u with op := d - 1 } : Uitgiftebesluit).geldig = false ∧ ({ u with door := .raadVanCommissarissen } : Uitgiftebesluit).geldig = false ∧
    ({ u with aanwijzing := some { a with ingetrokken := some d } } : Uitgiftebesluit).geldig = true ∧ ({ u with aanwijzing := some { a with ingetrokken := some d, herroepelijk := true } } : Uitgiftebesluit).geldig = false ∧
    ({ u with aanwijzing := some { a with herroepelijk := true } } : Uitgiftebesluit).geldig = true ∧ ({ a with orgaan := .buitenstaander } : Aanwijzing).geldt d = false ∧ ({ a with doorAVofStatuten := false } : Aanwijzing).geldt d = false ∧
    ({ u with door := .algemeneVergadering, aantal := 999 } : Uitgiftebesluit).geldig = true ∧
    ({ u with door := .algemeneVergadering, benadeeldeSoortenAkkoord := [true, false] } : Uitgiftebesluit).geldig = false := by decide +kernel

/-- Art. 2:96 lid 3 en 4: de nv legde de tekst van het besluit van de algemene vergadering binnen acht dagen neer bij het handelsregister, en gaf elke uitgifte op binnen acht dagen na het kwartaal. -/
@[artikel "2:96" 3, artikel "2:96" 4]
def art2_96_registerOpTijd (besluit : Dag) (tekstNeergelegd : Option Dag) (eindeKwartaal : Dag) (uitgifteOpgegeven : Option Dag) : Bool :=
  binnenTermijn besluit (.dagen 8) tekstNeergelegd && binnenTermijn eindeKwartaal (.dagen 8) uitgifteOpgegeven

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

/-- Art. 2:97: hoeveel er wordt geplaatst als minder is ingeschreven dan bekendgemaakt: alleen iets als de voorwaarden dat uitdrukkelijk bepalen. -/
@[artikel "2:97"]
def art2_97_geplaatst (bekendgemaakt ingeschreven : Nat) (ookLagerBepaald : Bool) : Nat := if bekendgemaakt ≤ ingeschreven then bekendgemaakt else if ookLagerBepaald then ingeschreven else 0

/-- **Mislukt een emissie, dan gaat zij helemaal niet door, tenzij het prospectus iets anders zei.** De aandeelhouders beslissen bij het geven van opties, niet als iemand ze gebruikt. Een beleggingsfonds geeft vrij uit. -/
theorem art2_97_mislukt : let d := Datum.nr ⟨2026, 9, 30⟩
    art2_97_geplaatst 100 90 false = 0 ∧ art2_97_geplaatst 100 90 true = 90 ∧ art2_97_geplaatst 100 130 false = 100 ∧ art2_97_geplaatst 100 100 false = 100 ∧
    Uitgiftesoort.optieVerlenen.regelsGelden none = true ∧ Uitgiftesoort.optieUitoefenen.regelsGelden none = false ∧ Uitgiftesoort.aandelen.regelsGelden none = true ∧
    Uitgiftesoort.aandelen.regelsGelden (some {}) = false ∧ Uitgiftesoort.aandelen.regelsGelden (some { vergunningBeheerder := false }) = true ∧
    art2_96_registerOpTijd d (some (d + 8)) d (some (d + 8)) = true ∧ art2_96_registerOpTijd d (some (d + 9)) d (some d) = false ∧ art2_96_registerOpTijd d (some d) d (some (d + 9)) = false := by decide +kernel

/-! ## Voorkeursrecht (art. 2:96a) -/

/-- Een aandeelhouder bij een uitgifte. -/
@[artikel "2:96a" 1, artikel "2:96a" 2]
structure Voorkeurshouder where
  /-- Het gezamenlijke bedrag van zijn aandelen. -/
  bedrag : Nat
  /-- Lid 2: zijn aandelen delen niet of maar beperkt boven een percentage in de winst, of boven het nominale bedrag in het overschot na vereffening. -/
  beperktInWinstOfOverschot : Bool := false
  deriving DecidableEq, Repr

/-- De omstandigheden van de uitgifte. -/
@[artikel "2:96a" 1, artikel "2:96a" 2, artikel "2:96a" 3]
structure Voorkeursuitgifte where
  aantal : Nat
  inNatura : Bool := false
  /-- Aan werknemers van de nv of een groepsmaatschappij. -/
  aanWerknemers : Bool := false
  /-- Lid 3: de nieuwe aandelen delen zelf beperkt in winst of overschot. -/
  beperkteSoort : Bool := false
  /-- De statuten geven ook in de gevallen van lid 1 (natura), 2 en 3 een voorkeursrecht. -/
  statutenRuimer : Bool := false
  /-- Beperkt of uitgesloten volgens lid 6. -/
  uitgesloten : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:96a lid 1–3: hoeveel nieuwe aandelen elke houder mag nemen, naar evenredigheid. Voor aandelen aan werknemers helpen ruimere statuten niet. -/
@[artikel "2:96a" 1, artikel "2:96a" 2, artikel "2:96a" 3]
def Voorkeursuitgifte.rechten (u : Voorkeursuitgifte) (houders : List Voorkeurshouder) : List Nat :=
  if u.uitgesloten || u.aanWerknemers || ((u.inNatura || u.beperkteSoort) && !u.statutenRuimer) then houders.map fun _ => 0
  else evenredig u.aantal (houders.map fun h => if h.beperktInWinstOfOverschot && !u.statutenRuimer then 0 else h.bedrag)

/-- **Een aandeelhouder kan zijn deel van de nv houden als er nieuwe aandelen komen**, maar niet bij aandelen voor het personeel of voor een ingebracht bedrijf. Een houder van preferente aandelen doet niet mee, tenzij de statuten
het zeggen. -/
theorem art2_96a_deel : let u : Voorkeursuitgifte := { aantal := 100 }
    u.rechten [{ bedrag := 30 }, { bedrag := 70 }] = [30, 70] ∧ u.rechten [{ bedrag := 50 }, { bedrag := 50, beperktInWinstOfOverschot := true }] = [100, 0] ∧
    ({ u with statutenRuimer := true } : Voorkeursuitgifte).rechten [{ bedrag := 50 }, { bedrag := 50, beperktInWinstOfOverschot := true }] = [50, 50] ∧
    ({ u with inNatura := true } : Voorkeursuitgifte).rechten [{ bedrag := 50 }] = [0] ∧ ({ u with inNatura := true, statutenRuimer := true } : Voorkeursuitgifte).rechten [{ bedrag := 50 }] = [100] ∧
    ({ u with aanWerknemers := true, statutenRuimer := true } : Voorkeursuitgifte).rechten [{ bedrag := 50 }] = [0] ∧ ({ u with beperkteSoort := true } : Voorkeursuitgifte).rechten [{ bedrag := 50 }] = [0] ∧
    ({ u with uitgesloten := true, statutenRuimer := true } : Voorkeursuitgifte).rechten [{ bedrag := 50 }] = [0] := by decide

/-- Er worden nooit meer aandelen toegezegd dan er komen. -/
theorem art2_96a_nietMeer (u : Voorkeursuitgifte) (hs : List Voorkeurshouder) : (u.rechten hs).sum ≤ u.aantal := by
  unfold Voorkeursuitgifte.rechten
  split
  · have : ∀ l : List Voorkeurshouder, (l.map fun _ => 0).sum = 0 := by intro l; induction l <;> simp_all
    rw [this]; exact Nat.zero_le _
  · exact evenredig_nietMeer _ _

/-- Hoe de uitgifte met voorkeursrecht is aangekondigd (art. 2:96a lid 4). -/
@[artikel "2:96a" 4]
inductive Emissieaankondiging where
  | staatscourantEnDagblad (staatscourant dagblad : Option Dag)
  /-- Schriftelijk aan alle aandeelhouders, op het adres dat zij opgaven. -/
  | brieven (alleOpNaam : Bool) (verzonden : Dag)
  deriving DecidableEq, Repr

/-- Art. 2:96a lid 4 en 5: de laatste dag van het voorkeursrecht is niet te vroeg: ten minste twee weken na de aankondiging in de Staatscourant of het versturen van de brieven. Brieven kunnen alleen als alle aandelen op naam staan. -/
@[artikel "2:96a" 4, artikel "2:96a" 5]
def Emissieaankondiging.genoegTijd (a : Emissieaankondiging) (laatsteDag : Dag) : Bool := match a with
  | .staatscourantEnDagblad s d => d.isSome && s.any fun s => decide (s + 14 ≤ laatsteDag)
  | .brieven opNaam v => opNaam && decide (v + 14 ≤ laatsteDag)

/-- Art. 2:96a lid 6 en 7: het voorkeursrecht is geldig beperkt of uitgesloten: door de algemene vergadering met een schriftelijke toelichting van reden en koers en een zwaardere meerderheid bij lage opkomst, of door een orgaan dat zowel mag
uitgeven als het voorkeursrecht mag beperken. -/
@[artikel "2:96a" 6, artikel "2:96a" 7]
def art2_96a_lid6_uitgesloten (door : Vennootschapsorgaan) (toegelicht : Bool) (s : Stemming) (uitgifte beperking : Option Aanwijzing) (op : Dag) : Bool :=
  if door == .algemeneVergadering then toegelicht && s.zwaarderBijLageOpkomst
  else uitgifte.any (fun a => a.orgaan == door && a.geldt op) && beperking.any fun a => a.orgaan == door && a.geldt op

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
    (Emissieaankondiging.staatscourantEnDagblad (some d) (some d)).genoegTijd (d + 14) = true ∧ (Emissieaankondiging.staatscourantEnDagblad (some d) (some d)).genoegTijd (d + 13) = false ∧
    (Emissieaankondiging.staatscourantEnDagblad (some d) none).genoegTijd (d + 14) = false ∧ (Emissieaankondiging.staatscourantEnDagblad none (some d)).genoegTijd (d + 14) = false ∧ (Emissieaankondiging.brieven false d).genoegTijd (d + 14) = false ∧
    (Emissieaankondiging.brieven true d).genoegTijd (d + 14) = true ∧ (Emissieaankondiging.brieven true d).genoegTijd (d + 13) = false := by decide +kernel

/-- Art. 2:96a lid 7, tweede zin: het besluit ligt binnen acht dagen bij het handelsregister, net als dat van art. 2:96 lid 3. -/
@[artikel "2:96a" 7]
def art2_96a_lid7_neergelegd (besluit : Dag) (neergelegd : Option Dag) : Bool := binnenTermijn besluit (.dagen 8) neergelegd

/-! ## Eigen aandelen verkrijgen (art. 2:98 en 2:98a) -/

/-- Een machtiging van de algemene vergadering om eigen aandelen te kopen. -/
@[artikel "2:98" 4]
structure Inkoopmachtiging where
  verleend : Dag
  maanden : Nat
  /-- Het nominale bedrag dat mag worden verkregen, de wijze en de prijsgrenzen zijn bepaald. -/
  maximum : Nat
  wijzeEnPrijsBepaald : Bool := true
  deriving DecidableEq, Repr

/-- Art. 2:98 lid 4: hoeveel maanden de machtiging hooguit duurt: vijf jaar, bij een notering in ruime zin achttien maanden. -/
@[artikel "2:98" 4]
def art2_98_maxMaanden (n : Notering) : Nat := if n.ruim then 18 else 60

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
  geplaatst : Nat
  notering : Notering := .geen
  machtiging : Option Inkoopmachtiging := none
  /-- De statuten sluiten verkrijging uit of beperken haar, en deze valt daarbuiten. -/
  statutenVerbieden : Bool := false
  /-- Lid 5: bestemd voor werknemers volgens een regeling die de statuten toestaan, en opgenomen in de prijscourant van een beurs. -/
  voorWerknemers : Bool := false
  /-- Lid 6: onder algemene titel, zoals bij een fusie. -/
  algemeneTitel : Bool := false
  /-- Lid 7: door een bank in opdracht en voor rekening van een ander. -/
  bankVoorAnder : Bool := false
  /-- Lid 8: de nv is een beleggingsmaatschappij met veranderlijk kapitaal, met dit maatschappelijk kapitaal. -/
  fonds : Option (Beleggingsfonds × Nat) := none
  deriving DecidableEq, Repr

/-- De balans waarmee wordt gerekend (art. 2:98 lid 3 en 2:98c lid 3). -/
@[artikel "2:98" 3, artikel "2:98c" 3]
structure Toetsbalans where
  stand : Vermogensstand
  /-- Wat na de balansdatum al verschuldigd werd: prijs van eigen aandelen, leningen van art. 2:98c lid 2 en uitkeringen aan anderen, door de nv en haar dochters. -/
  sindsdien : Nat := 0
  /-- Het einde van het laatst afgesloten boekjaar waarover nog geen jaarrekening is vastgesteld; `none`: alles is vastgesteld. -/
  nietVastgesteldSinds : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 2:98 lid 3 en 2:98c lid 3: de nv mag dit bedrag nu nog besteden: er is genoeg vrij, en er is geen boekjaar meer dan zes maanden voorbij zonder vastgestelde jaarrekening. -/
@[artikel "2:98" 3, artikel "2:98c" 3]
def Toetsbalans.laatToe (t : Toetsbalans) (bedrag : Nat) (op : Dag) : Bool :=
  decide (bedrag = 0 ∨ bedrag ≤ (t.stand.na t.sindsdien).vrij) && t.nietVastgesteldSinds.all fun e => decide (op ≤ Kalender.maandenLater e 6)

/-- Art. 2:98 lid 4 en 5: er is een geldige machtiging, of zij is niet nodig: om niet, of voor werknemers. -/
@[artikel "2:98" 4, artikel "2:98" 5]
def Inkoop.gemachtigd (i : Inkoop) : Bool :=
  i.omNiet || i.voorWerknemers || i.machtiging.any fun m => decide (m.maanden ≤ art2_98_maxMaanden i.notering ∧ m.verleend ≤ i.op ∧ i.op ≤ Kalender.maandenLater m.verleend m.maanden ∧ i.nominaal ≤ m.maximum) && m.wijzeEnPrijsBepaald

/-- Art. 2:98 lid 2: na de verkrijging is bij een genoteerde nv niet meer dan de helft van het kapitaal in eigen handen of bij dochters. -/
@[artikel "2:98" 2]
def Inkoop.binnenHelft (i : Inkoop) : Bool := !i.notering.ruim || decide (2 * (i.nominaal + i.alGehouden) ≤ i.geplaatst)

/-- Art. 2:98: de verkrijging is toegestaan. Wat onder algemene titel overgaat, mag altijd; niet volgestorte aandelen verder nooit. Een bank die voor een ander koopt en een beleggingsfonds hoeven niet aan lid 2–4 te voldoen; een fonds houdt ten
minste een tiende van het maatschappelijke kapitaal uitstaan. -/
@[artikel "2:98" 1, artikel "2:98" 2, artikel "2:98" 3, artikel "2:98" 4, artikel "2:98" 5, artikel "2:98" 6, artikel "2:98" 7, artikel "2:98" 8, artikel "2:98" 9]
def Inkoop.toegestaan (i : Inkoop) (t : Toetsbalans) : Bool :=
  i.algemeneTitel || (i.volgestort && match i.fonds.filter (·.1.veranderlijkKapitaal) with
    | some (_, maatschappelijk) => decide (maatschappelijk ≤ 10 * (i.geplaatst - i.alGehouden - i.nominaal))
    | none => i.bankVoorAnder || (!i.statutenVerbieden && t.laatToe (if i.omNiet then 0 else i.prijs) i.op && i.binnenHelft && i.gemachtigd))

vereist WetOpHetFinancieelToezicht voor Inkoop.toegestaan omdat "art. 2:98 lid 7: een onderneming die het bedrijf van bank mag uitoefenen"

/-- **Een nv kan alleen eigen aandelen kopen met geld dat zij mag missen, en met toestemming van de aandeelhouders.** Een beursfonds moet die toestemming elke anderhalf jaar vernieuwen, een gewone nv elke vijf jaar. -/
theorem art2_98_inkoop : let d := Datum.nr ⟨2026, 9, 1⟩
    let t : Toetsbalans := { stand := ⟨1000, 500, 100⟩ }
    let m : Inkoopmachtiging := { verleend := d - 10, maanden := 60, maximum := 50 }
    let i : Inkoop := { op := d, prijs := 400, nominaal := 50, geplaatst := 500, machtiging := some m }
    i.toegestaan t = true ∧ ({ i with prijs := 401 } : Inkoop).toegestaan t = false ∧ i.toegestaan { t with sindsdien := 1 } = false ∧ ({ i with machtiging := none } : Inkoop).toegestaan t = false ∧ ({ i with nominaal := 51 } : Inkoop).toegestaan t = false ∧
    ({ i with notering := .gereglementeerdeMarkt } : Inkoop).toegestaan t = false ∧ ({ i with notering := .gereglementeerdeMarkt, machtiging := some { m with maanden := 18 } } : Inkoop).toegestaan t = true ∧
    ({ i with machtiging := some { m with maanden := 61 } } : Inkoop).toegestaan t = false ∧ ({ i with machtiging := some { m with wijzeEnPrijsBepaald := false } } : Inkoop).toegestaan t = false ∧
    ({ i with machtiging := some { m with verleend := d + 1 } } : Inkoop).toegestaan t = false ∧ ({ i with machtiging := some { m with verleend := Datum.nr ⟨2026, 7, 31⟩, maanden := 1 } } : Inkoop).toegestaan t = false ∧
    ({ i with volgestort := false } : Inkoop).toegestaan t = false ∧ ({ i with statutenVerbieden := true } : Inkoop).toegestaan t = false ∧ ({ i with machtiging := none, voorWerknemers := true } : Inkoop).toegestaan t = true ∧
    ({ i with prijs := 0, omNiet := true, machtiging := none } : Inkoop).toegestaan { stand := ⟨0, 500, 0⟩ } = true ∧ ({ i with volgestort := false, algemeneTitel := true, machtiging := none } : Inkoop).toegestaan t = true := by decide +kernel

/-- **Zes maanden na het boekjaar moet de jaarrekening er zijn, anders mag de nv geen aandelen terugkopen.** Een genoteerde nv mag nooit meer dan de helft van zichzelf bezitten, een beleggingsfonds koopt vrij terug zolang een tiende uitstaat. -/
theorem art2_98_grenzen : let e := Datum.nr ⟨2025, 12, 31⟩
    let t : Toetsbalans := { stand := ⟨1000, 500, 0⟩, nietVastgesteldSinds := some e }
    t.laatToe 1 (Datum.nr ⟨2026, 6, 30⟩) = true ∧ t.laatToe 1 (Datum.nr ⟨2026, 7, 1⟩) = false ∧
    Inkoop.binnenHelft { op := e, nominaal := 30, alGehouden := 20, geplaatst := 100, notering := .multilateraleHandelsfaciliteit } = true ∧ Inkoop.binnenHelft { op := e, nominaal := 31, alGehouden := 20, geplaatst := 100, notering := .multilateraleHandelsfaciliteit } = false ∧
    Inkoop.binnenHelft { op := e, nominaal := 31, alGehouden := 20, geplaatst := 100 } = true ∧
    Inkoop.toegestaan { op := e, nominaal := 60, alGehouden := 20, geplaatst := 100, prijs := 9999, fonds := some ({}, 200) } t = true ∧ Inkoop.toegestaan { op := e, nominaal := 61, alGehouden := 20, geplaatst := 100, fonds := some ({}, 200) } t = false ∧
    Inkoop.toegestaan { op := e, nominaal := 60, alGehouden := 20, geplaatst := 100, prijs := 9999, fonds := some ({ inStatuten := false }, 200) } t = false ∧
    Inkoop.toegestaan { op := e, nominaal := 60, geplaatst := 100, prijs := 9999, bankVoorAnder := true } t = true ∧ Inkoop.toegestaan { op := e, volgestort := false, nominaal := 60, geplaatst := 100, bankVoorAnder := true } t = false := by decide +kernel

/-- Wat er met de aandelen gebeurt als de nv ze in strijd met art. 2:98 lid 2–4 verkreeg, of via een stroman (art. 2:98a lid 1 en 2 en 2:98b). -/
@[artikel "2:98a" 1, artikel "2:98a" 2]
inductive GevolgVerbodenInkoop where
  /-- De nv is geen eigenaar geworden; de bestuurders vergoeden hoofdelijk de schade van een verkoper te goeder trouw. -/
  | nietig
  /-- De aandelen zijn van de gezamenlijke bestuurders, die hoofdelijk de prijs met wettelijke rente aan de nv vergoeden. -/
  | vanBestuurders
  deriving DecidableEq, Repr

/-- Art. 2:98a lid 1 en 2: aandelen op naam: nietig; aandelen aan toonder en certificaten: van de bestuurders. -/
@[artikel "2:98a" 1, artikel "2:98a" 2]
def art2_98a_gevolg (opNaam certificaat : Bool) : GevolgVerbodenInkoop := if opNaam && !certificaat then .nietig else .vanBestuurders

/-- Wat de nv te veel of te lang houdt (art. 2:98a lid 3–5). -/
@[artikel "2:98a" 3, artikel "2:98a" 4, artikel "2:98a" 5]
structure EigenBezit where
  /-- De dag van omzetting in een nv, van verkrijging om niet of onder algemene titel, of (`werknemersaandeel`) van verkrijging voor werknemers zonder machtiging. -/
  sinds : Dag
  /-- Nominaal bedrag dat de nv met haar dochters houdt en in pand heeft. -/
  gehouden : Nat
  geplaatst : Nat
  /-- Lid 4: het gaat om een niet volgestort aandeel, verkregen onder algemene titel. -/
  nietVolgestort : Bool := false
  /-- Lid 5: verkregen voor werknemers zonder machtiging van de vergadering. -/
  werknemersaandeel : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:98a lid 3–5: hoeveel er op deze dag van rechtswege op de bestuurders is overgegaan: na drie jaar alles boven een tiende van het geplaatste kapitaal, bij een niet volgestort aandeel na drie jaar alles, en bij een werknemersaandeel na
een jaar alles. -/
@[artikel "2:98a" 3, artikel "2:98a" 4, artikel "2:98a" 5]
def EigenBezit.naarBestuurders (e : EigenBezit) (op : Dag) : Nat :=
  if op ≤ Kalender.jarenLater e.sinds (if e.werknemersaandeel then 1 else 3) then 0
  else if e.nietVolgestort || e.werknemersaandeel then e.gehouden else e.gehouden - e.geplaatst / 10

/-- Art. 2:98b: iemand die in eigen naam maar voor rekening van de nv aandelen in haar kapitaal kreeg, moet ze onverwijld tegen betaling overdragen. Staan zij op naam, dan gaan zij op de bestuurders over. Uitkomst: (overdragen aan de nv,
gevolg). -/
@[artikel "2:98b"]
def art2_98b_stroman (opNaam : Bool) : Bool × Option GevolgVerbodenInkoop := (true, if opNaam then some .vanBestuurders else none)

/-- **Wat de nv niet mag houden, komt bij de bestuurders terecht.** Een kwart eigen aandelen uit een erfenis mag drie jaar blijven liggen; daarna moeten de bestuurders alles boven een tiende zelf betalen. Voor personeelsaandelen is de tijd een
jaar. -/
theorem art2_98a_drieJaar : let d := Datum.nr ⟨2023, 9, 1⟩; let e : EigenBezit := { sinds := d, gehouden := 250, geplaatst := 1000 }
    e.naarBestuurders (Datum.nr ⟨2026, 9, 1⟩) = 0 ∧ e.naarBestuurders (Datum.nr ⟨2026, 9, 2⟩) = 150 ∧ ({ e with gehouden := 100 } : EigenBezit).naarBestuurders (Datum.nr ⟨2030, 1, 1⟩) = 0 ∧
    ({ e with gehouden := 1, nietVolgestort := true } : EigenBezit).naarBestuurders (Datum.nr ⟨2026, 9, 1⟩) = 0 ∧ ({ e with gehouden := 1, nietVolgestort := true } : EigenBezit).naarBestuurders (Datum.nr ⟨2026, 9, 2⟩) = 1 ∧
    ({ e with werknemersaandeel := true } : EigenBezit).naarBestuurders (Datum.nr ⟨2024, 9, 1⟩) = 0 ∧ ({ e with werknemersaandeel := true } : EigenBezit).naarBestuurders (Datum.nr ⟨2024, 9, 2⟩) = 250 ∧
    art2_98a_gevolg true false = .nietig ∧ art2_98a_gevolg false false = .vanBestuurders ∧ art2_98a_gevolg true true = .vanBestuurders ∧ art2_98b_stroman true = (true, some .vanBestuurders) ∧ art2_98b_stroman false = (true, none) := by
  decide +kernel

/-! ## Geen steun aan kopers van aandelen (art. 2:98c) -/

/-- Hoe de nv of een dochter iemand helpt om aandelen in de nv te nemen of te verkrijgen. -/
@[artikel "2:98c" 1, artikel "2:98c" 2]
inductive Aandelensteun where
  /-- Zekerheid, een koersgarantie, zich sterk maken of medeverbinden. -/
  | zekerheidOfGarantie
  | lening
  deriving DecidableEq, Repr

/-- Een lening aan iemand die aandelen in de nv wil nemen of verkrijgen. -/
@[artikel "2:98c" 2, artikel "2:98c" 5, artikel "2:98c" 6]
structure Aandelenlening where
  bedrag : Nat
  /-- a: rente en zekerheden zijn billijk naar de markt. -/
  marktvoorwaarden : Bool := true
  /-- c: de kredietwaardigheid is nauwgezet onderzocht. -/
  kredietOnderzocht : Bool := true
  /-- d: het gaat om nieuwe aandelen of aandelen die de nv zelf houdt; `some b`: de prijs is al dan niet billijk. -/
  prijsBillijk : Option Bool := none
  bestuursbesluit : Bool := true
  /-- Lid 6: bij de oproeping vermeld, met een rapport ter inzage over reden, belang, voorwaarden, koers en risico's. -/
  vermeldMetRapport : Bool := true
  stemming : Stemming
  deriving DecidableEq, Repr

/-- Art. 2:98c lid 5: de algemene vergadering keurde goed: bij een beursvennootschap (gereglementeerde markt of multilaterale handelsfaciliteit) met 95 procent van de stemmen, anders met twee derde als minder dan de helft van het kapitaal er is. -/
@[artikel "2:98c" 5]
def art2_98c_goedgekeurd (n : Notering) (s : Stemming) : Bool :=
  if n == .gereglementeerdeMarkt || n == .multilateraleHandelsfaciliteit then decide (0 < s.uitgebracht ∧ 95 * s.uitgebracht ≤ 100 * s.voor) else s.zwaarderBijLageOpkomst

/-- Art. 2:98c lid 1–3, 5, 6, 8 en 9: de steun is toegestaan. Voor aandelen voor werknemers, en voor een bank in de gewone uitoefening van haar bedrijf, gelden de beperkingen niet. -/
@[artikel "2:98c" 1, artikel "2:98c" 2, artikel "2:98c" 3, artikel "2:98c" 5, artikel "2:98c" 6, artikel "2:98c" 8, artikel "2:98c" 9]
def Aandelensteun.toegestaan (a : Aandelensteun) (voorWerknemersOfBankGewoonBedrijf : Bool) (l : Aandelenlening) (t : Toetsbalans) (n : Notering) (op : Dag) : Bool :=
  voorWerknemersOfBankGewoonBedrijf || (a == .lening && l.bestuursbesluit && l.marktvoorwaarden && l.kredietOnderzocht && l.prijsBillijk.getD true && t.laatToe l.bedrag op && l.vermeldMetRapport && art2_98c_goedgekeurd n l.stemming)

/-- Art. 2:98c lid 4: na de lening houdt de nv een niet-uitkeerbare reserve van hetzelfde bedrag aan; zo is het geld niet ook nog als dividend uit te keren. -/
@[artikel "2:98c" 4]
def art2_98c_lid4_reserve (v : Vermogensstand) (uitstaandeLeningen : Nat) : Vermogensstand := { v with verplichteReserves := v.verplichteReserves + uitstaandeLeningen }

/-- Art. 2:98c lid 7: het rapport ligt binnen acht dagen na de goedkeuring bij het handelsregister. -/
@[artikel "2:98c" 7]
def art2_98c_lid7_opTijd (goedgekeurd : Dag) (rapportNeergelegd : Option Dag) : Bool := binnenTermijn goedgekeurd (.dagen 8) rapportNeergelegd

/-- **Een nv mag niet garant staan voor de bank van wie haar koopt, maar onder strenge voorwaarden wel zelf lenen.** Bij een beursfonds moeten bijna alle stemmen voor zijn. Een personeelsplan valt erbuiten. -/
theorem art2_98c_garantie : let d := Datum.nr ⟨2026, 9, 1⟩
    let t : Toetsbalans := { stand := ⟨1000, 500, 100⟩ }
    let l : Aandelenlening := { bedrag := 400, stemming := { voor := 94, uitgebracht := 100, vertegenwoordigd := 80, geplaatst := 100 } }
    Aandelensteun.lening.toegestaan false l t .geen d = true ∧ Aandelensteun.zekerheidOfGarantie.toegestaan false l t .geen d = false ∧ Aandelensteun.zekerheidOfGarantie.toegestaan true l t .geen d = true ∧
    Aandelensteun.lening.toegestaan false l t .gereglementeerdeMarkt d = false ∧ Aandelensteun.lening.toegestaan false { l with stemming := { l.stemming with voor := 95 } } t .multilateraleHandelsfaciliteit d = true ∧
    Aandelensteun.lening.toegestaan false l t .multilateraleHandelsfaciliteit d = false ∧ Aandelensteun.lening.toegestaan false l t .vergelijkbaarBuitenEU d = true ∧ Aandelensteun.lening.toegestaan false { l with bedrag := 401 } t .geen d = false ∧
    Aandelensteun.lening.toegestaan false { l with marktvoorwaarden := false } t .geen d = false ∧ Aandelensteun.lening.toegestaan false { l with kredietOnderzocht := false } t .geen d = false ∧
    Aandelensteun.lening.toegestaan false { l with prijsBillijk := some false } t .geen d = false ∧ Aandelensteun.lening.toegestaan false { l with bestuursbesluit := false } t .geen d = false ∧
    Aandelensteun.lening.toegestaan false { l with vermeldMetRapport := false } t .geen d = false ∧ Aandelensteun.lening.toegestaan false { l with stemming := { voor := 6, uitgebracht := 10, vertegenwoordigd := 40, geplaatst := 100 } } t .geen d = false ∧
    art2_98c_goedgekeurd .gereglementeerdeMarkt { voor := 0, uitgebracht := 0 } = false ∧ art2_98c_lid7_opTijd d (some (d + 8)) = true ∧ art2_98c_lid7_opTijd d (some (d + 9)) = false ∧ art2_96a_lid7_neergelegd d (some (d + 9)) = false ∧
    art2_96a_lid7_neergelegd d (some (d + 8)) = true := by decide +kernel

/-- **Uitgeleend geld is niet meer uit te keren**: de reserve van lid 4 verlaagt de vrije ruimte met precies het geleende bedrag. -/
theorem art2_98c_reserve (v : Vermogensstand) (l : Nat) : (art2_98c_lid4_reserve v l).vrij = v.vrij - l := by simp only [art2_98c_lid4_reserve, Vermogensstand.vrij]; omega

/-! ## Dochters (art. 2:98d) -/

/-- Hoe een dochtermaatschappij aandelen in de nv voor eigen rekening krijgt. -/
@[artikel "2:98d" 1]
inductive Dochterverkrijging where
  /-- Bij een uitgifte. -/
  | nemen
  /-- Van een ander; `nvZouMogen`: de nv zou deze verkrijging zelf mogen doen (`Inkoop.toegestaan`). -/
  | verkrijgen (nvZouMogen : Bool)
  deriving DecidableEq, Repr

/-- Art. 2:98d lid 1 en 4: de verkrijging mag. Certificaten tellen als aandelen. -/
@[artikel "2:98d" 1, artikel "2:98d" 4]
def Dochterverkrijging.toegestaan : Dochterverkrijging → Bool
  | .nemen => false
  | .verkrijgen b => b

/-- Art. 2:98d lid 2: wat de bestuurders van de nv hoofdelijk aan de dochter vergoeden, tegen overdracht van de aandelen: de prijs, tenzij een bestuurder bewijst dat het niet aan de nv is te wijten. De wettelijke rente komt erbij. -/
@[artikel "2:98d" 2]
def art2_98d_lid2_vergoeding (d : Dochterverkrijging) (prijs : Nat) (nietTeWijtenBewezen : Bool) : Nat := if d.toegestaan || nietTeWijtenBewezen then 0 else prijs

/-- Art. 2:98d lid 3: het bedrag aan aandelen dat een dochter na drie jaar te veel houdt en waarvoor de bestuurders van de nv betalen: wat de nv en haar dochters samen boven een tiende hebben, hooguit wat deze dochter zelf houdt. `sinds`: de dag waarop zij
dochter werd, de moeder een nv werd, of zij de aandelen om niet of onder algemene titel kreeg. -/
@[artikel "2:98d" 3]
def art2_98d_lid3_teVeel (e : EigenBezit) (vanDezeDochter : Nat) (op : Dag) (nietTeWijtenBewezen : Bool) : Nat := if nietTeWijtenBewezen then 0 else min vanDezeDochter (e.naarBestuurders op)

/-- **Wat een nv zelf niet mag, mag haar dochter ook niet.** Nieuwe aandelen in de moeder nemen kan een dochter nooit. Kon de nv er niets aan doen, dan hoeft een bestuurder niet te betalen. -/
theorem art2_98d_dochter : Dochterverkrijging.nemen.toegestaan = false ∧
    (let d := Datum.nr ⟨2026, 9, 1⟩; let i : Inkoop := { op := d, prijs := 401, nominaal := 10, geplaatst := 500, voorWerknemers := true }
     (Dochterverkrijging.verkrijgen (i.toegestaan { stand := ⟨1000, 500, 100⟩ })).toegestaan = false ∧ (Dochterverkrijging.verkrijgen ({ i with prijs := 400 }.toegestaan { stand := ⟨1000, 500, 100⟩ })).toegestaan = true) ∧
    art2_98d_lid2_vergoeding .nemen 100 false = 100 ∧ art2_98d_lid2_vergoeding .nemen 100 true = 0 ∧ art2_98d_lid2_vergoeding (.verkrijgen true) 100 false = 0 ∧
    art2_98d_lid3_teVeel { sinds := Datum.nr ⟨2023, 9, 1⟩, gehouden := 250, geplaatst := 1000 } 80 (Datum.nr ⟨2026, 9, 2⟩) false = 80 ∧
    art2_98d_lid3_teVeel { sinds := Datum.nr ⟨2023, 9, 1⟩, gehouden := 250, geplaatst := 1000 } 200 (Datum.nr ⟨2026, 9, 2⟩) false = 150 ∧
    art2_98d_lid3_teVeel { sinds := Datum.nr ⟨2023, 9, 1⟩, gehouden := 250, geplaatst := 1000 } 200 (Datum.nr ⟨2026, 9, 2⟩) true = 0 := by decide +kernel

/-! ## Grenzen -/

/-- **Een machtiging werkt van de eerste tot en met de laatste dag, bij een beursfonds hooguit achttien maanden.** Zonder vrije ruimte is ook een aankoop van één cent te veel. Bij 94,9 procent van de stemmen kan een beursfonds een koper geen geld lenen; één aandeelhouder die alles
heeft, kan alleen beslissen. -/
theorem art2_98_machtiging : let d := Datum.nr ⟨2026, 3, 1⟩
    let i (op : Dag) (n : Notering) (m : Nat) : Inkoop := { op := op, prijs := 1, nominaal := 1, geplaatst := 100, notering := n, machtiging := some { verleend := d, maanden := m, maximum := 1 } }
    (i d .geen 60).gemachtigd = true ∧ (i (Datum.nr ⟨2031, 3, 1⟩) .geen 60).gemachtigd = true ∧ (i (Datum.nr ⟨2031, 3, 2⟩) .geen 60).gemachtigd = false ∧ (i d .gereglementeerdeMarkt 18).gemachtigd = true ∧ (i d .gereglementeerdeMarkt 19).gemachtigd = false ∧
    Toetsbalans.laatToe { stand := ⟨500, 500, 0⟩ } 1 d = false ∧ Toetsbalans.laatToe { stand := ⟨400, 500, 0⟩ } 0 d = true ∧ art2_98c_goedgekeurd .gereglementeerdeMarkt { voor := 949, uitgebracht := 1000 } = false ∧ art2_98c_goedgekeurd .gereglementeerdeMarkt { voor := 1, uitgebracht := 1 } = true := by
  decide +kernel

end Wetgeving.BurgerlijkWetboek
