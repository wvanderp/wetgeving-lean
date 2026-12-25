import Wetgeving.Rijk.Gemeentewet.H02.Vergadering
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H04.Voorbereiding
import Wetgeving.Rijk.WetJustitieleEnStrafvorderlijkeGegevens.H02.VerklaringOmtrentGedrag
import Wetgeving.Rijk.Kieswet.HV.Opvolging

/-!
# Gemeentewet, hoofdstuk III: de wethouders (art. 35–50)

Bron: BWBR0005416, toestand 31 januari 2024, geldend op de peildatum 9 februari 2024.
<https://wetten.overheid.nl/BWBR0005416/2024-02-09>

De onverenigbare betrekkingen (art. 36b) en de eed (art. 41a) staan in `H02/Samenstelling.lean`.
-/

namespace Wetgeving.Gemeentewet

/-! ## Art. 35 en 36: benoeming en aantal -/

/-- Art. 35 lid 1: de raad benoemt de wethouders, met een geheime stemming (art. 31). -/
@[artikel "35" 1]
def art35_lid1_benoemer : Orgaan := .raad

/-- Art. 35 lid 2: de burgemeester hoort de uitkomst van de onderhandelingen en kan zijn opvattingen geven. Een goedkeuring is het
niet: wat hij ervan vindt, bepaalt niet of de benoeming mag. -/
@[artikel "35" 2]
def art35_lid2_voldaan (geinformeerd gelegenheidOpvattingen _burgemeesterMeeEens : Bool) : Bool :=
  geinformeerd && gelegenheidOpvattingen

/-- Art. 36 lid 5: "afgerond tot het dichtstbijgelegen gehele getal", hier van `procent` procent van `n`. -/
@[artikel "36" 5]
def art36_lid5_afgerond (procent n : Nat) : Nat := (procent * n + 50) / 100

/-- Art. 36 lid 1, 3 en 5: het hoogste aantal wethouders: twintig procent van het aantal raadsleden, bij deeltijd vijfentwintig. Er zijn
er altijd minstens twee. -/
@[artikel "36" 1, artikel "36" 3, artikel "36" 5]
def art36_maximum (raadsleden : Nat) (deeltijd : Bool) : Nat :=
  max 2 (art36_lid5_afgerond (if deeltijd then 25 else 20) raadsleden)

/-- Art. 36 lid 1 en 3: is dit aantal toegestaan? -/
@[artikel "36" 1, artikel "36" 3]
def art36_aantalToegestaan (raadsleden aantal : Nat) (deeltijd : Bool) : Bool :=
  decide (2 ≤ aantal) && decide (aantal ≤ art36_maximum raadsleden deeltijd)

/-- "Het dichtstbijgelegen gehele getal" is altijd duidelijk: een raad heeft een oneven aantal leden, en dan komt twintig of
vijfentwintig procent nooit precies op een half uit. -/
theorem art36_afrondingEenduidig (inwoners : Nat) :
    20 * art8_lid1_raadsleden inwoners % 100 ≠ 50 ∧ 25 * art8_lid1_raadsleden inwoners % 100 ≠ 50 := by
  have h := art8_oneven inwoners
  omega

/-- In de kleinste gemeenten maakt deeltijd geen verschil: bij negen raadsleden zijn het precies twee wethouders. -/
theorem art36_kleinsteRaad (n : Nat) (d : Bool) : art36_aantalToegestaan 9 n d = true ↔ n = 2 := by
  cases d <;> simp [art36_aantalToegestaan, art36_maximum, art36_lid5_afgerond] <;> omega

/-- 85.000 inwoners: 37 raadsleden, hoogstens zeven wethouders, of negen in deeltijd. De grootste raad: negen of elf. -/
example : art36_maximum (art8_lid1_raadsleden 85000) false = 7 ∧ art36_maximum (art8_lid1_raadsleden 85000) true = 9 ∧
    art36_maximum 45 false = 9 ∧ art36_maximum 45 true = 11 := by decide

/-- Art. 36 lid 3 en 4: de tijdsbestedingsnormen, in procenten van een volledige baan. Samen ten hoogste tien procent meer dan zonder
deeltijd. Interpretatiekeuze: zonder deeltijd had de gemeente het hoogste aantal van lid 1 gehad, allemaal voltijds. Leest men
"zou hebben bedragen" als het aantal dat de raad echt had gekozen, dan is de ruimte kleiner. -/
@[artikel "36" 2, artikel "36" 3, artikel "36" 4]
def art36_lid3_normToegestaan (raadsleden : Nat) (normen : List Nat) : Bool :=
  art36_aantalToegestaan raadsleden normen.length true && normen.all (fun n => decide (n ≤ 100)) &&
    decide (10 * normen.sum ≤ 11 * (100 * art36_maximum raadsleden false))

/-- Negen wethouders op 85 procent passen bij 37 raadsleden, negen op 90 procent niet. -/
example : art36_lid3_normToegestaan 37 (List.replicate 9 85) = true ∧
    art36_lid3_normToegestaan 37 (List.replicate 9 90) = false := by decide

/-- Art. 38 en 42: "ten minste de helft van het met inachtneming van artikel 36 bepaalde aantal wethouders". -/
@[artikel "38", artikel "42" 1, artikel "42" 2]
def helftBereikt (bepaaldAantal inFunctieOfAangenomen : Nat) : Bool := decide (bepaaldAantal ≤ 2 * inFunctieOfAangenomen)

/-! ## Art. 36a: vereisten -/

/-- Een ontheffing van het ingezetenschap (art. 36a lid 3). -/
@[artikel "36a" 3]
structure Woonontheffing where
  vanaf : Dag
  /-- De duur van de ontheffing en van elke verlenging, in dagen. -/
  jarenPerBesluit : List Nat
  /-- Een verlenging vraagt een bijzonder geval. -/
  bijzonderGeval : Bool
  deriving DecidableEq, Repr

/-- Art. 36a lid 3: "voor de duur van een jaar", in bijzondere gevallen telkens met hoogstens een jaar verlengd. Hoe vaak, staat er
niet. Een besluit duurt hier een heel jaar. -/
@[artikel "36a" 3]
def Woonontheffing.geldt (o : Woonontheffing) (dag : Dag) : Bool :=
  o.jarenPerBesluit.all (· == 1) && (decide (o.jarenPerBesluit.length ≤ 1) || o.bijzonderGeval) &&
    decide (o.vanaf ≤ dag) && decide (dag < Kalender.jarenLater o.vanaf o.jarenPerBesluit.length)

/-- Art. 36a: de vereisten bij de benoeming. Voor lid 1 gelden de eisen van art. 10 op de dag van benoeming; het ingezetenschap kan
door ontheffing vervallen. De verklaring omtrent het gedrag is niet ouder dan drie maanden. -/
@[artikel "36a" 1, artikel "36a" 2, artikel "36a" 3, artikel "36a" 4]
def art36a_vereisten {G : Type} [DecidableEq G] (p : Kieswet.Persoon G) (gemeente : G) (benoeming : Datum)
    (vog : Option WetJustitieleEnStrafvorderlijkeGegevens.Verklaring) (ontheffing : Option Woonontheffing)
    (wethouderInAndereGemeente : Bool) : Bool :=
  (p.woontIn (· == gemeente) || ontheffing.any (·.geldt benoeming.nr)) &&
    Datum.leeftijdBereikt p.geboren benoeming 18 && !p.ontzet benoeming && art10_lid2_voldaan p benoeming && !art10_lid3_uitgezonderd p &&
    vog.any (WetJustitieleEnStrafvorderlijkeGegevens.vogOpgesteldBinnen 3 · benoeming.nr) && !wethouderInAndereGemeente

/-- Wie zonder ontheffing wethouder kan worden, kan ook raadslid worden. Omgekeerd niet: een raadslid heeft geen verklaring omtrent
het gedrag nodig. -/
theorem art36a_strengerDanRaadslid {G : Type} [DecidableEq G] (p : Kieswet.Persoon G) (g : G) (d : Datum)
    (v : Option WetJustitieleEnStrafvorderlijkeGegevens.Verklaring) (e : Bool) (h : art36a_vereisten p g d v none e = true) :
    art10_vereisten p g d = true ∧ v ≠ none := by
  simp only [art36a_vereisten, Bool.and_eq_true, Option.any_none, Bool.or_false] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, _⟩ := h
  refine ⟨by simp [art10_vereisten, h1, h2, h4] ; exact ⟨by simpa using h3, by simpa using h5⟩, ?_⟩
  intro hv; simp [hv] at h6

/-! ## Art. 37–42: van verkiezing tot nieuw college -/

/-- Art. 37: na de verkiezing benoemt de raad in nieuwe samenstelling de wethouders. -/
@[artikel "37"]
def art37_magBenoemen (naVerkiezing nieuweSamenstelling : Bool) : Bool := !naVerkiezing || nieuweSamenstelling

/-- Art. 40: de laatste dag om de benoeming aan te nemen: de tiende dag na de kennisgeving (met de Algemene termijnenwet). -/
@[artikel "40"]
def art40_uiterlijk (kennisgeving : Dag) : Option Dag := AlgemeneTermijnenwet.einddag kennisgeving (.dagen 10)

/-- Art. 40: is de benoeming aangenomen? Zwijgen geldt als weigeren. -/
@[artikel "40"]
def art40_aangenomen (kennisgeving : Dag) (antwoord : Option (Dag × Bool)) : Bool :=
  antwoord.any fun (d, ja) => ja && (art40_uiterlijk kennisgeving).any (d ≤ ·)

/-- Een kennisgeving op dinsdag 30 april 2024: de tiende dag, 10 mei, is een gelijkgestelde vrije dag; het wordt maandag 13 mei. -/
example : (art40_uiterlijk (Datum.nr ⟨2024, 4, 30⟩)).map Kalender.datumVan = some ⟨2024, 5, 13⟩ := by decide +kernel

/-- Art. 38 en 42 lid 1: de dag waarop zoveel benoemingen zijn aangenomen dat de helft bereikt is. `aangenomen` staat op volgorde van
dag. Op dat moment gaan de eerste benoemingen in en treden de oude wethouders af. -/
@[artikel "38", artikel "42" 1]
def art42_lid1_wisseldag (bepaaldAantal : Nat) (aangenomen : List Dag) : Option Dag := aangenomen[(bepaaldAantal + 1) / 2 - 1]?

/-- Art. 38: de benoeming gaat in op de wisseldag, of als hij later aanneemt op die latere dag. -/
@[artikel "38"]
def art38_ingang (wisseldag aangenomen : Dag) : Dag := max wisseldag aangenomen

/-- Zeven wethouders: bij de vierde aanvaarding wisselt het college. -/
example : art42_lid1_wisseldag 7 [10, 11, 11, 15, 20] = some 15 ∧ art38_ingang 15 10 = 15 ∧ art38_ingang 15 20 = 20 := by decide

/-- Er is nooit een gat tussen het oude en het nieuwe college: op de wisseldag heeft minstens de helft aangenomen. -/
theorem art42_lid1_geenGat (n : Nat) (l : List Dag) (d : Dag) (h : art42_lid1_wisseldag n l = some d) :
    helftBereikt n ((n + 1) / 2) = true ∧ (n + 1) / 2 - 1 < l.length := by
  refine ⟨by simp only [helftBereikt, decide_eq_true_eq]; omega, ?_⟩
  exact (List.getElem?_eq_some_iff.mp h).1

/-- Art. 39 en 41: een opengevallen plaats of een geweigerde benoeming leidt "zo spoedig mogelijk" tot een nieuwe benoeming, tenzij de
raad bij een tussentijdse vacature het aantal vermindert. -/
@[artikel "39", artikel "41"]
def nieuweBenoemingNodig (tussentijdseVacature geweigerd raadVermindertAantal : Bool) : Bool :=
  geweigerd || (tussentijdseVacature && !raadVermindertAantal)

/-- Art. 42 lid 2: vallen er tussentijds zoveel wethouders weg dat minder dan de helft in functie is, dan vervangt de burgemeester
het college. -/
@[artikel "42" 2]
def art42_lid2_burgemeesterVervangt (bepaaldAantal inFunctie : Nat) : Bool := !helftBereikt bepaaldAantal inFunctie

/-- Van zeven wethouders kunnen er drie opstappen zonder dat de burgemeester het college vervangt; bij de vierde gebeurt dat wel. -/
example : art42_lid2_burgemeesterVervangt 7 4 = false ∧ art42_lid2_burgemeesterVervangt 7 3 = true := by decide

/-! ## Art. 41b en 41c: nevenfuncties en gedrag -/

/-- Een nevenfunctie van een wethouder (art. 41b) of burgemeester (art. 67). -/
@[artikel "41b", artikel "67"]
structure Nevenfunctie where
  /-- Lid 1: ongewenst met het oog op een goede vervulling van het ambt; bij de burgemeester ook wegens zijn onpartijdigheid en
  onafhankelijkheid. -/
  ongewenst : Bool
  /-- Uit hoofde van het ambt. Alleen art. 67 zondert die uit van melding en openbaarheid. -/
  ambtshalve : Bool := false
  /-- Lid 2: het voornemen is aan de raad gemeld. -/
  gemeld : Bool
  /-- Lid 3: terstond openbaar, elektronisch en op het gemeentehuis. -/
  openbaar : Bool
  /-- Lid 4 (wethouder) en 3 (burgemeester): de inkomsten zijn uiterlijk 1 april na het kalenderjaar openbaar gemaakt. -/
  inkomstenOpenbaar : Bool
  deriving DecidableEq, Repr

/-- Art. 41b lid 1–4: de wethouder houdt zich aan de regels. De inkomsten hoeven niet openbaar als hij in deeltijd werkt. -/
@[artikel "41b" 1, artikel "41b" 2, artikel "41b" 3, artikel "41b" 4]
def Nevenfunctie.wethouderInOrde (n : Nevenfunctie) (deeltijd : Bool) : Bool :=
  !n.ongewenst && n.gemeld && n.openbaar && (deeltijd || n.inkomstenOpenbaar)

/-- Art. 41b lid 4 en 67 lid 3: de laatste dag om de inkomsten over een kalenderjaar openbaar te maken. -/
@[artikel "41b" 4, artikel "67" 3]
def inkomstenUiterlijk (kalenderjaar : Nat) : Datum := ⟨kalenderjaar + 1, 4, 1⟩

/-- Art. 41b lid 5 en 67 lid 4: inkomsten zijn het fiscale loon zonder de eindheffingsbestanddelen. -/
@[artikel "41b" 5, artikel "67" 4]
def inkomstenUitNevenfunctie (loon eindheffing : Nat) : Nat := loon - eindheffing

vereist WetOpDeLoonbelasting1964 art "9" voor inkomstenUitNevenfunctie omdat "wat loon is"
vereist WetOpDeLoonbelasting1964 art "31" voor inkomstenUitNevenfunctie omdat "de eindheffingsbestanddelen"

/-! ## Art. 43 en 46–50: ontslag -/

/-- Art. 43 lid 1 en 2: de dag waarop een schriftelijk ontslag ingaat: een maand later, of eerder als de opvolger aanneemt. Neemt hij
onmiddellijk ontslag, dan meteen. -/
@[artikel "43" 1, artikel "43" 2]
def art43_ingang (ontslagGenomen : Dag) (onmiddellijk : Bool) (opvolgerNeemtAan : Option Dag) : Dag :=
  if onmiddellijk then ontslagGenomen
  else min (Kalender.maandenLater ontslagGenomen 1) (opvolgerNeemtAan.getD (Kalender.maandenLater ontslagGenomen 1))

/-- Een opvolger kan het ontslag alleen vervroegen. -/
theorem art43_opvolgerVervroegt (d : Dag) (o : Option Dag) : art43_ingang d false o ≤ art43_ingang d false none := by
  simp only [art43_ingang, Bool.false_eq_true, ite_false]
  exact Nat.le_trans (Nat.min_le_left _ _) (by simp)

/-- Waarom de raad een wethouder ontslaat (art. 46, 47 en 49). -/
@[artikel "46", artikel "47", artikel "49"]
inductive Ontslaggrond where
  /-- Art. 46: zijn benoeming is ingegaan en hij heeft nog een onverenigbare functie, waaruit hij zich niet onverwijld laat
  ontheffen. -/
  | houdtOnverenigbareFunctie
  /-- Art. 47: hij voldoet niet meer aan art. 36a lid 1 en 2 en neemt niet onmiddellijk ontslag. -/
  | verliestVereiste
  /-- Art. 47: hij gaat een onverenigbare functie bekleden en neemt niet onmiddellijk ontslag. -/
  | aanvaardtOnverenigbareFunctie
  /-- Art. 49: de raad heeft het vertrouwen opgezegd en hij neemt niet onmiddellijk ontslag. -/
  | vertrouwenOpgezegd
  deriving DecidableEq, Repr

/-- Art. 46 lid 2, 47 lid 2 en 49: moet de raad ontslaan ("verleent hem ontslag"), of mag hij het ("kan … besluiten")? -/
@[artikel "46" 1, artikel "46" 2, artikel "47" 1, artikel "47" 2, artikel "49"]
def Ontslaggrond.raadMoet : Ontslaggrond → Bool
  | .vertrouwenOpgezegd => false
  | _ => true

/-- Art. 46 lid 3 en 47 lid 2: het ontslag gaat direct na de bekendmaking in. Art. 49 zegt daar niets over; ook dan werkt een besluit
in de regel vanaf de bekendmaking (art. 3:40 Awb). -/
@[artikel "46" 3, artikel "47" 2]
def Ontslaggrond.terstondNaBekendmaking : Ontslaggrond → Bool
  | .vertrouwenOpgezegd => false
  | _ => true

/-- Art. 46 lid 4, 47 lid 2 en 49: art. 4:8 Awb geldt niet: de raad hoeft de wethouder voor het ontslag niet te horen. -/
@[artikel "46" 4, artikel "47" 2, artikel "49"]
def Ontslaggrond.moetHoren (_ : Ontslaggrond) (_ : Awb.Art4_8_Belanghebbende) : Bool := false

/-- Zonder deze uitzondering had de raad een wethouder die bedenkingen heeft wel moeten horen. -/
example : let b : Awb.Art4_8_Belanghebbende := { bedenkingenVerwacht := true, steuntOpZijnGegevens := true, nietZelfVerstrekt := true }
    Awb.art4_8_horen b = true ∧ Ontslaggrond.vertrouwenOpgezegd.moetHoren b = false := by decide

/-- Wat een wethouder bij de rechter tegen zijn ontslag kan aanvoeren (art. 50). -/
@[artikel "50"]
inductive Ontslagbezwaar where
  /-- Of er reden was voor het ontslag. -/
  | gronden
  /-- De rest: bevoegdheid, de geheime stemming van art. 31, het quorum. -/
  | totstandkoming
  deriving DecidableEq, Repr

/-- Art. 50: "De rechter treedt niet in de beoordeling van de gronden." -/
@[artikel "50"]
def art50_rechterToetst (b : Ontslagbezwaar) : Bool := b == .totstandkoming

/-! ## Art. 44–44j: bezoldiging -/

/-- Wat een wethouder (art. 44) of burgemeester (art. 66) ontvangt. -/
@[artikel "44", artikel "66"]
inductive Inkomst where
  /-- Lid 1: de bezoldiging volgens AMvB. -/
  | bezoldiging
  /-- Lid 2 en 3: een andere vergoeding die bij of krachtens de wet is toegekend. -/
  | krachtensWet
  /-- Lid 3: iets anders ten laste van de gemeente. -/
  | overigTenLasteVanGemeente
  /-- Lid 4 en 5: een vergoeding uit een nevenfunctie die bij het ambt hoort en daarmee eindigt. -/
  | ambtshalveNevenfunctie
  /-- Lid 6: andere inkomsten. -/
  | andereNevenfunctie
  deriving DecidableEq, Repr

/-- Wat er met een inkomst gebeurt. -/
inductive Bestemming where
  | behouden | nietToegestaan
  /-- Lid 4: in de gemeentekas. -/
  | gemeentekas
  /-- Lid 6: verrekend met de bezoldiging. -/
  | verrekend
  deriving DecidableEq, Repr

/-- Art. 44 lid 3–7 en 66 lid 3–6: de bestemming van een inkomst. Een wethouder in deeltijd houdt zijn andere inkomsten (art. 44 lid 7).
De burgemeester kent geen deeltijd. -/
@[artikel "44" 1, artikel "44" 3, artikel "44" 4, artikel "44" 5, artikel "44" 6, artikel "44" 7, artikel "66" 1, artikel "66" 3,
  artikel "66" 4, artikel "66" 5, artikel "66" 6]
def Inkomst.bestemming (deeltijd : Bool) : Inkomst → Bestemming
  | .bezoldiging | .krachtensWet => .behouden
  | .overigTenLasteVanGemeente => .nietToegestaan
  | .ambtshalveNevenfunctie => .gemeentekas
  | .andereNevenfunctie => if deeltijd then .behouden else .verrekend

vereist WetSchadeloosstellingLedenTweedeKamer art "3" voor Inkomst.bestemming omdat "hoe andere inkomsten worden verrekend"

/-- Art. 44 lid 1, 2 en 8 en 66 lid 1, 2 en 7: de AMvB waarin de bezoldiging, de overige voorzieningen en het opgeven van
neveninkomsten staan. Alleen lid 2 is een mogelijkheid. -/
@[artikel "44" 2, artikel "44" 8, artikel "66" 2, artikel "66" 7]
def rechtspositieregels : List (String × Grondwet.Opdracht) :=
  [("bezoldiging", ⟨.bijOfKrachtens, true⟩), ("kosten en voorzieningen", ⟨.bijOfKrachtens, false⟩),
    ("opgave van neveninkomsten", ⟨.bijOfKrachtens, true⟩)]

/-- De bezoldiging en het deel waarop beslag kan worden gelegd, per periode in euro (art. 44a–44g). Art. 44j: een uitkering na het ambt
of aan nabestaanden is gelijkgesteld. -/
@[artikel "44a", artikel "44j"]
structure Bezoldiging where
  bedrag : Nat
  /-- De beslagvrije voet van art. 475c–475e Rv. -/
  beslagvrijeVoet : Nat
  /-- Vergoeding van kosten volgens art. 44 lid 2. -/
  kostenvergoeding : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 44a en 44i: waarop beslag mogelijk is, ook bij een vordering van de ontvanger (art. 19 Invorderingswet 1990). Een
kostenvergoeding is er vrij van. -/
@[artikel "44a" 1, artikel "44a" 2, artikel "44i"]
def Bezoldiging.voorBeslag (b : Bezoldiging) : Nat := b.bedrag - b.beslagvrijeVoet

vereist WetboekVanBurgerlijkeRechtsvordering art "475c" voor Bezoldiging.voorBeslag omdat "de beslagvrije voet"
vereist Invorderingswet1990 art "19" voor Bezoldiging.voorBeslag omdat "invordering bij een derde geldt als beslag"

/-- Art. 44b en 44c: wat de gemeente met de bezoldiging kan verrekenen: niet meer dan waarop beslag kan, maar voor genoten huisvesting of
voeding ook uit de beslagvrije voet. Eerder beslag houdt verrekening niet tegen (lid 2). -/
@[artikel "44b", artikel "44c" 1, artikel "44c" 2, artikel "44c" 3]
def Bezoldiging.verrekenbaar (b : Bezoldiging) (schuld huisvestingOfVoeding : Nat) : Nat :=
  min schuld b.voorBeslag + min huisvestingOfVoeding (min b.bedrag b.beslagvrijeVoet)

/-- Ook met huisvesting en voeding erbij verrekent de gemeente nooit meer dan de bezoldiging. -/
theorem Bezoldiging.verrekenbaar_nietMeer (b : Bezoldiging) (s h : Nat) : b.verrekenbaar s h ≤ b.bedrag := by
  simp only [verrekenbaar, voorBeslag]; omega

/-- Een korting op de bezoldiging voor een schuldeiser (art. 44d). -/
@[artikel "44d"]
structure Korting where
  /-- Lid 1: de wethouder erkent de vordering, of zij blijkt uit een onherroepelijke uitspraak of een authentieke akte. -/
  erkend : Bool
  onherroepelijkeUitspraak : Bool
  authentiekeAkte : Bool
  /-- Lid 3: beslag, faillissement, surseance of schuldsanering. -/
  beslagOfInsolventie : Bool
  deriving DecidableEq, Repr

/-- Art. 44d: de korting die mag worden toegepast. -/
@[artikel "44d" 1, artikel "44d" 2, artikel "44d" 3]
def Bezoldiging.korting (b : Bezoldiging) (k : Korting) (vordering : Nat) : Nat :=
  if (k.erkend || k.onherroepelijkeUitspraak || k.authentiekeAkte) && !k.beslagOfInsolventie then min vordering b.voorBeslag else 0

/-- Art. 44e: voor samenloop van beslagen (art. 475b lid 2 Rv) tellen verrekening en korting als beslag. -/
@[artikel "44e"]
inductive TeltAlsBeslag where
  | beslag | verrekening | korting
  deriving DecidableEq, Repr

vereist WetboekVanBurgerlijkeRechtsvordering art "475b" lid 2 voor TeltAlsBeslag omdat "samenloop van beslagen"

/-- Art. 44f: het deel van schuldeiser `i` bij meer schuldeisers zonder voorrang: naar evenredigheid van de schulden, naar beneden
afgerond. -/
@[artikel "44f"]
def art44f_deel (beschikbaar : Nat) (schulden : List Nat) (i : Nat) : Nat :=
  beschikbaar * schulden.getD i 0 / schulden.sum

example : art44f_deel 300 [1000, 500] 0 = 200 ∧ art44f_deel 300 [1000, 500] 1 = 100 := by decide

/-- Art. 44g lid 1: overdracht of verpanding van de bezoldiging geldt alleen voor het deel waarop beslag kan. -/
@[artikel "44g" 1]
def Bezoldiging.overdraagbaar (b : Bezoldiging) (overgedragen : Nat) : Nat := min overgedragen b.voorBeslag

/-- Art. 44g lid 2 en 44h: betaalt de gemeente aan een gemachtigde, is zij dan van haar schuld af? Nodig is een schriftelijke volmacht.
Die is altijd herroepelijk; na het einde telt de betaling alleen nog als de gemeente haar niet meer op tijd kon tegenhouden toen zij
van het einde hoorde. -/
@[artikel "44g" 2, artikel "44h"]
def betalingAanGemachtigdeBevrijdt (schriftelijk geeindigd nogTijdigInTeTrekken : Bool) : Bool :=
  schriftelijk && (!geeindigd || !nogTijdigInTeTrekken)

/-! ## Art. 45–45b: verlof en vervanging -/

/-- Een verzoek om verlof (art. 45 lid 1–3). -/
@[artikel "45" 1, artikel "45" 2, artikel "45" 3]
inductive Verlofverzoek where
  /-- Lid 1: zwangerschap en bevalling, met de gevraagde ingangsdag en de vermoedelijke dag van de bevalling. -/
  | zwangerschap (ingang bevalling : Dag)
  /-- Lid 2 en 3: ziekte. `doorBurgemeester`: de burgemeester vraagt het namens de zieke wethouder. -/
  | ziekte (nietBinnenAchtWekenHervatten doorBurgemeester zelfNietInStaat vervangingDringendNodig : Bool)
  deriving DecidableEq, Repr

/-- Art. 45 lid 1–3 en 5: het college moet het verlof verlenen. Er is steeds een verklaring van een arts of verloskundige bij. -/
@[artikel "45" 1, artikel "45" 2, artikel "45" 3, artikel "45" 5]
def Verlofverzoek.toewijzen (v : Verlofverzoek) (verklaringBijgevoegd : Bool) (alVerleendDezeZittingsperiode : Nat) : Bool :=
  verklaringBijgevoegd && decide (alVerleendDezeZittingsperiode < 3) && match v with
    | .zwangerschap ingang bevalling => decide (bevalling ≤ ingang + weken 6) && decide (ingang + weken 4 ≤ bevalling)
    | .ziekte lang burgemeester nietInStaat dringend => lang && (!burgemeester || (nietInStaat && dringend))

/-- Art. 45 lid 4 en 45b lid 2: het verlof eindigt, en de vervanger is ontslagen, op de dag waarop zestien weken zijn verstreken sinds
de dag van ingang. -/
@[artikel "45" 4, artikel "45b" 2]
def art45_lid4_einde (ingang : Dag) : Dag := ingang + weken 16

/-- Art. 45a: het college beslist uiterlijk op de veertiende dag na indiening. -/
@[artikel "45a" 1]
def art45a_uiterlijk (indiening : Dag) : Option Dag := AlgemeneTermijnenwet.einddag indiening (.dagen 14)

/-- Art. 45a lid 2: het college volgt de verklaring van de arts of verloskundige en noemt de dag van ingang. -/
@[artikel "45a" 2]
def art45a_lid2_beslissingInOrde (volgtVerklaring noemtIngangsdag : Bool) : Bool := volgtVerklaring && noemtIngangsdag

/-- Voor zwangerschapsverlof gelden dezelfde grenzen en dezelfde duur als voor raadsleden (art. X 10 Kieswet). -/
theorem art45_alsRaadslid (ingang bevalling n : Nat) :
    (Verlofverzoek.zwangerschap ingang bevalling).toewijzen true n =
        (Kieswet.art_X10_lid4_magNog n && Kieswet.art_X10_lid1_ingang ingang bevalling) ∧
      art45_lid4_einde ingang = Kieswet.art_X10_lid3_terug ingang := by
  simp [Verlofverzoek.toewijzen, Kieswet.art_X10_lid4_magNog, Kieswet.art_X10_lid1_ingang, art45_lid4_einde,
    Kieswet.art_X10_lid3_terug]

/-- Art. 45b lid 1: de vervanger telt niet mee voor het hoogste aantal wethouders. Art. 45b lid 3: valt hij uit voor het einde van het
verlof, dan kan de raad voor de rest een ander benoemen. -/
@[artikel "45b" 1, artikel "45b" 3]
def art45b_aantalToegestaan (raadsleden wethouders vervangers metVerlof : Nat) (deeltijd : Bool) : Bool :=
  art36_aantalToegestaan raadsleden wethouders deeltijd && decide (vervangers ≤ metVerlof)

end Wetgeving.Gemeentewet
