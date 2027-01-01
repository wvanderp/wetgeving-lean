import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verjaring
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Verbintenissen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ArbeidAlgemeen
import Wetgeving.Rijk.WetOpDeOndernemingsraden.H05a.KleineOndernemingen

/-!
# Burgerlijk Wetboek Boek 7, titel 10, afdeling 8: overgang van een onderneming (art. 7:662–7:666a)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

De vervreemder is de werkgever tot de overgang, de verkrijger die daarna. Andere artikelen rekenen hiermee verder via `Bedrijfsovergang.beschermt` (geldt de bescherming van art. 7:663–7:665?), `art7_665_initiatief` (voor art. 7:673) en `art7_670_lid8_opzegverbod` (voor art. 7:670).

**Lezingen.**
1. *Het tijdstip (7:663).* De overgang vindt plaats op dag `op`. Vanaf die dag is de verkrijger werkgever. Een verplichting die op die dag ontstaat, is niet "ontstaan vóór dat tijdstip". Andere lezing: op het uur van de overgang.
2. *Gedurende een jaar na de overgang (7:663).* Tot en met dezelfde datum een jaar later; na een overgang op 28 februari 2027 tot en met 29 februari 2028, want het jaar begint op 1 maart (`termijnEinde`). Andere lezing: tot en met 28 februari 2028. Daarna is de vervreemder niet meer verbonden, ook niet na een aanmaning: het is geen verjaring. Beslissend is de dag waarop de werknemer hem in rechte aanspreekt. Andere lezingen: een aanmaning binnen het jaar is genoeg; of de
   vervreemder komt na het jaar ook vrij als er al een procedure loopt. De Algemene termijnenwet verlengt de termijn niet: die geldt niet voor een termijn van een jaar.
3. *Ontstaan (7:663).* Loon ontstaat naarmate er wordt gewerkt, ook als het later wordt betaald. Voor een maand waarin de overgang valt, zijn er dus twee posten. Voor de dag waarop iets ontstaat, is niemand ervoor verbonden. Andere lezing: de dag waarop het opeisbaar wordt.
4. *Onderdelen a, b en c (7:664 lid 1).* Eén ervan is genoeg. De wet zet er geen "of" tussen.
5. *Pensioen dat niet overgaat (7:664).* De vervreemder blijft dan verbonden voor wat voor de overgang is ontstaan, zonder het jaar van art. 7:663: dat hoort bij verplichtingen waarvoor ook de verkrijger verbonden is. Uit de oude pensioenovereenkomst ontstaat daarna niets nieuws. Andere lezing: de tweede zin van art. 7:663 geldt ook hier, omdat art. 7:664 alleen de eerste buiten toepassing laat.
6. *Op verzoek van de werknemer beëindigd (7:665 onder a).* Ook een einde met wederzijds goedvinden waarom de werknemer vroeg. Een vergoeding geeft dat niet: art. 7:673 lid 1 noemt zo'n einde niet.
7. *De artikelen 662 tot en met 665 (7:666).* Art. 7:665a valt daarbuiten: ook een failliete werkgever moet zijn werknemers inlichten. Wat een overgang is, volgt daarvoor nog steeds uit art. 7:662. Andere lezing: zonder art. 7:662 is er voor art. 7:665a geen overgang meer.
8. *Het zeeschip (7:666a).* Voldoet een schip niet aan lid 1, dan mist alleen wie op dat schip werkt de bescherming, en niet de rest van het personeel. Andere lezing: dan geldt de afdeling voor de hele overgang niet.
9. *Opzeggen bij alleen zeeschepen (7:670 lid 8).* Is de afdeling niet van toepassing, dan is er geen "in artikel 662 … bedoelde overgang" en geldt ook het opzegverbod niet. Andere lezing: het verbod blijft, want alleen art. 7:666 noemt het.
10. *Failliet verklaard (7:666 onder a).* Uiterlijk op de dag van de overgang. Surseance van betaling noemt de wet niet. Ook voor het opzegverbod van art. 7:670 lid 8 telt de dag van de overgang en niet die van de opzegging: art. 7:666 zet dat lid opzij voor "de overgang van een onderneming indien" de werkgever failliet is.
    Wie voor het faillissement wegens de komende overgang is ontslagen, kan zich dus niet op lid 8 beroepen als de overgang pas daarna volgt. Andere lezing: de toestand op de dag van de opzegging beslist, zodat een opzegging van voor het faillissement verboden blijft.
11. *Ingesteld krachtens artikel 35c of 35d (7:665a).* De instelling beslist. Was de personeelsvertegenwoordiging geldig ingesteld en is zij er nog, dan telt zij ook als de onderneming daarna vijftig of meer mensen kreeg of een lid vertrok. Zij is er nog zolang zij ten minste één lid heeft; zijn alle leden weg, dan is er niemand meer die voor het personeel optreedt en moet de werkgever het zelf inlichten. Andere lezingen: ook zonder leden blijft zij ingesteld; of zij telt alleen zolang de onderneming binnen de grenzen van die artikelen blijft.

**Invoer.** Of de eenheid haar identiteit behoudt, of een wijziging aanmerkelijk is, of een bericht tijdig was, en of een opzegging wegens de overgang is gedaan. Wat er geldt als een werknemer niet mee wil, zegt de tekst niet.
De transitievergoeding (art. 7:673) staat in `Transitievergoeding.lean` en rekent met `art7_665_initiatief`; `art7_673_lid1_en_7_665` toont daar het verband. De andere opzegverboden staan in `Opzegverboden.lean`, dat `art7_670_lid8_opzegverbod` gebruikt.
-/

namespace Wetgeving.BurgerlijkWetboek

open WetOpDeOndernemingsraden (Bedrijf)

/-! ## Wat een overgang is (art. 7:662) -/

/-- Waardoor de eenheid overgaat (art. 7:662 lid 1 onder a). -/
@[artikel "7:662" 1]
inductive Overgangsoorzaak where
  | overeenkomst | fusie | splitsing
  /-- Iets anders, zoals een erfenis. -/
  | andere
  deriving DecidableEq, Repr

/-- Wat de eenheid doet (art. 7:662 lid 1 onder b). -/
@[artikel "7:662" 1]
inductive Eenheidsactiviteit where
  /-- "een al dan niet hoofdzakelijk economische activiteit" -/
  | economisch (hoofdzakelijk : Bool)
  /-- "waaronder begrepen de uitoefening van openbaar gezag" -/
  | openbaarGezag
  | nietEconomisch
  deriving DecidableEq, Repr

/-- Een geheel dat overgaat (art. 7:662 lid 1 onder b). -/
@[artikel "7:662" 1]
structure EconomischeEenheid where
  /-- "een geheel van georganiseerde middelen" -/
  georganiseerdeMiddelen : Bool := true
  /-- Waartoe het is bestemd. -/
  activiteit : Eenheidsactiviteit := .economisch true
  deriving DecidableEq, Repr

/-- Art. 7:662 lid 1 onder b: is dit een economische eenheid? -/
@[artikel "7:662" 1]
def EconomischeEenheid.voldoet (e : EconomischeEenheid) : Bool := e.georganiseerdeMiddelen && e.activiteit != .nietEconomisch

/-- Welk deel van het bedrijf overgaat (art. 7:662 lid 2). -/
@[artikel "7:662" 2]
inductive Overgangsomvang where
  | onderneming
  | vestiging
  | onderdeelVanOnderneming
  | onderdeelVanVestiging
  /-- Geen deel van een onderneming, zoals een enkele machine. -/
  | losseZaken
  deriving DecidableEq, Repr

/-- Art. 7:662 lid 2: wordt dit deel "beschouwd als een onderneming"? -/
@[artikel "7:662" 2]
def Overgangsomvang.alsOnderneming (o : Overgangsomvang) : Bool := o != .losseZaken

/-- Gaan er zeeschepen mee over (art. 7:666a)? -/
@[artikel "7:666a" 1, artikel "7:666a" 2]
inductive Zeeschipomvang where
  | geen
  /-- Lid 1: een zeeschip "als onderdeel van de overgang van een onderneming". -/
  | onderdeel
  /-- Lid 2: "uitsluitend een of meer zeeschepen". -/
  | uitsluitend
  deriving DecidableEq, Repr

/-- Of de werkgever zijn schulden nog betaalt (art. 7:666 onder a). -/
@[artikel "7:666"]
inductive Werkgeversinsolventie where
  | geen
  | surseance
  /-- `sinds`: de dag waarop hij failliet is verklaard; `totBoedel`: de onderneming behoort tot de boedel. -/
  | faillissement (sinds : Dag) (totBoedel : Bool)
  deriving DecidableEq, Repr

/-- De entiteiten van art. 7:666 onder b. -/
@[artikel "7:666"]
inductive Afwikkelingsentiteit where
  /-- Art. 3A:2 Wft, zoals een bank. -/
  | entiteit3A2
  /-- Art. 3A:78 Wft, zoals een verzekeraar. -/
  | entiteit3A78
  deriving DecidableEq, Repr

/-- Wat de Nederlandsche Bank toepast op een entiteit in afwikkeling (art. 7:666 onder b). -/
@[artikel "7:666"]
inductive Afwikkelingsinstrument where
  | overgangOnderneming | overbruggingsinstelling | afsplitsingActiva
  /-- Een instrument dat art. 7:666 niet noemt, zoals bail-in. -/
  | ander
  deriving DecidableEq, Repr

/-- Art. 7:666 onder b: het nummer van het artikel in hoofdstuk 3A Wft dat voor deze entiteit bij het instrument hoort: "3A:28, 3A:37, 3A:41, 3A:104, 3A:112, onderscheidenlijk 3A:117". `none`: het instrument staat er niet bij. -/
@[artikel "7:666"]
def Afwikkelingsinstrument.artikel3A : Afwikkelingsinstrument → Afwikkelingsentiteit → Option Nat
  | .overgangOnderneming, .entiteit3A2 => some 28
  | .overbruggingsinstelling, .entiteit3A2 => some 37
  | .afsplitsingActiva, .entiteit3A2 => some 41
  | .overgangOnderneming, .entiteit3A78 => some 104
  | .overbruggingsinstelling, .entiteit3A78 => some 112
  | .afsplitsingActiva, .entiteit3A78 => some 117
  | .ander, _ => none

vereist WetOpHetFinancieelToezicht art "3a:2" voor Afwikkelingsentiteit omdat "art. 7:666 onder b: welke entiteiten"
vereist WetOpHetFinancieelToezicht art "3a:78" voor Afwikkelingsentiteit omdat "art. 7:666 onder b: welke entiteiten"
vereist WetOpHetFinancieelToezicht art "3a:28" voor Afwikkelingsinstrument.artikel3A omdat "art. 7:666 onder b: overgang van de onderneming"
vereist WetOpHetFinancieelToezicht art "3a:37" voor Afwikkelingsinstrument.artikel3A omdat "art. 7:666 onder b: de overbruggingsinstelling"
vereist WetOpHetFinancieelToezicht art "3a:41" voor Afwikkelingsinstrument.artikel3A omdat "art. 7:666 onder b: afsplitsing van activa"
vereist WetOpHetFinancieelToezicht art "3a:104" voor Afwikkelingsinstrument.artikel3A omdat "art. 7:666 onder b: overgang van de onderneming"
vereist WetOpHetFinancieelToezicht art "3a:112" voor Afwikkelingsinstrument.artikel3A omdat "art. 7:666 onder b: de overbruggingsinstelling"
vereist WetOpHetFinancieelToezicht art "3a:117" voor Afwikkelingsinstrument.artikel3A omdat "art. 7:666 onder b: afsplitsing van activa"

/-- De feiten van een overgang (art. 7:662, 7:666 en 7:666a). -/
@[artikel "7:662" 1, artikel "7:662" 2, artikel "7:666", artikel "7:666a" 1]
structure Bedrijfsovergang where
  /-- De dag van de overgang. -/
  op : Dag
  oorzaak : Overgangsoorzaak := .overeenkomst
  eenheid : EconomischeEenheid := {}
  omvang : Overgangsomvang := .onderneming
  /-- De eenheid "behoudt" haar identiteit. -/
  behoudtIdentiteit : Bool := true
  zeeschepen : Zeeschipomvang := .geen
  /-- Art. 7:666a lid 1: de verkrijger valt onder de territoriale werkingssfeer van het Verdrag betreffende de Europese Unie. -/
  verkrijgerInUnie : Bool := true
  /-- Art. 7:666a lid 1: de overgegane onderneming blijft onder die werkingssfeer. -/
  ondernemingBlijftInUnie : Bool := true
  insolventie : Werkgeversinsolventie := .geen
  /-- Art. 7:666 onder b: de werkgever is zo'n entiteit, en dit instrument wordt op hem toegepast. -/
  afwikkeling : Option (Afwikkelingsentiteit × Afwikkelingsinstrument) := none
  deriving DecidableEq, Repr

/-- Art. 7:662: is dit een overgang van een onderneming? -/
@[artikel "7:662" 1, artikel "7:662" 2]
def Bedrijfsovergang.isOvergang (o : Bedrijfsovergang) : Bool := o.oorzaak != .andere && o.eenheid.voldoet && o.omvang.alsOnderneming && o.behoudtIdentiteit

/-- **Ook een gemeentelijke dienst of één filiaal kan als onderneming overgaan**, als hij maar als geheel doorgaat. Verkoop van een losse machine, een erfenis of een bedrijf dat bij de koper niet herkenbaar blijft, is geen overgang. -/
theorem art7_662_overgang (d : Dag) (h : Bool) (oz : Overgangsoorzaak) : let o : Bedrijfsovergang := { op := d }
    { o with oorzaak := oz }.isOvergang = (oz != .andere) ∧ { o with eenheid := { activiteit := .economisch h } }.isOvergang = true ∧ { o with eenheid := { activiteit := .openbaarGezag } }.isOvergang = true ∧
    { o with eenheid := { activiteit := .nietEconomisch } }.isOvergang = false ∧ { o with eenheid := { georganiseerdeMiddelen := false } }.isOvergang = false ∧ { o with behoudtIdentiteit := false }.isOvergang = false ∧
    { o with omvang := .vestiging }.isOvergang = true ∧ { o with omvang := .onderdeelVanOnderneming }.isOvergang = true ∧ { o with omvang := .onderdeelVanVestiging }.isOvergang = true ∧ { o with omvang := .losseZaken }.isOvergang = false := by
  cases h <;> cases oz <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Wanneer de bescherming niet geldt (art. 7:666 en 7:666a) -/

/-- Art. 7:666a: is afdeling 8 van toepassing, voor een werknemer die wel of niet op een zeeschip werkt (`opZeeschip`)? -/
@[artikel "7:666a" 1, artikel "7:666a" 2]
def Bedrijfsovergang.afdelingGeldt (o : Bedrijfsovergang) (opZeeschip : Bool) : Bool := o.isOvergang && match o.zeeschepen with
  | .geen => true
  | .onderdeel => !opZeeschip || o.verkrijgerInUnie || o.ondernemingBlijftInUnie
  | .uitsluitend => false

/-- Art. 7:666: valt deze overgang buiten art. 7:662 tot en met 7:665 en 7:670 lid 8? -/
@[artikel "7:666"]
def art7_666_uitgezonderd (o : Bedrijfsovergang) : Bool :=
  (match o.insolventie with | .faillissement sinds totBoedel => decide (sinds ≤ o.op) && totBoedel | _ => false) || o.afwikkeling.any fun (e, i) => (i.artikel3A e).isSome

vereist Faillissementswet art "1" voor art7_666_uitgezonderd omdat "art. 7:666 onder a: in staat van faillissement verklaard"
vereist Faillissementswet art "20" voor art7_666_uitgezonderd omdat "art. 7:666 onder a: wat tot de boedel behoort"

/-- Geldt de bescherming van art. 7:663, 7:664 en 7:665 en van art. 7:670 lid 8 bij deze overgang? -/
@[artikel "7:666", artikel "7:666a" 1, artikel "7:666a" 2]
def Bedrijfsovergang.beschermt (o : Bedrijfsovergang) (opZeeschip : Bool := false) : Bool := o.afdelingGeldt opZeeschip && !art7_666_uitgezonderd o

/-- **Wie een failliet bedrijf koopt, hoeft het personeel niet over te nemen; wie koopt van een bedrijf in surseance, wel.** Valt het bedrijf buiten de boedel of gaat de werkgever pas na de overgang failliet, dan blijft de bescherming. -/
theorem art7_666_faillissement (d : Dag) : let o (i : Werkgeversinsolventie) : Bedrijfsovergang := { op := d, insolventie := i }
    (o .geen).beschermt = true ∧ (o .surseance).beschermt = true ∧ (o (.faillissement d true)).beschermt = false ∧ (o (.faillissement d false)).beschermt = true ∧ (o (.faillissement (d + 1) true)).beschermt = true := by
  simp [Bedrijfsovergang.beschermt, Bedrijfsovergang.afdelingGeldt, Bedrijfsovergang.isOvergang, EconomischeEenheid.voldoet, Overgangsomvang.alsOnderneming, art7_666_uitgezonderd]

/-- **Grijpt de Nederlandsche Bank in bij een bank of verzekeraar en plaatst zij het bedrijf over, dan gaat het personeel niet vanzelf mee.** Dat geldt bij drie instrumenten, elk met een eigen artikel voor banken en voor verzekeraars. Bij bail-in, waar de onderneming blijft waar zij is, blijft de bescherming. -/
theorem art7_666_afwikkeling (d : Dag) (e : Afwikkelingsentiteit) (i : Afwikkelingsinstrument) : ({ op := d, afwikkeling := some (e, i) } : Bedrijfsovergang).beschermt = (i == .ander) ∧
    ([Afwikkelingsentiteit.entiteit3A2, .entiteit3A78].flatMap fun e => [Afwikkelingsinstrument.overgangOnderneming, .overbruggingsinstelling, .afsplitsingActiva].filterMap (·.artikel3A e)) = [28, 37, 41, 104, 112, 117] := by
  cases e <;> cases i <;> exact ⟨rfl, rfl⟩

/-- **Verkoopt een rederij alleen haar schepen, dan is de bemanning niet beschermd; verkoopt zij het hele bedrijf, dan wel**, zolang de koper of het bedrijf in de Unie zit. Verdwijnt alles naar buiten de Unie, dan verliest alleen de bemanning haar bescherming en niet het kantoor. -/
theorem art7_666a_zeeschip (d : Dag) : let o (z : Zeeschipomvang) (koper bedrijf : Bool) : Bedrijfsovergang := { op := d, zeeschepen := z, verkrijgerInUnie := koper, ondernemingBlijftInUnie := bedrijf }
    (o .uitsluitend true true).beschermt true = false ∧ (o .uitsluitend true true).beschermt false = false ∧ (o .onderdeel true false).beschermt true = true ∧ (o .onderdeel false true).beschermt true = true ∧
    (o .onderdeel false false).beschermt true = false ∧ (o .onderdeel false false).beschermt false = true ∧ (o .geen false false).beschermt false = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Pensioen en sparen (art. 7:664) -/

/-- De pensioenovereenkomst van een werknemer bij de overgang (art. 7:664 lid 1 en 2). -/
@[artikel "7:664" 1, artikel "7:664" 2]
structure PensioenBijOvergang where
  /-- Lid 1 onder a: de verkrijger doet de werknemer een aanbod dat hetzelfde is als dat aan zijn eigen werknemers. -/
  zelfdeAanbod : Bool := false
  /-- Lid 1 onder a: de dag waarop hij dat aanbod aan zijn eigen werknemers deed. -/
  eigenAanbodOp : Option Dag := none
  /-- Lid 2: het bedrijfstakpensioenfonds waarin de werknemer voor de overgang verplicht deelnam. -/
  fondsVoor : Option String := none
  /-- Lid 1 onder b en lid 2: het fonds waarin deelneming na de overgang, bij de verkrijger, verplicht is. -/
  fondsNa : Option String := none
  /-- Lid 1 onder b: de werknemer "gaat deelnemen in dat fonds". -/
  gaatDeelnemen : Bool := false
  /-- Lid 1 onder c: waarin van de pensioenovereenkomst is afgeweken. -/
  afgewekenIn : Option Afspraakbron := none
  deriving DecidableEq, Repr

/-- Art. 7:664 lid 1 onder a, b en c: is er een grond waarom het pensioen niet overgaat? `op`: de dag van de overgang. -/
@[artikel "7:664" 1]
def art7_664_lid1_grond (op : Dag) (p : PensioenBijOvergang) : Bool :=
  (p.zelfdeAanbod && p.eigenAanbodOp.any (· < op)) || (p.fondsNa.isSome && p.gaatDeelnemen) || p.afgewekenIn.any collectieveBronnen.contains

/-- Art. 7:664 lid 2: blijft voor de werknemer "deze zelfde verplichting" gelden om in een bedrijfstakpensioenfonds deel te nemen? Dan geldt lid 1 niet. -/
@[artikel "7:664" 2]
def art7_664_lid2_zelfdeFonds (p : PensioenBijOvergang) : Bool := p.fondsVoor.isSome && p.fondsVoor == p.fondsNa

/-- De spaarregeling van een werknemer bij de overgang (art. 7:664 lid 3). -/
@[artikel "7:664" 3]
structure SpaarregelingBijOvergang where
  /-- De verkrijger neemt hem op in zijn eigen spaarregeling. -/
  opgenomen : Bool := false
  /-- Sinds wanneer die voor de werknemers van de verkrijger geldt. -/
  geldtSinds : Option Dag := none
  deriving DecidableEq, Repr

/-- Waaruit een recht of verplichting van de werkgever voortvloeit (art. 7:663 en 7:664). -/
@[artikel "7:663", artikel "7:664" 1, artikel "7:664" 3]
inductive Postsoort where
  /-- De arbeidsovereenkomst zelf, zoals loon, vakantie en het tekort aan uren. -/
  | arbeidsovereenkomst
  /-- Een pensioenovereenkomst (art. 1 Pensioenwet). -/
  | pensioen (p : PensioenBijOvergang)
  /-- Een spaarregeling (art. 3 lid 1 van de oude Pensioen- en spaarfondsenwet). -/
  | sparen (s : SpaarregelingBijOvergang)
  deriving DecidableEq, Repr

/-- Art. 7:664: is art. 7:663, eerste zin, niet van toepassing op deze post? -/
@[artikel "7:664" 1, artikel "7:664" 2, artikel "7:664" 3]
def Postsoort.uitgezonderd (op : Dag) : Postsoort → Bool
  | .arbeidsovereenkomst => false
  | .pensioen p => art7_664_lid1_grond op p && !art7_664_lid2_zelfdeFonds p
  | .sparen s => s.opgenomen && s.geldtSinds.any (· < op)

vereist Pensioenwet art "1" voor PensioenBijOvergang omdat "art. 7:664 lid 1: wat een pensioenovereenkomst is"

/-- **Eén grond is genoeg om het oude pensioen achter te laten.** Het aanbod moet hetzelfde zijn als dat van vóór de overgang aan het eigen personeel; een aanbod dat pas op de dag van de overgang werd bedacht, telt niet. Met de werknemer zelf afwijken kan niet, in een cao wel. -/
theorem art7_664_lid1_gronden (d : Dag) (h : 0 < d) : let u (p : PensioenBijOvergang) := (Postsoort.pensioen p).uitgezonderd d
    u {} = false ∧ u { zelfdeAanbod := true, eigenAanbodOp := some (d - 1) } = true ∧ u { zelfdeAanbod := true, eigenAanbodOp := some d } = false ∧ u { zelfdeAanbod := true } = false ∧ u { eigenAanbodOp := some (d - 1) } = false ∧
    u { fondsNa := some "B", gaatDeelnemen := true } = true ∧ u { fondsNa := some "B" } = false ∧ u { gaatDeelnemen := true } = false ∧
    u { afgewekenIn := some .cao } = true ∧ u { afgewekenIn := some .bestuursorgaan } = true ∧ u { afgewekenIn := some .schriftelijk } = false := by
  have h1 : d - 1 < d := Nat.sub_lt h Nat.one_pos
  refine ⟨rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;> simp [Postsoort.uitgezonderd, art7_664_lid1_grond, art7_664_lid2_zelfdeFonds, h1]

/-- **Blijft de werknemer verplicht in hetzelfde fonds, dan gaat het pensioen gewoon mee over**, ook als de verkrijger een eigen regeling aanbiedt. Bij een ander fonds, of als de verplichting pas bij de verkrijger begint, geldt lid 1 wel. -/
theorem art7_664_lid2_fonds (d : Dag) (a : Option Afspraakbron) (z : Bool) (e : Option Dag) : let u (voor na : Option String) := (Postsoort.pensioen { fondsVoor := voor, fondsNa := na, gaatDeelnemen := true, zelfdeAanbod := z, eigenAanbodOp := e, afgewekenIn := a }).uitgezonderd d
    u (some "A") (some "A") = false ∧ u (some "A") (some "B") = true ∧ u none (some "B") = true ∧ (u none none = (z && e.any (· < d) || a.any collectieveBronnen.contains)) ∧ u (some "A") none = u none none := by
  simp [Postsoort.uitgezonderd, art7_664_lid1_grond, art7_664_lid2_zelfdeFonds]

/-- **Een spaarregeling blijft achter als de verkrijger de werknemer in zijn eigen, al bestaande spaarregeling opneemt.** Een regeling die op de dag van de overgang begint, is te laat. -/
theorem art7_664_lid3_sparen (d : Dag) : let u (s : SpaarregelingBijOvergang) := (Postsoort.sparen s).uitgezonderd (d + 1)
    u { opgenomen := true, geldtSinds := some d } = true ∧ u { opgenomen := true, geldtSinds := some (d + 1) } = false ∧ u { opgenomen := true } = false ∧ u { geldtSinds := some d } = false := by simp [Postsoort.uitgezonderd]

/-! ## Wie na de overgang werkgever is (art. 7:663) -/

/-- De twee werkgevers bij een overgang. -/
@[artikel "7:663"]
inductive Overgangspartij where
  /-- "die werkgever": de werkgever tot de overgang. -/
  | vervreemder
  | verkrijger
  deriving DecidableEq, Repr

/-- Een recht of verplichting van de vervreemder uit een arbeidsovereenkomst (art. 7:663). -/
@[artikel "7:663"]
structure Werkgeverspost where
  ontstaan : Dag
  /-- Een recht van de werkgever, zoals een concurrentiebeding; anders een verplichting. -/
  isRecht : Bool := false
  soort : Postsoort := .arbeidsovereenkomst
  /-- De tijd waarin er een arbeidsovereenkomst met de vervreemder is. -/
  dienst : Diensttijdvak
  /-- "een daar werkzame werknemer": hij werkt in de onderneming die overgaat, en niet in een deel dat blijft. -/
  daarWerkzaam : Bool := true
  opZeeschip : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:663, eerste zin: komt de verkrijger "van rechtswege" in de plaats van de vervreemder bij deze werknemer? De arbeidsovereenkomst moet "op dat tijdstip" bestaan. -/
@[artikel "7:663"]
def Werkgeverspost.werknemerGaatOver (p : Werkgeverspost) (o : Bedrijfsovergang) : Bool :=
  o.beschermt p.opZeeschip && p.daarWerkzaam && decide (p.dienst.van ≤ o.op) && p.dienst.totEnMet.all (o.op ≤ ·)

/-- Art. 7:663, eerste zin, met 7:664: gaat deze post over op de verkrijger? -/
@[artikel "7:663", artikel "7:664" 1, artikel "7:664" 3]
def Werkgeverspost.gaatOver (p : Werkgeverspost) (o : Bedrijfsovergang) : Bool := p.werknemerGaatOver o && !p.soort.uitgezonderd o.op

/-- Art. 7:663, tweede zin: de laatste dag waarop de vervreemder "naast de verkrijger" verbonden is: "nog gedurende een jaar na de overgang". -/
@[artikel "7:663"]
def Bedrijfsovergang.vervreemderTot (o : Bedrijfsovergang) : Dag := termijnEinde o.op 1

/-- Art. 7:663, tweede zin: is de vervreemder op dag `d` nog verbonden voor een verplichting die is overgegaan? Alleen als zij "vóór dat tijdstip" is ontstaan. -/
@[artikel "7:663"]
def Werkgeverspost.vervreemderNaast (p : Werkgeverspost) (o : Bedrijfsovergang) (d : Dag) : Bool := !p.isRecht && decide (p.ontstaan < o.op) && decide (d ≤ o.vervreemderTot)

/-- Art. 7:663 en 7:664: wie op dag `d` het recht heeft, of tot de verplichting is gehouden. Voor de post is ontstaan, is dat niemand. -/
@[artikel "7:663", artikel "7:664" 1, artikel "7:664" 3]
def Werkgeverspost.partijen (p : Werkgeverspost) (o : Bedrijfsovergang) (d : Dag) : List Overgangspartij :=
  if d < p.ontstaan then []
  else if d < o.op || !p.werknemerGaatOver o then [.vervreemder]
  else if p.gaatOver o then .verkrijger :: (if p.vervreemderNaast o d then [.vervreemder] else [])
  else if p.ontstaan < o.op then [.vervreemder] else []

/-- Art. 7:663, tweede zin, met 6:6 lid 2 en 6:7 lid 1: welk deel van een geldschuld de werknemer op dag `d` van deze partij kan vorderen, als teller en noemer. Van een recht van de werkgever valt voor de werknemer niets te vorderen: de wet spreekt van "de nakoming van de verplichtingen". Twee verbonden werkgevers zijn hoofdelijk verbonden. -/
@[artikel "7:663", artikel "6:6" 2, artikel "6:7" 1]
def Werkgeverspost.teVorderen (p : Werkgeverspost) (o : Bedrijfsovergang) (d : Dag) (schuld : Nat) (van : Overgangspartij) : Option (Nat × Nat) :=
  let verbonden := p.partijen o d
  if !p.isRecht && verbonden.contains van then some ((art6_6_verdeling false (some .hoofdelijk) none false).teVorderen schuld verbonden.length) else none

/-- Een werknemer die al jaren in dienst is, met een verplichting die op dag `ontstaan` ontstond. -/
def voorbeeldPost (ontstaan : Datum) : Werkgeverspost := { ontstaan := ontstaan.nr, dienst := { van := Datum.nr ⟨2020, 1, 1⟩ } }

/-- **Achterstallig loon kan de werknemer een jaar lang bij beide werkgevers halen, en bij elk helemaal.** Overgang op 1 juni 2026: tot en met 1 juni 2027 bij allebei, daarna alleen bij de verkrijger. Loon dat op of na de dag van de overgang ontstaat, betaalt alleen de verkrijger. Was de vervreemder niet hoofdelijk verbonden, dan kon
hij met de helft volstaan (art. 6:6 lid 1). -/
theorem art7_663_jaar (s : Nat) : let o : Bedrijfsovergang := { op := Datum.nr ⟨2026, 6, 1⟩ }; let oud := voorbeeldPost ⟨2026, 5, 31⟩; let nieuw := voorbeeldPost ⟨2026, 6, 1⟩
    oud.partijen o (Datum.nr ⟨2026, 5, 31⟩) = [.vervreemder] ∧ oud.partijen o (Datum.nr ⟨2026, 6, 1⟩) = [.verkrijger, .vervreemder] ∧ oud.partijen o (Datum.nr ⟨2027, 6, 1⟩) = [.verkrijger, .vervreemder] ∧ oud.partijen o (Datum.nr ⟨2027, 6, 2⟩) = [.verkrijger] ∧
    nieuw.partijen o (Datum.nr ⟨2026, 6, 1⟩) = [.verkrijger] ∧ oud.teVorderen o (Datum.nr ⟨2027, 6, 1⟩) s .vervreemder = some (s, 1) ∧ oud.teVorderen o (Datum.nr ⟨2027, 6, 1⟩) s .verkrijger = some (s, 1) ∧
    oud.teVorderen o (Datum.nr ⟨2027, 6, 2⟩) s .vervreemder = none ∧ (art6_6_verdeling false none none false).teVorderen s 2 = (s, 2) := by
  have h : let o : Bedrijfsovergang := { op := Datum.nr ⟨2026, 6, 1⟩ }; let oud := voorbeeldPost ⟨2026, 5, 31⟩
      oud.partijen o (Datum.nr ⟨2027, 6, 1⟩) = [.verkrijger, .vervreemder] ∧ oud.partijen o (Datum.nr ⟨2027, 6, 2⟩) = [.verkrijger] := by decide +kernel
  refine ⟨by decide +kernel, by decide +kernel, h.1, h.2, by decide +kernel, ?_, ?_, ?_, rfl⟩ <;> simp only [Werkgeverspost.teVorderen, h.1, h.2] <;> rfl

/-- **Van een recht van de werkgever heeft de werknemer niets te vorderen**, bij geen van beiden en op geen enkele dag. Een concurrentiebeding gaat over, maar geeft de werknemer geen vordering; achterstallig loon van dezelfde dag wel. -/
theorem art7_663_alleenVerplichtingen (p : Werkgeverspost) (o : Bedrijfsovergang) (d : Dag) (s : Nat) (van : Overgangspartij) (h : p.isRecht = true) : p.teVorderen o d s van = none ∧
    (let koop : Bedrijfsovergang := { op := Datum.nr ⟨2026, 6, 1⟩ }; let beding := { voorbeeldPost ⟨2026, 5, 31⟩ with isRecht := true }
      beding.partijen koop koop.op = [.verkrijger] ∧ ((voorbeeldPost ⟨2026, 5, 31⟩).teVorderen koop koop.op 100 .verkrijger).isSome = true) := by
  refine ⟨by simp [Werkgeverspost.teVorderen, h], by decide +kernel⟩

/-- **Voor loon dat nog niet is ontstaan, is niemand verbonden.** Ontstaat het op of na de dag van de overgang, dan bindt het de vervreemder nooit, als de werknemer mee overging. Wie niet mee overging, houdt de vervreemder ook voor zijn latere loon als werkgever. -/
theorem art7_663_ontstaan (p : Werkgeverspost) (o : Bedrijfsovergang) (d : Dag) (s : Nat) : (d < p.ontstaan → p.partijen o d = [] ∧ ∀ van, p.teVorderen o d s van = none) ∧
    (o.op ≤ p.ontstaan → p.werknemerGaatOver o = true → .vervreemder ∉ p.partijen o d ∧ p.teVorderen o d s .vervreemder = none) ∧
    (p.ontstaan ≤ d → p.werknemerGaatOver o = false → p.partijen o d = [.vervreemder]) := by
  refine ⟨fun h => ?_, fun h hw => ?_, fun h hw => ?_⟩
  · simp [Werkgeverspost.teVorderen, Werkgeverspost.partijen, h]
  · have hn : Overgangspartij.vervreemder ∉ p.partijen o d := by
      unfold Werkgeverspost.partijen
      by_cases h1 : d < p.ontstaan
      · simp [h1]
      · have h2 : ¬ d < o.op := Nat.not_lt.2 (Nat.le_trans h (Nat.not_lt.1 h1))
        have h3 : ¬ p.ontstaan < o.op := Nat.not_lt.2 h
        cases hg : p.gaatOver o <;> simp [h1, h2, h3, hw, Werkgeverspost.vervreemderNaast]
    exact ⟨hn, by simp [Werkgeverspost.teVorderen, hn]⟩
  · simp [Werkgeverspost.partijen, Nat.not_lt.2 h, hw]

/-- **Een jaar is een jaar, ook als de laatste dag een zondag is.** Na een overgang op 1 augustus 2026 is zondag 1 augustus 2027 de laatste dag: de Algemene termijnenwet verlengt een termijn van een jaar niet. Na een overgang op 28 februari 2027 telt 29 februari 2028 nog mee, en na 29 februari 2028 loopt het jaar tot en met
28 februari 2029. -/
theorem art7_663_jaareinde : let tot (d : Datum) := Kalender.datumVan (Bedrijfsovergang.vervreemderTot { op := d.nr })
    tot ⟨2026, 8, 1⟩ = ⟨2027, 8, 1⟩ ∧ AlgemeneTermijnenwet.teltMee (Datum.nr ⟨2027, 8, 1⟩) = false ∧ AlgemeneTermijnenwet.einddag (Datum.nr ⟨2026, 8, 1⟩) (.jaren 1) = some (Datum.nr ⟨2027, 8, 1⟩) ∧
    tot ⟨2027, 2, 28⟩ = ⟨2028, 2, 29⟩ ∧ tot ⟨2028, 2, 29⟩ = ⟨2029, 2, 28⟩ := by decide +kernel

/-- **Een aanmaning houdt de verkrijger vast, maar de vervreemder niet.** Loon van mei 2026 verjaart na vijf jaar (art. 3:308), en een brief op 1 mei 2027 geeft tegen de verkrijger een nieuwe termijn van vijf jaar. De vervreemder is na een jaar vrij, ook al is de vordering dan nog lang niet verjaard. -/
theorem art7_663_geenVerjaring : let o : Bedrijfsovergang := { op := Datum.nr ⟨2026, 6, 1⟩ }; let p := voorbeeldPost ⟨2026, 5, 31⟩; let loon := Vordering.periodiek (Datum.nr ⟨2026, 5, 31⟩); let d := Datum.nr ⟨2027, 6, 2⟩
    let naBrief := loon.laatsteDag.bind (verjaringMet · loon.duur (stuitingenVan true [(Datum.nr ⟨2027, 5, 1⟩, .aanmaning true none)]))
    loon.laatsteDag = some (Datum.nr ⟨2031, 5, 31⟩) ∧ naBrief = some (Datum.nr ⟨2032, 5, 1⟩) ∧ isVerjaard naBrief d = false ∧ p.partijen o d = [.verkrijger] := by decide +kernel

/-- **Alleen wie op de dag van de overgang in dat bedrijf werkt, gaat mee.** Was hij al uit dienst, werkt hij in een deel dat blijft of is het bedrijf uit een faillissement gekocht, dan houdt hij alleen de vervreemder, maar zonder de grens van een jaar. Een recht, zoals een concurrentiebeding, heeft na de overgang alleen de verkrijger. -/
theorem art7_663_wieGaatMee (d : Dag) (h : 1000 < d) : let o : Bedrijfsovergang := { op := d }; let p : Werkgeverspost := { ontstaan := d - 1, dienst := { van := 1 } }
    p.gaatOver o = true ∧ { p with dienst := { van := 1, totEnMet := some d } }.gaatOver o = true ∧ { p with dienst := { van := d } }.gaatOver o = true ∧ { p with dienst := { van := d + 1 } }.gaatOver o = false ∧
    { p with dienst := { van := 1, totEnMet := some (d - 1) } }.partijen o (d + 5000) = [.vervreemder] ∧ { p with daarWerkzaam := false }.partijen o (d + 5000) = [.vervreemder] ∧
    p.partijen { o with insolventie := .faillissement (d - 30) true } (d + 5000) = [.vervreemder] ∧ { p with isRecht := true }.partijen o d = [.verkrijger] := by
  have h2 : ¬ d ≤ d - 1 := Nat.not_le.2 (Nat.sub_lt (Nat.lt_trans (by decide) h) Nat.one_pos)
  have h3 : 1 ≤ d := Nat.lt_trans (by decide : 0 < 1000) h
  simp [Werkgeverspost.partijen, Werkgeverspost.gaatOver, Werkgeverspost.werknemerGaatOver, Werkgeverspost.vervreemderNaast, Bedrijfsovergang.beschermt, Bedrijfsovergang.afdelingGeldt, Bedrijfsovergang.isOvergang,
    EconomischeEenheid.voldoet, Overgangsomvang.alsOnderneming, art7_666_uitgezonderd, Postsoort.uitgezonderd, h2, h3]
  exact Nat.le_add_right d 5001

/-- **Werkt een matroos op een schip dat uit de Unie verdwijnt, dan blijft hij bij de rederij die verkocht; zijn collega op kantoor gaat mee** (art. 7:666a lid 1). -/
theorem art7_663_matroos : let o : Bedrijfsovergang := { op := Datum.nr ⟨2026, 6, 1⟩, zeeschepen := .onderdeel, verkrijgerInUnie := false, ondernemingBlijftInUnie := false }; let p := voorbeeldPost ⟨2026, 7, 1⟩
    { p with opZeeschip := true }.partijen o (Datum.nr ⟨2026, 7, 1⟩) = [.vervreemder] ∧ p.partijen o (Datum.nr ⟨2026, 7, 1⟩) = [.verkrijger] := by decide +kernel

/-- **Gaat het pensioen niet over, dan blijft de vervreemder alleen aansprakelijk voor de premie van vóór de overgang, ook na een jaar.** De verkrijger geeft dan zijn eigen pensioen; uit het oude ontstaat niets nieuws. Gaat het wel over, dan geldt hetzelfde als voor loon. -/
theorem art7_664_partijen : let o : Bedrijfsovergang := { op := Datum.nr ⟨2026, 6, 1⟩ }; let post (ontstaan : Datum) (p : PensioenBijOvergang) := { voorbeeldPost ontstaan with soort := .pensioen p }
    let eigen : PensioenBijOvergang := { zelfdeAanbod := true, eigenAanbodOp := some (Datum.nr ⟨2024, 1, 1⟩) }; let later := Datum.nr ⟨2028, 1, 1⟩
    (post ⟨2026, 5, 1⟩ eigen).partijen o later = [.vervreemder] ∧ (post ⟨2026, 6, 1⟩ eigen).partijen o later = [] ∧ (post ⟨2026, 5, 1⟩ {}).partijen o later = [.verkrijger] ∧
    (post ⟨2026, 5, 1⟩ {}).partijen o (Datum.nr ⟨2026, 7, 1⟩) = [.verkrijger, .vervreemder] ∧ (post ⟨2026, 6, 1⟩ {}).partijen o later = [.verkrijger] := by decide +kernel

/-! ## Slechtere arbeidsvoorwaarden (art. 7:665) -/

/-- Hoe een arbeidsovereenkomst eindigt (art. 7:665 en 7:673 lid 1 onder a). -/
@[artikel "7:665"]
inductive Arbeidseindewijze where
  | opgezegd
  /-- Door de rechter ontbonden. -/
  | ontbonden
  | wederzijdsGoedvinden
  /-- "na een einde van rechtswege … niet aansluitend … voortgezet" -/
  | nietVoortgezet
  deriving DecidableEq, Repr

/-- Het einde van een arbeidsovereenkomst (art. 7:665). -/
@[artikel "7:665"]
structure Arbeidseinde where
  wijze : Arbeidseindewijze
  /-- Door wie of op wiens verzoek zij is beëindigd, of op wiens initiatief zij niet is voortgezet. -/
  initiatief : Arbeidspartij
  /-- Was zij voor bepaalde of voor onbepaalde tijd aangegaan? -/
  duur : Werkduur := .onbepaald
  deriving DecidableEq, Repr

/-- Wat de overgang met de arbeidsvoorwaarden doet (art. 7:665, aanhef). -/
@[artikel "7:665"]
structure Overgangsnadeel where
  /-- Er is een "aanmerkelijke wijziging van de arbeidsvoorwaarden". -/
  aanmerkelijkeWijziging : Bool := true
  tenNadeleVanWerknemer : Bool := true
  /-- De overgang heeft haar tot gevolg. -/
  doorOvergang : Bool := true
  /-- De werknemer vertrekt "om die reden". -/
  omDieReden : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:665: geldt de arbeidsovereenkomst "als beëindigd of niet voortgezet op initiatief van de werkgever", terwijl de werknemer het initiatief nam? -/
@[artikel "7:665"]
def art7_665_geldt (o : Bedrijfsovergang) (opZeeschip : Bool) (n : Overgangsnadeel) (e : Arbeidseinde) : Bool :=
  o.beschermt opZeeschip && n.aanmerkelijkeWijziging && n.tenNadeleVanWerknemer && n.doorOvergang && n.omDieReden && e.initiatief == .werknemer && (e.wijze != .nietVoortgezet || e.duur == .bepaald)

/-- Art. 7:665: van wie "met het oog op de toepassing van artikel 673" het initiatief uitging. Voor andere bepalingen, zoals de opzegtermijn, telt `Arbeidseinde.initiatief`. -/
@[artikel "7:665"]
def art7_665_initiatief (o : Bedrijfsovergang) (opZeeschip : Bool) (n : Overgangsnadeel) (e : Arbeidseinde) : Arbeidspartij := if art7_665_geldt o opZeeschip n e then .werkgever else e.initiatief


/-- **Wie opstapt omdat de nieuwe baas de voorwaarden flink verslechtert, geldt als ontslagen.** Dat geldt voor opzeggen, voor ontbinding op zijn verzoek en voor een tijdelijk contract dat hij niet voortzet. Ontbreekt een van de voorwaarden, dan is het zijn eigen vertrek. -/
theorem art7_665_opstappen (d : Dag) (w : Arbeidseindewijze) : let o : Bedrijfsovergang := { op := d }; let wie (n : Overgangsnadeel) := art7_665_initiatief o false n { wijze := w, initiatief := .werknemer, duur := .bepaald }
    wie {} = .werkgever ∧ wie { aanmerkelijkeWijziging := false } = .werknemer ∧ wie { tenNadeleVanWerknemer := false } = .werknemer ∧ wie { doorOvergang := false } = .werknemer ∧ wie { omDieReden := false } = .werknemer := by
  cases w <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Bij niet voortzetten gaat het alleen om een contract voor bepaalde tijd**; opzeggen telt bij elk contract. Na een koop uit een faillissement helpt art. 7:665 de werknemer niet. Nam de werkgever zelf het initiatief, dan verandert er niets. -/
theorem art7_665_grenzen (d : Dag) (w : Arbeidseindewijze) (u : Werkduur) (n : Overgangsnadeel) : let o : Bedrijfsovergang := { op := d }
    art7_665_initiatief o false {} { wijze := .nietVoortgezet, initiatief := .werknemer } = .werknemer ∧ art7_665_initiatief o false {} { wijze := .opgezegd, initiatief := .werknemer } = .werkgever ∧
    art7_665_initiatief { o with insolventie := .faillissement d true } false n { wijze := w, initiatief := .werknemer, duur := u } = .werknemer ∧
    art7_665_initiatief o false n { wijze := w, initiatief := .werkgever, duur := u } = .werkgever := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · simp [art7_665_initiatief, art7_665_geldt, Bedrijfsovergang.beschermt, art7_666_uitgezonderd]
  · simp [art7_665_initiatief]

/-! ## Werknemers inlichten (art. 7:665a) -/

/-- Wat de werkgever moet laten weten (art. 7:665a onder a–e). -/
@[artikel "7:665a"]
inductive Overgangsbericht where
  /-- a -/
  | voorgenomenBesluit
  /-- b -/
  | voorgenomenDatum
  /-- c -/
  | reden
  /-- d: "de juridische, economische, en sociale gevolgen … voor de werknemers" -/
  | juridischeGevolgen | economischeGevolgen | socialeGevolgen
  /-- e -/
  | overwogenMaatregelen
  deriving DecidableEq, Repr

/-- Art. 7:665a: alles wat de werknemers moeten horen. -/
@[artikel "7:665a"]
def Overgangsbericht.alle : List Overgangsbericht := [.voorgenomenBesluit, .voorgenomenDatum, .reden, .juridischeGevolgen, .economischeGevolgen, .socialeGevolgen, .overwogenMaatregelen]

/-- Art. 7:665a: is er "geen ondernemingsraad … noch een personeelsvertegenwoordiging … ingesteld krachtens artikel 35c, eerste lid, of artikel 35d, eerste lid", van de Wet op de ondernemingsraden? `b`: de onderneming nu; `bijInstelling`: toen de vertegenwoordiging werd ingesteld. Toen moest zij aan dat artikel voldoen: ten minste drie gekozen leden, in een onderneming zonder ondernemingsraad en zonder plicht daartoe. Nu moet zij er nog zijn, met ten minste één lid (lezing 11). Is er nooit een ingesteld, dan maakt `bijInstelling` niet uit. -/
@[artikel "7:665a"]
def art7_665a_zonderVertegenwoordiging (b bijInstelling : Bedrijf) : Bool :=
  !b.ondernemingsraad && !(b.vertegenwoordiging.any (fun v => decide (0 < v.leden)) && bijInstelling.soortVertegenwoordiging.isSome && bijInstelling.vertegenwoordiging.any (·.geldig))

/-- Art. 7:665a: wat de werkgever een eigen werknemer nog had moeten laten weten. `betrokken`: die is "betrokken … bij de overgang"; `tijdigGemeld`: wat hij tijdig hoorde. `b` en `bijInstelling`: zie `art7_665a_zonderVertegenwoordiging`. -/
@[artikel "7:665a"]
def art7_665a_ontbreekt (o : Bedrijfsovergang) (opZeeschip : Bool) (b bijInstelling : Bedrijf) (betrokken : Bool) (tijdigGemeld : List Overgangsbericht) : List Overgangsbericht :=
  if o.afdelingGeldt opZeeschip && art7_665a_zonderVertegenwoordiging b bijInstelling && betrokken then Overgangsbericht.alle.filter fun m => !tijdigGemeld.contains m else []

/-- **Zonder ondernemingsraad of personeelsvertegenwoordiging moet de werkgever het personeel zelf inlichten.** Een vertegenwoordiging met twee leden, of een die is ingesteld toen het bedrijf al vijftig mensen had en een ondernemingsraad moest hebben, telt niet. Vertelt hij alleen dat en wanneer hij verkoopt, dan ontbreken nog vijf onderwerpen. -/
theorem art7_665a_wie (d : Dag) : let o : Bedrijfsovergang := { op := d }; let n (b : Bedrijf) := (art7_665a_ontbreekt o false b b true []).length
    n ⟨20, false, none⟩ = 7 ∧ n ⟨20, true, none⟩ = 0 ∧ n ⟨20, false, some ⟨3, true⟩⟩ = 0 ∧ n ⟨5, false, some ⟨3, true⟩⟩ = 0 ∧ n ⟨20, false, some ⟨2, true⟩⟩ = 7 ∧ n ⟨50, false, some ⟨3, true⟩⟩ = 7 ∧
    art7_665a_ontbreekt o false ⟨20, false, none⟩ ⟨20, false, none⟩ false [] = [] ∧
    art7_665a_ontbreekt o false ⟨20, false, none⟩ ⟨20, false, none⟩ true [.voorgenomenBesluit, .voorgenomenDatum] = [.reden, .juridischeGevolgen, .economischeGevolgen, .socialeGevolgen, .overwogenMaatregelen] := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Groeit een bedrijf van twintig naar zestig mensen, dan telt de personeelsvertegenwoordiging die het al had nog mee.** Was zij bij de instelling niet geldig, of bestaat zij niet meer, dan moet de werkgever het personeel zelf inlichten. Vertrekken later een of twee van de drie leden, dan blijft zij ingesteld; zijn ze alle drie weg, dan telt zij niet meer. -/
theorem art7_665a_naGroei (d : Dag) : let pvt (leden : Nat) : Option WetOpDeOndernemingsraden.Vertegenwoordiging := some ⟨leden, true⟩
    let n (nu toen : Bedrijf) := (art7_665a_ontbreekt { op := d } false nu toen true []).length
    n ⟨60, false, pvt 3⟩ ⟨20, false, pvt 3⟩ = 0 ∧ n ⟨60, false, pvt 3⟩ ⟨50, false, pvt 3⟩ = 7 ∧ n ⟨60, false, pvt 3⟩ ⟨20, false, pvt 2⟩ = 7 ∧ n ⟨60, false, none⟩ ⟨20, false, pvt 3⟩ = 7 ∧ n ⟨20, false, pvt 2⟩ ⟨20, false, pvt 3⟩ = 0 ∧
    n ⟨20, false, pvt 1⟩ ⟨20, false, pvt 3⟩ = 0 ∧ n ⟨20, false, pvt 0⟩ ⟨20, false, pvt 3⟩ = 7 ∧
    n ⟨60, true, none⟩ ⟨20, false, none⟩ = 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Wie volgens de Wet op de ondernemingsraden het hele personeel bijeen moet roepen, moet het ook over een overgang inlichten, als er nooit een geldige personeelsvertegenwoordiging is ingesteld** (art. 35b lid 1 van die wet). Was die er wel, dan kan het anders zijn (`art7_665a_ledenVertrokken`). Andersom niet: een bedrijf van vijf hoeft geen vergadering te houden, maar moet zijn mensen wel inlichten. -/
theorem art7_665a_vergaderplicht (b bijInstelling : Bedrijf) (h : b.vergaderplicht = true) (hi : bijInstelling.vertegenwoordiging.any (·.geldig) = false) : art7_665a_zonderVertegenwoordiging b bijInstelling = true ∧
    Bedrijf.vergaderplicht ⟨5, false, none⟩ = false ∧ art7_665a_zonderVertegenwoordiging ⟨5, false, none⟩ ⟨5, false, none⟩ = true := by
  refine ⟨?_, by decide, by decide⟩
  simp only [WetOpDeOndernemingsraden.Bedrijf.vergaderplicht, Bool.and_eq_true] at h
  simp only [art7_665a_zonderVertegenwoordiging, hi, Bool.and_false, Bool.not_false, Bool.and_true]
  exact h.1.2

/-- **Vertrekt een van de drie leden van de personeelsvertegenwoordiging, dan moet de ondernemer weer personeelsvergaderingen houden, maar hoeft hij het personeel niet zelf over een overgang in te lichten.** Art. 35b lid 1 van de Wet op de ondernemingsraden kijkt hier naar de leden van nu, art. 7:665a naar de instelling (lezing 11). Waren het er bij de instelling al twee, dan moet hij allebei. -/
theorem art7_665a_ledenVertrokken : let pvt (leden : Nat) : Bedrijf := ⟨20, false, some ⟨leden, true⟩⟩
    (pvt 2).vergaderplicht = true ∧ art7_665a_zonderVertegenwoordiging (pvt 2) (pvt 3) = false ∧ art7_665a_zonderVertegenwoordiging (pvt 2) (pvt 2) = true := by decide

/-- **Een failliete werkgever moet zijn personeel nog wel inlichten, al gaat het niet mee over.** Art. 7:666 zet art. 7:662 tot en met 7:665 opzij, maar niet art. 7:665a. Gaan er alleen zeeschepen over, dan vervalt ook die plicht (art. 7:666a lid 2). -/
theorem art7_665a_faillissement (d : Dag) : let b : Bedrijf := ⟨20, false, none⟩; let o : Bedrijfsovergang := { op := d, insolventie := .faillissement d true }
    o.beschermt = false ∧ art7_665a_ontbreekt o false b b true [] = Overgangsbericht.alle ∧ art7_665a_ontbreekt { op := d, zeeschepen := .uitsluitend } true b b true [] = [] ∧ art7_665a_ontbreekt { op := d, omvang := .losseZaken } false b b true [] = [] := by
  refine ⟨?_, rfl, rfl, rfl⟩
  simp [Bedrijfsovergang.beschermt, art7_666_uitgezonderd]

/-! ## Geen ontslag wegens de overgang (art. 7:670 lid 8) -/

/-- Art. 7:670 lid 8 met 7:666: mag de werkgever de arbeidsovereenkomst niet opzeggen? Of hij failliet is, wordt op de dag van de overgang beoordeeld (lezing 10). `werkzaam`: de werknemer werkt in zijn onderneming; `wegensOvergang`: de overgang is de reden van de opzegging. De andere opzegverboden van art. 7:670 staan in `Opzegverboden.lean`. -/
@[artikel "7:670" 8, artikel "7:666"]
def art7_670_lid8_opzegverbod (o : Bedrijfsovergang) (opZeeschip werkzaam wegensOvergang : Bool) : Bool := o.beschermt opZeeschip && werkzaam && wegensOvergang

/-- **De verkoop van het bedrijf is geen reden voor ontslag, behalve in een faillissement.** Om een andere reden opzeggen verbiedt dit lid niet. -/
theorem art7_670_lid8_verkoop (d : Dag) : let o : Bedrijfsovergang := { op := d }
    art7_670_lid8_opzegverbod o false true true = true ∧ art7_670_lid8_opzegverbod o false true false = false ∧ art7_670_lid8_opzegverbod o false false true = false ∧
    art7_670_lid8_opzegverbod { o with insolventie := .faillissement d true } false true true = false ∧ art7_670_lid8_opzegverbod { o with zeeschepen := .uitsluitend } true true true = false := by
  refine ⟨rfl, rfl, rfl, ?_, rfl⟩
  simp [art7_670_lid8_opzegverbod, Bedrijfsovergang.beschermt, art7_666_uitgezonderd]

/-- **Voor het opzegverbod telt of de werkgever op de dag van de overgang failliet is, niet op de dag van de opzegging** (lezing 10). Is hij dan failliet, dan geldt het verbod niet, ook niet voor een opzegging van eerder; de regel vraagt daarom niet naar de dag van de opzegging. Een faillissement van een dag na de overgang verandert niets. -/
theorem art7_670_lid8_dagVanOvergang (overgang sinds : Dag) :
    art7_670_lid8_opzegverbod { op := overgang, insolventie := .faillissement sinds true } false true true = decide (overgang < sinds) := by
  by_cases h : sinds ≤ overgang
  · simp [art7_670_lid8_opzegverbod, Bedrijfsovergang.beschermt, art7_666_uitgezonderd, h, Nat.not_lt.2 h]
  · simp [art7_670_lid8_opzegverbod, Bedrijfsovergang.beschermt, Bedrijfsovergang.afdelingGeldt, Bedrijfsovergang.isOvergang, EconomischeEenheid.voldoet, Overgangsomvang.alsOnderneming, art7_666_uitgezonderd, h, Nat.not_le.1 h]

/-- **Het opzegverbod wijst naar lid 2 van art. 7:662, maar wat een overgang is, staat in lid 1 onder a.** Lid 2 zegt alleen dat ook een onderdeel een onderneming is, en heeft geen onderdelen. Bij dezelfde uitkomst van lid 2 kan er wel en geen overgang zijn. -/
@[verkeerdeVerwijzing in "7:670" lid 8, staat "7:662" lid 2 onder "a", bedoeld "7:662" lid 1 onder "a"]
theorem art7_670_lid8_verkeerdLid (d : Dag) : let koop : Bedrijfsovergang := { op := d }; let erfenis : Bedrijfsovergang := { op := d, oorzaak := .andere }
    koop.omvang.alsOnderneming = erfenis.omvang.alsOnderneming ∧ art7_670_lid8_opzegverbod koop false true true = true ∧ art7_670_lid8_opzegverbod erfenis false true true = false := ⟨rfl, rfl, rfl⟩

end Wetgeving.BurgerlijkWetboek
