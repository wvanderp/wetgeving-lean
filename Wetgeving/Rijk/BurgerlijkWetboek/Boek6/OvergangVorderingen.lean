import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Derdenbescherming
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Vernietiging
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Verbintenissen

/-!
# Burgerlijk Wetboek Boek 6: overgang van vorderingen en subrogatie (art. 6:142–6:154)

Bron: BWBR0005289, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005289/2026-12-09>

Hoe een vordering overgaat, staat in Boek 3 (`Cessie`, `Overdracht`). Hier staat wat dat betekent voor nevenrechten, bewijs, verweermiddelen en derden die een schuld van een ander betalen. Verrekening na overgang (art. 6:130) staat in `VerrekeningGevolgen.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Nevenrechten en stukken (art. 6:142–6:144) -/

/-- Een recht dat bij een vordering hoort (art. 6:142). -/
@[artikel "6:142" 1, artikel "6:142" 2]
inductive Nevenrecht where
  | pandOfHypotheek
  | borgtocht
  | voorrecht
  /-- De bevoegdheid om een bestaande executoriale titel ten uitvoer te leggen. -/
  | executorialeTitel
  /-- Bedongen rente die op deze dag opeisbaar wordt. -/
  | bedongenRente (opeisbaarOp : Dag)
  /-- Een boete die op deze dag is verbeurd. -/
  | boete (verbeurdOp : Dag)
  /-- `opgelegdOp`: de dag waarop de rechter haar oplegde; `aanNieuweSchuldenaar`: aan wie de schuld overnam, niet aan de oude schuldenaar. Die twee tellen alleen bij schuldoverneming (art. 6:157 lid 4). -/
  | dwangsom (opgelegdOp verbeurdOp : Dag) (aanNieuweSchuldenaar : Bool := false)
  /-- Lid 1 geeft met "zoals" voorbeelden: een ander recht dat bij de vordering hoort. -/
  | ander
  deriving DecidableEq, Repr

/-- Art. 6:142: krijgt de nieuwe schuldeiser het nevenrecht bij een overgang op deze dag? Rente die dan al opeisbaar is, en een boete of dwangsom die al is verbeurd, blijven bij de oude. -/
@[artikel "6:142" 1, artikel "6:142" 2]
def Nevenrecht.gaatMee (n : Nevenrecht) (overgang : Dag) : Bool := match n with
  | .bedongenRente d | .boete d | .dwangsom _ d _ => decide (overgang < d)
  | _ => true

/-- **Het pandrecht reist mee, net als art. 3:82 zegt; de rente van vorig jaar niet.** -/
theorem art6_142_metOud (overgang d : Dag) (h : d ≤ overgang) : Nevenrecht.pandOfHypotheek.gaatMee overgang = art3_82_gaatMee .pand true ∧ Nevenrecht.pandOfHypotheek.gaatMee overgang = art3_82_gaatMee .hypotheek true ∧
    (Nevenrecht.bedongenRente d).gaatMee overgang = false ∧ (Nevenrecht.bedongenRente (overgang + 1)).gaatMee overgang = true := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · simp [Nevenrecht.gaatMee]; exact h
  · simp [Nevenrecht.gaatMee]

/-- **Een dwangsom volgt de dag waarop zij is verbeurd, niet die waarop de rechter haar oplegde**; voor een boete geldt hetzelfde. Een nevenrecht dat de wet niet noemt, gaat gewoon mee. -/
theorem art6_142_lid2_dwangsom (opgelegd overgang : Dag) : (Nevenrecht.dwangsom opgelegd overgang).gaatMee overgang = false ∧ (Nevenrecht.dwangsom opgelegd (overgang + 1)).gaatMee overgang = true ∧ (Nevenrecht.boete overgang).gaatMee overgang = false ∧
    (Nevenrecht.boete (overgang + 1)).gaatMee overgang = true ∧ Nevenrecht.ander.gaatMee overgang = true := by simp [Nevenrecht.gaatMee]

/-- Wat de vorige schuldeiser bij de overgang onder zich heeft (art. 6:143). -/
@[artikel "6:143" 1, artikel "6:143" 2, artikel "6:143" 3, artikel "6:143" 4]
inductive Overgangsstuk where
  /-- `eigenBelang`: de vorige schuldeiser houdt er zelf belang bij. -/
  | bewijsstuk (eigenBelang : Bool)
  | executorialeTitel (eigenBelang : Bool)
  | pand
  | hypotheek
  deriving DecidableEq, Repr

/-- Wat hij ermee moet doen. -/
@[artikel "6:143" 1, artikel "6:143" 2, artikel "6:143" 3, artikel "6:143" 4]
inductive Overgangsplicht where
  | afgeven
  /-- Een afschrift of uittreksel met gelijke bewijskracht, op verlangen en kosten van de nieuwe schuldeiser. -/
  | afschrift
  /-- De nieuwe schuldeiser in de gelegenheid stellen de titel ten uitvoer te leggen. -/
  | gelegenheidGeven
  /-- Desverlangd meewerken zodat de overgang uit de openbare registers blijkt. -/
  | meewerkenAanRegister
  | geen
  deriving DecidableEq, Repr

/-- Art. 6:143: de plicht van de vorige schuldeiser. `heleVordering`: de hele vordering ging over; alleen dan moet hij het pand afgeven (lid 3). -/
@[artikel "6:143" 1, artikel "6:143" 2, artikel "6:143" 3, artikel "6:143" 4]
def Overgangsstuk.plicht (s : Overgangsstuk) (heleVordering : Bool) : Overgangsplicht := match s with
  | .bewijsstuk b => if b then .afschrift else .afgeven
  | .executorialeTitel b => if b then .gelegenheidGeven else .afgeven
  | .pand => if heleVordering then .afgeven else .geen
  | .hypotheek => .meewerkenAanRegister

/-- **Wie de halve vordering verkoopt, hoeft het pand niet af te geven**, al gaat het pandrecht voor dat deel wel mee. -/
theorem art6_143_halveVordering (d : Dag) : Overgangsstuk.pand.plicht false = .geen ∧ Overgangsstuk.pand.plicht true = .afgeven ∧ Nevenrecht.pandOfHypotheek.gaatMee d = true ∧
    (Overgangsstuk.bewijsstuk true).plicht true ≠ (Overgangsstuk.executorialeTitel true).plicht true := by simp [Overgangsstuk.plicht, Nevenrecht.gaatMee]

/-- Is dit een overdracht van een vordering aan toonder of order "overeenkomstig artikel 93 van Boek 3", dus door levering van het papier? -/
@[artikel "6:144" 2, artikel "6:146" 1]
def Overdracht.volgensArt3_93 (o : Overdracht) : Bool := match o.goed, o.levering with
  | .vordering .aanToonder, .papier | .vordering .aanOrder, .papierMetEndossement => o.geleverd
  | _, _ => false

/-- Art. 6:144: staat de vorige schuldeiser in voor verplichtingen die met de vordering overgaan, zoals uit een pand? Niet bij overdracht van toonder- of orderpapier. -/
@[artikel "6:144" 1, artikel "6:144" 2]
def Overdracht.vorigeStaatIn (o : Overdracht) (verplichtingenGaanMee : Bool) : Bool := verplichtingenGaanMee && !o.volgensArt3_93

/-- **Bij een gewone vordering blijft de verkoper aansprakelijk voor de meeverhuizende plichten, bij papier niet.** Ook toonderpapier dat met een akte wordt overgedragen omdat het niet in de macht van de verkoper is, valt onder de gewone regel. -/
theorem art6_144_papier : ({ goed := .vordering .opNaam, levering := .akteEnMededeling } : Overdracht).vorigeStaatIn true = true ∧ ({ goed := .vordering .aanToonder, levering := .papier } : Overdracht).vorigeStaatIn true = false ∧
    ({ goed := .vordering .aanToonder, levering := .akteEnMededeling, omstandigheden := { inMachtVervreemder := false } } : Overdracht).vorigeStaatIn true = true := by decide

/-! ## Verweermiddelen (art. 6:145–6:148) -/

/-- Een verweer van de schuldenaar, met wat de verkrijger ervan wist. -/
@[artikel "6:145", artikel "6:146" 1, artikel "6:146" 2, artikel "6:147"]
inductive Verweermiddel where
  /-- Art. 6:146 lid 1: gegrond op de verhouding tot een vorige schuldeiser, zoals een betaling of een ondeugdelijke levering. -/
  | uitVerhouding (bekendAanVerkrijger kenbaarUitPapier : Bool)
  /-- Art. 6:146 lid 2: onbekwaamheid of onbevoegdheid. `kenbaarUitRegister`: uit een openbaar register dat de wet daarvoor voorschrijft, zoals het curateleregister. -/
  | onbekwaamOfOnbevoegd (bekendAanVerkrijger kenbaarUitPapier kenbaarUitRegister : Bool)
  /-- Art. 6:147: het papier is tegen zijn wil in omloop, zijn handtekening is vals of het papier is vervalst. `toeTeRekenen`: dat is aan de schuldenaar toe te rekenen. -/
  | valsOfTegenWil (toeTeRekenen : Bool) (verkrijger : Wetenschap)
  /-- Een verweer dat uit de vordering of het papier zelf volgt, zoals dat zij nog niet opeisbaar is. Art. 6:146 en 6:147 noemen het niet, dus het blijft (art. 6:145). -/
  | uitVorderingZelf
  deriving DecidableEq, Repr

/-- Art. 6:145–6:148: kan de schuldenaar het verweer voeren tegen wie de vordering van de vorige schuldeiser kreeg? Voor diens rechtsopvolgers: `art6_146_inKeten`. `papier`: de vordering is overgedragen volgens art. 3:93, of er is een beperkt recht op toonder- of orderpapier gevestigd (art. 6:148). Anders blijft elk verweer
staan (art. 6:145). -/
@[artikel "6:145", artikel "6:146" 1, artikel "6:146" 2, artikel "6:147", artikel "6:148"]
def Verweermiddel.tegenwerpbaar (v : Verweermiddel) (papier : Bool) : Bool := !papier || match v with
  | .uitVerhouding b k => b || k
  | .onbekwaamOfOnbevoegd b k r => b || k || r
  | .valsOfTegenWil t w => !(t && w.teGoederTrouw)
  | .uitVorderingZelf => true

/-- **Wie een schuld per cessie koopt, koopt ook de klachten.** Bij een cheque of wissel niet: alleen wat de koper wist of op het papier kon zien, telt. -/
theorem art6_145_en_146 (v : Verweermiddel) : v.tegenwerpbaar ({ goed := .vordering .opNaam, levering := .akteEnMededeling } : Overdracht).volgensArt3_93 = true ∧
    (Verweermiddel.uitVerhouding false false).tegenwerpbaar ({ goed := .vordering .aanOrder, levering := .papierMetEndossement } : Overdracht).volgensArt3_93 = false ∧ (Verweermiddel.uitVerhouding false true).tegenwerpbaar true = true := by
  refine ⟨?_, by decide, by decide⟩
  simp [Verweermiddel.tegenwerpbaar, Overdracht.volgensArt3_93]

/-- **Wie onder curatele staat, kan zich ook tegen een onwetende koper van zijn wissel verweren**, als de curatele in het register staat. -/
theorem art6_146_lid2_curatele (r : Bool) : (Verweermiddel.onbekwaamOfOnbevoegd false false r).tegenwerpbaar true = r := rfl

/-- **Een valse handtekening is ook tegenover een goedgelovige koper een verweer, tenzij de schuldenaar haar mogelijk maakte**, bijvoorbeeld door zijn chequeboek te laten slingeren. Een koper die twijfelde, heeft daar niets aan. -/
theorem art6_147_chequeboek : (Verweermiddel.valsOfTegenWil false {}).tegenwerpbaar true = true ∧ (Verweermiddel.valsOfTegenWil true {}).tegenwerpbaar true = false ∧
    (Verweermiddel.valsOfTegenWil true { redenTotTwijfel := true }).tegenwerpbaar true = true := by decide

/-- **Dat een wissel nog niet opeisbaar is, kan de schuldenaar tegen iedere houder zeggen**, ook tegen wie van niets wist. -/
theorem art6_145_uitVorderingZelf (papier : Bool) : Verweermiddel.uitVorderingZelf.tegenwerpbaar papier = true := by cases papier <;> rfl

/-- Art. 6:146 lid 1 en 6:147: "de verkrijger en diens rechtsopvolgers". Elke schakel is een overgang sinds het verweer ontstond: het verweer met wat díe verkrijger ervan wist, en of het papier volgens art. 3:93 overging. Kon de schuldenaar het tegen een van hen niet voeren, dan ook niet tegen wie daarna komt.
Leeskeuze: dat geldt ook als een latere verkrijger het verweer wel kende, want hij is rechtsopvolger. -/
@[artikel "6:146" 1, artikel "6:147"]
def art6_146_inKeten (schakels : List (Verweermiddel × Bool)) : Bool := schakels.all fun (v, papier) => v.tegenwerpbaar papier

/-- **Is een wissel eenmaal in handen van iemand die van niets wist, dan is het verweer voorgoed weg**, ook tegen een latere houder die het wel kende. Kende de eerste het en de tweede niet, dan is het bij de tweede weg. Alleen als elke houder het kende, blijft het staan. Een goedgelovige houder van een vals papier dekt zijn opvolgers net zo (art. 6:147). -/
theorem art6_146_rechtsopvolgers (eerder later : List (Verweermiddel × Bool)) (v : Verweermiddel) (h : v.tegenwerpbaar true = false) : art6_146_inKeten (eerder ++ (v, true) :: later) = false ∧
    art6_146_inKeten [(.uitVerhouding false false, true), (.uitVerhouding true false, true)] = false ∧ art6_146_inKeten [(.uitVerhouding true false, true), (.uitVerhouding false false, true)] = false ∧
    art6_146_inKeten [(.uitVerhouding true false, true), (.uitVerhouding true false, true)] = true ∧ art6_146_inKeten [(.valsOfTegenWil true {}, true), (.valsOfTegenWil true { redenTotTwijfel := true }, true)] = false := by
  refine ⟨by simp [art6_146_inKeten, h], by decide, by decide, by decide, by decide⟩

/-! ## Vernietigen en ontbinden na de overgang (art. 6:149) -/

/-- Wie de schuldenaar bij vernietiging of ontbinding tegenover zich vindt. -/
@[artikel "6:149" 1, artikel "6:149" 2]
inductive Tegenpartij where
  | oorspronkelijkeSchuldeiser
  | nieuweSchuldeiser
  deriving DecidableEq, Repr

/-- Art. 6:149: tot wie de schuldenaar zich richt en aan wie hij het daarna zo spoedig mogelijk meedeelt. Zolang de vordering tot vernietiging of ontbinding niet is verjaard, oefent hij zijn bevoegdheid uit tegen de oorspronkelijke schuldeiser; daarna
kan hij de grond nog als verweer inroepen tegen de nieuwe. `none`: geen mededeling, omdat de vernietiging of ontbinding de nieuwe schuldeiser niet kan worden tegengeworpen. -/
@[artikel "6:149" 1, artikel "6:149" 2]
def art6_149_wegen (verjaard tegenwerpbaar : Bool) : Tegenpartij × Option Tegenpartij :=
  if verjaard then (.nieuweSchuldeiser, some .oorspronkelijkeSchuldeiser) else (.oorspronkelijkeSchuldeiser, if tegenwerpbaar then some .nieuweSchuldeiser else none)

/-- Art. 6:149 lid 1 en 3: geldt dit? Bij overgang onder bijzondere titel, en bij een beperkt recht op de vordering na mededeling aan de schuldenaar. -/
@[artikel "6:149" 1, artikel "6:149" 3]
def art6_149_geldt (overgangBijzondereTitel beperktRechtMeegedeeld : Bool) : Bool := overgangBijzondereTitel || beperktRechtMeegedeeld

/-- **Vernietigen kan drie jaar, en alleen tegen wie de schuldenaar handelde; het verweer daarna gaat tegen wie nu geld vraagt.** De termijn is die van art. 3:52. -/
theorem art6_149_naDrieJaar (g : Vernietigingsgrond) (l op : Dag) (hl : g.laatsteDag = some l) (h : l < op) : (art6_149_wegen (isVerjaard g.laatsteDag op) true).1 = .nieuweSchuldeiser ∧
    (art6_149_wegen (isVerjaard g.laatsteDag l) true).1 = .oorspronkelijkeSchuldeiser ∧ (art6_149_wegen (isVerjaard g.laatsteDag l) true).2 = some .nieuweSchuldeiser ∧ (art6_149_wegen (isVerjaard g.laatsteDag l) false).2 = none := by
  simp [art6_149_wegen, isVerjaard, hl, h]

/-- **Een stil pandrecht verandert voor de schuldenaar niets**: zolang hem niets is meegedeeld, hoeft hij alleen met zijn eigen schuldeiser te rekenen. -/
theorem art6_149_lid3_stilPand : art6_149_geldt false false = false ∧ art6_149_geldt false true = true := by decide

/-! ## Subrogatie (art. 6:150–6:154) -/

/-- De gronden waarop een vordering bij wijze van subrogatie overgaat op een derde (art. 6:150). -/
@[artikel "6:150"]
inductive Subrogatiegrond where
  /-- a: zijn goed is voor de vordering uitgewonnen. -/
  | goedUitgewonnen
  /-- b: hij voldoet omdat zijn goed voor de vordering is verbonden. -/
  | eigenGoedVerbonden
  /-- c: hij voldoet om uitwinning van eens anders goed te voorkomen. `rechtOpGoedVerloren`: door de uitwinning zou zijn recht op dat goed verloren gaan; `eigenVorderingInGevaar`: of de voldoening van zijn eigen vordering kwam in gevaar. -/
  | uitwinningVoorkomen (rechtOpGoedVerloren eigenVorderingInGevaar : Bool)
  /-- d: een overeenkomst met de schuldenaar. `schuldeiserWistBijVoldoening`: de schuldeiser kende haar toen of was ingelicht. -/
  | overeenkomst (schuldeiserWistBijVoldoening : Bool)
  /-- Iemand betaalt zonder een van deze gronden. -/
  | geen
  deriving DecidableEq, Repr

@[artikel "6:150"]
def Subrogatiegrond.gaatOver : Subrogatiegrond → Bool
  | .goedUitgewonnen | .eigenGoedVerbonden => true
  | .uitwinningVoorkomen r v => r || v
  | .overeenkomst w => w
  | .geen => false

/-- Art. 6:150 en 6:151 lid 1: het bedrag dat op de derde overgaat: niet voor zover de schuld hem zelf aangaat in zijn verhouding tot de schuldenaar. -/
@[artikel "6:150", artikel "6:151" 1]
def Subrogatiegrond.overgegaan (g : Subrogatiegrond) (voldaan gaatHemAan : Nat) : Nat := if g.gaatOver then voldaan - gaatHemAan else 0

/-- Art. 6:151 lid 2: wat de derde kan halen bij een borg of een ander die geen schuldenaar is: ten hoogste wat de schuld die ander aangaat in zijn verhouding tot de schuldenaar. -/
@[artikel "6:151" 2]
def art6_151_lid2_opBorg (overgegaan gaatBorgAan : Nat) : Nat := min overgegaan gaatBorgAan

/-- **Een vriend die zomaar je schuld betaalt, komt niet in de plaats van de schuldeiser; een ouder die zijn huis verbond wel.** Een borg die gewoon borg staat, gaat de schuld niet aan, dus op hem is dan niets te verhalen. -/
theorem art6_150_vriend (s : Nat) : Subrogatiegrond.geen.overgegaan s 0 = 0 ∧ Subrogatiegrond.eigenGoedVerbonden.overgegaan s 0 = s ∧ (Subrogatiegrond.overeenkomst false).overgegaan s 0 = 0 ∧
    art6_151_lid2_opBorg (Subrogatiegrond.eigenGoedVerbonden.overgegaan s 0) 0 = 0 := by simp [Subrogatiegrond.overgegaan, Subrogatiegrond.gaatOver, art6_151_lid2_opBorg]

/-- **Derden en hoofdelijke schuldenaren worden gelijk behandeld**: ook bij art. 6:12 gaat alleen over wat iemand boven zijn eigen deel betaalt, en hoogstens het deel van de ander. -/
theorem art6_151_alsArt6_12 (voldaan eigen ander : Nat) : art6_151_lid2_opBorg (Subrogatiegrond.goedUitgewonnen.overgegaan voldaan eigen) ander = art6_12_subrogatie voldaan eigen ander := rfl

/-- Iemand die net als de gesubrogeerde aansprakelijk was zonder schuldenaar te zijn (art. 6:152). -/
@[artikel "6:152" 1, artikel "6:152" 2]
structure MedeZekerheidsgever where
  /-- Waarvoor hij bij de voldoening jegens de schuldeiser aansprakelijk was. -/
  aansprakelijk : Nat
  /-- Wat de schuldeiser toen op hem had kunnen verhalen. -/
  verhaalbaar : Nat
  deriving DecidableEq, Repr

/-- Art. 6:152 lid 1 en 2: het deel dat onverhaalbaar bleef, omgeslagen naar aansprakelijkheid over de gesubrogeerde en de anderen. Uitkomst: wat hij van elke ander kan vorderen. -/
@[artikel "6:152" 1, artikel "6:152" 2]
def art6_152_omslag (onvoldaan eigenAansprakelijk : Nat) (anderen : List MedeZekerheidsgever) : List Nat :=
  let delen := (evenredig onvoldaan (eigenAansprakelijk :: anderen.map (·.aansprakelijk))).tail
  List.zipWith (fun d a => min d a.verhaalbaar) delen anderen

/-- **Twee zekerheidsgevers delen het verlies naar het bedrag waarvoor zij instonden**, en niemand betaalt meer dan de schuldeiser bij hem had kunnen halen. -/
theorem art6_152_delen : art6_152_omslag 90000 100000 [⟨50000, 50000⟩] = [30000] ∧ art6_152_omslag 90000 100000 [⟨50000, 20000⟩] = [20000] := by decide

/-- De omslag levert van een ander nooit meer op dan wat daar te halen was. -/
theorem art6_152_lid2_hoogstens (o e : Nat) (l : List MedeZekerheidsgever) (i : Nat) (x : Nat) (a : MedeZekerheidsgever) (hx : (art6_152_omslag o e l)[i]? = some x) (ha : l[i]? = some a) : x ≤ a.verhaalbaar := by
  simp only [art6_152_omslag, List.getElem?_zipWith, ha] at hx
  split at hx
  · simp_all; omega
  · cases hx

/-- Art. 6:152 lid 3: ieder die bijdroeg, kan het bijgedragene later alsnog terugvragen van wie eerst geen verhaal bood. Uitkomst: wat er per persoon nog openstaat, na wat al is teruggehaald. -/
@[artikel "6:152" 3]
def art6_152_lid3_terug (bijgedragen teruggehaald : List Nat) : List Nat := List.zipWith (· - ·) bijgedragen teruggehaald

/-- **De omslag scheldt de schuldenaar niets kwijt**: wat de een van de ander kreeg, kan die ander later nog bij de schuldenaar halen. -/
theorem art6_152_lid3_later : art6_152_lid3_terug (art6_152_omslag 90000 100000 [⟨50000, 50000⟩]) [0] = [30000] ∧ art6_152_lid3_terug (art6_152_omslag 90000 100000 [⟨50000, 50000⟩]) [30000] = [0] := by decide

/-- Art. 6:153: bij subrogatie gaat bedongen rente alleen over voor het tijdvak na de overgang. Anders dan bij art. 6:142 telt het tijdvak, niet de dag waarop de rente opeisbaar wordt. Rente over de dagen `van` tot en met `tot`, die dag voor dag loopt. -/
@[artikel "6:153"]
def art6_153_rente (rente : Nat) (van tot overgang : Dag) : Nat := rente * (tot - max overgang (van - 1)) / (tot + 1 - van)

/-- **Wie de vordering koopt, krijgt de hele lopende rentetermijn; wie door betaling wordt gesubrogeerd alleen het deel na zijn betaling.** Rente over honderd dagen, overgang na dertig dagen. -/
theorem art6_153_verschilMetKoop : (Nevenrecht.bedongenRente 100).gaatMee 30 = true ∧ art6_153_rente 10000 1 100 30 = 7000 ∧ art6_153_rente 10000 1 100 0 = 10000 ∧ art6_153_rente 10000 1 100 100 = 0 := by decide

/-- Art. 6:154: schendt de schuldeiser zijn plicht tegenover wie gesubrogeerd zal worden? Hij onthoudt zich van elke gedraging die ten koste van deze afbreuk doet aan de rechten waarin hij mag verwachten te treden. `gaatOver`: het bedrag dat "zo hij de vordering voldoet" op hem overgaat, volgens art. 6:150 en 6:151 lid 1 (`Subrogatiegrond.overgegaan`) of bij een borg of hoofdelijk schuldenaar volgens art. 6:12 (`art6_12_subrogatie`). -/
@[artikel "6:154"]
def art6_154_geschonden (gaatOver : Nat) (doetAfbreuk mochtRechtVerwachten : Bool) : Bool := decide (0 < gaatOver) && doetAfbreuk && mochtRechtVerwachten

/-- **De bank mag het pand van de schuldenaar niet weggeven als de derde die zijn huis verbond daarop mocht rekenen.** Tegenover wie nooit in haar plaats zou treden, of wie de hele schuld zelf aangaat, heeft zij die plicht niet. -/
theorem art6_154_pandVrijgegeven : let gaatOver (g : Subrogatiegrond) (eigen : Nat) := g.overgegaan 1000 eigen
    art6_154_geschonden (gaatOver .eigenGoedVerbonden 0) true true = true ∧ art6_154_geschonden (gaatOver .geen 0) true true = false ∧ art6_154_geschonden (gaatOver .eigenGoedVerbonden 1000) true true = false ∧
    art6_154_geschonden (gaatOver .eigenGoedVerbonden 0) true false = false ∧ art6_154_geschonden (gaatOver .eigenGoedVerbonden 0) false true = false := by decide

/-- **Een onbekwame kan zich verweren zodra de koper het wist, het op het papier stond of in het register**; één daarvan is genoeg. -/
theorem art6_146_lid2_eenIsGenoeg (b k r : Bool) : (Verweermiddel.onbekwaamOfOnbevoegd b k r).tegenwerpbaar true = false ↔ b = false ∧ k = false ∧ r = false := by cases b <;> cases k <;> cases r <;> decide

/-- **Een huurder die de hypotheek van zijn verhuurder betaalt om niet op straat te staan, wordt gesubrogeerd; een schuldeiser die zijn eigen vordering redt ook.** Wie niets te verliezen heeft niet (art. 6:150 onder c). -/
theorem art6_150_c_huurder (s : Nat) : (Subrogatiegrond.uitwinningVoorkomen true false).overgegaan s 0 = s ∧ (Subrogatiegrond.uitwinningVoorkomen false true).overgegaan s 0 = s ∧ (Subrogatiegrond.uitwinningVoorkomen false false).overgegaan s 0 = 0 := by
  simp [Subrogatiegrond.overgegaan, Subrogatiegrond.gaatOver]

/-- **De rente van de hele termijn gaat alleen mee als de overgang voor de eerste dag ligt.** Een termijn van honderd dagen vanaf dag 11, overgang op dag 10 of op dag 11. -/
theorem art6_153_eersteDag : art6_153_rente 10000 11 110 10 = 10000 ∧ art6_153_rente 10000 11 110 11 = 9900 ∧ art6_153_rente 10000 11 110 0 = 10000 := by decide

end Wetgeving.BurgerlijkWetboek
