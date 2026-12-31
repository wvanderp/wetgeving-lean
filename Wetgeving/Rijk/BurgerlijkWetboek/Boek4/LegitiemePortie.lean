import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.AndereWettelijkeRechten
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.Versterf

/-!
# Burgerlijk Wetboek Boek 4, titel 4, afdeling 3: hoe groot de legitieme portie is (art. 4:63–4:78)

Bron: BWBR0002761, toestand 1 juli 2025.
<https://wetten.overheid.nl/BWBR0002761/2025-07-01>

Een kind kan altijd de helft van zijn deel in geld opeisen, wat er ook in het testament staat. Hoe het die vordering geldend maakt
(art. 4:79–4:92), staat in `LegitiemeVordering.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater maandenLater)

/-! ## Wie legitimaris is en voor welk deel (art. 4:63 en 4:64) -/

/-- Een mogelijke legitimaris (art. 4:63). -/
@[artikel "4:63" 1, artikel "4:63" 2, artikel "4:63" 3]
structure Legitimaris where
  /-- Een afstammeling die de wet als erfgenaam roept. -/
  afstammeling : Bool
  /-- Leeg: uit eigen hoofde geroepen. Anders waarom ieder wegviel die tussen hem en de erflater staat, zoals zijn vader en zijn grootvader. -/
  plaatsvervullingVoor : List Wegvalgrond := []
  verworpen : Bool := false
  /-- Bij de verwerping verklaarde hij tevens dat hij zijn legitieme wil. -/
  bijVerwerpingVoorbehouden : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:63 lid 2 en 3: heeft hij recht op een legitieme portie? Plaatsvervulling telt alleen voor wie niet meer bestaat of onwaardig is. -/
@[artikel "4:63" 1, artikel "4:63" 2, artikel "4:63" 3]
def Legitimaris.heeftRecht (l : Legitimaris) : Bool :=
  l.afstammeling && l.plaatsvervullingVoor.all (fun g => g == .bestaatNietMeer || g == .onwaardig) && (!l.verworpen || l.bijVerwerpingVoorbehouden)

/-- **Is de zoon onterfd, dan erven zijn kinderen wel in zijn plaats, maar een legitieme portie hebben zij niet**: die heeft de zoon zelf. Was hij overleden, dan gaat ook de legitieme naar hen over. Een achterkleinkind heeft haar niet als een van zijn voorgangers is onterfd. -/
theorem art4_63_kleinkind : (Stamtak.tak "zoon" (some .onterfd) [.tak "kleinkind" none []]).erft 1 = true ∧ ({ afstammeling := true, plaatsvervullingVoor := [.onterfd] } : Legitimaris).heeftRecht = false ∧
    ({ afstammeling := true } : Legitimaris).heeftRecht = true ∧ ({ afstammeling := true, plaatsvervullingVoor := [.bestaatNietMeer] } : Legitimaris).heeftRecht = true ∧
    ({ afstammeling := true, plaatsvervullingVoor := [.bestaatNietMeer, .onwaardig] } : Legitimaris).heeftRecht = true ∧ ({ afstammeling := true, plaatsvervullingVoor := [.bestaatNietMeer, .onterfd] } : Legitimaris).heeftRecht = false := by decide +kernel

/-- **Wie verwerpt zonder iets te zeggen, verliest ook zijn legitieme.** Een ouder of echtgenoot heeft er nooit recht op. -/
theorem art4_63_verwerpen (o : List Wegvalgrond) (b : Bool) : ({ afstammeling := true, verworpen := true } : Legitimaris).heeftRecht = false ∧
    ({ afstammeling := true, verworpen := true, bijVerwerpingVoorbehouden := true } : Legitimaris).heeftRecht = true ∧ (Legitimaris.mk false o b b).heeftRecht = false := by
  refine ⟨by decide, by decide, by simp [Legitimaris.heeftRecht]⟩

/-- Art. 4:64 lid 1: het aantal achtergelaten personen van art. 4:10 lid 1 onder a: de niet van tafel en bed gescheiden echtgenoot en de kinderen. Een vooroverleden kind met afstammelingen telt als één (lid 2). -/
@[artikel "4:64" 1, artikel "4:64" 2]
def art4_64_aantal (echtgenoot : Bool) (levendeKinderen overledenKinderenMetAfstammelingen : Nat) : Nat := (if echtgenoot then 1 else 0) + levendeKinderen + overledenKinderenMetAfstammelingen

/-- Art. 4:64 lid 1: de legitieme portie van een kind: de helft van de berekeningswaarde, gedeeld door dat aantal. -/
@[artikel "4:64" 1]
def art4_64_portie (waarde aantal : Nat) : Nat := waarde / 2 / aantal

/-- Art. 4:64 lid 2: het deel van een kleinkind of verdere afstammeling in de portie van het overleden kind. `delers`: over hoeveel staken de portie in elke generatie wordt verdeeld, de hoogste eerst. -/
@[artikel "4:64" 2]
def art4_64_kleinkind (waarde aantal : Nat) (delers : List Nat) : Nat := delers.foldl (· / ·) (art4_64_portie waarde aantal)

/-- **Bij een weduwe en twee kinderen is de legitieme een zesde.** Van € 360.000 kan een onterfde dochter € 60.000 vragen; is zij overleden, dan haar twee kinderen ieder € 30.000. Leeft een van die twee ook niet meer, dan krijgen diens twee kinderen ieder € 15.000. -/
theorem art4_64_zesde : art4_64_portie 360000 (art4_64_aantal true 2 0) = 60000 ∧ art4_64_kleinkind 360000 (art4_64_aantal true 1 1) [2] = 30000 ∧ art4_64_kleinkind 360000 (art4_64_aantal true 1 1) [2, 2] = 15000 := by decide

/-- **De legitieme porties van alle kinderen samen zijn nooit meer dan de helft**, zodat de erflater over de andere helft altijd vrij kan beschikken. -/
theorem art4_64_helftVrij (w k d : Nat) (e : Bool) : (k + d) * art4_64_portie w (art4_64_aantal e k d) ≤ w / 2 := by
  have h : k + d ≤ art4_64_aantal e k d := by cases e <;> simp [art4_64_aantal] <;> omega
  exact Nat.le_trans (Nat.mul_le_mul_right _ h) (Nat.mul_div_le _ _)

/-! ## Giften (art. 4:66–4:69) -/

/-- Hoe een gift in elkaar zit, voor de waardering (art. 4:66). -/
@[artikel "4:66" 1, artikel "4:66" 2, artikel "4:66" 3]
inductive Giftvorm where
  /-- Een gewone gift, met de waarde op het tijdstip van de prestatie. -/
  | gewoon (bijPrestatie : Nat)
  /-- Lid 2: het genot voorbehouden tot het overlijden, of een voordeel dat pas daarna ten volle wordt genoten; de waarde na het overlijden. -/
  | genotNaOverlijden (naOverlijden : Nat)
  /-- Lid 2: beloofd maar bij het overlijden nog niet verricht; `uitNalatenschap`: tot waar de nalatenschap toereikend is. -/
  | nietVerricht (naOverlijden uitNalatenschap : Nat)
  /-- Lid 2: aanwijzing als begunstigde bij een sommenverzekering; de waarde volgens art. 7:188 lid 2 en 3 (`Begunstiging.waardeGift`). -/
  | verzekering (volgens7_188 : Nat)
  /-- Lid 3: een goed tegen een recht dat aan het leven van de erflater hangt, zoals een lijfrente. `genotVanGoed`: het deel van de tegenprestatie dat bestond in genot van dat goed zelf. -/
  | tegenRechtOpLeven (goed tegenprestatie genotVanGoed : Nat)
  deriving DecidableEq, Repr

/-- Art. 4:66: de waarde van een gift. Dat de erflater had kunnen herroepen, telt niet. -/
@[artikel "4:66" 1, artikel "4:66" 2, artikel "4:66" 3]
def Giftvorm.waarde : Giftvorm → Nat
  | .gewoon w | .genotNaOverlijden w | .verzekering w => w
  | .nietVerricht w u => min w u
  | .tegenRechtOpLeven g t v => g - (t - v)

/-- **Wie het huis aan een kind geeft maar er zelf blijft wonen, geeft de waarde bij zijn dood weg.** Verkoopt hij het voor een woonrecht, dan telt dat woonrecht niet als tegenprestatie; een maandelijkse uitkering wel. -/
theorem art4_66_woonrecht : (Giftvorm.tegenRechtOpLeven 300000 120000 120000).waarde = 300000 ∧ (Giftvorm.tegenRechtOpLeven 300000 120000 0).waarde = 180000 ∧
    (Giftvorm.genotNaOverlijden 400000).waarde = 400000 ∧ (Giftvorm.nietVerricht 10000 4000).waarde = 4000 := by decide

/-- Art. 4:66 lid 2, tweede zin: het deel van een nog niet verrichte prestatie waarvoor de nalatenschap niet toereikend is. Met dat deel wordt geen rekening gehouden, bij de gift niet en bij de schuld die eruit ontstond ook niet. -/
@[artikel "4:66" 2]
def Giftvorm.ontoereikend : Giftvorm → Nat
  | .nietVerricht w u => w - u
  | _ => 0

/-- Waarom een gift (deels) niet als gift telt (art. 4:69 lid 1). -/
@[artikel "4:69" 1]
inductive Giftkarakter where
  | gewoon
  /-- a: aan iemand voor wiens onderhoud de erflater moreel moest zorgen. `uitvloeisel`: het bedrag dat daaruit voortvloeit; `passendBijMiddelen`: het bedrag dat in overeenstemming was met zijn inkomen en vermogen. -/
  | morelePlicht (uitvloeisel passendBijMiddelen : Nat)
  /-- b: een gebruikelijke gift; `bovenmatig`: het bedrag dat te veel was. -/
  | gebruikelijk (bovenmatig : Nat)
  deriving DecidableEq, Repr

/-- Art. 4:69 lid 1: welk deel van een gift van deze waarde niet als gift wordt beschouwd ("voor zover"). -/
@[artikel "4:69" 1]
def Giftkarakter.geenGift (waarde : Nat) : Giftkarakter → Nat
  | .gewoon => 0
  | .morelePlicht u passend => min waarde (min u passend)
  | .gebruikelijk teVeel => waarde - teVeel

/-- Een gift van de erflater, met wat art. 4:7, 4:67, 4:68 en 4:69 ervan willen weten. -/
@[artikel "4:67", artikel "4:68", artikel "4:69" 1, artikel "4:69" 2]
structure Gift where
  vorm : Giftvorm
  /-- De dag van de prestatie. -/
  prestatie : Dag
  /-- Art. 4:67 onder a: kennelijk gedaan en aanvaard met het vooruitzicht dat legitimarissen worden benadeeld. -/
  kennelijkBenadelend : Bool := false
  /-- Onder b: altijd herroepbaar geweest, of bij de gift voor inkorting vatbaar verklaard. -/
  herroepbaarOfInkortbaar : Bool := false
  /-- Onder d: aan een afstammeling die zelf legitimaris is, of van wie een afstammeling dat is. -/
  aanLegitimaireTak : Bool := false
  /-- Art. 4:68: aan de echtgenoot; het deel dat hem door de gemeenschap of een verrekenbeding niet verrijkte. -/
  zonderVerrijking : Nat := 0
  /-- Art. 4:69 lid 1. -/
  karakter : Giftkarakter := .gewoon
  /-- Art. 4:7 lid 1 onder i: er ontstond een schuld van de nalatenschap uit, omdat zij als legaat geldt (art. 4:126). Bij een polis is dat niet zo: daar betaalt de verzekeraar. -/
  alsLegaat : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:67 onder c: is het een voordeel dat pas na het overlijden ten volle wordt genoten? Leeskeuze: ook een huis tegen een woonrecht voor het leven, en een prestatie die bij het overlijden nog moest worden verricht; die laatste noemt art. 4:66 lid 2 in één adem met de andere. -/
@[artikel "4:67"]
def Giftvorm.naDeDood : Giftvorm → Bool
  | .genotNaOverlijden _ | .verzekering _ | .nietVerricht .. => true
  | .tegenRechtOpLeven _ _ genot => decide (0 < genot)
  | .gewoon _ => false

/-- Art. 4:66, 4:68 en 4:69: de waarde die in deze afdeling als gift telt. Verrijkte de gift de echtgenoot maar voor een deel, dan geldt art. 4:69 naar evenredigheid voor dat deel. De uitzondering voor passende en gebruikelijke giften geldt niet voor giften waaruit een schuld onder i ontstond (art. 4:69 lid 2). -/
@[artikel "4:66" 1, artikel "4:68", artikel "4:69" 1, artikel "4:69" 2]
def Gift.waarde (g : Gift) : Nat :=
  let verrijking := g.vorm.waarde - g.zonderVerrijking
  verrijking - if g.alsLegaat then 0 else g.karakter.geenGift g.vorm.waarde * verrijking / g.vorm.waarde

/-- Art. 4:67: hoort de gift bij een van de groepen die bij de legitieme meetellen? -/
@[artikel "4:67"]
def Gift.inAanmerking (g : Gift) (overleden : Dag) : Bool :=
  g.kennelijkBenadelend || g.herroepbaarOfInkortbaar || g.vorm.naDeDood || g.aanLegitimaireTak || decide (overleden ≤ jarenLater g.prestatie 5)

/-- **Een gewone gift aan een vriend telt vijf jaar mee, een gift aan een kind zonder grens in de tijd.** -/
theorem art4_67_vijfJaar : let g : Gift := { vorm := .gewoon 50000, prestatie := Datum.nr ⟨2020, 4, 1⟩ }
    g.inAanmerking (Datum.nr ⟨2025, 4, 1⟩) = true ∧ g.inAanmerking (Datum.nr ⟨2025, 4, 2⟩) = false ∧ { g with aanLegitimaireTak := true }.inAanmerking (Datum.nr ⟨2060, 1, 1⟩) = true := by decide +kernel

/-- **Verjaardagscadeaus tellen nooit mee, hoe kort voor het overlijden ook, maar wat bovenmatig was wel**: van een cadeau van € 1.000 waar € 200 gewoon was, telt € 800. Dat geldt ook voor onderhoud uit een morele plicht, voor zover hij het zich kon veroorloven. -/
theorem art4_69_verjaardag (g : Gift) (hl : g.alsLegaat = false) : { g with karakter := .gebruikelijk 0 }.waarde = 0 ∧
    ({ vorm := .gewoon 1000, prestatie := 0, karakter := .gebruikelijk 800 } : Gift).waarde = 800 ∧ ({ vorm := .gewoon 1000, prestatie := 0, karakter := .morelePlicht 700 900 } : Gift).waarde = 300 ∧
    ({ vorm := .gewoon 1000, prestatie := 0, karakter := .morelePlicht 700 400 } : Gift).waarde = 600 ∧ ({ vorm := .gewoon 1000, prestatie := 0, zonderVerrijking := 600, karakter := .gebruikelijk 400 } : Gift).waarde = 160 ∧ ({ vorm := .gewoon 1000, prestatie := 0, karakter := .gebruikelijk 0, alsLegaat := true } : Gift).waarde = 1000 := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by decide⟩
  simp only [Gift.waarde, Giftkarakter.geenGift, hl, Nat.sub_zero, Bool.false_eq_true, ite_false]
  rcases Nat.eq_zero_or_pos g.vorm.waarde with h | h
  · simp [h]
  · rw [Nat.mul_div_cancel_left _ h]; exact Nat.sub_self _

/-- **Wie zijn vrouw geld geeft dat toch al van hen samen was, geeft niets weg**; verrijkte het haar voor twee vijfde, dan telt dat deel. -/
theorem art4_68_echtgenoot (w : Nat) (d : Dag) : ({ vorm := .gewoon w, prestatie := d, zonderVerrijking := w } : Gift).waarde = 0 ∧ ({ vorm := .gewoon 100000, prestatie := d, zonderVerrijking := 60000 } : Gift).waarde = 40000 := by
  refine ⟨by simp [Gift.waarde, Giftvorm.waarde, Giftkarakter.geenGift], ?_⟩
  show ({ vorm := .gewoon 100000, prestatie := 0, zonderVerrijking := 60000 } : Gift).waarde = 40000
  decide

/-- **Een huis dat vijftien jaar geleden aan een vriend ging tegen een woonrecht voor het leven, telt nog mee**, want het volle genot kwam pas bij de dood. -/
theorem art4_67_woonrecht : let g : Gift := { vorm := .tegenRechtOpLeven 300000 120000 120000, prestatie := Datum.nr ⟨2010, 1, 1⟩ }
    g.inAanmerking (Datum.nr ⟨2026, 1, 1⟩) = true ∧ g.waarde = 300000 ∧ { g with vorm := .tegenRechtOpLeven 300000 120000 0 }.inAanmerking (Datum.nr ⟨2026, 1, 1⟩) = false ∧ { g with vorm := .nietVerricht 5 5 }.inAanmerking (Datum.nr ⟨2026, 1, 1⟩) = true := by decide +kernel

/-! ## Waarover de portie wordt berekend (art. 4:65) -/

/-- Art. 4:65: de goederen, plus de giften die meetellen, min de schulden onder a, b, c en f. Giften waaruit een schuld onder i ontstond, blijven erbuiten: wat ervoor nodig is, zit nog in de goederen. Een toegezegde gift die de nalatenschap niet kan betalen, telt voor dat deel ook als schuld niet
(art. 4:66 lid 2); dat deel van de schuld onder a komt er daarom weer bij. -/
@[artikel "4:65", artikel "4:66" 2]
def Boedel.legitimaireMassa (b : Boedel) (giften : List Gift) (overleden : Dag) : Nat :=
  let mee := giften.filter fun g => g.inAanmerking overleden && !g.alsLegaat
  b.goederen + (mee.map (·.waarde)).sum + (mee.map (·.vorm.ontoereikend)).sum - b.schuldenVan [.vanErflater, .lijkbezorging, .vereffening, .wettelijkeRechten]

/-- **Wie € 10.000 belooft en maar € 4.000 nalaat, maakt de legitieme niet kleiner**: de belofte telt bij de giften en bij de schulden voor hetzelfde bedrag. -/
theorem art4_66_belofte (d o : Dag) : Boedel.legitimaireMassa { goederen := 4000, schulden := [(.vanErflater, 10000)] } [{ vorm := .nietVerricht 10000 4000, prestatie := d }] o = 4000 := by
  simp [Boedel.legitimaireMassa, Gift.inAanmerking, Giftvorm.naDeDood, Gift.waarde, Giftvorm.waarde, Giftvorm.ontoereikend, Giftkarakter.geenGift, Boedel.schuldenVan]

/-- **Alles vooraf weggeven helpt niet**: wie zijn vermogen van € 200.000 een jaar voor zijn dood aan een vriend schenkt, laat een lege boedel na, maar zijn enige kind kan € 100.000 vragen. Schulden gaan er wel af. -/
theorem art4_65_wegschenken : let g : Gift := { vorm := .gewoon 200000, prestatie := Datum.nr ⟨2025, 1, 1⟩ }
    art4_64_portie (Boedel.legitimaireMassa { goederen := 0 } [g] (Datum.nr ⟨2026, 1, 1⟩)) 1 = 100000 ∧
    Boedel.legitimaireMassa { goederen := 30000, schulden := [(.vanErflater, 10000), (.executele, 5000), (.legaat, 8000)] } [g] (Datum.nr ⟨2026, 1, 1⟩) = 220000 := by decide +kernel

/-- **Het loon van de executeur en de erfbelasting drukken de legitieme niet**, anders dan bij de som ineens van art. 4:37. -/
theorem art4_65_executeur (g n : Nat) (d : Dag) : Boedel.legitimaireMassa { goederen := g, schulden := [(.executele, n), (.belasting, n)] } [] d = g ∧
    Boedel.waardeVoorSommen { goederen := g, schulden := [(.executele, n), (.belasting, n)] } = g - (n + n) := by
  simp [Boedel.legitimaireMassa, Boedel.waardeVoorSommen, Boedel.na, Boedel.schuldenVan]

/-! ## Wat ervan afgaat (art. 4:70–4:76) -/

/-- Art. 4:70 lid 1 en 3: de giften aan de legitimaris zelf, hoe lang geleden ook, en wat hij krijgt "of kan verkrijgen" uit een sommenverzekering die de erflater uit een morele plicht sloot en die door zijn overlijden uitkeert (geen pensioen). Wie de uitkering weigert, ziet haar er dus toch afgaan. -/
@[artikel "4:70" 1, artikel "4:70" 3]
def art4_70_aftrek (giftenAanHem : List Gift) (verzekeringUitNatuurlijkeVerbintenis : Nat) (isPensioen : Bool) : Nat :=
  (giftenAanHem.map (·.waarde)).sum + if isPensioen then 0 else verzekeringUitNatuurlijkeVerbintenis

/-- Art. 4:70 lid 2: giften aan een overleden of onwaardig kind gaan van de porties van zijn afstammelingen af, naar evenredigheid. -/
@[artikel "4:70" 2]
def art4_70_lid2 (giftAanOuder : Nat) (portiesVanStaak : List Nat) : List Nat := evenredig giftAanOuder portiesVanStaak

/-- **Een kind dat zijn deel al bij leven kreeg, kan niet nog eens de legitieme vragen**; kleinkinderen krijgen de gift aan hun overleden vader voor de voeten geworpen. Een pensioen telt niet mee. -/
theorem art4_70_alGekregen : art4_70_aftrek [{ vorm := .gewoon 60000, prestatie := 0 }] 0 false = 60000 ∧ art4_70_aftrek [] 40000 true = 0 ∧ art4_70_aftrek [] 40000 false = 40000 ∧
    art4_70_lid2 60000 [30000, 30000] = [30000, 30000] := by decide

/-- De laatste dag van een termijn in maanden uit deze afdeling. Art. 4:77: de kantonrechter kan de termijnen van art. 4:72, 4:73, 4:74 lid 2 en 3 en 4:75 lid 2 en 4 om bijzondere omstandigheden verlengen, ook achteraf; korter maken kan hij ze niet. De maand van art. 4:75 lid 3 noemt art. 4:77 niet. -/
@[artikel "4:77"]
def legitiemetermijn (begin' : Dag) (maanden : Nat) (verlengdTot : Option Dag := none) : Option Dag := (AlgemeneTermijnenwet.einddag begin' (.maanden maanden)).map fun e => max e (verlengdTot.getD e)

/-- Wat er op een legaat aan de legitimaris drukt (art. 4:73). -/
@[artikel "4:73" 1, artikel "4:73" 2]
structure Legaatbezwaren where
  /-- a: gemaakt onder een voorwaarde, een last of een bewind. -/
  voorwaardeLastOfBewind : Bool := false
  /-- b: met sublegaten te zijnen laste die tot iets anders verplichten dan geld. -/
  lastigeSublegaten : Bool := false
  /-- c: wanneer het opeisbaar wordt. -/
  opeisbaarOp : Option Dag := none
  /-- c: hij is mede-erfgenaam, en het wordt pas na de verdeling opeisbaar. -/
  medeErfgenaamNaVerdeling : Bool := false
  /-- d: het komt ten laste van erfgenamen wier erfdelen ervoor ontoereikend zijn. -/
  erfdelenOntoereikend : Bool := false
  /-- Lid 2: de bevoegdheid van art. 4:125 lid 2 is hem ontzegd. -/
  geenOpschorting : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:73 lid 1 onder c: wordt het te laat opeisbaar: later dan zes maanden na het overlijden? Een gewoon geldlegaat is dat zodra de zes maanden om zijn (art. 4:125 lid 1), en dus niet te laat. -/
@[artikel "4:73" 1]
def Legaatbezwaren.teLaatOpeisbaar (l : Legaatbezwaren) (overleden : Dag) : Bool := l.opeisbaarOp.any (maandenLater overleden 6 + 1 < ·) || l.medeErfgenaamNaVerdeling

/-- Art. 4:73: is er een bezwaar dat vrij verwerpen toelaat? -/
@[artikel "4:73" 1, artikel "4:73" 2]
def Legaatbezwaren.bezwaard (l : Legaatbezwaren) (overleden : Dag) : Bool := l.voorwaardeLastOfBewind || l.lastigeSublegaten || l.teLaatOpeisbaar overleden || l.erfdelenOntoereikend || l.geenOpschorting

/-- Waarom de erflater in termijnen laat betalen (art. 4:74 lid 1): wat in de uiterste wil is vermeld. -/
@[artikel "4:74" 1]
inductive Termijnengrond where
  | geen
  /-- Anders wordt de voortzetting van een beroep of bedrijf van de erflater in ernstige mate bemoeilijkt. -/
  | bedrijfVanErflater
  /-- Hetzelfde voor de onderneming van een nv of bv. -/
  | vennootschap (erflaterBestuurder meerderheidMetMedebestuurders : Bool)
  /-- Een andere reden, bijvoorbeeld het bedrijf van een ander. -/
  | anders
  deriving DecidableEq, Repr

/-- Art. 4:74 lid 1: telt de vermelde grond? -/
@[artikel "4:74" 1]
def Termijnengrond.telt : Termijnengrond → Bool
  | .bedrijfVanErflater => true
  | .vennootschap b m => b && m
  | .geen | .anders => false

/-- Wat de erflater een legitimaris naliet, met de bezwaren die verwerpen zonder nadeel mogelijk maken (art. 4:72–4:75). -/
@[artikel "4:72", artikel "4:73" 1, artikel "4:73" 2, artikel "4:74" 1, artikel "4:75" 1]
inductive Nagelaten where
  /-- Een erfdeel. `bezwaard`: onder een voorwaarde, last of bewind; `lastigeLegaten`: met legaten te zijnen laste die tot iets anders verplichten dan geld of goederen van de nalatenschap. -/
  | erfdeel (bezwaard lastigeLegaten : Bool)
  /-- Een legaat van een bepaalde geldsom of van goederen der nalatenschap die geen vordering zijn. -/
  | legaat (bezwaren : Legaatbezwaren)
  /-- Een ander legaat, bijvoorbeeld een vordering of een goed dat niet in de nalatenschap zit. -/
  | anderLegaat
  /-- Een geldlegaat in termijnen; de waarde die ervan afgaat, is de contante waarde (`Nagelaten.aftrek` krijgt die als invoer). -/
  | termijnen (grond : Termijnengrond) (bezwaren : Legaatbezwaren)
  /-- Onder bewind op een vermelde grond: ongeschikt of onmachtig tot beheer, of de schuldeisers zouden het krijgen. Leeskeuze: een voorwaarde of last ernaast maakt verwerpen dan ook niet vrij, want art. 4:75 lid 1 zegt "ook bij verwerping". -/
  | bewindMetGrond
  deriving DecidableEq, Repr

/-- Art. 4:72–4:75: kan hij verwerpen zonder dat de waarde van zijn legitieme afgaat? Termijnen zonder een grond die telt, zijn een gewoon geldlegaat van art. 4:73. -/
@[artikel "4:72", artikel "4:73" 1, artikel "4:73" 2, artikel "4:74" 1, artikel "4:75" 1]
def Nagelaten.vrijTeVerwerpen (overleden : Dag) : Nagelaten → Bool
  | .erfdeel bezwaard lastig => bezwaard || lastig
  | .legaat b => b.bezwaard overleden
  | .anderLegaat => true
  | .termijnen grond b => !grond.telt && b.bezwaard overleden
  | .bewindMetGrond => false

/-- Moet de vrije verwerping binnen drie maanden? Bij een ander legaat noemt de wet geen termijn. -/
@[artikel "4:72", artikel "4:73" 1]
def Nagelaten.termijnGeldt : Nagelaten → Bool
  | .anderLegaat => false
  | _ => true

/-- De zekerheid die een legitimaris bij een legaat in termijnen vraagt (art. 4:74 lid 3). -/
@[artikel "4:74" 3]
structure Termijnenzekerheid where
  verzochtOp : Dag
  /-- De kantonrechter beval haar, met deze laatste dag. -/
  bevolenTot : Option Dag := none
  gesteldOp : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 4:74 lid 3: bleef de bevolen zekerheid uit, na een verzoek binnen drie maanden na het overlijden? -/
@[artikel "4:74" 3, artikel "4:77"]
def Termijnenzekerheid.uitgebleven (z : Termijnenzekerheid) (overleden op : Dag) (verlengdTot : Option Dag := none) : Bool :=
  (legitiemetermijn overleden 3 verlengdTot).any (z.verzochtOp ≤ ·) && z.bevolenTot.any fun t => decide (t < op) && !z.gesteldOp.any (· ≤ t)

/-- Art. 4:71–4:75: wat er van de legitieme afgaat. `verworpen`: de dag van verwerping; `none` als hij aanvaardt en het dus krijgt (art. 4:71). `verlengdTot`: de kantonrechter verlengde de termijn (art. 4:77). Bleef bij termijnen de bevolen zekerheid uit, dan kan hij "alsnog" verwerpen zonder aftrek. -/
@[artikel "4:71", artikel "4:72", artikel "4:73" 1, artikel "4:73" 2, artikel "4:74" 1, artikel "4:74" 3, artikel "4:75" 1, artikel "4:77"]
def Nagelaten.aftrek (n : Nagelaten) (waarde : Nat) (overleden : Dag) (verworpen : Option Dag) (verlengdTot : Option Dag := none) (zekerheid : Option Termijnenzekerheid := none) : Nat := match verworpen with
  | none => waarde
  | some d =>
    let vrij := n.vrijTeVerwerpen overleden && (!n.termijnGeldt || (legitiemetermijn overleden 3 verlengdTot).any (d ≤ ·))
    let geenZekerheid := match n with
      | .termijnen .. => zekerheid.any (·.uitgebleven overleden d verlengdTot)
      | _ => false
    if vrij || geenZekerheid then 0 else waarde

/-- **Een kind dat een gewoon erfdeel weigert om geld te kunnen eisen, krijgt minder of niets; zit er een bewind op, dan mag het binnen drie maanden wel.** Een maand te laat kan alleen de kantonrechter nog helpen. -/
theorem art4_72_bewind : let d := Datum.nr ⟨2026, 1, 12⟩
    (Nagelaten.erfdeel false false).aftrek 80000 d (some (Datum.nr ⟨2026, 2, 1⟩)) = 80000 ∧ (Nagelaten.erfdeel true false).aftrek 80000 d (some (Datum.nr ⟨2026, 4, 13⟩)) = 0 ∧
    (Nagelaten.erfdeel true false).aftrek 80000 d (some (Datum.nr ⟨2026, 5, 13⟩)) = 80000 ∧ (Nagelaten.erfdeel true false).aftrek 80000 d (some (Datum.nr ⟨2026, 5, 13⟩)) (some (Datum.nr ⟨2026, 6, 1⟩)) = 0 := by decide +kernel

/-- **Eén zin in het testament maakt het verschil**: staat erbij waarom het bewind nodig is, dan helpt verwerpen niet meer. Wie aanvaardt, ziet altijd de waarde eraf gaan. -/
theorem art4_75_grond (w : Nat) (o : Dag) (v : Dag) (t : Option Dag) (n : Nagelaten) (z : Option Termijnenzekerheid) (b : Legaatbezwaren) : Nagelaten.bewindMetGrond.aftrek w o (some v) t z = w ∧ n.aftrek w o none t z = w ∧ (Nagelaten.termijnen .bedrijfVanErflater b).aftrek w o (some v) t = w := by
  simp [Nagelaten.aftrek, Nagelaten.vrijTeVerwerpen, Termijnengrond.telt]

/-- **Alleen het eigen bedrijf van de erflater, of een vennootschap waarin hij als bestuurder met zijn medebestuurders de meerderheid had, is een grond voor termijnen**, niet het bedrijf van een ander. Zonder zo'n grond is het een gewoon legaat. -/
theorem art4_74_bedrijf (o : Dag) (g : Termijnengrond) : (Termijnengrond.vennootschap true true).telt = true ∧ (Termijnengrond.vennootschap true false).telt = false ∧ (Termijnengrond.vennootschap false true).telt = false ∧ Termijnengrond.anders.telt = false ∧
    (Nagelaten.termijnen .geen { voorwaardeLastOfBewind := true }).vrijTeVerwerpen o = true ∧ (Nagelaten.termijnen g {}).vrijTeVerwerpen o = false := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, by simp [Nagelaten.vrijTeVerwerpen, Legaatbezwaren.bezwaard, Legaatbezwaren.teLaatOpeisbaar]⟩

/-- **Geen borg, geen aftrek**: stelt de broer die het bedrijf voortzet de bevolen zekerheid niet op tijd, dan kan de zus het legaat alsnog verwerpen en haar hele legitieme vragen. Vroeg zij pas na drie maanden om zekerheid, dan niet. -/
theorem art4_74_zekerheid : let o := Datum.nr ⟨2026, 1, 12⟩; let n : Nagelaten := .termijnen .bedrijfVanErflater {}
    let z : Termijnenzekerheid := { verzochtOp := Datum.nr ⟨2026, 3, 1⟩, bevolenTot := some (Datum.nr ⟨2026, 8, 1⟩) }
    n.aftrek 80000 o (some (Datum.nr ⟨2026, 8, 2⟩)) none (some z) = 0 ∧ n.aftrek 80000 o (some (Datum.nr ⟨2026, 8, 1⟩)) none (some z) = 80000 ∧ n.aftrek 80000 o none none (some z) = 80000 ∧
    n.aftrek 80000 o (some (Datum.nr ⟨2026, 8, 2⟩)) none (some { z with gesteldOp := some (Datum.nr ⟨2026, 8, 1⟩) }) = 80000 ∧
    n.aftrek 80000 o (some (Datum.nr ⟨2026, 8, 2⟩)) none (some { z with verzochtOp := Datum.nr ⟨2026, 4, 14⟩ }) = 80000 ∧
    n.aftrek 80000 o (some (Datum.nr ⟨2026, 8, 2⟩)) (some (Datum.nr ⟨2026, 5, 1⟩)) (some { z with verzochtOp := Datum.nr ⟨2026, 4, 14⟩ }) = 0 := by decide +kernel

/-- Hoe het geschil over een vermelde grond afloopt (art. 4:74 lid 2 en 4:75 lid 2). Wie de grond staande houdt, moet haar bewijzen. -/
@[artikel "4:74" 2, artikel "4:75" 2]
inductive Grondoordeel where
  /-- Bewezen; `teZwaar`: maar zij rechtvaardigt de regels of het tempo niet. -/
  | bewezen (teZwaar : Bool)
  | nietBewezen
  deriving DecidableEq, Repr

/-- Wat de legitimaris dan kan. -/
@[artikel "4:74" 2, artikel "4:75" 2, artikel "4:75" 3]
inductive Grondgevolg where
  | blijftZo
  /-- De rechter kan het tempo van betaling versnellen, of de regels van het bewind wijzigen of ten dele opheffen. -/
  | rechterWijzigt
  /-- Bij termijnen: betaling van de contante waarde ineens. Bij bewind: zijn legitieme in geld. -/
  | geldIneens
  deriving DecidableEq, Repr

/-- Art. 4:74 lid 2: het gevolg bij een legaat in termijnen. Is de grond onjuist, dan krijgt hij geld ineens als hij dat binnen drie maanden na het overlijden verklaarde. -/
@[artikel "4:74" 2, artikel "4:77"]
def Grondoordeel.gevolgBijTermijnen (o : Grondoordeel) (overleden : Dag) (verklaardOp : Option Dag) (verlengdTot : Option Dag := none) : Grondgevolg := match o with
  | .bewezen teZwaar => if teZwaar then .rechterWijzigt else .blijftZo
  | .nietBewezen => if (legitiemetermijn overleden 3 verlengdTot).any fun t => verklaardOp.any (· ≤ t) then .geldIneens else .blijftZo

/-- Het geschil over de grond van een bewind (art. 4:75 lid 2 en 3). -/
@[artikel "4:75" 2, artikel "4:75" 3]
structure Bewindgeschil where
  /-- Hij heeft de nalatenschap of het legaat aanvaard. -/
  aanvaard : Bool := true
  betwistOp : Option Dag
  oordeel : Grondoordeel
  /-- Wanneer de uitspraak dat de grond onjuist is, in kracht van gewijsde ging. -/
  uitspraakGewijsde : Option Dag := none
  /-- Wanneer hij schriftelijk aan de bewindvoerder verklaarde dat hij geld wil. -/
  geldGevraagdOp : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 4:75 lid 2 en 3: wat het geschil oplevert. Betwisten kan alleen wie heeft aanvaard, binnen drie maanden na het overlijden; het geld moet hij daarna nog vragen, binnen een maand nadat de uitspraak in kracht van gewijsde is gegaan. Die maand kan niet worden verlengd (art. 4:77). Leeskeuze: dat de rechter te zware regels wijzigt of ten dele opheft (lid 2, tweede zin), is niet aan de drie maanden gebonden; wie de grond niet betwist, kan nog steeds klagen over de regels. -/
@[artikel "4:75" 2, artikel "4:75" 3, artikel "4:77"]
def Bewindgeschil.gevolg (g : Bewindgeschil) (overleden : Dag) (verlengdTot : Option Dag := none) : Grondgevolg := match g.oordeel with
  | .bewezen teZwaar => if g.aanvaard && teZwaar then .rechterWijzigt else .blijftZo
  | .nietBewezen =>
    let betwist := g.aanvaard && (legitiemetermijn overleden 3 verlengdTot).any fun t => g.betwistOp.any (· ≤ t)
    let gevraagd := g.uitspraakGewijsde.any fun u => (AlgemeneTermijnenwet.einddag u (.maanden 1)).any fun t => g.geldGevraagdOp.any (· ≤ t)
    if betwist && gevraagd then .geldIneens else .blijftZo

/-- **"Mijn zoon kan niet met geld omgaan" moeten de andere erfgenamen bewijzen, niet de zoon weerleggen.** Lukt dat niet, dan krijgt hij zijn legitieme in geld, als hij daar binnen een maand om vraagt. Zwijgt hij drie maanden na het overlijden, of verwierp hij, dan helpt het hem niet. -/
theorem art4_75_bewijs : let o := Datum.nr ⟨2026, 1, 12⟩
    let g : Bewindgeschil := { betwistOp := some (Datum.nr ⟨2026, 4, 13⟩), oordeel := .nietBewezen, uitspraakGewijsde := some (Datum.nr ⟨2026, 9, 1⟩), geldGevraagdOp := some (Datum.nr ⟨2026, 10, 1⟩) }
    g.gevolg o = .geldIneens ∧ { g with betwistOp := some (Datum.nr ⟨2026, 4, 14⟩) }.gevolg o = .blijftZo ∧ { g with betwistOp := some (Datum.nr ⟨2026, 4, 14⟩) }.gevolg o (some (Datum.nr ⟨2026, 6, 1⟩)) = .geldIneens ∧
    { g with geldGevraagdOp := some (Datum.nr ⟨2026, 10, 2⟩) }.gevolg o (some (Datum.nr ⟨2027, 1, 1⟩)) = .blijftZo ∧ { g with geldGevraagdOp := none }.gevolg o = .blijftZo ∧ { g with aanvaard := false }.gevolg o = .blijftZo ∧
    { g with oordeel := .bewezen true }.gevolg o = .rechterWijzigt ∧ { g with oordeel := .bewezen false }.gevolg o = .blijftZo := by decide +kernel

/-- **Klopt de reden voor de termijnen niet, dan moet de dochter binnen drie maanden na het overlijden om betaling ineens vragen**, niet pas na de uitspraak. Klopt zij wel maar kan het sneller, dan kan de rechter dat bepalen. -/
theorem art4_74_ineens : let o := Datum.nr ⟨2026, 1, 12⟩
    Grondoordeel.nietBewezen.gevolgBijTermijnen o (some (Datum.nr ⟨2026, 4, 13⟩)) = .geldIneens ∧ Grondoordeel.nietBewezen.gevolgBijTermijnen o (some (Datum.nr ⟨2026, 4, 14⟩)) = .blijftZo ∧
    Grondoordeel.nietBewezen.gevolgBijTermijnen o none = .blijftZo ∧ (Grondoordeel.bewezen true).gevolgBijTermijnen o none = .rechterWijzigt := by decide +kernel

/-- Art. 4:75 lid 3, tweede zin: wat de bewindvoerder doet als hij geld kiest: eerst wat hij voor de legitieme te gelde maakt (volgens art. 4:147), dan wat hij uitkeert aan wie het bij verwerping hadden gekregen. -/
@[artikel "4:75" 3]
def art4_75_lid3_uitkering (onderBewind legitieme : Nat) : Nat × Nat := (min onderBewind legitieme, onderBewind - legitieme)

/-- **Wie geld kiest, houdt niet ook nog de rest van zijn erfdeel**: dat gaat naar de anderen. -/
theorem art4_75_rest (b l : Nat) : (art4_75_lid3_uitkering b l).1 + (art4_75_lid3_uitkering b l).2 = b ∧ art4_75_lid3_uitkering 90000 50000 = (50000, 40000) := by
  refine ⟨?_, by decide⟩
  simp only [art4_75_lid3_uitkering]; omega

/-- De akte van een bewind over een gift die van de legitieme afgaat (art. 4:75 lid 4). -/
@[artikel "4:75" 4]
inductive Giftbewind where
  /-- De akte noemt een grond van lid 1; `onjuistSinds`: wanneer de uitspraak dat zij onjuist is, in kracht van gewijsde ging. -/
  | metGrond (onjuistSinds : Option Dag)
  | zonderGrond
  deriving DecidableEq, Repr

/-- Art. 4:75 lid 4: de laatste dag om aan de bewindvoerder te schrijven dat hij zijn legitieme in geld wil. Noemt de akte een grond, dan zijn lid 2 en 3 van overeenkomstige toepassing: eerst moet zij onjuist zijn bevonden. Noemt zij er geen, dan drie maanden na het overlijden. `none`: het kan (nog) niet. -/
@[artikel "4:75" 4, artikel "4:77"]
def Giftbewind.verklarenTot (g : Giftbewind) (overleden : Dag) (verlengdTot : Option Dag := none) : Option Dag := match g with
  | .metGrond onjuist => onjuist.bind fun u => AlgemeneTermijnenwet.einddag u (.maanden 1)
  | .zonderGrond => legitiemetermijn overleden 3 verlengdTot

/-- **Staat in de schenkingsakte waarom er een bewind is, dan moet het kind die reden eerst laten sneuvelen**; staat er niets, dan heeft het drie maanden, die de kantonrechter kan verlengen maar niet verkorten. -/
theorem art4_75_giftbewind : let o := Datum.nr ⟨2025, 1, 13⟩
    (Giftbewind.metGrond none).verklarenTot o = none ∧ (Giftbewind.metGrond (some (Datum.nr ⟨2026, 9, 1⟩))).verklarenTot o = some (Datum.nr ⟨2026, 10, 1⟩) ∧ Giftbewind.zonderGrond.verklarenTot o = some (Datum.nr ⟨2025, 4, 14⟩) ∧
    Giftbewind.zonderGrond.verklarenTot o (some (Datum.nr ⟨2025, 7, 1⟩)) = some (Datum.nr ⟨2025, 7, 1⟩) ∧ Giftbewind.zonderGrond.verklarenTot o (some (Datum.nr ⟨2025, 2, 1⟩)) = some (Datum.nr ⟨2025, 4, 14⟩) := by decide +kernel

/-- Art. 4:75 lid 5 en 4:76: de waarde die bij de aftrek telt. Een bewind drukt haar alleen als de grond onjuist is verklaard en hij toch geen geld vraagt; het wettelijke vruchtgebruik drukt haar nooit. -/
@[artikel "4:75" 5, artikel "4:76"]
def aftrekwaarde (w : Goederenwaarde) (drukVanBewind : Nat) (grondOnjuist vraagtGeld : Bool) : Nat := w.erfrechtelijk - if grondOnjuist && !vraagtGeld then drukVanBewind else 0

/-- **Een erfdeel onder bewind telt voor de volle waarde**, en dat de weduwe er vruchtgebruik van heeft, maakt het ook niet minder waard. -/
theorem art4_76_volleWaarde (n l v b : Nat) (g : Bool) : aftrekwaarde ⟨n, l, v⟩ b false g = n ∧ aftrekwaarde ⟨n, l, v⟩ b true true = n ∧ aftrekwaarde ⟨n, l, v⟩ b true false = n - b := by
  simp [aftrekwaarde, Goederenwaarde.erfrechtelijk]

/-- Wat een legitimaris te vorderen heeft: de portie, min giften en erfrechtelijke verkrijgingen (art. 4:70–4:76 en 4:80 lid 1). -/
@[artikel "4:70" 1, artikel "4:71", artikel "4:80" 1]
def legitiemeVordering (portie giften erfrechtelijk : Nat) : Nat := portie - giften - erfrechtelijk

/-- **Wie door giften en erfenis samen al zijn hele portie heeft, kan niets meer vragen.** -/
theorem legitiemeVordering_genoeg (p g e : Nat) (h : p ≤ g + e) : legitiemeVordering p g e = 0 ∧ legitiemeVordering 60000 20000 10000 = 30000 := by
  refine ⟨?_, by decide⟩
  simp only [legitiemeVordering]; omega

/-! ## Stukken en inlichtingen (art. 4:78) -/

/-- Bij wie de legitimaris moet zijn (art. 4:78). -/
@[artikel "4:78" 1, artikel "4:78" 2]
inductive Boedelhouder where
  | erfgenaam
  | executeur (metBeheer : Bool)
  | ander
  deriving DecidableEq, Repr

/-- Art. 4:78: hoort hij tot degenen die een legitimaris kan aanspreken: de erfgenamen en de executeurs die het beheer hebben? Alleen een legitimaris die zelf geen erfgenaam is. -/
@[artikel "4:78" 1, artikel "4:78" 2]
def Boedelhouder.aanspreekbaar (legitimarisIsErfgenaam : Bool) : Boedelhouder → Bool
  | .erfgenaam => !legitimarisIsErfgenaam
  | .executeur beheer => !legitimarisIsErfgenaam && beheer
  | .ander => false

/-- Art. 4:78 lid 1: moet deze persoon inzage, een afschrift en inlichtingen geven? `nodigVoorPortie`: hij heeft het nodig om zijn legitieme portie te berekenen. -/
@[artikel "4:78" 1]
def Boedelhouder.moetInlichten (b : Boedelhouder) (legitimarisIsErfgenaam : Bool) (nodigVoorPortie : Bool := true) : Bool := b.aanspreekbaar legitimarisIsErfgenaam && nodigVoorPortie

/-- Art. 4:78 lid 2: moet hij de boedelbeschrijving onder ede bevestigen, in tegenwoordigheid van de legitimaris? Alleen als die erom verzoekt en de kantonrechter hem oproept; dat "kan" de kantonrechter. -/
@[artikel "4:78" 2]
def Boedelhouder.moetZweren (b : Boedelhouder) (legitimarisIsErfgenaam verzocht kantonrechterRoeptOp : Bool) : Bool := b.aanspreekbaar legitimarisIsErfgenaam && verzocht && kantonrechterRoeptOp

/-- **De dochter kan haar broers niet zelf een eed laten afleggen**; dat gaat via de kantonrechter, en die mag het weigeren. Liefdesbrieven van vader hoeven zij haar niet te laten zien. -/
theorem art4_78_eed (b : Boedelhouder) (e v : Bool) : b.moetZweren e v false = false ∧ b.moetZweren e false v = false ∧ Boedelhouder.erfgenaam.moetZweren false true true = true ∧ b.moetInlichten e false = false := by
  cases b <;> simp [Boedelhouder.moetZweren, Boedelhouder.moetInlichten, Boedelhouder.aanspreekbaar]

/-- **Een onterfde dochter mag de bankafschriften van haar vader bij haar broers opvragen, maar volgens dit artikel niet bij de bank.** -/
theorem art4_78_bank : Boedelhouder.erfgenaam.moetInlichten false = true ∧ (Boedelhouder.executeur false).moetInlichten false = false ∧ Boedelhouder.ander.moetInlichten false = false ∧
    WettelijkRecht.somIneens.inzageAlsLegitimaris false = true := by decide

/-- De drie maanden zijn hard: een dag te laat verworpen, en de waarde gaat van de legitieme af. -/
theorem art4_72_dagTeLaat : (Nagelaten.erfdeel true false).aftrek 80000 (Datum.nr ⟨2026, 1, 12⟩) (some (Datum.nr ⟨2026, 4, 14⟩)) = 80000 := by decide +kernel

/-- **Elk bezwaar van art. 4:73 is op zichzelf genoeg om een legaat vrij te verwerpen**, en zonder bezwaar kan het niet. -/
theorem art4_73_elkBezwaar (o : Dag) (l : Legaatbezwaren) : (Nagelaten.legaat l).vrijTeVerwerpen o = false ↔
    l.voorwaardeLastOfBewind = false ∧ l.lastigeSublegaten = false ∧ l.teLaatOpeisbaar o = false ∧ l.erfdelenOntoereikend = false ∧ l.geenOpschorting = false := by
  simp [Nagelaten.vrijTeVerwerpen, Legaatbezwaren.bezwaard, and_assoc]

/-- **Een legaat dat pas na zeven maanden wordt betaald, mag het kind weigeren; een gewoon geldlegaat van na een half jaar niet.** Moet een mede-erfgenaam op de verdeling wachten, dan ook. -/
theorem art4_73_teLaat : let o := Datum.nr ⟨2026, 1, 12⟩
    (Nagelaten.legaat { opeisbaarOp := some (Datum.nr ⟨2026, 7, 13⟩) }).vrijTeVerwerpen o = false ∧ (Nagelaten.legaat { opeisbaarOp := some (Datum.nr ⟨2026, 7, 14⟩) }).vrijTeVerwerpen o = true ∧
    (Nagelaten.legaat { medeErfgenaamNaVerdeling := true }).vrijTeVerwerpen o = true := by decide +kernel

/-- Zonder echtgenoot tellen alleen de kinderen. -/
theorem art4_64_alleenKinderen (k d : Nat) : art4_64_aantal false k d = k + d ∧ art4_64_aantal true k d = k + d + 1 := by simp [art4_64_aantal]; omega

/-- **Een gift om het kind te benadelen telt altijd mee, en een herroepbare ook**, hoe lang geleden ook. Levert een woonrecht nog € 1 aan genot, dan werkte de gift na de dood. -/
theorem art4_67_langGeleden : let g : Gift := { vorm := .gewoon 5000, prestatie := Datum.nr ⟨2000, 1, 1⟩ }; let o := Datum.nr ⟨2026, 1, 1⟩
    g.inAanmerking o = false ∧ { g with kennelijkBenadelend := true }.inAanmerking o = true ∧ { g with herroepbaarOfInkortbaar := true }.inAanmerking o = true ∧ { g with vorm := .tegenRechtOpLeven 5000 1 1 }.inAanmerking o = true := by decide +kernel

/-- Een gift die als legaat geldt, wordt niet bij de goederen geteld, want zij is er nog; een oude gift ook niet. -/
theorem art4_65_alsLegaat : let g : Gift := { vorm := .gewoon 5000, prestatie := Datum.nr ⟨2025, 1, 1⟩ }; let o := Datum.nr ⟨2026, 1, 1⟩
    Boedel.legitimaireMassa { goederen := 1000, schulden := [] } [g] o = 6000 ∧ Boedel.legitimaireMassa { goederen := 1000, schulden := [] } [{ g with alsLegaat := true }] o = 1000 ∧ Boedel.legitimaireMassa { goederen := 1000, schulden := [] } [{ g with prestatie := Datum.nr ⟨2000, 1, 1⟩ }] o = 1000 := by decide +kernel

/-- **Een legaat dat geen goed uit de nalatenschap is en ook geen geld, mag een onterfd kind altijd weigeren zonder dat het van zijn legitieme afgaat**, ook na jaren. Een schilderij van vader zelf valt juist onder art. 4:73 lid 1 (`Nagelaten.legaat`). -/
theorem art4_73_anderLegaat (w : Nat) (o v : Dag) (t : Option Dag) : Nagelaten.anderLegaat.aftrek w o (some v) t = 0 := by simp [Nagelaten.aftrek, Nagelaten.vrijTeVerwerpen, Nagelaten.termijnGeldt]

/-- Op de laatste dag kan het kind nog zekerheid vragen; heeft de rechter niets bevolen, dan is er niets uitgebleven. -/
theorem art4_74_laatsteDag : let o := Datum.nr ⟨2026, 1, 12⟩; let z : Termijnenzekerheid := { verzochtOp := Datum.nr ⟨2026, 4, 13⟩, bevolenTot := some (Datum.nr ⟨2026, 6, 1⟩) }
    (legitiemetermijn o 3 none) = some (Datum.nr ⟨2026, 4, 13⟩) ∧ z.uitgebleven o (Datum.nr ⟨2026, 6, 2⟩) = true ∧ { z with bevolenTot := none }.uitgebleven o (Datum.nr ⟨2026, 6, 2⟩) = false := by decide +kernel

/-- Wie het bewind niet betwist, of nog geen uitspraak heeft, krijgt geen geld ineens. -/
theorem art4_75_nietBetwist (o : Dag) (t g u : Option Dag) : ({ betwistOp := none, oordeel := .nietBewezen, uitspraakGewijsde := u, geldGevraagdOp := g } : Bewindgeschil).gevolg o t = .blijftZo ∧ ({ betwistOp := g, oordeel := .nietBewezen, geldGevraagdOp := g } : Bewindgeschil).gevolg o t = .blijftZo := by
  constructor <;> cases legitiemetermijn o 3 t <;> simp_all [Bewindgeschil.gevolg]

/-- Een kind dat zelf erfgenaam is, vraagt de executeur niet via dit artikel om inlichtingen. -/
theorem art4_78_zelfErfgenaam (b : Bool) : (Boedelhouder.executeur b).aanspreekbaar true = false ∧ (Boedelhouder.executeur true).aanspreekbaar false = true := by cases b <;> decide

end Wetgeving.BurgerlijkWetboek
