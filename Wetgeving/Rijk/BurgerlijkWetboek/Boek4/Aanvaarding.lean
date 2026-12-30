import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.VoogdijBewind
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.Erfgenamen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.Executeurs
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.Legaten

/-!
# Burgerlijk Wetboek Boek 4, titel 6, afdeling 2: aanvaarden en verwerpen (art. 4:190–4:201)

Bron: BWBR0002761, toestand 1 juli 2025.
<https://wetten.overheid.nl/BWBR0002761/2025-07-01>

Een erfgenaam kiest: zuiver, beneficiair of niet. Wie niets doet, kan er door zijn gedrag, een termijn of een mede-erfgenaam toch aan vastzitten.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater maandenLater)

/-! ## De keuze (art. 4:190 en 4:191) -/

/-- Een verklaring van een erfgenaam over zijn keuze (art. 4:190 en 4:191). -/
@[artikel "4:190" 1, artikel "4:190" 2, artikel "4:190" 3, artikel "4:191" 1]
structure Keuzeverklaring where
  keuze : Erfkeuze
  naOpenvallen : Bool := true
  /-- Lid 3: onder voorwaarde of tijdsbepaling. -/
  voorwaardelijk : Bool := false
  /-- Lid 3: over een deel van het erfdeel; `aangroeiDoorVoorwaarde`: wat er later door een vervulde voorwaarde bij komt, mag apart. -/
  overDeel : Bool := false
  aangroeiDoorVoorwaarde : Bool := false
  /-- Art. 4:191 lid 1: ter griffie van de rechtbank van het sterfhuis. -/
  terGriffie : Bool := true
  /-- Hij koos al eerder. -/
  alGekozen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:190 lid 2–4 en 4:191 lid 1: werkt de verklaring? Wat de erflater ervan vond, telt niet. -/
@[artikel "4:190" 2, artikel "4:190" 3, artikel "4:190" 4, artikel "4:191" 1]
def Keuzeverklaring.geldig (k : Keuzeverklaring) : Bool := k.naOpenvallen && !k.voorwaardelijk && (k.aangroeiDoorVoorwaarde || (!k.overDeel && !k.alGekozen)) && k.terGriffie

/-- **Je kunt niet het huis aanvaarden en de schulden weigeren**, niet bij leven van vader afzien, en niet terugkomen op je keuze. -/
theorem art4_190_allesOfNiets (e : Erfkeuze) : ({ keuze := e, overDeel := true } : Keuzeverklaring).geldig = false ∧ ({ keuze := e, naOpenvallen := false } : Keuzeverklaring).geldig = false ∧
    ({ keuze := e, alGekozen := true } : Keuzeverklaring).geldig = false ∧ ({ keuze := e, alGekozen := true, aangroeiDoorVoorwaarde := true } : Keuzeverklaring).geldig = true ∧ ({ keuze := e } : Keuzeverklaring).geldig = true := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Art. 4:190 lid 4: is een gedane keuze op deze grond te vernietigen? Niet wegens dwaling of benadeling van schuldeisers; bedreiging of bedrog noemt de wet niet, dus daarvoor geldt Boek 3. -/
@[artikel "4:190" 4]
def art4_190_vernietigbaar (g : Gebrek) : Geldigheid := match g with
  | .dwaling | .benadeling => .geldig
  | _ => g.gevolg .eenzijdigOngericht

/-- **"Ik wist niet dat er schulden waren" maakt een aanvaarding niet ongedaan**; daarvoor is er art. 4:194a. Wie werd bedreigd, kan zijn keuze wel vernietigen. -/
theorem art4_190_dwaling : art4_190_vernietigbaar .dwaling = .geldig ∧ Gebrek.dwaling.gevolg .meerzijdig = .vernietigbaar ∧ art4_190_vernietigbaar .bedreiging = .vernietigbaar := by decide

/-- Art. 4:191 lid 2: kan de kantonrechter maatregelen tot behoud voorschrijven? Zolang niet alle erfgenamen hebben aanvaard. -/
@[artikel "4:191" 2]
def art4_191_maatregelen (keuzes : List (Option Erfkeuze)) : Bool := !keuzes.all fun k => k == some .zuiver || k == some .beneficiair

/-- Is er nog een erfgenaam die niet koos of die verwierp, dan kan de kantonrechter bijvoorbeeld het huis laten verzegelen. -/
theorem art4_191_nietGekozen : art4_191_maatregelen [some .zuiver, none] = true ∧ art4_191_maatregelen [some .zuiver, some .beneficiair] = false := by decide

/-! ## Kiezen zonder het te zeggen (art. 4:192) -/

/-- Wat een erfgenaam zonder verklaring deed (art. 4:192 lid 1). -/
@[artikel "4:192" 1]
inductive Erfgenaamdaad where
  /-- Een overeenkomst om goederen van de nalatenschap te vervreemden of bezwaren. -/
  | verkoopOfBezwaring
  /-- Goederen op een andere manier aan het verhaal van schuldeisers onttrekken. -/
  | onttrekken
  /-- Bijvoorbeeld de uitvaart regelen, de planten water geven of de post openen. -/
  | beheerOfZorg
  deriving DecidableEq, Repr

/-- Art. 4:192 lid 1: aanvaardt hij hiermee zuiver? `ondubbelzinnig`: hij gedraagt zich zonder voorbehoud als erfgenaam die zuiver aanvaardt. Wie al koos, verandert niets meer. -/
@[artikel "4:192" 1]
def Erfgenaamdaad.zuivereAanvaarding (d : Erfgenaamdaad) (ondubbelzinnig alGekozen : Bool) : Bool := d != .beheerOfZorg && ondubbelzinnig && !alGekozen

/-- **Wie vaders auto verkoopt, zit aan zijn schulden vast; wie de begrafenis regelt niet.** -/
theorem art4_192_auto (o : Bool) : Erfgenaamdaad.verkoopOfBezwaring.zuivereAanvaarding true false = true ∧ Erfgenaamdaad.beheerOfZorg.zuivereAanvaarding o false = false ∧ Erfgenaamdaad.verkoopOfBezwaring.zuivereAanvaarding o true = false := by cases o <;> decide

/-- De stand voor een erfgenaam die nog niet koos (art. 4:192 lid 2–4). -/
@[artikel "4:192" 2, artikel "4:192" 3, artikel "4:192" 4]
structure Stilzitten where
  /-- De laatste dag van de termijn die de kantonrechter stelde of verlengde; zij begint pas na betekening en inschrijving. -/
  termijnTot : Option Dag := none
  /-- De dag waarop een mede-erfgenaam beneficiair aanvaardde, en die waarop hij dat hoorde. -/
  medeErfgenaamBeneficiair : Option Dag := none
  kennis : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 4:192 lid 4: tot wanneer hij na de beneficiaire aanvaarding van een ander nog zelf kan kiezen: de lopende termijn, of drie maanden nadat hij het hoorde. -/
@[artikel "4:192" 4]
def Stilzitten.kiezenTot (s : Stilzitten) : Option Dag := s.medeErfgenaamBeneficiair.bind fun b => match s.termijnTot with
  | some t => if b ≤ t then some t else s.kennis.bind (AlgemeneTermijnenwet.einddag · (.maanden 3))
  | none => s.kennis.bind (AlgemeneTermijnenwet.einddag · (.maanden 3))

/-- Art. 4:192 lid 3 en 4: hoe wie stilzit op dag `op` geldt. Heeft een ander beneficiair aanvaard voordat de gestelde termijn afliep, dan geldt hij als beneficiair; liep een termijn af zonder dat, dan als zuiver. -/
@[artikel "4:192" 3, artikel "4:192" 4]
def Stilzitten.geldtAls (s : Stilzitten) (op : Dag) : Option Erfkeuze :=
  let zuiverDoorTermijn := s.termijnTot.any fun t => decide (t < op) && !s.medeErfgenaamBeneficiair.any (· ≤ t)
  if zuiverDoorTermijn then some .zuiver else if s.medeErfgenaamBeneficiair.any (· ≤ op) then some .beneficiair else none

/-- **Niets doen is veilig zolang niemand een termijn laat stellen; daarna is het gevaarlijk.** Is er een voorzichtige zus die op tijd beneficiair aanvaardt, dan lift de stilzittende broer mee. -/
theorem art4_192_stilzitten (op : Dag) : ({} : Stilzitten).geldtAls op = none ∧ ({ termijnTot := some 100 } : Stilzitten).geldtAls 101 = some .zuiver ∧ ({ termijnTot := some 100, medeErfgenaamBeneficiair := some 90 } : Stilzitten).geldtAls 101 = some .beneficiair ∧
    ({ termijnTot := some 100, medeErfgenaamBeneficiair := some 110 } : Stilzitten).geldtAls 111 = some .zuiver := by
  refine ⟨by simp [Stilzitten.geldtAls], by decide, by decide, by decide⟩

/-- Hij kan dan nog drie maanden zelf kiezen, of zolang de gestelde termijn loopt. Zuiver aanvaarden kan alleen met een verklaring op de griffie. -/
theorem art4_192_kiezenTot : ({ medeErfgenaamBeneficiair := some (Datum.nr ⟨2026, 1, 5⟩), kennis := some (Datum.nr ⟨2026, 1, 13⟩) } : Stilzitten).kiezenTot = some (Datum.nr ⟨2026, 4, 13⟩) ∧
    ({ medeErfgenaamBeneficiair := some 90, kennis := some 95, termijnTot := some 100 } : Stilzitten).kiezenTot = some 100 := by decide +kernel

/-! ## Minderjarigen en anderen met een vertegenwoordiger (art. 4:193) -/

/-- Wat een wettelijke vertegenwoordiger voor de erfgenaam wil kiezen. -/
@[artikel "4:193" 1]
def art4_193_mag (k : Erfkeuze) (machtigingKantonrechter : Bool) : Bool := match k with
  | .zuiver => false
  | .beneficiair => true
  | .verworpen => machtigingKantonrechter

/-- Art. 4:193 lid 1 en 2: hoe een vertegenwoordigde erfgenaam op dag `op` geldt als zijn vertegenwoordiger niets doet: na drie maanden (of een verlenging) beneficiair. -/
@[artikel "4:193" 1, artikel "4:193" 2]
def art4_193_geldtAls (toegekomen : Dag) (verlengdTot : Option Dag) (op : Dag) : Option Erfkeuze := if (verlengdTot.or (AlgemeneTermijnenwet.einddag toegekomen (.maanden 3))).any (· < op) then some .beneficiair else none

/-- **Een kind kan nooit met de schulden van opa blijven zitten**: zuiver aanvaarden kan niet, en als de ouders niets doen geldt het als beneficiair. Verwerpen mag niet zonder de kantonrechter. -/
theorem art4_193_kind (m : Bool) : art4_193_mag .zuiver m = false ∧ art4_193_mag .verworpen false = false ∧ art4_193_geldtAls (Datum.nr ⟨2026, 1, 13⟩) none (Datum.nr ⟨2026, 4, 14⟩) = some .beneficiair ∧
    ({ keuze := some .beneficiair } : Erfgenaamgedrag).metEigenVermogen = false := by refine ⟨rfl, rfl, by decide +kernel, by decide⟩

/-- Ook een voogd die een gewone erfenis aanneemt, komt niet verder dan beneficiair; een erfenis met lasten vraagt daarbij nog een machtiging (art. 1:345). -/
theorem art4_193_voogd : Voogdhandeling.aannemenMetLast.kantonrechterNodig = true ∧ art4_193_mag .beneficiair false = true := by decide

/-- Art. 4:193 lid 3: gelden de regels voor vertegenwoordigers? Niet als de curator in een faillissement voor de erfgenaam optreedt. -/
@[artikel "4:193" 3]
def art4_193_geldt (doorFaillissementscurator : Bool) : Bool := !doorFaillissementscurator

vereist Faillissementswet art "41" voor art4_193_geldt omdat "de curator aanvaardt alleen beneficiair en verwerpt met machtiging van de rechter-commissaris"

theorem art4_193_curator : art4_193_geldt true = false ∧ art4_193_geldt false = true := by decide

/-! ## Alsnog beneficiair (art. 4:194 en 4:194a) -/

/-- Wat een zuiver aanvaard hebbende erfgenaam ontdekte. -/
@[artikel "4:194" 1, artikel "4:194" 2, artikel "4:194a" 1]
inductive Ontdekking where
  /-- Art. 4:194 lid 1: een uiterste wil waardoor hij legaten en lasten minder goed uit zijn erfdeel kan betalen. -/
  | wilMetMeerLasten
  /-- Art. 4:194 lid 2: een uiterste wil of latere gebeurtenis die zijn erfdeel groter maakt. -/
  | groterErfdeel
  /-- Art. 4:194a: een schuld; `hoordeTeKennen`: hij kende haar of behoorde haar te kennen. -/
  | schuld (kendeOfHoordeTeKennen : Bool)
  /-- Bijvoorbeeld dat het huis minder waard is. -/
  | tegenvallendeWaarde
  deriving DecidableEq, Repr

/-- Art. 4:194 en 4:194a lid 1: machtigt de kantonrechter hem om alsnog beneficiair te aanvaarden? Als hij het binnen drie maanden na de ontdekking vraagt. -/
@[artikel "4:194" 1, artikel "4:194" 2, artikel "4:194a" 1]
def Ontdekking.alsnogBeneficiair (o : Ontdekking) (ontdekt verzoek : Dag) : Bool := (AlgemeneTermijnenwet.einddag ontdekt (.maanden 3)).any (verzoek ≤ ·) && match o with
  | .wilMetMeerLasten | .groterErfdeel => true
  | .schuld k => !k
  | .tegenvallendeWaarde => false

/-- **Een onbekende belastingschuld van moeder kan nog worden afgewend, als je binnen drie maanden naar de kantonrechter gaat**; een huis dat minder opbrengt dan gedacht niet. -/
theorem art4_194a_belastingschuld (o v : Dag) : (Ontdekking.schuld false).alsnogBeneficiair (Datum.nr ⟨2026, 1, 13⟩) (Datum.nr ⟨2026, 4, 13⟩) = true ∧ (Ontdekking.schuld false).alsnogBeneficiair (Datum.nr ⟨2026, 1, 13⟩) (Datum.nr ⟨2026, 4, 14⟩) = false ∧
    (Ontdekking.schuld true).alsnogBeneficiair o v = false ∧ Ontdekking.tegenvallendeWaarde.alsnogBeneficiair o v = false := by
  refine ⟨by decide +kernel, by decide +kernel, by simp [Ontdekking.alsnogBeneficiair], by simp [Ontdekking.alsnogBeneficiair]⟩

/-- Art. 4:194 lid 1 en 2, tweede zin: wat ook na de machtiging ten laste van zijn hele vermogen blijft: wat hij zonder de ontdekking ook al uit eigen zak had moeten betalen. `schulden`: de schulden en lasten die hij al kende; `oudErfdeel`: zijn erfdeel zonder de ontdekking. -/
@[artikel "4:194" 1, artikel "4:194" 2]
def art4_194_blijftEigenLast (bekendeSchulden oudErfdeel : Nat) : Nat := bekendeSchulden - oudErfdeel

/-- **De machtiging maakt de oude vergissing niet goed, alleen de nieuwe**: wie al € 5.000 tekortkwam, blijft die betalen. -/
theorem art4_194_oudeTekort (s e : Nat) (h : s ≤ e) : art4_194_blijftEigenLast s e = 0 ∧ art4_194_blijftEigenLast 25000 20000 = 5000 := ⟨Nat.sub_eq_zero_of_le h, by decide⟩

/-- Art. 4:194a lid 2: ontheffing na vereffening of verdeling: welk deel van een onverwachte schuld hij nog moet betalen: niet meer dan wat hij uit de nalatenschap kreeg. Geen ontheffing als de schuldeiser door zijn gedrag mocht vertrouwen dat hij zou betalen. -/
@[artikel "4:194a" 2]
def art4_194a_lid2 (schuld uitNalatenschap : Nat) (kendeOfHoordeTeKennen : Bool) (ontdekt verzoek : Dag) (schuldeiserMochtVertrouwen : Bool) : Nat :=
  if (Ontdekking.schuld kendeOfHoordeTeKennen).alsnogBeneficiair ontdekt verzoek && !schuldeiserMochtVertrouwen then min schuld uitNalatenschap else schuld

/-- **Komt de rekening pas na de verdeling, dan betaal je hoogstens terug wat je erfde.** Beloofde je de schuldeiser al te betalen, dan alles. -/
theorem art4_194a_naVerdeling (s u : Nat) : let d := Datum.nr ⟨2026, 1, 13⟩
    art4_194a_lid2 30000 12000 false d d false = 12000 ∧ art4_194a_lid2 s u false d d true = s ∧ art4_194a_lid2 s u true d d false = s := by
  refine ⟨by decide +kernel, by simp [art4_194a_lid2], by simp [art4_194a_lid2, Ontdekking.alsnogBeneficiair]⟩

/-! ## Beneficiair aanvaard: samen vereffenen (art. 4:195–4:200) -/

/-- Art. 4:195: is hij vereffenaar? Heeft één erfgenaam beneficiair aanvaard en moet er worden vereffend, dan zijn alle erfgenamen dat, ook wie zuiver aanvaardde; de echtgenoot met vruchtgebruik telt mee, tenzij een bepaling anders strekt (lid 2). -/
@[artikel "4:195" 1, artikel "4:195" 2]
def art4_195_vereffenaar (keuzes : List (Option Erfkeuze)) (moetVereffend isErfgenaam echtgenootMetVruchtgebruik : Bool) : Bool := keuzes.contains (some .beneficiair) && moetVereffend && (isErfgenaam || echtgenootMetVruchtgebruik)

/-- **Eén voorzichtig kind maakt van alle kinderen vereffenaar.** -/
theorem art4_195_eenGenoeg : art4_195_vereffenaar [some .zuiver, some .beneficiair] true true false = true ∧ art4_195_vereffenaar [some .zuiver, some .zuiver] true true false = false := by decide

/-- Art. 4:196: moet de beneficiaire aanvaarding in de Staatscourant? Alleen als de kantonrechter dat gelast, op verzoek van een belanghebbende of ambtshalve. -/
@[artikel "4:196"]
def art4_196_bekendmaken (gelast : Bool) : Bool := gelast

/-- Art. 4:197 lid 3: wordt de boedelnotaris ook bekendgemaakt? Als de aanvaarding zelf bekend is gemaakt. -/
@[artikel "4:197" 3]
def art4_197_notarisBekendmaken (gelast : Bool) : Bool := art4_196_bekendmaken gelast

/-- Een verzoek om een andere boedelnotaris (art. 4:197 lid 2). -/
@[artikel "4:197" 1, artikel "4:197" 2]
structure Notariswissel where
  kennisgeving : Dag
  verzoek : Dag
  verzoekers : Nat
  erfgenamen : Nat
  /-- Het deel dat de verzoekers samen hebben, in procenten. -/
  gerechtigdProcent : Nat
  nieuweBereid : Bool := true
  deriving DecidableEq, Repr

/-- Art. 4:197 lid 2: kan de kantonrechter een andere notaris aanwijzen? Op verzoek van de meerderheid, of van wie samen meer dan de helft heeft, binnen een maand. -/
@[artikel "4:197" 2]
def Notariswissel.mogelijk (n : Notariswissel) : Bool := n.nieuweBereid && (AlgemeneTermijnenwet.einddag n.kennisgeving (.maanden 1)).any (n.verzoek ≤ ·) && (decide (n.erfgenamen < 2 * n.verzoekers) || decide (50 < n.gerechtigdProcent))

/-- **De erfgenaam die het eerst een notaris kiest, wint, tenzij de meerderheid binnen een maand in actie komt**; precies de helft is niet genoeg. -/
theorem art4_197_helft : let k := Datum.nr ⟨2026, 1, 13⟩
    ({ kennisgeving := k, verzoek := k, verzoekers := 1, erfgenamen := 2, gerechtigdProcent := 50 } : Notariswissel).mogelijk = false ∧ ({ kennisgeving := k, verzoek := k, verzoekers := 1, erfgenamen := 3, gerechtigdProcent := 60 } : Notariswissel).mogelijk = true ∧
    ({ kennisgeving := k, verzoek := Datum.nr ⟨2026, 2, 14⟩, verzoekers := 3, erfgenamen := 3, gerechtigdProcent := 100 } : Notariswissel).mogelijk = false ∧ art4_197_notarisBekendmaken false = false := by decide +kernel

/-- Art. 4:198: mag één erfgenaam als vereffenaar alleen handelen? Alleen onderhoud, behoud en wat niet kan wachten; verder samen, tenzij de kantonrechter anders bepaalt. -/
@[artikel "4:198"]
def art4_198_alleen (onderhoudBehoudOfSpoed kantonrechterStaatToe : Bool) : Bool := onderhoudBehoudOfSpoed || kantonrechterStaatToe

/-- **Benoemde vereffenaars mogen elk alleen handelen, erfgenamen-vereffenaars niet.** De wet draait het uitgangspunt om (art. 4:198 en 4:206 lid 2). -/
theorem art4_198_omgekeerd : art4_198_alleen false false = false ∧ art4_198_alleen true false = true ∧ meerBeheerders false false false = true := by decide

/-- Art. 4:199: wat een beneficiaire erfgenaam kan worden opgelegd of zelf moet doen: zekerheid als de kantonrechter die gelast (lid 1), en melden zodra hem een tekort blijkt (lid 2). -/
@[artikel "4:199" 1, artikel "4:199" 2]
def art4_199_melden (goederen schulden : Nat) : Bool := decide (goederen < schulden)

/-- Art. 4:199 lid 1 en 4:203 lid 1 onder b: wat volgt als hij de gelaste zekerheid niet stelt: de rechtbank kan een vereffenaar benoemen. -/
@[artikel "4:199" 1]
def art4_199_zekerheidGeschonden (gelast gesteld : Bool) : Bool := gelast && !gesteld

/-- **Blijkt de boedel negatief, dan moet dat meteen naar de kantonrechter**, ook als het om een euro gaat. -/
theorem art4_199_tekort : art4_199_melden 10000 10001 = true ∧ art4_199_melden 10000 10000 = false ∧ art4_199_zekerheidGeschonden true false = true ∧ art4_199_zekerheidGeschonden false false = false := by decide

/-- Art. 4:200 lid 1 en 2: gaan vorderingen en beperkte rechten tussen de erflater en deze erfgenaam door vermenging teniet? Niet tijdens de vereffening als hij beneficiair aanvaardde en niet met zijn hele vermogen aansprakelijk is. -/
@[artikel "4:200" 1, artikel "4:200" 2]
def art4_200_vermenging (e : Erfgenaamgedrag) (vereffeningLoopt : Bool) : Bool := !(e.keuze == some .beneficiair && vereffeningLoopt && !e.metEigenVermogen)

/-- Art. 4:200 lid 3: voor welk bedrag, en in welke rang, hij schuldeiser wordt als hij een schuld (of een last in geld) uit eigen zak betaalde. -/
@[artikel "4:200" 3]
def art4_200_inDePlaats (betaald : Nat) (s : Nalatenschapsschuld) (metF : Bool) (e : Erfgenaamgedrag) : Option (Nat × Nat) := if e.metEigenVermogen then none else some (betaald, s.rang metF)

/-- **Wie beneficiair aanvaardt, krijgt de voorgeschoten uitvaart met voorrang terug, en wat hij van vader te goed had ook.** Bij zuivere aanvaarding vloeit alles ineen. -/
theorem art4_200_uitvaart : art4_200_inDePlaats 6000 .lijkbezorging false { keuze := some .beneficiair } = some (6000, 0) ∧ art4_200_vermenging { keuze := some .beneficiair } true = false ∧
    art4_200_vermenging { keuze := some .zuiver } true = true ∧ art4_200_vermenging { keuze := some .beneficiair, goederenOnttrokken := true } true = true := by decide

/-! ## Legaten (art. 4:201) -/

/-- Art. 4:201: heeft de legataris het legaat op dag `op`? Hij krijgt het vanzelf, zonder aanvaarding, tot hij het verwerpt. Verwerpen kan niet meer na aanvaarding of na het verstrijken van een termijn van de kantonrechter; het is vormvrij maar moet ondubbelzinnig zijn. -/
@[artikel "4:201" 1, artikel "4:201" 2, artikel "4:201" 3]
def art4_201_heeftLegaat (verworpenOp aanvaardOp termijnTot : Option Dag) (ondubbelzinnig : Bool) : Bool :=
  !(verworpenOp.any fun v => ondubbelzinnig && !aanvaardOp.any (· ≤ v) && termijnTot.all (v ≤ ·))

/-- **Zwijgen betekent bij een legaat ja, en bij een erfenis nog niets.** Een legataris staat ook nooit voor de schulden in. -/
theorem art4_201_zwijgen (t : Option Dag) (o : Bool) : art4_201_heeftLegaat none none t o = true ∧ ({} : Stilzitten).geldtAls 5 = none ∧ art4_201_heeftLegaat (some 5) none none true = false ∧
    art4_201_heeftLegaat (some 5) (some 4) none true = true ∧ art4_201_heeftLegaat (some 12) none (some 10) true = true ∧ art4_201_heeftLegaat (some 5) none none false = true := by
  refine ⟨rfl, by decide, by decide, by decide, by decide, by decide⟩

/-- Op de laatste dag van de termijn kan hij nog kiezen; de dag erna niet meer. -/
theorem art4_192_laatsteDag : ({ termijnTot := some 100 } : Stilzitten).geldtAls 100 = none ∧ ({ termijnTot := some 100, medeErfgenaamBeneficiair := some 100 } : Stilzitten).geldtAls 101 = some .beneficiair := by decide

end Wetgeving.BurgerlijkWetboek
