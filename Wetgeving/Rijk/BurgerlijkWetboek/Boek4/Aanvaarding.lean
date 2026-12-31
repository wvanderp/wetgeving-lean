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
  /-- Lid 3: over een deel van het erfdeel. -/
  overDeel : Bool := false
  /-- Lid 3: het gaat alleen om wat hem opkwam doordat een voorwaarde bij een erfstelling werd vervuld. -/
  aangroeiDoorVoorwaarde : Bool := false
  /-- Over die aangroei koos hij al. -/
  aangroeiAlGekozen : Bool := false
  /-- Art. 4:191 lid 1: ter griffie van de rechtbank van het sterfhuis. -/
  terGriffie : Bool := true
  /-- Wat hij al eerder koos. -/
  alGekozen : Option Erfkeuze := none
  /-- De kantonrechter machtigde hem om alsnog beneficiair te aanvaarden (art. 4:194 en 4:194a lid 1). -/
  machtigingAlsnogBeneficiair : Bool := false
  /-- De erflater verbood deze keuze in zijn uiterste wil. -/
  erflaterVerbood : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:190 lid 2–4 en 4:191 lid 1: werkt de verklaring? Een verbod van de erflater telt niet: hij "kan de erfgenamen in hun keuze niet beperken". Terugkomen op een keuze kan niet; alleen wie zuiver aanvaardde, kan met een machtiging alsnog beneficiair aanvaarden. Over wat later door een vervulde
voorwaarde opkomt, kan "een erfgenaam die reeds aanvaard heeft" apart kiezen. Lid 3 is een wet die een voorwaarde of tijdsbepaling uitsluit (art. 3:38 lid 1). -/
@[artikel "4:190" 2, artikel "4:190" 3, artikel "4:190" 4, artikel "4:191" 1, artikel "4:194" 1, artikel "4:194a" 1]
def Keuzeverklaring.geldig (k : Keuzeverklaring) : Bool :=
  k.naOpenvallen && art3_38_toegestaan k.voorwaardelijk true false && k.terGriffie &&
    if k.aangroeiDoorVoorwaarde then !k.aangroeiAlGekozen && (k.alGekozen == some .zuiver || k.alGekozen == some .beneficiair)
    else !k.overDeel && (k.alGekozen.isNone || (k.machtigingAlsnogBeneficiair && k.alGekozen == some .zuiver && k.keuze == .beneficiair))

/-- **Je kunt niet het huis aanvaarden en de schulden weigeren**, niet bij leven van vader afzien, en niet terugkomen op je keuze. Vader kan verwerpen ook niet verbieden. -/
theorem art4_190_allesOfNiets (e f : Erfkeuze) : ({ keuze := e, overDeel := true } : Keuzeverklaring).geldig = false ∧ ({ keuze := e, naOpenvallen := false } : Keuzeverklaring).geldig = false ∧ ({ keuze := e, terGriffie := false } : Keuzeverklaring).geldig = false ∧
    ({ keuze := e, voorwaardelijk := true } : Keuzeverklaring).geldig = false ∧ ({ keuze := e, alGekozen := some f } : Keuzeverklaring).geldig = false ∧ ({ keuze := e } : Keuzeverklaring).geldig = true ∧ ({ keuze := e, erflaterVerbood := true } : Keuzeverklaring).geldig = true := by
  cases e <;> cases f <;> decide

/-- **Wie verwierp, kan niet alsnog de extraatjes aannemen die later vrijkomen; wie aanvaardde, mag daar apart over kiezen.** Met een machtiging kan wie zuiver aanvaardde nog beneficiair worden, maar niet verwerpen. -/
theorem art4_190_aangroei (e : Erfkeuze) : ({ keuze := e, alGekozen := some .zuiver, aangroeiDoorVoorwaarde := true } : Keuzeverklaring).geldig = true ∧ ({ keuze := e, alGekozen := some .beneficiair, aangroeiDoorVoorwaarde := true } : Keuzeverklaring).geldig = true ∧
    ({ keuze := e, alGekozen := some .verworpen, aangroeiDoorVoorwaarde := true } : Keuzeverklaring).geldig = false ∧ ({ keuze := e, aangroeiDoorVoorwaarde := true } : Keuzeverklaring).geldig = false ∧
    ({ keuze := .beneficiair, alGekozen := some .zuiver, machtigingAlsnogBeneficiair := true } : Keuzeverklaring).geldig = true ∧ ({ keuze := .verworpen, alGekozen := some .zuiver, machtigingAlsnogBeneficiair := true } : Keuzeverklaring).geldig = false ∧
    ({ keuze := .beneficiair, alGekozen := some .verworpen, machtigingAlsnogBeneficiair := true } : Keuzeverklaring).geldig = false := by cases e <;> decide

/-- Art. 4:190 lid 4: vanaf wanneer een geldige keuze werkt: terug tot het ogenblik van het openvallen. -/
@[artikel "4:190" 4]
def Keuzeverklaring.werktVanaf (k : Keuzeverklaring) (opengevallen _gekozenOp : Dag) : Option Dag := if k.geldig then some opengevallen else none

/-- **Wie een half jaar na de dood verwerpt, is nooit erfgenaam geweest.** -/
theorem art4_190_terug (o g : Dag) : ({ keuze := .verworpen } : Keuzeverklaring).werktVanaf o g = some o ∧ ({ keuze := .verworpen, terGriffie := false } : Keuzeverklaring).werktVanaf o g = none := ⟨rfl, rfl⟩

/-- Art. 4:190 lid 4: is een gedane keuze op deze grond te vernietigen? Niet wegens dwaling of benadeling van schuldeisers; bedreiging of bedrog noemt de wet niet, dus daarvoor geldt Boek 3. -/
@[artikel "4:190" 4]
def art4_190_vernietigbaar (g : Gebrek) : Geldigheid := match g with
  | .dwaling | .benadeling => .geldig
  | _ => g.gevolg .eenzijdigOngericht

/-- **"Ik wist niet dat er schulden waren" maakt een aanvaarding niet ongedaan**; daarvoor is er art. 4:194a. Wie werd bedreigd, kan zijn keuze wel vernietigen. -/
theorem art4_190_dwaling : art4_190_vernietigbaar .dwaling = .geldig ∧ Gebrek.dwaling.gevolg .meerzijdig = .vernietigbaar ∧ art4_190_vernietigbaar .bedreiging = .vernietigbaar := by decide

/-- Art. 4:191 lid 2: kan de kantonrechter maatregelen tot behoud voorschrijven? Zolang niet alle erfgenamen hebben aanvaard. Wie verwierp, is geen erfgenaam meer (art. 4:190 lid 4); wie in zijn plaats komt, hoort wel in de lijst. -/
@[artikel "4:191" 2]
def art4_191_maatregelen (keuzes : List (Option Erfkeuze)) : Bool :=
  let over := keuzes.filter (· != some .verworpen)
  over.isEmpty || over.any (·.isNone)

/-- Is er nog een erfgenaam die niet koos, dan kan de kantonrechter bijvoorbeeld het huis laten verzegelen; verwierp de een en aanvaardde de ander, dan niet meer. -/
theorem art4_191_nietGekozen : art4_191_maatregelen [some .zuiver, none] = true ∧ art4_191_maatregelen [some .zuiver, some .beneficiair] = false ∧ art4_191_maatregelen [some .zuiver, some .verworpen] = false ∧ art4_191_maatregelen [some .verworpen] = true ∧ art4_191_maatregelen [] = true := by decide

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

/-- Art. 4:192 lid 1: aanvaardt hij hiermee zuiver? `ondubbelzinnig`: hij gedraagt zich zonder voorbehoud als erfgenaam die zuiver aanvaardt. Wie al koos, verandert niets meer. Heeft een mede-erfgenaam door een verklaring beneficiair aanvaard, dan kan hij alleen nog met een verklaring ter griffie zuiver
aanvaarden (lid 4, tweede zin). -/
@[artikel "4:192" 1, artikel "4:192" 4]
def Erfgenaamdaad.zuivereAanvaarding (d : Erfgenaamdaad) (ondubbelzinnig alGekozen : Bool) (medeErfgenaamBeneficiair : Bool := false) : Bool := d != .beheerOfZorg && ondubbelzinnig && !alGekozen && !medeErfgenaamBeneficiair

/-- **Is een zus al beneficiair, dan kan de broer die vaders auto verkoopt daarmee niet meer per ongeluk zuiver aanvaarden.** Onttrekt hij goederen, dan staat hij wel met eigen geld in (art. 4:184 lid 2 onder c). -/
theorem art4_192_naZus (d : Erfgenaamdaad) (o g : Bool) : d.zuivereAanvaarding o g true = false ∧ ({ keuze := some .beneficiair, goederenOnttrokken := true } : Erfgenaamgedrag).metEigenVermogen = true := by cases d <;> cases o <;> cases g <;> decide

/-- Een termijn die de kantonrechter op verzoek van een belanghebbende stelt (art. 4:192 lid 2). -/
@[artikel "4:192" 2]
structure Keuzetermijn where
  /-- De belanghebbende liet de beschikking aan de erfgenaam betekenen, en daarna met vermelding daarvan inschrijven in het boedelregister. -/
  betekend : Dag
  ingeschreven : Dag
  duurInDagen : Nat
  /-- Verlengingen op verzoek van de erfgenaam: wanneer verleend, en tot en met welke dag. Ook zij komen in het boedelregister (`Boedelregisterfeit.keuzetermijn`). -/
  verlengingen : List (Dag × Dag) := []
  deriving DecidableEq, Repr

/-- Art. 4:192 lid 2: de eerste en de laatste dag. Zij gaat in op de dag nadat is betekend en ingeschreven; verlengen kan alleen voordat zij afloopt. -/
@[artikel "4:192" 2]
def Keuzetermijn.periode (k : Keuzetermijn) : Dag × Dag :=
  let start := max k.betekend k.ingeschreven
  (start + 1, k.verlengingen.foldl (fun t v => if v.1 ≤ t then max t v.2 else t) (start + k.duurInDagen))

/-- **Zolang de beschikking niet in het register staat, loopt er niets.** Vraagt hij om uitstel als de tijd al om is, dan is het te laat. -/
theorem art4_192_periode : let k : Keuzetermijn := { betekend := 10, ingeschreven := 14, duurInDagen := 30 }
    k.periode = (15, 44) ∧ { k with verlengingen := [(44, 60)] }.periode = (15, 60) ∧ { k with verlengingen := [(45, 60)] }.periode = (15, 44) ∧ { k with verlengingen := [(40, 60), (60, 70)] }.periode = (15, 70) := by decide

/-- **Wie vaders auto verkoopt, zit aan zijn schulden vast; wie de begrafenis regelt niet.** -/
theorem art4_192_auto (o : Bool) : Erfgenaamdaad.verkoopOfBezwaring.zuivereAanvaarding true false = true ∧ Erfgenaamdaad.beheerOfZorg.zuivereAanvaarding o false = false ∧ Erfgenaamdaad.verkoopOfBezwaring.zuivereAanvaarding o true = false := by cases o <;> decide

/-- De stand voor een erfgenaam die nog niet koos (art. 4:192 lid 2–4). -/
@[artikel "4:192" 2, artikel "4:192" 3, artikel "4:192" 4]
structure Stilzitten where
  /-- De eerste en laatste dag van de termijn die de kantonrechter stelde of verlengde (`Keuzetermijn.periode`). -/
  termijn : Option (Dag × Dag) := none
  /-- De dag waarop een mede-erfgenaam "door een verklaring" beneficiair aanvaardde (dus niet door tijdsverloop, zoals bij art. 4:193 lid 2), en die waarop hij dat hoorde. -/
  medeErfgenaamBeneficiair : Option Dag := none
  kennis : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 4:192 lid 4: tot wanneer hij na de beneficiaire aanvaarding van een ander nog zelf kan kiezen: tot het einde van de termijn die op dat tijdstip voor hem liep, en anders drie maanden nadat hij het hoorde. Was zijn termijn al verlopen, dan geldt hij als zuiver aanvaard hebbend (lid 3) en valt er niets
meer te kiezen. `none`: geen einde, of geen keuze meer; zie `geldtAls`. -/
@[artikel "4:192" 3, artikel "4:192" 4]
def Stilzitten.kiezenTot (s : Stilzitten) : Option Dag := s.medeErfgenaamBeneficiair.bind fun b =>
  let naKennis := s.kennis.bind (AlgemeneTermijnenwet.einddag · (.maanden 3))
  match s.termijn with
  | some (van, tot) => if tot < b then none else if van ≤ b then some tot else naKennis
  | none => naKennis

/-- Art. 4:192 lid 3 en 4: hoe wie stilzit op dag `op` geldt. Heeft een ander beneficiair aanvaard voordat de gestelde termijn afliep, dan geldt hij als beneficiair; liep een termijn af zonder dat, dan als zuiver. -/
@[artikel "4:192" 3, artikel "4:192" 4]
def Stilzitten.geldtAls (s : Stilzitten) (op : Dag) : Option Erfkeuze :=
  let zuiverDoorTermijn := s.termijn.any fun t => decide (t.2 < op) && !s.medeErfgenaamBeneficiair.any (· ≤ t.2)
  if zuiverDoorTermijn then some .zuiver else if s.medeErfgenaamBeneficiair.any (· ≤ op) then some .beneficiair else none

/-- **Niets doen is veilig zolang niemand een termijn laat stellen; daarna is het gevaarlijk.** Is er een voorzichtige zus die op tijd beneficiair aanvaardt, dan lift de stilzittende broer mee. -/
theorem art4_192_stilzitten (op : Dag) : ({} : Stilzitten).geldtAls op = none ∧ ({ termijn := some (70, 100) } : Stilzitten).geldtAls 101 = some .zuiver ∧ ({ termijn := some (70, 100), medeErfgenaamBeneficiair := some 90 } : Stilzitten).geldtAls 101 = some .beneficiair ∧
    ({ termijn := some (70, 100), medeErfgenaamBeneficiair := some 110 } : Stilzitten).geldtAls 111 = some .zuiver := by
  refine ⟨by simp [Stilzitten.geldtAls], by decide, by decide, by decide⟩

/-- **Hij kan dan nog drie maanden zelf kiezen, of zolang de termijn loopt die hij al had.** Een termijn die pas daarna wordt gesteld, kort die drie maanden niet in; was zijn termijn al voorbij, dan komt de voorzichtige zus te laat om hem te redden. -/
theorem art4_192_kiezenTot : let s : Stilzitten := { medeErfgenaamBeneficiair := some (Datum.nr ⟨2026, 1, 5⟩), kennis := some (Datum.nr ⟨2026, 1, 13⟩) }
    s.kiezenTot = some (Datum.nr ⟨2026, 4, 13⟩) ∧ { s with termijn := some (Datum.nr ⟨2026, 1, 1⟩, Datum.nr ⟨2026, 3, 1⟩) }.kiezenTot = some (Datum.nr ⟨2026, 3, 1⟩) ∧
    { s with termijn := some (Datum.nr ⟨2026, 2, 1⟩, Datum.nr ⟨2026, 3, 1⟩) }.kiezenTot = some (Datum.nr ⟨2026, 4, 13⟩) ∧ { s with termijn := some (Datum.nr ⟨2025, 12, 1⟩, Datum.nr ⟨2026, 1, 4⟩) }.kiezenTot = none := by decide +kernel

/-- **Op de grensdagen telt de termijn van de rechter mee**: begint of eindigt zij op de dag waarop de zus beneficiair aanvaardt, dan "liep" zij toen en heeft de broer tot het einde daarvan. Vanaf diezelfde dag geldt hij als beneficiair. -/
theorem art4_192_grensdagen : ({ medeErfgenaamBeneficiair := some 100, termijn := some (100, 130) } : Stilzitten).kiezenTot = some 130 ∧ ({ medeErfgenaamBeneficiair := some 100, termijn := some (70, 100) } : Stilzitten).kiezenTot = some 100 ∧
    ({ medeErfgenaamBeneficiair := some 100 } : Stilzitten).geldtAls 100 = some .beneficiair ∧ ({ medeErfgenaamBeneficiair := some 100 } : Stilzitten).geldtAls 99 = none := by decide

/-! ## Minderjarigen en anderen met een vertegenwoordiger (art. 4:193) -/

/-- Wat een wettelijke vertegenwoordiger voor de erfgenaam wil kiezen. -/
@[artikel "4:193" 1]
def art4_193_mag (k : Erfkeuze) (machtigingKantonrechter : Bool) : Bool := match k with
  | .zuiver => false
  | .beneficiair => true
  | .verworpen => machtigingKantonrechter

/-- Art. 4:193 lid 3: gelden de regels voor vertegenwoordigers? Niet als de curator in een faillissement voor de erfgenaam optreedt. -/
@[artikel "4:193" 3]
def art4_193_geldt (doorFaillissementscurator : Bool) : Bool := !doorFaillissementscurator

vereist Faillissementswet art "41" voor art4_193_geldt omdat "de curator aanvaardt alleen beneficiair en verwerpt met machtiging van de rechter-commissaris"

/-- Art. 4:193 lid 1–3: hoe een vertegenwoordigde erfgenaam op dag `op` geldt als zijn vertegenwoordiger niets doet: na drie maanden beneficiair. `verlengingen`: "een of meer malen", in volgorde, telkens wanneer verleend en tot en met welke dag; elk telt alleen als zij "voor de afloop" van de dan lopende termijn is verleend (art. 4:192 lid 2, tweede zin) en maakt die nooit korter. De kantonrechter kan het in het boedelregister laten aantekenen (`Boedelregisterfeit.tijdsverloopVertegenwoordiger`). Voor een curator in een faillissement geldt dit niet. -/
@[artikel "4:193" 1, artikel "4:193" 2, artikel "4:193" 3]
def art4_193_geldtAls (toegekomen : Dag) (verlengingen : List (Dag × Dag)) (op : Dag) (doorFaillissementscurator : Bool := false) : Option Erfkeuze :=
  if art4_193_geldt doorFaillissementscurator && ((AlgemeneTermijnenwet.einddag toegekomen (.maanden 3)).map fun e => verlengingen.foldl (fun t v => if v.1 ≤ t then max t v.2 else t) e).any (· < op) then some .beneficiair else none

/-- **Een kind komt niet door niets te doen met de schulden van opa te zitten**: zuiver aanvaarden kan niet, en als de ouders zwijgen geldt het als beneficiair. Verwerpen mag niet zonder de kantonrechter. -/
theorem art4_193_kind (m : Bool) (d op : Dag) (v : List (Dag × Dag)) : art4_193_mag .zuiver m = false ∧ art4_193_mag .verworpen false = false ∧ art4_193_geldtAls (Datum.nr ⟨2026, 1, 13⟩) [] (Datum.nr ⟨2026, 4, 14⟩) = some .beneficiair ∧ art4_193_geldtAls (Datum.nr ⟨2026, 1, 13⟩) [] (Datum.nr ⟨2026, 4, 13⟩) = none ∧
    art4_193_geldtAls (Datum.nr ⟨2026, 1, 13⟩) [(Datum.nr ⟨2026, 4, 1⟩, Datum.nr ⟨2026, 6, 1⟩)] (Datum.nr ⟨2026, 6, 1⟩) = none ∧ art4_193_geldtAls (Datum.nr ⟨2026, 1, 13⟩) [(Datum.nr ⟨2026, 5, 1⟩, Datum.nr ⟨2026, 6, 1⟩)] (Datum.nr ⟨2026, 5, 10⟩) = some .beneficiair ∧
    art4_193_geldtAls (Datum.nr ⟨2026, 1, 13⟩) [(Datum.nr ⟨2026, 1, 20⟩, Datum.nr ⟨2026, 2, 1⟩)] (Datum.nr ⟨2026, 4, 13⟩) = none ∧ art4_193_geldtAls d v op true = none ∧
    ({ keuze := some .beneficiair } : Erfgenaamgedrag).metEigenVermogen = false := by refine ⟨rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, rfl, by decide⟩

/-- **Op de laatste dag van de drie maanden kan de kantonrechter de voogd nog meer tijd geven**, een dag later niet meer. -/
theorem art4_193_verlengenLaatsteDag : let d := Datum.nr ⟨2026, 1, 13⟩; let op := Datum.nr ⟨2026, 5, 10⟩
    art4_193_geldtAls d [(Datum.nr ⟨2026, 4, 13⟩, Datum.nr ⟨2026, 6, 1⟩)] op = none ∧ art4_193_geldtAls d [(Datum.nr ⟨2026, 4, 14⟩, Datum.nr ⟨2026, 6, 1⟩)] op = some .beneficiair := by decide +kernel

/-- Ook een voogd die een gewone erfenis aanneemt, komt niet verder dan beneficiair; een erfenis met lasten vraagt daarbij nog een machtiging (art. 1:345). -/
theorem art4_193_voogd : Voogdhandeling.aannemenMetLast.kantonrechterNodig = true ∧ art4_193_mag .beneficiair false = true ∧ art4_193_mag .zuiver true = false := by decide

theorem art4_193_curator : art4_193_geldt true = false ∧ art4_193_geldt false = true := by decide

/-! ## Alsnog beneficiair (art. 4:194 en 4:194a) -/

/-- Wat een zuiver aanvaard hebbende erfgenaam ontdekte. -/
@[artikel "4:194" 1, artikel "4:194" 2, artikel "4:194a" 1]
inductive Ontdekking where
  /-- Art. 4:194 lid 1: een uiterste wil waardoor hij legaten en lasten minder goed uit zijn erfdeel kan betalen. -/
  | wilMetMeerLasten
  /-- Art. 4:194 lid 2: een uiterste wil die zijn erfdeel groter maakt. -/
  | groterErfdeel
  /-- Art. 4:194 lid 2: een gebeurtenis op deze dag die zijn erfdeel groter maakte, zoals een verwerping door een ander. -/
  | vergrotendeGebeurtenis (voorgevallenOp : Dag)
  /-- Art. 4:194a: een schuld; `hoordeTeKennen`: hij kende haar of behoorde haar te kennen. -/
  | schuld (kendeOfHoordeTeKennen : Bool)
  /-- Bijvoorbeeld dat het huis minder waard is. -/
  | tegenvallendeWaarde
  deriving DecidableEq, Repr

/-- Is het verzoek op tijd: binnen drie maanden na de ontdekking (art. 4:194 en 4:194a)? -/
@[artikel "4:194" 1, artikel "4:194" 2, artikel "4:194a" 1, artikel "4:194a" 2]
def binnenDrieMaandenNaOntdekking (ontdekt verzoek : Dag) : Bool := (AlgemeneTermijnenwet.einddag ontdekt (.maanden 3)).any (verzoek ≤ ·)

/-- Art. 4:194 en 4:194a lid 1: machtigt de kantonrechter hem om alsnog beneficiair te aanvaarden? Als hij zuiver heeft aanvaard, het pas daarna ontdekte (een gebeurtenis moet ook pas na zijn aanvaarding zijn voorgevallen), en het binnen drie maanden na de ontdekking vraagt. -/
@[artikel "4:194" 1, artikel "4:194" 2, artikel "4:194a" 1]
def Ontdekking.alsnogBeneficiair (o : Ontdekking) (zuiverAanvaardOp : Option Dag) (ontdekt verzoek : Dag) : Bool := zuiverAanvaardOp.any (· ≤ ontdekt) && binnenDrieMaandenNaOntdekking ontdekt verzoek && match o with
  | .wilMetMeerLasten | .groterErfdeel => true
  | .vergrotendeGebeurtenis d => zuiverAanvaardOp.any (· ≤ d)
  | .schuld k => !k
  | .tegenvallendeWaarde => false

/-- **Een onbekende belastingschuld van moeder kan nog worden afgewend, als je binnen drie maanden naar de kantonrechter gaat**; een huis dat minder opbrengt dan gedacht niet. Wie het al wist toen hij zuiver aanvaardde, komt te laat. -/
theorem art4_194a_belastingschuld (o v : Dag) (a : Option Dag) : let d := Datum.nr ⟨2026, 1, 13⟩
    (Ontdekking.schuld false).alsnogBeneficiair (some d) d (Datum.nr ⟨2026, 4, 13⟩) = true ∧ (Ontdekking.schuld false).alsnogBeneficiair (some d) d (Datum.nr ⟨2026, 4, 14⟩) = false ∧ Ontdekking.wilMetMeerLasten.alsnogBeneficiair (some (d + 1)) d (d + 2) = false ∧
    Ontdekking.wilMetMeerLasten.alsnogBeneficiair (some d) d d = true ∧ Ontdekking.groterErfdeel.alsnogBeneficiair (some d) d d = true ∧ Ontdekking.groterErfdeel.alsnogBeneficiair none d d = false ∧
    (Ontdekking.schuld true).alsnogBeneficiair a o v = false ∧ Ontdekking.tegenvallendeWaarde.alsnogBeneficiair a o v = false := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by simp [Ontdekking.alsnogBeneficiair], by simp [Ontdekking.alsnogBeneficiair]⟩

/-- Wat er op de nalatenschap van de erfgenaam drukt (art. 4:194 lid 1). -/
@[artikel "4:194" 1]
structure Erfdeellasten where
  /-- Alle schulden van de nalatenschap behalve legaten, bekend of niet. -/
  schulden : Nat
  bekendeLegaten : Nat := 0
  onbekendeLegaten : Nat := 0
  bekendeLasten : Nat := 0
  onbekendeLasten : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 4:194 lid 1, tweede zin: wat ook na de machtiging ten laste van zijn hele vermogen blijft: de schulden, met uitzondering van de legaten die hij niet kende, en de lasten die hij al kende, voor zover hij die ook zonder de nieuwe uiterste wil niet uit zijn erfdeel had kunnen betalen. -/
@[artikel "4:194" 1]
def Erfdeellasten.blijftEigenLast (e : Erfdeellasten) (oudErfdeel : Nat) : Nat := e.schulden + e.bekendeLegaten + e.bekendeLasten - oudErfdeel

/-- Art. 4:194 lid 2, tweede zin: hetzelfde bij een groter erfdeel: hij voldoet de schulden en lasten uit eigen vermogen voor zover dat ook zonder de ontdekking zo was geweest. Of hij ze kende, telt hier niet. `schuldenEnLasten`: die er zonder de ontdekking ook waren. -/
@[artikel "4:194" 2]
def art4_194_lid2_eigenLast (schuldenEnLasten oudErfdeel : Nat) : Nat := schuldenEnLasten - oudErfdeel

/-- **De machtiging maakt de oude vergissing niet goed, alleen de nieuwe**: wie al € 5.000 tekortkwam, blijft die betalen, ook als een deel van de schulden hem toen onbekend was. Alleen de legaten en lasten die hij toen niet kende, hoeven niet uit eigen zak. -/
theorem art4_194_oudeTekort (s e n m : Nat) (h : s ≤ e) : ({ schulden := s, onbekendeLegaten := n, onbekendeLasten := m } : Erfdeellasten).blijftEigenLast e = 0 ∧ ({ schulden := 25000, onbekendeLegaten := 40000 } : Erfdeellasten).blijftEigenLast 20000 = 5000 ∧
    ({ schulden := 15000, bekendeLegaten := 4000, bekendeLasten := 3000 } : Erfdeellasten).blijftEigenLast 20000 = 2000 ∧ art4_194_lid2_eigenLast 25000 20000 = 5000 := by
  refine ⟨by simp [Erfdeellasten.blijftEigenLast]; omega, by decide, by decide, by decide⟩

/-- Art. 4:194a lid 2: ontheffing als de schuld pas na vereffening of verdeling bekend wordt: welk deel hij nog moet betalen: niet meer dan wat hij uit de nalatenschap kreeg. Geen ontheffing als de schuldeiser door zijn gedrag mocht vertrouwen dat hij zou betalen. -/
@[artikel "4:194a" 2]
def art4_194a_lid2 (schuld uitNalatenschap : Nat) (naVereffeningOfVerdeling kendeOfHoordeTeKennen : Bool) (ontdekt verzoek : Dag) (schuldeiserMochtVertrouwen : Bool) : Nat :=
  if naVereffeningOfVerdeling && !kendeOfHoordeTeKennen && binnenDrieMaandenNaOntdekking ontdekt verzoek && !schuldeiserMochtVertrouwen then min schuld uitNalatenschap else schuld

/-- **Komt de rekening pas na de verdeling, dan betaal je hoogstens terug wat je erfde.** Beloofde je de schuldeiser al te betalen, dan alles. Komt zij eerder, dan is er alleen de weg van lid 1. -/
theorem art4_194a_naVerdeling (s u : Nat) (b : Bool) : let d := Datum.nr ⟨2026, 1, 13⟩
    art4_194a_lid2 30000 12000 true false d d false = 12000 ∧ art4_194a_lid2 s u true false d d true = s ∧ art4_194a_lid2 s u true true d d false = s ∧ art4_194a_lid2 s u false false d d b = s ∧ art4_194a_lid2 30000 12000 true false d (Datum.nr ⟨2026, 4, 14⟩) false = 30000 := by
  refine ⟨by decide +kernel, by simp [art4_194a_lid2], by simp [art4_194a_lid2], by simp [art4_194a_lid2], by decide +kernel⟩

/-! ## Beneficiair aanvaard: samen vereffenen (art. 4:195–4:200) -/

/-- Wie als erfgenaam geldt voor de vereffening (art. 4:195). -/
@[artikel "4:195" 1, artikel "4:195" 2]
inductive Vereffeningspersoon where
  | erfgenaam
  /-- De echtgenoot met een vruchtgebruik van titel 3, afdeling 2; `strekkingAnders`: uit de strekking van de bepaling waar het om gaat, volgt dat hij niet als erfgenaam telt. -/
  | echtgenootMetVruchtgebruik (strekkingAnders : Bool)
  | ander
  deriving DecidableEq, Repr

/-- Art. 4:195 lid 2: geldt hij als erfgenaam? -/
@[artikel "4:195" 2]
def Vereffeningspersoon.alsErfgenaam : Vereffeningspersoon → Bool
  | .erfgenaam => true
  | .echtgenootMetVruchtgebruik anders => !anders
  | .ander => false

/-- Art. 4:195: is hij vereffenaar? Heeft één erfgenaam beneficiair aanvaard en moet er "uit dien hoofde" worden vereffend, dan zijn alle erfgenamen dat, ook wie zuiver aanvaardde. Benoemde de rechtbank iemand, dan treedt die in hun plaats (art. 4:203 lid 2). -/
@[artikel "4:195" 1, artikel "4:195" 2, artikel "4:203" 2]
def art4_195_vereffenaar (keuzes : List (Option Erfkeuze)) (moetWegensBeneficiair : Bool) (wie : Vereffeningspersoon) (rechtbankBenoemdeVereffenaar : Bool := false) : Bool :=
  keuzes.contains (some .beneficiair) && moetWegensBeneficiair && wie.alsErfgenaam && !rechtbankBenoemdeVereffenaar

/-- **Eén voorzichtig kind maakt van alle kinderen vereffenaar**, en van de weduwe met vruchtgebruik ook, tot de rechtbank een ander benoemt. -/
theorem art4_195_eenGenoeg (w : Vereffeningspersoon) (k : List (Option Erfkeuze)) (m : Bool) : let ks := [some Erfkeuze.zuiver, some .beneficiair]
    art4_195_vereffenaar ks true .erfgenaam = true ∧ art4_195_vereffenaar ks true (.echtgenootMetVruchtgebruik false) = true ∧ art4_195_vereffenaar ks true (.echtgenootMetVruchtgebruik true) = false ∧ art4_195_vereffenaar ks true .ander = false ∧
    art4_195_vereffenaar ks false w = false ∧ art4_195_vereffenaar [some .zuiver, some .zuiver] true .erfgenaam = false ∧ art4_195_vereffenaar k m w true = false := by
  refine ⟨by decide, by decide, by decide, by decide, by simp [art4_195_vereffenaar], by decide, by simp [art4_195_vereffenaar]⟩

/-- Waardoor de kantonrechter over bekendmaking beslist (art. 4:196). -/
@[artikel "4:196"]
inductive Bekendmakingsaanleiding where
  | verzoekBelanghebbende
  | ambtshalve
  | verzoekAnder
  deriving DecidableEq, Repr

/-- Art. 4:196: moeten de erfgenamen de beneficiaire aanvaarding bekendmaken in de Staatscourant? Alleen als de kantonrechter dat gelast, op verzoek van een belanghebbende of ambtshalve. -/
@[artikel "4:196"]
def art4_196_bekendmaken (beneficiairAanvaard : Bool) (a : Bekendmakingsaanleiding) (kantonrechterGelast : Bool) : Bool := beneficiairAanvaard && a != .verzoekAnder && kantonrechterGelast

/-- Een boedelnotaris die in de Staatscourant komt (art. 4:197 lid 3). -/
@[artikel "4:197" 3]
structure Boedelnotaris where
  naam : String
  adres : String
  deriving DecidableEq, Repr

/-- Art. 4:197 lid 3: wat er over de boedelnotaris wordt bekendgemaakt, "op dezelfde wijze" als de aanvaarding: dat hij is aangewezen, met naam en adres. `none`: niets, omdat de aanvaarding niet bekend wordt gemaakt of er geen boedelnotaris is. -/
@[artikel "4:197" 3]
def art4_197_notarisBekendmaken (aanvaardingBekendgemaakt : Bool) (n : Option Boedelnotaris) : Option Boedelnotaris := if aanvaardingBekendgemaakt then n else none

/-- **Wie beneficiair aanvaardt, hoeft dat niet uit zichzelf in de Staatscourant te zetten.** Moet het wel, dan staat de notaris erbij. -/
theorem art4_196_staatscourant (n : Option Boedelnotaris) (a : Bekendmakingsaanleiding) (g : Bool) : art4_196_bekendmaken true a false = false ∧ art4_196_bekendmaken true .ambtshalve true = true ∧ art4_196_bekendmaken true .verzoekBelanghebbende true = true ∧ art4_196_bekendmaken true .verzoekAnder true = false ∧
    art4_196_bekendmaken false a g = false ∧ art4_197_notarisBekendmaken true n = n ∧ art4_197_notarisBekendmaken false n = none := by cases a <;> simp [art4_196_bekendmaken, art4_197_notarisBekendmaken]

/-- Wat een boedelnotaris bij het begin moet doen (art. 4:197 lid 1 en 2, tweede zin). -/
@[artikel "4:197" 1, artikel "4:197" 2]
inductive Notarisplicht where
  /-- Zich als boedelnotaris, of de vervanging, laten inschrijven in het boedelregister. -/
  | inschrijven
  /-- "Zo spoedig mogelijk" kennis geven aan deze persoon. -/
  | kennisgeven (aan : String)
  deriving DecidableEq, Repr

/-- Art. 4:197 lid 1 en 2: de plichten. Wie op verzoek van een erfgenaam optreedt, bericht de overige erfgenamen; wie een ander vervangt, alle erfgenamen en de eerstaangewezene. -/
@[artikel "4:197" 1, artikel "4:197" 2]
def art4_197_plichten (erfgenamen : List String) (opVerzoekVan : String) (vervangt : Option String) : List Notarisplicht :=
  .inschrijven :: match vervangt with
    | none => (erfgenamen.filter (· != opVerzoekVan)).map .kennisgeven
    | some eerste => .kennisgeven eerste :: erfgenamen.map .kennisgeven

/-- Kiest Anna notaris Kok, dan schrijft Kok haar broers aan; komt notaris Smit in zijn plaats, dan hoort ook Kok dat. -/
theorem art4_197_kok : art4_197_plichten ["Anna", "Bram"] "Anna" none = [.inschrijven, .kennisgeven "Bram"] ∧ art4_197_plichten ["Anna", "Bram"] "Bram" (some "Kok") = [.inschrijven, .kennisgeven "Kok", .kennisgeven "Anna", .kennisgeven "Bram"] := by decide

/-- Een verzoek om een andere boedelnotaris (art. 4:197 lid 2). -/
@[artikel "4:197" 1, artikel "4:197" 2]
structure Notariswissel where
  kennisgeving : Dag
  verzoek : Dag
  verzoekers : Nat
  erfgenamen : Nat
  /-- Het deel dat de verzoekers samen hebben, als `deel` van `geheel`. -/
  deel : Nat
  geheel : Nat
  nieuweBereid : Bool := true
  deriving DecidableEq, Repr

/-- Art. 4:197 lid 2: kan de kantonrechter een andere notaris aanwijzen? Op verzoek van de meerderheid, of van wie samen meer dan de helft heeft, binnen een maand. -/
@[artikel "4:197" 2]
def Notariswissel.mogelijk (n : Notariswissel) : Bool := n.nieuweBereid && (AlgemeneTermijnenwet.einddag n.kennisgeving (.maanden 1)).any (n.verzoek ≤ ·) && (decide (n.erfgenamen < 2 * n.verzoekers) || decide (n.geheel < 2 * n.deel))

/-- **De erfgenaam die het eerst een notaris kiest, wint, tenzij de meerderheid binnen een maand in actie komt**; precies de helft is niet genoeg. -/
theorem art4_197_helft : let k := Datum.nr ⟨2026, 1, 13⟩
    let n : Notariswissel := { kennisgeving := k, verzoek := k, verzoekers := 1, erfgenamen := 2, deel := 1, geheel := 2 }
    n.mogelijk = false ∧ { n with erfgenamen := 3, deel := 101, geheel := 200 }.mogelijk = true ∧ { n with verzoekers := 2, erfgenamen := 3, deel := 1, geheel := 9 }.mogelijk = true ∧ { n with verzoekers := 2, nieuweBereid := false }.mogelijk = false ∧
    { n with verzoek := Datum.nr ⟨2026, 2, 13⟩, verzoekers := 2 }.mogelijk = true ∧ { n with verzoek := Datum.nr ⟨2026, 2, 17⟩, verzoekers := 2 }.mogelijk = false := by decide +kernel

/-- Art. 4:198: mag één erfgenaam als vereffenaar deze handeling alleen verrichten? Zo nodig onderhoud, behoud en wat niet kan wachten; verder samen, tenzij de kantonrechter anders bepaalt (`kantonrechter`: ruimer of juist beperkter). -/
@[artikel "4:198"]
def art4_198_alleen (onderhoudBehoudOfSpoed : Bool) (kantonrechter : Option Bool) : Bool := kantonrechter.getD onderhoudBehoudOfSpoed

/-- **Benoemde vereffenaars mogen elk alleen handelen, erfgenamen-vereffenaars niet.** De wet draait het uitgangspunt om (art. 4:198 en 4:206 lid 2). -/
theorem art4_198_omgekeerd (b : Bool) : art4_198_alleen false none = false ∧ art4_198_alleen true none = true ∧ art4_198_alleen b (some true) = true ∧ art4_198_alleen b (some false) = false ∧ meerBeheerders .vereffenaar false false .geen = true := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Wie om zekerheid van een beneficiaire erfgenaam vraagt (art. 4:199 lid 1). -/
@[artikel "4:199" 1]
inductive Zekerheidsverzoeker where
  | belanghebbende | boedelnotaris | ander
  deriving DecidableEq, Repr

/-- Art. 4:199 lid 1: welk bedrag aan zekerheid een erfgenaam moet stellen: wat de kantonrechter vaststelt, als de nalatenschap beneficiair is aanvaard en de juiste persoon erom vraagt. Ook de aard bepaalt de kantonrechter. -/
@[artikel "4:199" 1]
def art4_199_zekerheid (beneficiairAanvaard : Bool) (v : Zekerheidsverzoeker) (kantonrechter : Option Nat) : Option Nat := if beneficiairAanvaard && v != .ander then kantonrechter else none

/-- Art. 4:199 lid 1 en 4:203 lid 1 onder b: voldoet hij niet aan de last? Dan kan de rechtbank een vereffenaar benoemen. `aardJuist`: in de voorgeschreven vorm. -/
@[artikel "4:199" 1]
def art4_199_zekerheidGeschonden (last : Option Nat) (gesteld : Nat) (aardJuist : Bool) : Bool := last.any fun b => decide (gesteld < b) || !aardJuist

/-- Art. 4:199 lid 2: moet een erfgenaam aan wie dit blijkt, "ten spoedigste" bij de kantonrechter melden dat de schulden de baten overtreffen? Alleen bij een beneficiair aanvaarde nalatenschap. -/
@[artikel "4:199" 2]
def art4_199_melden (beneficiairAanvaard gebleken : Bool) (goederen schulden : Nat) : Bool := beneficiairAanvaard && gebleken && decide (goederen < schulden)

/-- **Blijkt een beneficiair aanvaarde boedel negatief, dan moet dat meteen naar de kantonrechter**, ook als het om een euro gaat. Bij zuivere aanvaarding hoeft dat niet. -/
theorem art4_199_tekort (g s : Nat) (b : Bool) (k : Option Nat) : art4_199_melden true true 10000 10001 = true ∧ art4_199_melden true true 10000 10000 = false ∧ art4_199_melden false b g s = false ∧ art4_199_melden b false g s = false ∧
    art4_199_zekerheidGeschonden (art4_199_zekerheid true .boedelnotaris (some 5000)) 4000 true = true ∧ art4_199_zekerheidGeschonden (some 5000) 5000 true = false ∧ art4_199_zekerheidGeschonden (some 5000) 5000 false = true ∧ art4_199_zekerheidGeschonden none g b = false ∧
    art4_199_zekerheid true .ander k = none ∧ art4_199_zekerheid false .belanghebbende k = none := by
  refine ⟨by decide, by decide, by simp [art4_199_melden], by simp [art4_199_melden], by decide, by decide, by decide, rfl, rfl, rfl⟩

/-- Art. 4:200 lid 1: geldt de bescherming van dit artikel? Alleen voor wie beneficiair aanvaardde, tot het einde van de vereffening, en niet als hij met zijn hele vermogen aansprakelijk is. Leeskeuze: dat hij dat alleen voor een uitgestelde legitieme is (art. 4:87 lid 5), neemt de bescherming niet weg. -/
@[artikel "4:200" 1]
def Erfgenaamgedrag.beschermd200 (e : Erfgenaamgedrag) (vereffeningLoopt : Bool) : Bool := e.keuze == some .beneficiair && vereffeningLoopt && !{ e with uitstelLegitieme := .geen }.metEigenVermogen

/-- Art. 4:200 lid 1 en 2: gaan vorderingen en beperkte rechten tussen de erflater en deze erfgenaam door vermenging teniet? `none`: hij heeft nog niet gekozen, dus dat staat nog niet vast. Wie verwierp, volgt de erflater niet op en houdt zijn eigen vordering. -/
@[artikel "4:200" 1, artikel "4:200" 2]
def art4_200_vermenging (e : Erfgenaamgedrag) (vereffeningLoopt : Bool) : Option Bool := match e.keuze with
  | none => none
  | some .verworpen => some false
  | some _ => some (!e.beschermd200 vereffeningLoopt)

/-- Wat de erfgenaam uit eigen zak betaalde (art. 4:200 lid 3). -/
@[artikel "4:200" 3]
inductive Voorgeschoten where
  | schuld (s : Nalatenschapsschuld) (bedrag : Nat)
  /-- Een last die verplicht tot een uitgave in geld ten laste van de nalatenschap. -/
  | lastInGeld (bedrag : Nat)
  deriving DecidableEq, Repr

/-- Art. 4:200 lid 3: voor welk bedrag, en in welke rang, hij dan schuldeiser van de nalatenschap is: "voor het bedrag van die schuld in de rang die zij had"; kreeg hij korting, dan dus toch voor de hele schuld. Een last in geld staat in rang gelijk met een legaat (art. 4:130 lid 3). -/
@[artikel "4:200" 1, artikel "4:200" 3]
def art4_200_inDePlaats (v : Voorgeschoten) (metF : Bool) (e : Erfgenaamgedrag) (vereffeningLoopt : Bool) : Option (Nat × Nat) :=
  if !e.beschermd200 vereffeningLoopt then none else some (match v with
    | .schuld s n => (n, s.rang metF)
    | .lastInGeld n => (n, Nalatenschapsschuld.legaat.rang metF))

/-- **Wie beneficiair aanvaardt, krijgt de voorgeschoten uitvaart met voorrang terug, en wat hij van vader te goed had ook.** Bij zuivere aanvaarding vloeit alles ineen; wie verwierp, blijft gewoon schuldeiser voor wat hij al te goed had. -/
theorem art4_200_uitvaart (v : Voorgeschoten) (b : Bool) : let e : Erfgenaamgedrag := { keuze := some .beneficiair }
    art4_200_inDePlaats (.schuld .lijkbezorging 6000) false e true = some (6000, 0) ∧ art4_200_inDePlaats (.lastInGeld 500) false e true = some (500, 5) ∧ art4_200_inDePlaats v b e false = none ∧ art4_200_inDePlaats v b { keuze := some .verworpen } true = none ∧ art4_200_inDePlaats v b { keuze := none } true = none ∧
    art4_200_inDePlaats v b { keuze := some .zuiver, ontheven := true } true = none ∧ art4_200_vermenging e true = some false ∧ art4_200_vermenging e false = some true ∧ art4_200_vermenging { keuze := some .zuiver } true = some true ∧
    art4_200_vermenging { keuze := some .beneficiair, goederenOnttrokken := true } true = some true ∧ art4_200_vermenging { keuze := some .verworpen } b = some false := by
  refine ⟨by decide, by decide, rfl, rfl, rfl, rfl, by decide, by decide, by decide, by decide, rfl⟩

/-! ## Legaten (art. 4:201) -/

/-- Art. 4:201: heeft de legataris het legaat op dag `op`? Hij krijgt het vanzelf, zonder aanvaarding, tot hij het verwerpt. Verwerpen kan niet meer na aanvaarding of na het verstrijken van een termijn van de kantonrechter; het is vormvrij maar moet ondubbelzinnig zijn. -/
@[artikel "4:201" 1, artikel "4:201" 2, artikel "4:201" 3]
def art4_201_heeftLegaat (verworpenOp aanvaardOp termijnTot : Option Dag) (ondubbelzinnig : Bool) (op : Dag) : Bool :=
  !(verworpenOp.any fun v => decide (v ≤ op) && ondubbelzinnig && !aanvaardOp.any (· ≤ v) && termijnTot.all (v ≤ ·))

/-- **Zwijgen betekent bij een legaat ja, en bij een erfenis nog niets.** -/
theorem art4_201_zwijgen (t : Option Dag) (o : Bool) (op : Dag) : art4_201_heeftLegaat none none t o op = true ∧ ({} : Stilzitten).geldtAls 5 = none ∧ art4_201_heeftLegaat (some 5) none none true 5 = false ∧ art4_201_heeftLegaat (some 5) none none true 4 = true ∧
    art4_201_heeftLegaat (some 5) (some 4) none true 9 = true ∧ art4_201_heeftLegaat (some 12) none (some 10) true 20 = true ∧ art4_201_heeftLegaat (some 10) none (some 10) true 20 = false ∧ art4_201_heeftLegaat (some 5) none none false 9 = true := by
  refine ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **Wie een legaat aanneemt, kan het diezelfde dag niet meer verwerpen**; wie eerst verwerpt, is het kwijt, ook als hij de dag erna spijt heeft. -/
theorem art4_201_zelfdeDag : art4_201_heeftLegaat (some 5) (some 5) none true 5 = true ∧ art4_201_heeftLegaat (some 5) (some 6) none true 6 = false := by decide

/-- Op de laatste dag van de termijn kan hij nog kiezen; de dag erna geldt hij als zuiver aanvaardend. Koos een mede-erfgenaam op die laatste dag nog beneficiair, dan geldt hij ook als beneficiair. -/
theorem art4_192_laatsteDag : ({ termijn := some (70, 100) } : Stilzitten).geldtAls 100 = none ∧ ({ termijn := some (70, 100) } : Stilzitten).geldtAls 101 = some .zuiver ∧ ({ termijn := some (70, 100), medeErfgenaamBeneficiair := some 100 } : Stilzitten).geldtAls 101 = some .beneficiair := by decide

/-- **Verwierp een zus al voordat hij zuiver aanvaardde, dan kan hij daar later niet op terugkomen**; deed zij het erna, dan wel. Over wat er door een vervulde voorwaarde bij komt, kiest hij één keer. Een weduwe die wegens een uitgestelde legitieme geheel aansprakelijk is, houdt voor het overige haar bescherming. -/
theorem art4_194_zusVerwerpt : (Ontdekking.vergrotendeGebeurtenis 50).alsnogBeneficiair (some 60) 70 71 = false ∧ (Ontdekking.vergrotendeGebeurtenis 65).alsnogBeneficiair (some 60) 70 71 = true ∧
    ({ keuze := .beneficiair, aangroeiDoorVoorwaarde := true, alGekozen := some .zuiver } : Keuzeverklaring).geldig = true ∧ ({ keuze := .beneficiair, aangroeiDoorVoorwaarde := true, alGekozen := some .zuiver, aangroeiAlGekozen := true } : Keuzeverklaring).geldig = false ∧
    ({ keuze := some .beneficiair, uitstelLegitieme := .wettelijkeVerdeling } : Erfgenaamgedrag).beschermd200 true = true := by decide +kernel

/-- **Verwerpt een zus op dezelfde dag als waarop hij zuiver aanvaardt, dan kan hij nog terug; de dag ervoor niet.** De wet zegt "na zijn aanvaarding"; het model rekent in dagen en geeft hem hier het voordeel. -/
theorem art4_194_zelfdeDag : (Ontdekking.vergrotendeGebeurtenis 60).alsnogBeneficiair (some 60) 70 71 = true ∧ (Ontdekking.vergrotendeGebeurtenis 59).alsnogBeneficiair (some 60) 70 71 = false := by decide +kernel

/-- Een tweede verlenging, verleend terwijl de eerste nog liep, telt ook. -/
theorem art4_193_tweemaal : let v := [(Datum.nr ⟨2026, 4, 1⟩, Datum.nr ⟨2026, 6, 1⟩), (Datum.nr ⟨2026, 5, 20⟩, Datum.nr ⟨2026, 9, 1⟩)]
    art4_193_geldtAls (Datum.nr ⟨2026, 1, 13⟩) v (Datum.nr ⟨2026, 9, 1⟩) = none ∧ art4_193_geldtAls (Datum.nr ⟨2026, 1, 13⟩) v (Datum.nr ⟨2026, 9, 2⟩) = some .beneficiair := by decide +kernel

end Wetgeving.BurgerlijkWetboek
