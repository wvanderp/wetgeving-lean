import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.LegitiemePortie

/-!
# Burgerlijk Wetboek Boek 4, titel 4, afdeling 3: de legitieme geldend maken (art. 4:79–4:92 en 4:34)

Bron: BWBR0002761, toestand 1 juli 2025.
<https://wetten.overheid.nl/BWBR0002761/2025-07-01>

Een legitimaris is schuldeiser, geen erfgenaam. Hij krijgt geld van de erfgenamen of, als dat niet genoeg is, van wie giften kreeg.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater maandenLater)

/-! ## De vordering (art. 4:79, 4:80 en 4:84) -/

/-- Op wie de legitimaris een vordering kan krijgen (art. 4:79 en 4:80 lid 1). -/
@[artikel "4:79", artikel "4:80" 1]
inductive Legitiemeschuldenaar where
  | gezamenlijkeErfgenamen
  /-- Bij een wettelijke verdeling (art. 4:13). -/
  | echtgenoot
  /-- Door inkorting van een gift (art. 4:89). -/
  | begiftigde
  deriving DecidableEq, Repr

/-- Art. 4:79 en 4:89 lid 1: wie moet betalen, in volgorde: eerst de nalatenschap, en alleen voor wat tekortkomt een begiftigde. -/
@[artikel "4:79", artikel "4:80" 1, artikel "4:89" 1]
def legitiemeSchuldenaren (verdeeldNaar13 : Bool) (tekort : Nat) : List Legitiemeschuldenaar :=
  (if verdeeldNaar13 then .echtgenoot else .gezamenlijkeErfgenamen) :: if tekort = 0 then [] else [.begiftigde]

/-- **Bij een gewoon gezin moet een onterfd kind bij moeder zijn, niet bij zijn broers.** Een vriend die geld kreeg, komt pas in beeld als de nalatenschap tekortschiet. -/
theorem art4_79_moeder : legitiemeSchuldenaren true 0 = [.echtgenoot] ∧ legitiemeSchuldenaren false 5 = [.gezamenlijkeErfgenamen, .begiftigde] := by decide

/-- Art. 4:80 lid 2: de waarde die er voor de legitimarissen samen is: de goederen min de schulden a, b, c en f. -/
@[artikel "4:80" 2]
def Boedel.waardeVoorLegitieme (b : Boedel) : Nat := b.na [.vanErflater, .lijkbezorging, .vereffening, .wettelijkeRechten]

/-- Art. 4:80 lid 2: de vorderingen, zo nodig evenredig verminderd. -/
@[artikel "4:80" 2]
def Boedel.legitiemeUitNalatenschap (b : Boedel) (vorderingen : List Nat) : List Nat := verdeelGroep b.waardeVoorLegitieme vorderingen

/-- Zonder giften is de berekeningswaarde precies wat er voor de legitimarissen is (art. 4:65 en 4:80 lid 2). -/
theorem art4_80_alsMassa (b : Boedel) (d : Dag) : b.legitimaireMassa [] d = b.waardeVoorLegitieme := by simp [Boedel.legitimaireMassa, Boedel.waardeVoorLegitieme, Boedel.na]

/-- **Zonder giften is er altijd genoeg voor alle legitimarissen**: hun porties zijn samen hoogstens de helft. Inkorten van giften is dus alleen nodig als er giften zijn. -/
theorem art4_80_genoegZonderGiften (b : Boedel) (d : Dag) (k o : Nat) (e : Bool) : (k + o) * art4_64_portie (b.legitimaireMassa [] d) (art4_64_aantal e k o) ≤ b.waardeVoorLegitieme := by
  rw [art4_80_alsMassa]
  exact Nat.le_trans (art4_64_helftVrij _ k o e) (Nat.div_le_self _ _)

theorem art4_80_verminderd : ({ goederen := 90000, schulden := [(.vanErflater, 60000)] } : Boedel).legitiemeUitNalatenschap [20000, 40000] = [10000, 20000] := by decide

/-- Art. 4:84: de verhoging: enkelvoudig, het deel van de wettelijke rente boven zes procent, vanaf de dag dat hij aanspraak maakte (niet vanaf het overlijden). -/
@[artikel "4:84"]
def art4_84_verhoging (voet : Dag → Nat) (vordering : Nat) (aanspraak : Dag) (jaren : Nat) : Nat := enkelvoudigeRente (bovenZesProcent voet) vordering aanspraak jaren

/-- De maatstaf is dezelfde als bij de wettelijke verdeling; alleen het begin verschilt. **Wie wacht met vragen, mist rente.** -/
theorem art4_84_alsArt13 (voet : Dag → Nat) (v : Nat) (d : Dag) (n : Nat) : art4_84_verhoging voet v d n = art4_13_verhoging voet none v d n := rfl

/-! ## Wanneer opeisbaar (art. 4:81–4:83 en 4:86) -/

/-- Waar de opeisbaarheid van afhangt. -/
@[artikel "4:81" 1, artikel "4:81" 2, artikel "4:81" 3, artikel "4:81" 4, artikel "4:82", artikel "4:83", artikel "4:86"]
structure Legitiemeopeisbaarheid where
  /-- Het overlijden, of bij een vermiste de dag waarop de beschikking in kracht van gewijsde ging (art. 4:86). -/
  begin' : Dag
  verdeeldNaar13 : Bool := false
  langstlevende : Langstlevende := {}
  /-- Lid 3: goederen kunnen nog met een vruchtgebruik van art. 4:29 of 4:30 worden belast. -/
  vruchtgebruikNogMogelijk : Bool := false
  /-- Lid 4: zo'n vruchtgebruik bestaat. -/
  vruchtgebruikBestaat : Bool := false
  /-- Art. 4:82: het testament stelt de vordering uit tot het overlijden van de echtgenoot of andere levensgezel. -/
  uitgesteldTotOverlijden : Bool := false
  deriving DecidableEq, Repr

/-- Is de langstlevende failliet of in de schuldsanering? -/
@[artikel "4:81" 2, artikel "4:81" 6]
def Langstlevende.insolvent (l : Langstlevende) (op : Dag) : Bool := l.failliet.any (· ≤ op) || l.inSanering op

/-- Art. 4:81–4:83: is de vordering op dag `op` opeisbaar tegenover de echtgenoot of levensgezel? Vaste leeskeuze: het uitstel van art. 4:82 gaat ook bij insolventie door, omdat dat artikel alleen het overlijden noemt; andere omstandigheden kan de erflater met art. 4:83 regelen (`gevalUitTestament`). -/
@[artikel "4:81" 1, artikel "4:81" 2, artikel "4:81" 3, artikel "4:81" 4, artikel "4:81" 6, artikel "4:82", artikel "4:83", artikel "4:86"]
def Legitiemeopeisbaarheid.opeisbaar (o : Legitiemeopeisbaarheid) (op : Dag) : Bool :=
  let l := o.langstlevende
  if o.vruchtgebruikNogMogelijk then false
  else if o.vruchtgebruikBestaat then l.insolvent op
  else if o.uitgesteldTotOverlijden then l.overleden.any (· ≤ op) || l.gevalUitTestament.any (· ≤ op)
  else if o.verdeeldNaar13 then l.vorderingOpeisbaar op
  else decide (maandenLater o.begin' 6 < op)

vereist Faillissementswet art "356" lid 2 voor Legitiemeopeisbaarheid.opeisbaar omdat "na de schuldsanering is de rest van de vordering weer niet opeisbaar"
vereist Faillissementswet art "358" lid 1 voor Legitiemeopeisbaarheid.opeisbaar omdat "de schone lei geldt niet voor de vordering van de legitimaris"

/-- Mag de erflater de vordering tot het overlijden van deze persoon uitstellen (art. 4:82)? -/
@[artikel "4:82"]
inductive Uitstelgerechtigde where
  /-- Niet van tafel en bed gescheiden. -/
  | echtgenoot
  | levensgezel (gemeenschappelijkeHuishouding notarieelSamenlevingscontract : Bool)
  | ander
  deriving DecidableEq, Repr

@[artikel "4:82", artikel "4:129"]
def Uitstelgerechtigde.uitstelMogelijk : Uitstelgerechtigde → Bool
  | .echtgenoot => true
  | .levensgezel h n => h && n
  | .ander => false

/-- **Een onterfd kind moet meestal wachten tot moeder overlijdt, ook als zij niet de wettelijke verdeling volgt maar vader dat in zijn testament zette.** Is er geen echtgenoot, dan is het een half jaar. -/
theorem art4_81_wachten (b op : Dag) : ({ begin' := b, verdeeldNaar13 := true } : Legitiemeopeisbaarheid).opeisbaar op = false ∧ ({ begin' := b, uitgesteldTotOverlijden := true } : Legitiemeopeisbaarheid).opeisbaar op = false ∧
    ({ begin' := b } : Legitiemeopeisbaarheid).opeisbaar op = decide (maandenLater b 6 < op) := by
  simp [Legitiemeopeisbaarheid.opeisbaar, Langstlevende.vorderingOpeisbaar, Langstlevende.inSanering]

/-- **Samenwonen zonder notaris is niet genoeg om de vriendin tegen de kinderen te beschermen.** -/
theorem art4_82_notaris : (Uitstelgerechtigde.levensgezel true false).uitstelMogelijk = false ∧ (Uitstelgerechtigde.levensgezel true true).uitstelMogelijk = true ∧ Uitstelgerechtigde.ander.uitstelMogelijk = false := by decide

/-- **Bij insolventie van de weduwe loopt de legitieme gelijk met de vordering van de andere kinderen op, behalve onder de clausule van art. 4:82.** Dan kan een onterfd kind te laat komen. -/
theorem art4_82_insolventie (b f : Dag) : ({ begin' := b, verdeeldNaar13 := true, langstlevende := { failliet := some f } } : Legitiemeopeisbaarheid).opeisbaar f = true ∧
    ({ begin' := b, vruchtgebruikBestaat := true, langstlevende := { failliet := some f } } : Legitiemeopeisbaarheid).opeisbaar f = true ∧
    ({ begin' := b, uitgesteldTotOverlijden := true, langstlevende := { failliet := some f } } : Legitiemeopeisbaarheid).opeisbaar f = false := by
  simp [Legitiemeopeisbaarheid.opeisbaar, Langstlevende.vorderingOpeisbaar, Langstlevende.insolvent]

/-- Art. 4:81 lid 5: wat bij bestaand vruchtgebruik van een andere erfgenaam kan worden gevorderd: naar zijn aandeel in de onbelaste goederen, gemeten aan alle goederen. -/
@[artikel "4:81" 5]
def art4_81_lid5 (vordering aandeelInOnbelast alleGoederen : Nat) : Nat := vordering * aandeelInOnbelast / alleGoederen

/-- **Een zoon wiens hele erfenis onder het vruchtgebruik van de weduwe valt, hoeft zijn onterfde zus nog niets te betalen.** -/
theorem art4_81_lid5_belast (v g : Nat) : art4_81_lid5 v 0 g = 0 ∧ art4_81_lid5 30000 50000 200000 = 7500 := by simp [art4_81_lid5]

/-! ## Vervallen (art. 4:85) -/

/-- Art. 4:85 lid 1: de laatste dag om te verklaren dat hij zijn legitieme wil: vijf jaar, of een redelijke termijn die een belanghebbende stelde. -/
@[artikel "4:85" 1, artikel "4:86"]
def art4_85_verklarenTot (begin' : Dag) (gesteld : Option Dag) : Dag := gesteld.elim (jarenLater begin' 5) (min (jarenLater begin' 5))

/-- Art. 4:85 lid 2: vervalt het deel ten laste van de echtgenoot? Als na negen maanden nog niet vaststaat hoeveel vruchtgebruik van art. 4:30 hij wil, en de legitimaris zich toen niet had gemeld. De kantonrechter kan verlengen (art. 4:77). -/
@[artikel "4:85" 2, artikel "4:86", artikel "4:77"]
def art4_85_lid2_vervalt (begin' : Dag) (vruchtgebruikStaatVastOp verklaardAanEchtgenoot verlengdTot : Option Dag) : Bool :=
  let uiterst := verlengdTot.getD (maandenLater begin' 9)
  !vruchtgebruikStaatVastOp.any (· ≤ maandenLater begin' 9) && !verklaardAanEchtgenoot.any (· ≤ uiterst)

/-- **Vijf jaar lijkt lang, maar tegenover de weduwe kan het al na negen maanden te laat zijn.** -/
theorem art4_85_negenMaanden : let d := Datum.nr ⟨2026, 1, 10⟩
    art4_85_verklarenTot d none = Datum.nr ⟨2031, 1, 10⟩ ∧ art4_85_lid2_vervalt d none (some (Datum.nr ⟨2026, 10, 11⟩)) none = true ∧ art4_85_lid2_vervalt d none (some (Datum.nr ⟨2026, 10, 10⟩)) none = false ∧
    art4_85_lid2_vervalt d (some (Datum.nr ⟨2026, 5, 1⟩)) none none = false := by decide +kernel

/-- Een gestelde termijn kan de vijf jaar nooit langer maken. -/
theorem art4_85_hoogstensVijf (b t : Dag) : art4_85_verklarenTot b (some t) ≤ jarenLater b 5 := Nat.min_le_left _ _

/-! ## Wie het draagt (art. 4:87 en 4:88) -/

/-- Waaruit de legitieme wordt betaald (art. 4:87 lid 1–3 en 7). -/
@[artikel "4:87" 1, artikel "4:87" 2, artikel "4:87" 3, artikel "4:87" 7]
structure Inkortingslagen where
  /-- Lid 1: het deel dat bij plaatsvervulling naar een afstammeling van de onterfde legitimaris gaat, als het testament niet anders zegt. -/
  aanAfstammelingVanHem : Nat := 0
  /-- Lid 1: de rest waarover niet door erfstelling of legaat is beschikt. -/
  onbeschikt : Nat := 0
  /-- Lid 2: erfstellingen en legaten, en lasten die geld of een goed kosten (lid 7). -/
  makingen : List Nat := []
  /-- Lid 2: makingen ter voldoening aan een natuurlijke verbintenis. -/
  natuurlijkeVerbintenissen : List Nat := []
  /-- Lid 3: wat een andere legitimaris niet boven zijn eigen portie krijgt. -/
  binnenLegitiemeVanAnder : List Nat := []
  deriving DecidableEq, Repr

/-- Art. 4:87 lid 1–3: hoeveel elke laag bijdraagt. Dezelfde rekenwijze als bij rangen van schuldeisers (art. 3:277), maar nu met wat ieder kan missen. -/
@[artikel "4:87" 1, artikel "4:87" 2, artikel "4:87" 3]
def Inkortingslagen.inkorten (l : Inkortingslagen) (schuld : Nat) : List (List Nat) :=
  verdeelOpbrengst schuld [[l.aanAfstammelingVanHem], [l.onbeschikt], l.makingen, l.natuurlijkeVerbintenissen, l.binnenLegitiemeVanAnder]

/-- **De kinderen van de onterfde zoon betalen hun eigen vader als eersten**, daarna de rest van de erfgenamen, dan wie iets in het testament kreeg, en een legaat uit morele plicht pas daarna. -/
theorem art4_87_volgorde : let l : Inkortingslagen := { aanAfstammelingVanHem := 20, onbeschikt := 30, makingen := [40, 60], natuurlijkeVerbintenissen := [25] }
    l.inkorten 15 = [[15], [0], [0, 0], [0], []] ∧ l.inkorten 100 = [[20], [30], [20, 30], [0], []] ∧ l.inkorten 160 = [[20], [30], [40, 60], [10], []] := by decide

/-- Er wordt nooit meer ingekort dan de legitimaris te vorderen heeft. -/
theorem art4_87_nietMeer (l : Inkortingslagen) (s : Nat) : ((l.inkorten s).map List.sum).sum ≤ s := art3_277_nietMeer _ _

/-- Art. 4:87 lid 3: moet ook een andere legitimaris inleveren, dan krijgen beiden hetzelfde deel van hun portie. `beschikbaar`: wat er voor hen beiden samen is. -/
@[artikel "4:87" 3]
def art4_87_lid3 (beschikbaar portie andereLegitieme : Nat) : List Nat := verdeelGroep beschikbaar [portie, andereLegitieme]

/-- **Twee kinderen met een gelijke legitieme eindigen gelijk**, ook als alleen de een in het testament staat. -/
theorem art4_87_lid3_gelijk (b p : Nat) : art4_87_lid3 b p p = [(art4_87_lid3 b p p).headD 0, (art4_87_lid3 b p p).headD 0] := by
  unfold art4_87_lid3 verdeelGroep
  split <;> simp [evenredig]

/-- Art. 4:87 lid 4: wie een legaat inkort door een verklaring aan de legataris. -/
@[artikel "4:87" 4]
def inkortingDoor (verdeeldNaar13 : Bool) : Legitiemeschuldenaar := if verdeeldNaar13 then .echtgenoot else .gezamenlijkeErfgenamen

/-- Het is dezelfde persoon als op wie de legitimaris zijn vordering heeft. -/
theorem art4_87_lid4_dezelfde (v : Bool) (t : Nat) : (legitiemeSchuldenaren v t).head? = some (inkortingDoor v) := by cases v <;> rfl

/-- Art. 4:87 lid 5 en 6: is de echtgenoot of levensgezel met zijn hele vermogen aansprakelijk voor een later opeisbare legitieme? Ook na beneficiaire aanvaarding. Bij een legaat gaat de schuld op hem over door het legaat te voldoen en de verklaring van lid 4. -/
@[artikel "4:87" 5, artikel "4:87" 6]
def art4_87_geheelVermogen (uitgesteld : Bool) (drukt : Bool) (alsLegaat legaatVoldaanEnVerklaard : Bool) : Bool := uitgesteld && drukt && (!alsLegaat || legaatVoldaanEnVerklaard)

/-- **Uitstel tot haar dood heeft een prijs: de weduwe staat met alles wat zij heeft in voor de legitieme.** Zonder uitstel beschermt beneficiaire aanvaarding haar wel. -/
theorem art4_87_prijs (l : Bool) : art4_87_geheelVermogen true true false l = true ∧ art4_87_geheelVermogen false true false l = false ∧ art4_87_geheelVermogen true true true false = false := by cases l <;> decide

/-- Art. 4:88: wat na betaling van de erfbelasting door de echtgenoot van de vordering overblijft. De legitimaris kan dat vragen zolang zijn vordering door art. 4:81 lid 2 of 4:82 niet opeisbaar is. -/
@[artikel "4:88"]
def art4_88_rest (vordering belasting : Nat) (nogNietOpeisbaar verzoek : Bool) : Nat := if nogNietOpeisbaar && verzoek then vordering - belasting else vordering

/-- **Een kind hoeft geen belasting voor te schieten over geld dat het nog niet krijgt**: moeder betaalt, en trekt het van de vordering af. -/
theorem art4_88_belasting : art4_88_rest 60000 6000 true true = 54000 ∧ art4_88_rest 60000 6000 true false = 60000 ∧ art4_88_rest 60000 6000 false true = 60000 := by decide

/-! ## Giften inkorten (art. 4:89 en 4:90) -/

/-- Art. 4:89 lid 3: van giften op volgorde, de jongste eerst, wat van elke gift wordt ingekort. `vrij`: het deel dat niet van de portie van een andere legitimaris afgaat (art. 4:90 lid 2). -/
@[artikel "4:89" 3, artikel "4:90" 2]
def inkortenJongsteEerst (tekort : Nat) : List Nat → List Nat
  | [] => []
  | vrij :: rest => min tekort vrij :: inkortenJongsteEerst (tekort - vrij) rest

/-- Er wordt nooit meer ingekort dan het tekort. -/
theorem art4_89_nietMeer (t : Nat) (gs : List Nat) : (inkortenJongsteEerst t gs).sum ≤ t := by
  induction gs generalizing t with
  | nil => simp [inkortenJongsteEerst]
  | cons g gs ih => have := ih (t - g); simp only [inkortenJongsteEerst, List.sum_cons]; omega

/-- Een gift met wat voor de inkorting telt. -/
@[artikel "4:89" 2, artikel "4:89" 3, artikel "4:90" 2]
structure InTeKortenGift where
  gift : Gift
  /-- Art. 4:90 lid 2: het deel dat al van de legitieme van een andere legitimaris afgaat. -/
  telBijAnder : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 4:89 lid 3, tweede zin: de dag die telt. Een voordeel voor na de dood geldt als gedaan bij het overlijden en is dus het jongst. -/
@[artikel "4:89" 3]
def InTeKortenGift.dag (g : InTeKortenGift) (overleden : Dag) : Dag := if g.gift.vorm.naDeDood then overleden else g.gift.prestatie

/-- Een gift op haar plaats zetten in een rij met de jongste vooraan. -/
def InTeKortenGift.voegIn (overleden : Dag) (g : InTeKortenGift) : List InTeKortenGift → List InTeKortenGift
  | [] => [g]
  | h :: rest => if h.dag overleden ≤ g.dag overleden then g :: h :: rest else h :: g.voegIn overleden rest

/-- Art. 4:89 en 4:90 lid 2: wat van elke gift af gaat, de jongste eerst; `giften` hoeven niet op volgorde te staan. Alleen giften van art. 4:67 zijn vatbaar (lid 2). -/
@[artikel "4:89" 1, artikel "4:89" 2, artikel "4:89" 3, artikel "4:90" 2]
def art4_89_inkorten (tekort : Nat) (giften : List InTeKortenGift) (overleden : Dag) : List (Dag × Nat) :=
  let vatbaar := (giften.filter (·.gift.inAanmerking overleden)).foldr (·.voegIn overleden) []
  (vatbaar.map (·.dag overleden)).zip (inkortenJongsteEerst tekort (vatbaar.map fun g => g.gift.vorm.waarde - g.telBijAnder))

/-- **Wie het laatst kreeg, betaalt het eerst terug.** Van een gift in 2024 en een in 2025 wordt eerst die van 2025 ingekort; een levensverzekering geldt als de allerlaatste gift. -/
theorem art4_89_jongste : let oud : InTeKortenGift := { gift := { vorm := .gewoon 50000, prestatie := Datum.nr ⟨2024, 1, 1⟩ } }
    let nieuw : InTeKortenGift := { gift := { vorm := .gewoon 20000, prestatie := Datum.nr ⟨2025, 1, 1⟩ } }
    let polis : InTeKortenGift := { gift := { vorm := .verzekering 10000, prestatie := Datum.nr ⟨2010, 1, 1⟩ } }
    let d := Datum.nr ⟨2026, 1, 1⟩
    art4_89_inkorten 25000 [oud, nieuw] d = [(Datum.nr ⟨2025, 1, 1⟩, 20000), (Datum.nr ⟨2024, 1, 1⟩, 5000)] ∧
    art4_89_inkorten 25000 [oud, nieuw, polis] d = [(d, 10000), (Datum.nr ⟨2025, 1, 1⟩, 15000), (Datum.nr ⟨2024, 1, 1⟩, 0)] := by decide +kernel

/-- Art. 4:89 lid 1: hoeveel de legitimaris bij begiftigden kan halen: wat hij uit de nalatenschap tekortkomt. De verhoging van art. 4:84 en het door hem verspeelde deel van art. 4:85 lid 2 tellen niet mee. -/
@[artikel "4:89" 1]
def art4_89_tekort (vordering uitNalatenschap verspeeld : Nat) : Nat := vordering - uitNalatenschap - verspeeld

/-- **Wie zich te laat bij de weduwe meldde, kan dat deel niet bij de begiftigden halen.** -/
theorem art4_89_verspeeld : art4_89_tekort 60000 20000 40000 = 0 ∧ art4_89_tekort 60000 20000 0 = 40000 := by decide

/-- Art. 4:90 lid 1: wat de begiftigde moet vergoeden: de waarde van het ingekorte deel, voor zover dat niet onredelijk is. -/
@[artikel "4:90" 1]
def art4_90_vergoeden (ingekort onredelijk : Nat) : Nat := ingekort - onredelijk

/-- Art. 4:90 lid 3: de laatste dag om een gift in te korten. Anders dan bij art. 4:85 noemt art. 4:86 deze termijn niet, zodat hij ook bij een vermiste vanaf het overlijden loopt. -/
@[artikel "4:90" 3]
def art4_90_inkortenTot (overleden : Dag) (gesteld : Option Dag) : Dag := gesteld.elim (jarenLater overleden 5) (min (jarenLater overleden 5))

/-- **Bij een vermiste is inkorting van giften al vervallen voordat iemand haar kan vragen.** De beschikking komt pas vijf jaar na het laatste bericht; art. 4:86 verschuift wel de termijn van art. 4:85, maar niet die van art. 4:90 lid 3. -/
theorem art4_90_vermiste : let laatste := Datum.nr ⟨2015, 1, 1⟩; let gewijsde := Datum.nr ⟨2021, 1, 1⟩
    art1_413_vanaf laatste false ≤ gewijsde ∧ art4_90_inkortenTot (art1_414_dag laatste none) none < gewijsde ∧
    gewijsde < art4_85_verklarenTot (erfrechtBegin (art1_414_dag laatste none) (some gewijsde)) none := by decide +kernel

/-- Zonder onredelijkheid is de volle waarde terug te betalen. -/
theorem art4_90_volle (i : Nat) : art4_90_vergoeden i 0 = i ∧ art4_90_vergoeden 20000 15000 = 5000 := ⟨rfl, by decide⟩

/-! ## Stiefkinderen, opvolgers en de langstlevende (art. 4:91, 4:92 en 4:34) -/

/-- Art. 4:91 lid 1: het deel van makingen en giften aan een stiefkind waarop kan worden ingekort: alleen boven twee keer de legitieme die een kind had gehad als de bevoordeelde stiefkinderen eigen kinderen waren. `uitgesloten`: de erflater schakelde de bescherming uit (lid 3). -/
@[artikel "4:91" 1, artikel "4:91" 3]
def art4_91_inkortbaar (gekregen massa : Nat) (echtgenoot : Bool) (eigenKinderen bevoordeeldeStiefkinderen : Nat) (uitgesloten : Bool) : Nat :=
  if uitgesloten then gekregen else gekregen - 2 * art4_64_portie massa (art4_64_aantal echtgenoot (eigenKinderen + bevoordeeldeStiefkinderen) 0)

/-- Art. 4:91 lid 2: wat door die bescherming niet kan worden ingekort, gaat van de vordering af. -/
@[artikel "4:91" 2]
def art4_91_lid2 (vordering nietInTeKorten : Nat) : Nat := vordering - nietInTeKorten

/-- **Een stiefkind mag evenveel krijgen als een eigen kind bij versterf zou krijgen**, zonder dat een onterfd kind daar iets van kan afhalen. Bij een weduwe, een eigen kind en een stiefkind is dat een derde. -/
theorem art4_91_derde : art4_91_inkortbaar 100000 300000 true 1 1 false = 0 ∧ art4_91_inkortbaar 130000 300000 true 1 1 false = 30000 ∧ art4_91_inkortbaar 100000 300000 true 1 1 true = 100000 ∧
    art4_91_lid2 75000 50000 = 25000 := by decide

/-- Wie de bevoegdheden van de legitimaris uitoefent (art. 4:92). -/
@[artikel "4:92" 1, artikel "4:92" 2, artikel "4:92" 3]
inductive Legitiemeopvolger where
  /-- Lid 1: na zijn overlijden. -/
  | gerechtigdeTotNalatenschap
  /-- Lid 2: de curator of bewindvoerder in de schuldsanering. -/
  | curatorOfBewindvoerder
  /-- Lid 3: een verkrijger; `metErfdeel`: samen met het erfdeel overgedragen. -/
  | verkrijger (metErfdeel : Bool)
  deriving DecidableEq, Repr

@[artikel "4:92" 1, artikel "4:92" 2, artikel "4:92" 3]
def Legitiemeopvolger.bevoegd : Legitiemeopvolger → Bool
  | .gerechtigdeTotNalatenschap | .curatorOfBewindvoerder => true
  | .verkrijger met => met

/-- **De curator van een failliet onterfd kind kan de legitieme voor de schuldeisers opeisen**; het kind kan de bevoegdheid niet los verkopen. -/
theorem art4_92_curator : Legitiemeopvolger.curatorOfBewindvoerder.bevoegd = true ∧ (Legitiemeopvolger.verkrijger false).bevoegd = false ∧ (Legitiemeopvolger.verkrijger true).bevoegd = true := by decide

/-- Art. 4:34 lid 1 en 3: wat de echtgenoot die uit de nalatenschap tekortkomt, aan vruchtgebruik kan halen: uit giften (jongste eerst, art. 4:89 lid 3), en als ook dat niet genoeg is uit wat een legitimaris door inkorting kreeg. -/
@[artikel "4:34" 1, artikel "4:34" 2, artikel "4:34" 3]
def art4_34_inkorten (aanspraak nalatenschap : Nat) (giften : List InTeKortenGift) (overleden : Dag) (doorLegitimarisIngekort : Nat) : List (Dag × Nat) × Nat :=
  let uitGiften := art4_89_inkorten (aanspraak - nalatenschap) giften overleden
  (uitGiften, min (aanspraak - nalatenschap - (uitGiften.map (·.2)).sum) doorLegitimarisIngekort)

/-- **De verzorging van de weduwe gaat voor de legitieme van de kinderen.** Is de boedel leeg, dan krijgt zij het vruchtgebruik van geld uit giften, en zo nodig van wat een kind al van de begiftigden haalde. -/
theorem art4_34_weduwe : let g : InTeKortenGift := { gift := { vorm := .gewoon 30000, prestatie := Datum.nr ⟨2025, 1, 1⟩ } }
    art4_34_inkorten 50000 10000 [g] (Datum.nr ⟨2026, 1, 1⟩) 25000 = ([(Datum.nr ⟨2025, 1, 1⟩, 30000)], 10000) ∧ art4_34_inkorten 50000 60000 [g] (Datum.nr ⟨2026, 1, 1⟩) 25000 = ([(Datum.nr ⟨2025, 1, 1⟩, 0)], 0) := by decide +kernel

/-- De geschillen die de kantonrechter op verzoek beslist (art. 4:34 lid 4): die over art. 4:34 tot en met 4:37. -/
@[artikel "4:34" 4]
def art4_34_kantonrechter (artikelnummer : Nat) : Bool := [34, 35, 36, 37].contains artikelnummer

/-- **Een geschil over de som ineens gaat naar de kantonrechter; voor een geschil over de legitieme zelf zegt de wet dat niet.** -/
theorem art4_34_rechter : art4_34_kantonrechter 36 = true ∧ art4_34_kantonrechter 80 = false := by decide

end Wetgeving.BurgerlijkWetboek
