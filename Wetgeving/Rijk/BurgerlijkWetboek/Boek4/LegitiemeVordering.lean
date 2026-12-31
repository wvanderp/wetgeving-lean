import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.LegitiemePortie

/-!
# Burgerlijk Wetboek Boek 4, titel 4, afdeling 3: de legitieme geldend maken (art. 4:79–4:92 en 4:34)

Bron: BWBR0002761, toestand 1 juli 2025.
<https://wetten.overheid.nl/BWBR0002761/2025-07-01>

Voor zijn legitieme is een legitimaris schuldeiser, ook als hij daarnaast nog iets erft. Hij krijgt geld van de erfgenamen of, als dat niet genoeg is, van wie giften kreeg.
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

/-- Art. 4:79 en 4:89 lid 1: wie moet betalen, in volgorde: eerst de nalatenschap, en alleen voor wat tekortkomt een begiftigde. Er is pas een vordering als de legitimaris aanspraak maakt; `inTeKorten`: de waarde van de giften die hij kan inkorten. -/
@[artikel "4:79", artikel "4:80" 1, artikel "4:89" 1]
def legitiemeSchuldenaren (aanspraakGemaakt verdeeldNaar13 : Bool) (tekort inTeKorten : Nat) : List Legitiemeschuldenaar :=
  if !aanspraakGemaakt then []
  else (if verdeeldNaar13 then .echtgenoot else .gezamenlijkeErfgenamen) :: if min tekort inTeKorten = 0 then [] else [.begiftigde]

/-- **Bij een gewoon gezin moet een onterfd kind bij moeder zijn, niet bij zijn broers.** Een vriend die geld kreeg, komt pas in beeld als de nalatenschap tekortschiet. Wie niets vraagt, krijgt niets. -/
theorem art4_79_moeder (v : Bool) (t g : Nat) : legitiemeSchuldenaren true true 0 g = [.echtgenoot] ∧ legitiemeSchuldenaren true false 5 9 = [.gezamenlijkeErfgenamen, .begiftigde] ∧
    legitiemeSchuldenaren true false 5 0 = [.gezamenlijkeErfgenamen] ∧ legitiemeSchuldenaren false v t g = [] := by
  refine ⟨by simp [legitiemeSchuldenaren], by decide, by decide, rfl⟩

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
def art4_84_verhoging (voet : Dag → Nat) (vordering : Nat) (aanspraak : Dag) (jaren : Nat) (dagen : Nat := 0) : Nat := enkelvoudigeRenteMetDagen (bovenZesProcent voet) vordering aanspraak jaren dagen

/-- De maatstaf is dezelfde als die van de wettelijke verdeling waar niemand anders over de verhoging heeft bepaald (art. 4:13 lid 4); het begin verschilt, en anders bepalen kan hier niet. -/
theorem art4_84_alsArt13 (voet : Dag → Nat) (v : Nat) (d : Dag) (n dagen : Nat) : art4_84_verhoging voet v d n dagen = art4_13_verhoging voet none v d n dagen := rfl

/-- **Wie wacht met vragen, mist rente**: overlijdt moeder op 1 januari 2026 en is de wettelijke rente 8 procent, dan heeft wie op 1 januari 2023 zijn legitieme van € 100.000 vroeg € 6.000 verhoging, en wie een jaar wachtte € 4.000. -/
theorem art4_84_wachten : jarenLater (Datum.nr ⟨2023, 1, 1⟩) 3 = Datum.nr ⟨2026, 1, 1⟩ ∧ jarenLater (Datum.nr ⟨2024, 1, 1⟩) 2 = Datum.nr ⟨2026, 1, 1⟩ ∧
    art4_84_verhoging (fun _ => 800) 100000 (Datum.nr ⟨2023, 1, 1⟩) 3 = 6000 ∧ art4_84_verhoging (fun _ => 800) 100000 (Datum.nr ⟨2024, 1, 1⟩) 2 = 4000 := by decide +kernel

/-! ## Wanneer opeisbaar (art. 4:81–4:83 en 4:86) -/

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

/-- Waar de opeisbaarheid van afhangt, voor het deel van de vordering dat ten laste komt van de echtgenoot of levensgezel, of van een legaat aan een ander. -/
@[artikel "4:81" 1, artikel "4:81" 2, artikel "4:81" 3, artikel "4:81" 4, artikel "4:82", artikel "4:83", artikel "4:86"]
structure Legitiemeopeisbaarheid where
  /-- Het overlijden, of bij een vermiste de dag waarop de beschikking in kracht van gewijsde ging (art. 4:86). -/
  begin' : Dag
  verdeeldNaar13 : Bool := false
  /-- Lid 2, slot: het gaat om het deel dat ten laste komt van een legaat aan een ander dan de echtgenoot. -/
  opLegaatAanAnder : Bool := false
  langstlevende : Langstlevende := {}
  /-- Lid 3: tot en met welke dag goederen nog met een vruchtgebruik van art. 4:29 of 4:30 kunnen worden belast (`art4_81_lid3_mogelijkTot`). -/
  vruchtgebruikMogelijkTot : Option Dag := none
  /-- Lid 4: zo'n vruchtgebruik bestaat. -/
  vruchtgebruikBestaat : Bool := false
  /-- Art. 4:82: het testament verbindt aan een beschikking voor deze persoon de voorwaarde dat de vordering pas na zijn overlijden opeisbaar is. -/
  voorwaarde82 : Option Uitstelgerechtigde := none
  /-- Art. 4:83: het testament laat de opeisbaarheid van een andere omstandigheid afhangen, zoals hertrouwen; de dag waarop die zich voordeed. -/
  omstandigheid83 : Option (Option Dag) := none
  deriving DecidableEq, Repr

/-- Is de langstlevende failliet of in de schuldsanering? -/
@[artikel "4:81" 2, artikel "4:81" 6]
def Langstlevende.insolvent (l : Langstlevende) (op : Dag) : Bool := l.failliet.any (· ≤ op) || l.inSanering op

/-- Art. 4:81 lid 3: tot en met welke dag de echtgenoot nog om vruchtgebruik kan vragen. "Buiten beschouwing" blijft art. 4:31 lid 4, eerste zin: dat hij door een ontzegging later nog eens mag vragen (`_naOntzegging`), stelt de legitimaris niet uit. -/
@[artikel "4:81" 3]
def art4_81_lid3_mogelijkTot (r : Verzorgingsrecht) (begin' : Dag) (gesteld _naOntzegging : Option Dag) : Option Dag := (r.dagen begin' gesteld none).1

/-- Art. 4:81–4:83: is de vordering op dag `op` opeisbaar? Leeskeuzen: het uitstel van art. 4:82 gaat ook bij insolventie door, omdat dat artikel alleen het overlijden noemt; bij een omstandigheid van art. 4:83 is de vordering ook na het overlijden van de echtgenoot opeisbaar; en de zes maanden van
lid 1 gelden naast elk uitstel, behalve bij de wettelijke verdeling, waar lid 2 "in afwijking van lid 1" zegt. -/
@[artikel "4:81" 1, artikel "4:81" 2, artikel "4:81" 3, artikel "4:81" 4, artikel "4:81" 6, artikel "4:82", artikel "4:83", artikel "4:86"]
def Legitiemeopeisbaarheid.opeisbaar (o : Legitiemeopeisbaarheid) (op : Dag) : Bool :=
  let l := o.langstlevende
  let zesMaanden := decide (maandenLater o.begin' 6 < op)
  let vanaf := zesMaanden || (o.verdeeldNaar13 && decide (o.begin' ≤ op))
  let overleden := l.overleden.any (· ≤ op)
  let uitstel82 := o.voorwaarde82.any (·.uitstelMogelijk)
  let na83 := o.omstandigheid83.any fun d => d.any (· ≤ op)
  let naar13 := vanaf && (overleden || l.insolvent op)
  if o.vruchtgebruikMogelijkTot.any (op ≤ ·) then false
  else if o.opLegaatAanAnder then
    if o.verdeeldNaar13 then (if o.vruchtgebruikBestaat then vanaf && l.insolvent op else zesMaanden || naar13) else zesMaanden
  else if uitstel82 then vanaf && (overleden || na83)
  else if o.vruchtgebruikBestaat then vanaf && l.insolvent op
  else if o.verdeeldNaar13 then naar13 || (vanaf && na83)
  else if o.omstandigheid83.isSome then vanaf && (overleden || na83)
  else zesMaanden

vereist Faillissementswet art "356" lid 2 voor Legitiemeopeisbaarheid.opeisbaar omdat "na de schuldsanering is de rest van de vordering weer niet opeisbaar"
vereist Faillissementswet art "358" lid 1 voor Legitiemeopeisbaarheid.opeisbaar omdat "de schone lei geldt niet voor de vordering van de legitimaris"

/-- **Een onterfd kind moet meestal wachten tot moeder overlijdt, ook als zij niet de wettelijke verdeling volgt maar vader dat in zijn testament zette.** Is er geen echtgenoot, dan is het een half jaar. -/
theorem art4_81_wachten (b op : Dag) : ({ begin' := b, verdeeldNaar13 := true } : Legitiemeopeisbaarheid).opeisbaar op = false ∧ ({ begin' := b, voorwaarde82 := some .echtgenoot } : Legitiemeopeisbaarheid).opeisbaar op = false ∧
    ({ begin' := b } : Legitiemeopeisbaarheid).opeisbaar op = decide (maandenLater b 6 < op) := by
  simp [Legitiemeopeisbaarheid.opeisbaar, Langstlevende.insolvent, Langstlevende.inSanering, Uitstelgerechtigde.uitstelMogelijk]

/-- **Voor het deel dat op een legaat aan een vriend drukt, gaat de weduwe na een faillissement nog vóór het half jaar om betalen**: lid 2, slot, zegt alleen dat het niet later wordt. Heeft zij vruchtgebruik van dat goed, dan geldt lid 4 en moet het kind wel wachten. -/
theorem art4_81_legaatEerder : let b := Datum.nr ⟨2026, 1, 10⟩
    let o : Legitiemeopeisbaarheid := { begin' := b, verdeeldNaar13 := true, opLegaatAanAnder := true, langstlevende := { failliet := some (Datum.nr ⟨2026, 3, 10⟩) } }
    o.opeisbaar (Datum.nr ⟨2026, 3, 10⟩) = true ∧ o.opeisbaar (Datum.nr ⟨2026, 3, 9⟩) = false ∧ { o with langstlevende := {}, vruchtgebruikBestaat := true }.opeisbaar (Datum.nr ⟨2027, 1, 1⟩) = false ∧
    { o with langstlevende := {} }.opeisbaar (Datum.nr ⟨2026, 7, 11⟩) = true := by decide +kernel

/-- **Staat een deel van de vordering tegenover een legaat aan een vriend, dan hoeft het kind daarvoor niet op moeders dood te wachten.** -/
theorem art4_81_legaatAanVriend (b op : Dag) (h : maandenLater b 6 < op) : ({ begin' := b, verdeeldNaar13 := true, opLegaatAanAnder := true } : Legitiemeopeisbaarheid).opeisbaar op = true ∧ ({ begin' := b, verdeeldNaar13 := true } : Legitiemeopeisbaarheid).opeisbaar op = false := by
  simp [Legitiemeopeisbaarheid.opeisbaar, Langstlevende.insolvent, Langstlevende.inSanering, h]

/-- **Een clausule voor een vriendin zonder samenlevingscontract werkt niet**: na een half jaar moet zij betalen. En sterft de echtgenoot al na twee maanden, dan wachten de erfgenamen bij art. 4:82 toch nog het hele half jaar; bij de wettelijke verdeling niet. -/
theorem art4_82_halfJaar : let b := Datum.nr ⟨2026, 1, 10⟩; let l : Langstlevende := { overleden := some (Datum.nr ⟨2026, 3, 10⟩) }
    ({ begin' := b, voorwaarde82 := some (.levensgezel true false) } : Legitiemeopeisbaarheid).opeisbaar (Datum.nr ⟨2026, 7, 11⟩) = true ∧
    ({ begin' := b, voorwaarde82 := some .echtgenoot, langstlevende := l } : Legitiemeopeisbaarheid).opeisbaar (Datum.nr ⟨2026, 7, 10⟩) = false ∧
    ({ begin' := b, voorwaarde82 := some .echtgenoot, langstlevende := l } : Legitiemeopeisbaarheid).opeisbaar (Datum.nr ⟨2026, 7, 11⟩) = true ∧
    ({ begin' := b, verdeeldNaar13 := true, langstlevende := l } : Legitiemeopeisbaarheid).opeisbaar (Datum.nr ⟨2026, 3, 10⟩) = true := by decide +kernel

/-- **"Pas als mijn vrouw hertrouwt" mag vader bepalen, ook zonder wettelijke verdeling** (art. 4:83). Was zij al failliet voordat vader stierf, dan is er vóór zijn dood natuurlijk nog niets op te eisen. -/
theorem art4_83_hertrouwen : let b := Datum.nr ⟨2026, 1, 10⟩; let na := Datum.nr ⟨2030, 1, 1⟩
    ({ begin' := b, omstandigheid83 := some none } : Legitiemeopeisbaarheid).opeisbaar na = false ∧ ({ begin' := b, omstandigheid83 := some (some na) } : Legitiemeopeisbaarheid).opeisbaar na = true ∧
    ({ begin' := b, omstandigheid83 := some none, langstlevende := { overleden := some na } } : Legitiemeopeisbaarheid).opeisbaar na = true ∧
    ({ begin' := b, verdeeldNaar13 := true, langstlevende := { failliet := some (Datum.nr ⟨2020, 1, 1⟩) } } : Legitiemeopeisbaarheid).opeisbaar (Datum.nr ⟨2026, 1, 9⟩) = false := by decide +kernel

/-- **Zolang de weduwe nog om vruchtgebruik kan vragen, kan niemand zijn legitieme opeisen**, ook zonder wettelijke verdeling; daarna wel. Dat zij door een ontzegging in het testament over één goed later nog iets kan vragen, telt niet mee. -/
theorem art4_81_vruchtgebruik (n : Option Dag) : let b := Datum.nr ⟨2026, 1, 10⟩
    let o : Legitiemeopeisbaarheid := { begin' := b, vruchtgebruikMogelijkTot := art4_81_lid3_mogelijkTot .verzorging b none n }
    o.vruchtgebruikMogelijkTot = some (Datum.nr ⟨2027, 1, 10⟩) ∧ o.opeisbaar (Datum.nr ⟨2027, 1, 10⟩) = false ∧ o.opeisbaar (Datum.nr ⟨2027, 1, 11⟩) = true := by
  show art4_81_lid3_mogelijkTot .verzorging (Datum.nr ⟨2026, 1, 10⟩) none none = _ ∧ Legitiemeopeisbaarheid.opeisbaar { begin' := Datum.nr ⟨2026, 1, 10⟩, vruchtgebruikMogelijkTot := art4_81_lid3_mogelijkTot .verzorging (Datum.nr ⟨2026, 1, 10⟩) none none } _ = false ∧
    Legitiemeopeisbaarheid.opeisbaar { begin' := Datum.nr ⟨2026, 1, 10⟩, vruchtgebruikMogelijkTot := art4_81_lid3_mogelijkTot .verzorging (Datum.nr ⟨2026, 1, 10⟩) none none } _ = true
  decide +kernel

/-- **Samenwonen zonder notaris is niet genoeg om de vriendin tegen de kinderen te beschermen.** -/
theorem art4_82_notaris : (Uitstelgerechtigde.levensgezel true false).uitstelMogelijk = false ∧ (Uitstelgerechtigde.levensgezel true true).uitstelMogelijk = true ∧ Uitstelgerechtigde.ander.uitstelMogelijk = false := by decide

/-- **Bij insolventie van de weduwe loopt de legitieme gelijk met de vordering van de andere kinderen op, behalve onder de clausule van art. 4:82**, ook als zij daarnaast vruchtgebruik heeft. Dan kan een onterfd kind te laat komen. -/
theorem art4_82_insolventie (b f : Dag) (v : Bool) (h : b ≤ f) (h6 : maandenLater b 6 < f) : ({ begin' := b, verdeeldNaar13 := true, langstlevende := { failliet := some f } } : Legitiemeopeisbaarheid).opeisbaar f = true ∧
    ({ begin' := b, vruchtgebruikBestaat := true, langstlevende := { failliet := some f } } : Legitiemeopeisbaarheid).opeisbaar f = true ∧
    ({ begin' := b, voorwaarde82 := some .echtgenoot, vruchtgebruikBestaat := v, langstlevende := { failliet := some f } } : Legitiemeopeisbaarheid).opeisbaar f = false := by
  simp [Legitiemeopeisbaarheid.opeisbaar, Langstlevende.insolvent, Uitstelgerechtigde.uitstelMogelijk, h, h6]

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
  let uiterst := max (maandenLater begin' 9) (verlengdTot.getD 0)
  !vruchtgebruikStaatVastOp.any (· ≤ uiterst) && !verklaardAanEchtgenoot.any (· ≤ uiterst)

/-- De kantonrechter kan de negen maanden alleen langer maken, voor beide vragen. -/
theorem art4_85_verlengd : let d := Datum.nr ⟨2026, 1, 10⟩
    art4_85_lid2_vervalt d none (some (Datum.nr ⟨2026, 10, 10⟩)) (some (Datum.nr ⟨2026, 6, 1⟩)) = false ∧ art4_85_lid2_vervalt d none (some (Datum.nr ⟨2026, 12, 1⟩)) (some (Datum.nr ⟨2027, 1, 10⟩)) = false ∧
    art4_85_lid2_vervalt d (some (Datum.nr ⟨2026, 11, 1⟩)) none (some (Datum.nr ⟨2027, 1, 10⟩)) = false := by decide +kernel

/-- **Vijf jaar lijkt lang, maar tegenover de weduwe kan het al na negen maanden te laat zijn.** -/
theorem art4_85_negenMaanden : let d := Datum.nr ⟨2026, 1, 10⟩
    art4_85_verklarenTot d none = Datum.nr ⟨2031, 1, 10⟩ ∧ art4_85_lid2_vervalt d none (some (Datum.nr ⟨2026, 10, 11⟩)) none = true ∧ art4_85_lid2_vervalt d none (some (Datum.nr ⟨2026, 10, 10⟩)) none = false ∧
    art4_85_lid2_vervalt d (some (Datum.nr ⟨2026, 5, 1⟩)) none none = false := by decide +kernel

/-- Een gestelde termijn kan de vijf jaar nooit langer maken. -/
theorem art4_85_hoogstensVijf (b t : Dag) : art4_85_verklarenTot b (some t) ≤ jarenLater b 5 := Nat.min_le_left _ _

/-! ## Wie het draagt (art. 4:87 en 4:88) -/

/-- Een andere legitimaris van wie moet worden ingekort (art. 4:87 lid 3). -/
@[artikel "4:87" 3]
structure Medelegitimaris where
  portie : Nat
  /-- Wat hem uit de nalatenschap toekomt en zijn portie niet te boven gaat. -/
  toekomend : Nat
  /-- Wat hij daarnaast al had, zoals een gift die van zijn portie afgaat. -/
  hadAl : Nat := 0
  /-- De volle portie van wie zijn legitieme vraagt, en wat die al had voordat zijn vordering is berekend. -/
  portieEiser : Nat
  eiserHadAl : Nat := 0
  deriving DecidableEq, Repr

/-- Waaruit de legitieme wordt betaald (art. 4:87 lid 1–3 en 7). -/
@[artikel "4:87" 1, artikel "4:87" 2, artikel "4:87" 3, artikel "4:87" 7, artikel "4:126" 1]
structure Inkortingslagen where
  /-- Lid 1: het deel dat bij plaatsvervulling naar een afstammeling van de onterfde legitimaris gaat, als het testament niet anders zegt. -/
  aanAfstammelingVanHem : Nat := 0
  /-- Lid 1: de rest waarover niet door erfstelling of legaat is beschikt. -/
  onbeschikt : Nat := 0
  /-- Lid 2: erfstellingen en legaten, en lasten die geld of een goed kosten (lid 7; `metLast`). -/
  makingen : List Nat := []
  /-- Lid 2: makingen ter voldoening aan een natuurlijke verbintenis. -/
  natuurlijkeVerbintenissen : List Nat := []
  /-- Art. 4:126 lid 1, tweede zin: giften die als legaat gelden en als laatste worden ingekort. -/
  giftenAlsLegaat : List Nat := []
  /-- Lid 2: uit de uiterste wil volgt een andere volgorde voor de makingen; dan deze groepen in plaats van `makingen` en `natuurlijkeVerbintenissen`. De giften blijven het laatst: daarvan kan alleen bij de gift zelf worden afgeweken. -/
  volgensTestament : Option (List (List Nat)) := none
  /-- Lid 3: een andere legitimaris. -/
  medelegitimaris : Option Medelegitimaris := none
  deriving DecidableEq, Repr

/-- Art. 4:87 lid 7: een last telt als legaat mee als hij strekt tot een uitgave van geld of van een goed uit de nalatenschap; anders niet. -/
@[artikel "4:87" 7]
def Inkortingslagen.metLast (l : Inkortingslagen) (waarde : Nat) (uitgaveVanGeldOfGoed : Bool) : Inkortingslagen :=
  if uitgaveVanGeldOfGoed then { l with makingen := waarde :: l.makingen, volgensTestament := l.volgensTestament.map eersteGroep } else l
where
  /-- Noemt het testament de last niet in zijn volgorde, dan hoort hij bij de groep die het eerst inlevert. -/
  eersteGroep : List (List Nat) → List (List Nat)
    | [] => [[waarde]]
    | g :: gs => (waarde :: g) :: gs

/-- Art. 4:87 lid 3: moet ook een andere legitimaris inleveren, dan krijgen beiden hetzelfde deel van hun portie. `beschikbaar`: wat er voor hen beiden samen is. -/
@[artikel "4:87" 3]
def art4_87_lid3 (beschikbaar portie andereLegitieme : Nat) : List Nat := verdeelGroep beschikbaar [portie, andereLegitieme]

/-- De lagen waar niets bijzonders voor geldt, in volgorde. -/
@[artikel "4:87" 1, artikel "4:87" 2, artikel "4:126" 1]
def Inkortingslagen.groepen (l : Inkortingslagen) : List (List Nat) :=
  [l.aanAfstammelingVanHem] :: [l.onbeschikt] :: (l.volgensTestament.getD [l.makingen, l.natuurlijkeVerbintenissen] ++ [l.giftenAlsLegaat])

/-- Art. 4:87 lid 1–3: hoeveel elke laag bijdraagt aan de schuld aan de legitimaris (of de legitimarissen samen). Dezelfde rekenwijze als bij rangen van schuldeisers (art. 3:277), maar nu met wat ieder kan missen. -/
@[artikel "4:87" 1, artikel "4:87" 2, artikel "4:126" 1]
def Inkortingslagen.inkorten (l : Inkortingslagen) (schuld : Nat) : List (List Nat) := verdeelOpbrengst schuld l.groepen

/-- Art. 4:87 lid 3: wat er als allerlaatste van de andere legitimaris afgaat. Schiet de rest tekort, dan wordt niet doorgekort tot de eiser alles heeft, maar tot beiden een even groot deel van hun portie hebben; de vordering wordt met de rest verminderd. -/
@[artikel "4:87" 3]
def Inkortingslagen.vanMedelegitimaris (l : Inkortingslagen) (schuld : Nat) : Nat :=
  let rest := schuld - ((l.inkorten schuld).map List.sum).sum
  l.medelegitimaris.elim 0 fun m => min (min rest m.toekomend) (m.hadAl + m.toekomend - (art4_87_lid3 (m.eiserHadAl + (schuld - rest) + m.hadAl + m.toekomend) m.portieEiser m.portie).getD 1 0)

/-- **De kinderen van de onterfde zoon betalen hun eigen vader als eersten**, daarna de rest van de erfgenamen, dan wie iets in het testament kreeg, een legaat uit morele plicht pas daarna, en een onherroepelijke schenking op papier het laatst. Het testament kan de volgorde van de makingen veranderen. -/
theorem art4_87_volgorde : let l : Inkortingslagen := { aanAfstammelingVanHem := 20, onbeschikt := 30, makingen := [40, 60], natuurlijkeVerbintenissen := [25], giftenAlsLegaat := [50] }
    l.inkorten 15 = [[15], [0], [0, 0], [0], [0]] ∧ l.inkorten 100 = [[20], [30], [20, 30], [0], [0]] ∧ l.inkorten 160 = [[20], [30], [40, 60], [10], [0]] ∧ l.inkorten 180 = [[20], [30], [40, 60], [25], [5]] ∧
    { l with volgensTestament := some [[60], [40, 25]] }.inkorten 100 = [[20], [30], [50], [0, 0], [0]] ∧ { l with volgensTestament := some [[60], [40, 25]] }.inkorten 185 = [[20], [30], [60], [40, 25], [10]] := by decide

/-- **Een last om € 40 aan een goed doel te geven, levert mee in; de last om de kat te verzorgen niet.** -/
theorem art4_87_lid7_last (l : Inkortingslagen) (w s : Nat) : (l.metLast w false).inkorten s = l.inkorten s ∧ (({ makingen := [60] } : Inkortingslagen).metLast 40 true).inkorten 50 = [[0], [0], [20, 30], [], []] ∧
    (({ volgensTestament := some [[60], [30]] } : Inkortingslagen).metLast 40 true).inkorten 50 = [[0], [0], [20, 30], [0], []] := ⟨rfl, by decide, by decide⟩

/-- **Erft de broer alles en is dat € 100, terwijl beiden een portie van € 60 hebben, dan eindigen zij ieder op € 50**: eerst gaat af wat hij boven zijn portie had, en dan nog zoveel dat zij gelijk staan. -/
theorem art4_87_tweeKinderen : let l : Inkortingslagen := { makingen := [40], medelegitimaris := some { portie := 60, toekomend := 60, portieEiser := 60 } }
    ((l.inkorten 60).map List.sum).sum = 40 ∧ l.vanMedelegitimaris 60 = 10 ∧ l.vanMedelegitimaris 40 = 0 := by decide

/-- **Had de eiser bij leven al € 30 gekregen, dan telt dat mee voor het gelijke deel**: hij krijgt er € 15 bij, en beiden eindigen op € 45 van hun € 60. -/
theorem art4_87_hadAl : let l : Inkortingslagen := { medelegitimaris := some { portie := 60, toekomend := 60, portieEiser := 60, eiserHadAl := 30 } }
    l.vanMedelegitimaris 30 = 15 := by decide

/-- Er wordt nooit meer ingekort dan de legitimaris te vorderen heeft. -/
theorem art4_87_nietMeer (l : Inkortingslagen) (s : Nat) : ((l.inkorten s).map List.sum).sum + l.vanMedelegitimaris s ≤ s := by
  have h : ((l.inkorten s).map List.sum).sum ≤ s := art3_277_nietMeer _ _
  have h2 : l.vanMedelegitimaris s ≤ s - ((l.inkorten s).map List.sum).sum := by
    simp only [Inkortingslagen.vanMedelegitimaris]
    cases l.medelegitimaris with
    | none => exact Nat.zero_le _
    | some m => exact Nat.le_trans (Nat.min_le_left ..) (Nat.min_le_left ..)
  omega

/-- **Twee kinderen met een gelijke legitieme eindigen gelijk**, ook als alleen de een in het testament staat. -/
theorem art4_87_lid3_gelijk (b p : Nat) : art4_87_lid3 b p p = [(art4_87_lid3 b p p).headD 0, (art4_87_lid3 b p p).headD 0] := by
  unfold art4_87_lid3 verdeelGroep
  split <;> simp [evenredig]

/-- Aan wie de vergoeding bij inkorting van een legaat of van een begunstiging ten goede komt: bij de wettelijke verdeling de echtgenoot, anders de gezamenlijke erfgenamen (art. 4:87 lid 4 en 4:127). -/
@[artikel "4:87" 4, artikel "4:127"]
def inkortingDoor (verdeeldNaar13 : Bool) : Legitiemeschuldenaar := if verdeeldNaar13 then .echtgenoot else .gezamenlijkeErfgenamen

/-- Het is dezelfde persoon als op wie de legitimaris zijn vordering heeft. -/
theorem art4_87_lid4_dezelfde (v : Bool) (t g : Nat) : (legitiemeSchuldenaren true v t g).head? = some (inkortingDoor v) := by cases v <;> rfl

/-- Art. 4:87 lid 4: kan deze erfgenaam (met een nummer) een legaat inkorten door een verklaring aan de legataris? Alleen de met het legaat belaste erfgenamen; bij de wettelijke verdeling alleen de echtgenoot. -/
@[artikel "4:87" 4]
def art4_87_lid4_verklaart (verdeeldNaar13 isEchtgenoot : Bool) (belasten : Legaatbelasten) (nummer : Nat) : Bool := if verdeeldNaar13 then isEchtgenoot else belasten.erfgenaamBelast nummer

/-- **Moest alleen Bram het legaat betalen, dan kan ook alleen Bram het inkorten**; bij een wettelijke verdeling doet moeder het. -/
theorem art4_87_lid4_bram (b : Legaatbelasten) (n : Nat) : art4_87_lid4_verklaart false false (.erfgenamen [1]) 1 = true ∧ art4_87_lid4_verklaart false false (.erfgenamen [1]) 0 = false ∧
    art4_87_lid4_verklaart true true b n = true ∧ art4_87_lid4_verklaart true false b n = false := ⟨rfl, rfl, rfl, rfl⟩

/-- Waardoor de vordering van de legitimaris nog niet opeisbaar is. -/
@[artikel "4:87" 5, artikel "4:87" 6, artikel "4:88"]
inductive Uitstelgrond where
  /-- Art. 4:81 lid 2: de wettelijke verdeling. -/
  | wettelijkeVerdeling
  /-- Een voorwaarde van art. 4:82. -/
  | voorwaarde82
  /-- Een omstandigheid van art. 4:83. -/
  | omstandigheid83
  /-- Art. 4:81 lid 3 of 4: een vruchtgebruik dat er is of nog kan komen. -/
  | vruchtgebruik
  /-- Alleen de zes maanden van art. 4:81 lid 1. -/
  | geen
  deriving DecidableEq, Repr

/-- Art. 4:87 lid 5: is de echtgenoot of levensgezel met zijn gehele vermogen aansprakelijk voor de schuld aan een legitimaris die ten laste van zijn erfdeel komt? Bij uitstel op grond van art. 4:81 lid 2, 4:82 of 4:83 altijd, "ook als hij de nalatenschap beneficiair had aanvaard"; anders alleen als hij
zuiver aanvaardde (art. 4:184 lid 2 onder a). -/
@[artikel "4:87" 5]
def art4_87_geheelVermogen (g : Uitstelgrond) (zuiverAanvaard : Bool) : Bool := zuiverAanvaard || g == .wettelijkeVerdeling || g == .voorwaarde82 || g == .omstandigheid83

/-- **Uitstel tot haar dood heeft een prijs: de weduwe staat met alles wat zij heeft in voor de legitieme.** Zonder uitstel beschermt beneficiaire aanvaarding haar wel, en ook als de vordering alleen door haar vruchtgebruik moet wachten. -/
theorem art4_87_prijs (z : Bool) (g : Uitstelgrond) : art4_87_geheelVermogen .wettelijkeVerdeling z = true ∧ art4_87_geheelVermogen .omstandigheid83 false = true ∧ art4_87_geheelVermogen .geen false = false ∧
    art4_87_geheelVermogen .vruchtgebruik false = false ∧ art4_87_geheelVermogen g true = true := by cases z <;> cases g <;> decide

/-- Art. 4:87 lid 6: rust de schuld die op een legaat aan de echtgenoot of levensgezel drukt, op hem zelf? Alleen als aan dat legaat een voorwaarde van art. 4:82 of 4:83 is verbonden, het legaat is voldaan en de verklaring van lid 4 is gedaan. -/
@[artikel "4:87" 6]
def art4_87_lid6_rustOpHem (g : Uitstelgrond) (legaatVoldaan verklaard : Bool) : Bool := (g == .voorwaarde82 || g == .omstandigheid83) && legaatVoldaan && verklaard

/-- Krijgt de vriendin het huis als legaat met zo'n voorwaarde, dan neemt zij met het huis en de verklaring ook de schuld aan het kind over; zonder verklaring blijft die bij de erfgenamen. -/
theorem art4_87_lid6_vriendin (b c : Bool) : art4_87_lid6_rustOpHem .voorwaarde82 true true = true ∧ art4_87_lid6_rustOpHem .voorwaarde82 true false = false ∧ art4_87_lid6_rustOpHem .omstandigheid83 false b = false ∧ art4_87_lid6_rustOpHem .wettelijkeVerdeling b c = false := by
  cases b <;> cases c <;> decide

/-- Art. 4:88, eerste zin: moet de echtgenoot of levensgezel de erfbelasting over de vordering voor de legitimaris betalen? Op diens verzoek, zolang de vordering door art. 4:81 lid 2 of een voorwaarde van art. 4:82 niet opeisbaar is; uitstel op grond van art. 4:83 of door vruchtgebruik noemt de wet niet. -/
@[artikel "4:88"]
def art4_88_verplicht (g : Uitstelgrond) (verzoek : Bool) : Bool := verzoek && (g == .wettelijkeVerdeling || g == .voorwaarde82)

/-- Art. 4:88, tweede zin: wat na betaling van de erfbelasting door de echtgenoot van de vordering overblijft. Er gaat af wat hij "ingevolge de eerste zin" echt heeft betaald. -/
@[artikel "4:88"]
def art4_88_rest (vordering voldaan : Nat) (verplicht : Bool) : Nat := if verplicht then vordering - voldaan else vordering

/-- **Een kind hoeft geen belasting voor te schieten over geld dat het nog niet krijgt**: moeder betaalt, en trekt het van de vordering af. Betaalt zij niet, dan gaat er ook niets af. -/
theorem art4_88_belasting : art4_88_rest 60000 6000 (art4_88_verplicht .wettelijkeVerdeling true) = 54000 ∧ art4_88_rest 60000 0 (art4_88_verplicht .wettelijkeVerdeling true) = 60000 ∧ art4_88_verplicht .voorwaarde82 true = true ∧
    art4_88_verplicht .wettelijkeVerdeling false = false ∧ art4_88_verplicht .omstandigheid83 true = false ∧ art4_88_verplicht .vruchtgebruik true = false ∧ art4_88_rest 60000 6000 (art4_88_verplicht .geen true) = 60000 := by decide

/-! ## Giften inkorten (art. 4:89 en 4:90) -/

/-- Een gift met wat voor de inkorting telt. -/
@[artikel "4:89" 1, artikel "4:89" 2, artikel "4:89" 3, artikel "4:90" 2, artikel "4:91" 1]
structure InTeKortenGift where
  gift : Gift
  /-- Gedaan aan de legitimaris die inkort. Zij is al van zijn portie afgetrokken (art. 4:70) en doet daaraan dus geen afbreuk. -/
  aanHemzelf : Bool := false
  /-- Art. 4:90 lid 2: het deel dat al van de legitieme van een andere legitimaris afgaat. -/
  telBijAnder : Nat := 0
  /-- Art. 4:91 lid 1: het deel dat als gift aan een stiefkind beschermd is. -/
  beschermd : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 4:89 lid 3, tweede zin: de dag die telt. Een voordeel voor na de dood geldt als gedaan bij het overlijden en is dus het jongst. -/
@[artikel "4:89" 3]
def InTeKortenGift.dag (g : InTeKortenGift) (overleden : Dag) : Dag := if g.gift.vorm.naDeDood then overleden else g.gift.prestatie

/-- Art. 4:126 lid 1 en 2: geldt de gift voor de inkorting als een legaat? Dan hoort zij bij art. 4:87 (`giftenAlsLegaat`) en niet hier; een polis ook. -/
@[artikel "4:126" 1, artikel "4:126" 2]
def Gift.inkortenAlsLegaat (g : Gift) : Bool := g.alsLegaat || match g.vorm with
  | .verzekering _ => true
  | _ => false

/-- Art. 4:89 lid 1 en 2: is de gift voor deze legitimaris vatbaar? Alleen giften van art. 4:67 die aan zijn portie afbreuk doen. -/
@[artikel "4:89" 1, artikel "4:89" 2]
def InTeKortenGift.vatbaar (g : InTeKortenGift) (overleden : Dag) : Bool := g.gift.inAanmerking overleden && !g.aanHemzelf && !g.gift.inkortenAlsLegaat

/-- De dagen van de giften, elke dag één keer en de jongste eerst. -/
def giftdagen : List Dag → List Dag
  | [] => []
  | d :: ds => (giftdagen ds).filter (d < ·) ++ d :: (giftdagen ds).filter (· < d)

/-- Art. 4:89 lid 3: het tekort over giften met een dag en een bedrag, de jongste dag eerst. Per dag de bedragen in de volgorde van de lijst. Leeskeuze: giften van dezelfde dag delen naar evenredigheid, want geen van beide is jonger. -/
@[artikel "4:89" 3]
def inkortenJongsteEerst (tekort : Nat) (giften : List (Dag × Nat)) : List (Dag × List Nat) :=
  let dagen := giftdagen (giften.map (·.1))
  dagen.zip (verdeelOpbrengst tekort (dagen.map fun d => (giften.filter (·.1 == d)).map (·.2)))

/-- Er wordt nooit meer ingekort dan het tekort. -/
theorem art4_89_nietMeer (t : Nat) (gs : List (Dag × Nat)) : ((inkortenJongsteEerst t gs).map (·.2.sum)).sum ≤ t := by
  have lengte (n : Nat) (l : List (List Nat)) : (verdeelOpbrengst n l).length = l.length := by induction l generalizing n <;> simp_all [verdeelOpbrengst]
  have e : (inkortenJongsteEerst t gs).map (·.2.sum) = (verdeelOpbrengst t ((giftdagen (gs.map (·.1))).map fun d => (gs.filter (·.1 == d)).map (·.2))).map List.sum := by
    simp only [inkortenJongsteEerst]
    rw [show (fun x : Dag × List Nat => x.2.sum) = List.sum ∘ Prod.snd from rfl, ← List.map_map, List.map_snd_zip]
    simp [lengte]
  rw [e]
  exact art3_277_nietMeer _ _

/-- Art. 4:89, 4:90 lid 2 en 4:91 lid 1: wat van de vatbare giften af gaat, de jongste eerst; `giften` hoeven niet op volgorde te staan. -/
@[artikel "4:89" 1, artikel "4:89" 2, artikel "4:89" 3, artikel "4:90" 2, artikel "4:91" 1]
def art4_89_inkorten (tekort : Nat) (giften : List InTeKortenGift) (overleden : Dag) : List (Dag × List Nat) :=
  inkortenJongsteEerst tekort ((giften.filter (·.vatbaar overleden)).map fun g => (g.dag overleden, g.gift.waarde - g.telBijAnder - g.beschermd))

/-- **Wie het laatst kreeg, betaalt het eerst terug.** Van een gift in 2024 en een in 2025 wordt eerst die van 2025 ingekort; een huis dat pas bij het overlijden vrijkomt, geldt als de allerlaatste gift. Kregen twee vrienden op dezelfde dag iets, dan delen zij de last. -/
theorem art4_89_jongste : let oud : InTeKortenGift := { gift := { vorm := .gewoon 50000, prestatie := Datum.nr ⟨2024, 1, 1⟩ } }
    let nieuw : InTeKortenGift := { gift := { vorm := .gewoon 20000, prestatie := Datum.nr ⟨2025, 1, 1⟩ } }
    let huis : InTeKortenGift := { gift := { vorm := .genotNaOverlijden 10000, prestatie := Datum.nr ⟨2010, 1, 1⟩ } }
    let d := Datum.nr ⟨2026, 1, 1⟩
    art4_89_inkorten 25000 [oud, nieuw] d = [(Datum.nr ⟨2025, 1, 1⟩, [20000]), (Datum.nr ⟨2024, 1, 1⟩, [5000])] ∧
    art4_89_inkorten 25000 [oud, nieuw, huis] d = [(d, [10000]), (Datum.nr ⟨2025, 1, 1⟩, [15000]), (Datum.nr ⟨2024, 1, 1⟩, [0])] ∧
    art4_89_inkorten 20000 [nieuw, nieuw] d = [(Datum.nr ⟨2025, 1, 1⟩, [10000, 10000])] := by decide +kernel

/-- **Wat hij zelf kreeg, kort een kind niet in**: dat ging al van zijn portie af. Een polis wordt als legaat ingekort (art. 4:87), en een beschermde gift aan een stiefkind blijft buiten schot. -/
theorem art4_89_afbreuk : let g : InTeKortenGift := { gift := { vorm := .gewoon 30000, prestatie := 100 } }
    art4_89_inkorten 20000 [{ g with aanHemzelf := true }] 200 = [] ∧ art4_89_inkorten 20000 [{ gift := { vorm := .verzekering 30000, prestatie := 100 } }] 200 = [] ∧
    art4_89_inkorten 20000 [{ g with beschermd := 30000 }] 200 = [(100, [0])] ∧ art4_89_inkorten 20000 [{ g with telBijAnder := 25000 }] 200 = [(100, [5000])] := by decide +kernel

/-- Art. 4:89 lid 1: hoeveel de legitimaris bij begiftigden kan halen: wat hij uit de nalatenschap tekortkomt. De verhoging van art. 4:84 en het door hem verspeelde deel van art. 4:85 lid 2 tellen niet mee. -/
@[artikel "4:89" 1]
def art4_89_tekort (vordering uitNalatenschap verspeeld : Nat) : Nat := vordering - uitNalatenschap - verspeeld

/-- **Wie zich te laat bij de weduwe meldde, kan dat deel niet bij de begiftigden halen.** -/
theorem art4_89_verspeeld : art4_89_tekort 60000 20000 40000 = 0 ∧ art4_89_tekort 60000 20000 0 = 40000 := by decide

/-- Art. 4:90 lid 1: wat de begiftigde moet vergoeden: de waarde van het ingekorte deel, voor zover dat niet onredelijk is. -/
@[artikel "4:90" 1]
def art4_90_vergoeden (ingekort onredelijk : Nat) : Nat := ingekort - onredelijk

/-- Art. 4:90 lid 1 en 3: wat de begiftigde aan de legitimaris verschuldigd is: niets zonder een verklaring van inkorting aan hem, en die moet er zijn voordat de bevoegdheid vervalt (`art4_90_inkortenTot`). -/
@[artikel "4:90" 1, artikel "4:90" 3]
def art4_90_verschuldigd (verklaardOp : Option Dag) (uiterlijk : Dag) (ingekort onredelijk : Nat) : Nat := if verklaardOp.any (· ≤ uiterlijk) then art4_90_vergoeden ingekort onredelijk else 0

/-- **Zonder brief hoeft de begiftigde niets terug te betalen**, en een brief na de termijn helpt niet meer. -/
theorem art4_90_brief (u i r : Nat) : art4_90_verschuldigd none u i r = 0 ∧ art4_90_verschuldigd (some (u + 1)) u i r = 0 ∧ art4_90_verschuldigd (some u) u i r = i - r := by simp [art4_90_verschuldigd, art4_90_vergoeden, Nat.not_succ_le_self]

/-- Art. 4:90 lid 3: de laatste dag om een gift in te korten. Anders dan bij art. 4:85 noemt art. 4:86 deze termijn niet, zodat hij ook bij een vermiste vanaf het overlijden loopt. -/
@[artikel "4:90" 3]
def art4_90_inkortenTot (overleden : Dag) (gesteld : Option Dag) : Dag := gesteld.elim (jarenLater overleden 5) (min (jarenLater overleden 5))

/-- **Bij een gewone vermissing is inkorting van giften al vervallen voordat iemand haar kan vragen.** De beschikking komt dan pas vijf jaar na het laatste bericht; art. 4:86 verschuift wel de termijn van art. 4:85, maar niet die van art. 4:90 lid 3. Is de dood waarschijnlijk, dan kan de beschikking al na een jaar
komen (art. 1:413 lid 2) en is er nog tijd over. -/
theorem art4_90_vermiste : let laatste := Datum.nr ⟨2015, 1, 1⟩; let gewijsde := Datum.nr ⟨2021, 1, 1⟩
    art1_413_vanaf laatste false ≤ gewijsde ∧ art4_90_inkortenTot (art1_414_dag laatste none) none < gewijsde ∧
    gewijsde < art4_85_verklarenTot (erfrechtBegin (art1_414_dag laatste none) (some gewijsde)) none := by decide +kernel

/-- Zonder onredelijkheid is de volle waarde terug te betalen. -/
theorem art4_90_volle (i : Nat) : art4_90_vergoeden i 0 = i ∧ art4_90_vergoeden 20000 15000 = 5000 := ⟨rfl, by decide⟩

/-! ## Stiefkinderen, opvolgers en de langstlevende (art. 4:91, 4:92 en 4:34) -/

/-- Wat een stiefkind van de erflater kreeg (art. 4:91). -/
@[artikel "4:91" 1, artikel "4:91" 3]
structure Stiefkindbevoordeling where
  /-- Makingen en giften samen. -/
  gekregen : Nat
  /-- Lid 1, tweede zin: wat het krijgt of kan krijgen uit een sommenverzekering die bij een eigen kind overeenkomstig art. 4:70 lid 3 met een gift gelijk zou staan. Het telt mee voor de grens, maar wordt zelf niet ingekort. -/
  uitVerzekering : Nat := 0
  /-- Lid 3: het deel van `gekregen` waarvoor de erflater de bescherming bij de gift of in zijn uiterste wil uitsloot, "geheel of ten dele". -/
  uitgesloten : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 4:91 lid 1 en 3: op welk deel van de makingen en giften aan een stiefkind kan worden ingekort: op wat is uitgesloten, en verder alleen op wat meer is dan twee keer de legitieme die een kind had gehad als de bevoordeelde stiefkinderen eigen kinderen waren. `staken`: de eigen kinderen, een
vooroverleden kind met afstammelingen inbegrepen (art. 4:64 lid 2). -/
@[artikel "4:91" 1, artikel "4:91" 3]
def Stiefkindbevoordeling.inkortbaar (s : Stiefkindbevoordeling) (massa : Nat) (echtgenoot : Bool) (staken bevoordeeldeStiefkinderen : Nat) : Nat :=
  let onderBescherming := s.gekregen - s.uitgesloten
  let grens := 2 * art4_64_portie massa (art4_64_aantal echtgenoot (staken + bevoordeeldeStiefkinderen) 0)
  min s.gekregen s.uitgesloten + min onderBescherming (onderBescherming + s.uitVerzekering - grens)

/-- Art. 4:91 lid 2: wat er van de vordering overblijft: voor zover door de bescherming niet kan worden ingekort, wordt zij verminderd. `inTeKorten`: wat er volgens art. 4:87 bij de anderen, en bij het stiefkind boven de grens, nog te halen is. -/
@[artikel "4:91" 2]
def art4_91_lid2 (vordering inTeKorten : Nat) : Nat := min vordering inTeKorten

/-- **Een stiefkind mag evenveel krijgen als een eigen kind bij versterf zou krijgen**, zonder dat een onterfd kind daar iets van kan afhalen. Bij een weduwe, een eigen kind en een stiefkind is dat een derde. Kan het onterfde kind elders genoeg halen, dan houdt het zijn hele vordering. -/
theorem art4_91_derde : ({ gekregen := 100000 } : Stiefkindbevoordeling).inkortbaar 300000 true 1 1 = 0 ∧ ({ gekregen := 130000 } : Stiefkindbevoordeling).inkortbaar 300000 true 1 1 = 30000 ∧
    ({ gekregen := 100000, uitgesloten := 100000 } : Stiefkindbevoordeling).inkortbaar 300000 true 1 1 = 100000 ∧ art4_91_lid2 75000 25000 = 25000 ∧ art4_91_lid2 75000 200000 = 75000 := by decide

/-- **Een polis voor het stiefkind vult de ruimte op**: met een legaat van € 90.000 en een uitkering van € 30.000 komt het € 20.000 boven de grens van een derde. Sluit de erflater de bescherming alleen voor een gift van € 40.000 uit, dan blijft de rest beschermd. -/
theorem art4_91_polis : ({ gekregen := 90000, uitVerzekering := 30000 } : Stiefkindbevoordeling).inkortbaar 300000 true 1 1 = 20000 ∧ ({ gekregen := 10000, uitVerzekering := 200000 } : Stiefkindbevoordeling).inkortbaar 300000 true 1 1 = 10000 ∧
    ({ gekregen := 100000, uitgesloten := 40000 } : Stiefkindbevoordeling).inkortbaar 300000 true 1 1 = 40000 := by decide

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

/-- Art. 4:34 lid 1: welke giften de echtgenoot kan inkorten, met dag en bedrag. Art. 4:89 lid 2 en 3 en 4:66, 4:68 en 4:69 gelden ook hier. Art. 4:90 lid 2 en 4:91 noemt art. 4:34 niet: dat een gift van de portie van een kind afgaat of naar een stiefkind ging, houdt hem niet tegen. -/
@[artikel "4:34" 1]
def art4_34_vatbareGiften (giften : List Gift) (overleden : Dag) : List (Dag × Nat) :=
  (giften.filter fun g => g.inAanmerking overleden && !g.inkortenAlsLegaat).map fun g => (({ gift := g } : InTeKortenGift).dag overleden, g.waarde)

/-- Art. 4:34 lid 1: wat de echtgenoot die uit de nalatenschap tekortkomt, kan halen: uit giften (jongste eerst, art. 4:89 lid 3), en als ook dat niet genoeg is uit wat een legitimaris door inkorting kreeg. `giften`: wat de begiftigden na die inkorting nog over hebben. Hij verklaart de inkorting aan de
begiftigde, binnen dezelfde termijn en met dezelfde grens van de redelijkheid als een legitimaris (`art4_90_verschuldigd`, art. 4:90 lid 1 en 3). -/
@[artikel "4:34" 1]
def art4_34_inkorten (aanspraak nalatenschap : Nat) (giften : List Gift) (overleden : Dag) (doorLegitimarisIngekort : Nat) : List (Dag × List Nat) × Nat :=
  let uitGiften := inkortenJongsteEerst (aanspraak - nalatenschap) (art4_34_vatbareGiften giften overleden)
  (uitGiften, min (aanspraak - nalatenschap - (uitGiften.map (·.2.sum)).sum) doorLegitimarisIngekort)

/-- **De verzorging van de weduwe gaat voor de legitieme van de kinderen.** Is de boedel leeg, dan krijgt zij het vruchtgebruik van geld uit giften, en zo nodig van wat een kind al van de begiftigden haalde. -/
theorem art4_34_weduwe : let g : Gift := { vorm := .gewoon 30000, prestatie := Datum.nr ⟨2025, 1, 1⟩ }
    art4_34_inkorten 50000 10000 [g] (Datum.nr ⟨2026, 1, 1⟩) 25000 = ([(Datum.nr ⟨2025, 1, 1⟩, [30000])], 10000) ∧ art4_34_inkorten 50000 60000 [g] (Datum.nr ⟨2026, 1, 1⟩) 25000 = ([(Datum.nr ⟨2025, 1, 1⟩, [0])], 0) := by decide +kernel

/-- **Een gift aan een kind die van zijn portie afgaat, is veilig voor een onterfde zus, maar niet voor de weduwe.** -/
theorem art4_34_giftAanKind : let g : Gift := { vorm := .gewoon 30000, prestatie := 100, aanLegitimaireTak := true }
    art4_89_inkorten 20000 [{ gift := g, telBijAnder := 30000 }] 200 = [(100, [0])] ∧ art4_34_inkorten 20000 0 [g] 200 0 = ([(100, [20000])], 0) := by decide +kernel

/-- Art. 4:34 lid 2: van dat geld krijgt de echtgenoot alleen het vruchtgebruik, niet het geld zelf, met de leden van art. 4:23 die ook bij het gewone verzorgingsvruchtgebruik gelden (art. 4:31 lid 1). Geldt dit lid van art. 4:23? -/
@[artikel "4:34" 2]
def art4_34_regime (artikel23Lid : Nat) : Bool := art4_31_regime artikel23Lid

/-- Art. 4:34 lid 3: waarover het vruchtgebruik zich "zo nodig" hoogstens uitstrekt: alle goederen van de nalatenschap en alle geldsommen waarvoor de giften kunnen worden ingekort. -/
@[artikel "4:34" 3]
def art4_34_hoogstens (goederen : Nat) (giften : List Gift) (overleden : Dag) : Nat := goederen + ((art4_34_vatbareGiften giften overleden).map (·.2)).sum

/-- **De weduwe kan zo nodig van alles het vruchtgebruik krijgen**, ook van het geld dat vader vorig jaar weggaf, maar zij kan het niet overdragen (art. 4:23 lid 5). -/
theorem art4_34_alles : art4_34_hoogstens 40000 [{ vorm := .gewoon 30000, prestatie := 100 }] 200 = 70000 ∧ art4_34_regime 5 = true ∧ art4_34_regime 3 = false := by decide +kernel

/-- De geschillen die de kantonrechter op verzoek beslist (art. 4:34 lid 4): die over art. 4:34 tot en met 4:37. -/
@[artikel "4:34" 4]
def art4_34_kantonrechter (artikelnummer : Nat) : Bool := [34, 35, 36, 37].contains artikelnummer

/-- **Een geschil over de som ineens gaat naar de kantonrechter; voor een geschil over de legitieme zelf zegt de wet dat niet.** -/
theorem art4_34_rechter : art4_34_kantonrechter 36 = true ∧ art4_34_kantonrechter 80 = false := by decide

/-- **Heeft de weduwe het vruchtgebruik en gaat zij failliet, dan is de legitieme opeisbaar, maar niet eerder dan zes maanden na de dood**; bij een wettelijke verdeling kan dat al op de eerste dag. -/
theorem art4_81_failliet : let o : Legitiemeopeisbaarheid := { begin' := Datum.nr ⟨2026, 1, 10⟩, vruchtgebruikBestaat := true, langstlevende := { failliet := some (Datum.nr ⟨2026, 1, 10⟩) } }
    o.opeisbaar (Datum.nr ⟨2026, 3, 1⟩) = false ∧ o.opeisbaar (Datum.nr ⟨2026, 7, 11⟩) = true ∧ { o with langstlevende := {} }.opeisbaar (Datum.nr ⟨2027, 1, 1⟩) = false ∧
    { o with vruchtgebruikBestaat := false, verdeeldNaar13 := true }.opeisbaar (Datum.nr ⟨2026, 1, 10⟩) = true ∧ { o with vruchtgebruikBestaat := false, verdeeldNaar13 := true }.opeisbaar (Datum.nr ⟨2026, 1, 9⟩) = false := by decide +kernel

/-- Doet niemand iets, dan vervalt het deel van de vordering dat ten laste van de echtgenoot zou komen; staat het vruchtgebruik op de allerlaatste dag vast, dan niet. -/
theorem art4_85_laatsteDag : let d := Datum.nr ⟨2026, 1, 10⟩
    art4_85_lid2_vervalt d none none none = true ∧ art4_85_lid2_vervalt d (some (Datum.nr ⟨2026, 10, 10⟩)) none none = false ∧ art4_85_lid2_vervalt d (some (Datum.nr ⟨2026, 10, 11⟩)) none none = true := by decide +kernel

/-- **De begiftigde kan een kortere termijn stellen, geen langere**: na vijf jaar is het hoe dan ook voorbij. -/
theorem art4_90_korter : let o := Datum.nr ⟨2026, 1, 10⟩
    art4_90_inkortenTot o none = Datum.nr ⟨2031, 1, 10⟩ ∧ art4_90_inkortenTot o (some (Datum.nr ⟨2027, 1, 10⟩)) = Datum.nr ⟨2027, 1, 10⟩ ∧ art4_90_inkortenTot o (some (Datum.nr ⟨2031, 6, 1⟩)) = Datum.nr ⟨2031, 1, 10⟩ := by decide +kernel

/-- Een oude gift aan een buurman kan ook voor het verzorgingsvruchtgebruik van de weduwe niet worden ingekort. -/
theorem art4_34_oudeGift : let g : Gift := { vorm := .gewoon 5000, prestatie := Datum.nr ⟨2025, 1, 1⟩ }; let o := Datum.nr ⟨2026, 1, 1⟩
    (art4_34_vatbareGiften [g] o).length = 1 ∧ art4_34_vatbareGiften [{ g with prestatie := Datum.nr ⟨2000, 1, 1⟩ }] o = [] := by decide +kernel

/-- De kantonrechter is er voor precies deze vier artikelen. -/
theorem art4_34_vier : ((List.range 60).filter art4_34_kantonrechter) = [34, 35, 36, 37] := by decide

/-- Kreeg de andere legitimaris vooral giften, dan kan er van de nalatenschap niet meer af dan hem daaruit toekomt. -/
theorem art4_87_hoogstensToekomend : ({ medelegitimaris := some { portie := 60, toekomend := 5, hadAl := 50, portieEiser := 60 } } : Inkortingslagen).vanMedelegitimaris 60 = 5 := by decide

end Wetgeving.BurgerlijkWetboek
