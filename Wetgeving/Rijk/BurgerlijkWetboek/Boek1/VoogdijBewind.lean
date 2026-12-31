import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Vernietiging
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Minderjarigen

/-!
# Burgerlijk Wetboek Boek 1, titel 14: het bewind van de voogd (art. 1:337–1:377)

Bron: BWBR0002656, toestand 5 juli 2025 (`BWBR0002656_2025-07-05_0.xml`).
<https://wetten.overheid.nl/BWBR0002656/2025-07-05>

`Voogdhandeling` zet naast elkaar voor welke handelingen de voogd de kantonrechter nodig heeft en wat er gebeurt als hij die overslaat. Een groot deel hiervan geldt ook voor ouders (art. 1:253k), de curator (art. 1:386) en de bewindvoerder bij afwezigheid
(art. 1:410). Bedragen in hele euro's.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Bevoegdheid en aansprakelijkheid (art. 1:337 en 1:337a) -/

/-- Art. 1:337a lid 1: van twee voogden mag ieder alleen handelen, "tenzij van bezwaren van de andere voogd is gebleken". -/
@[artikel "1:337a" 1]
def art1_337a_alleenBevoegd (tweeVoogden bezwaarAnder : Bool) : Bool := !tweeVoogden || !bezwaarAnder

/-- Art. 1:369 en 1:370: wanneer een ander dan de voogd het bewind voert. -/
@[artikel "1:369" 1, artikel "1:370" 1]
inductive AnderBewind where
  /-- Art. 1:369: gemeenschappelijke goederen van kinderen onder verschillende voogden, tot de verdeling. -/
  | gemeenschappelijk
  /-- Art. 1:370: het vermogen of een deel ervan met de vruchten, voor de duur van de minderjarigheid. -/
  | belangKind
  deriving DecidableEq, Repr

/-- Art. 1:369 lid 1 en 1:370 lid 1 en 9: loopt het bewind nog? Dat van art. 1:369 tot de verdeling, dat van art. 1:370 tot het kind meerderjarig is of de kantonrechter het opheft. -/
@[artikel "1:369" 1, artikel "1:370" 1, artikel "1:370" 9]
def AnderBewind.looptOp (b : AnderBewind) (verdeeld meerderjarig opgeheven : Option Dag) (op : Dag) : Bool := match b with
  | .gemeenschappelijk => verdeeld.all fun d => decide (op < d)
  | .belangKind => meerderjarig.all (fun d => decide (op < d)) && opgeheven.all fun d => decide (op < d)

/-- Een goed van het kind (art. 1:337 lid 3, 1:369 lid 1 en 1:370 lid 1). -/
@[artikel "1:337" 3, artikel "1:369" 1, artikel "1:370" 1]
inductive Voogdijgoed where
  | gewoon
  /-- Geschonken of vermaakt en daarbij "onder bewind" gesteld; `vervallen`: dat bewind is voorbij. -/
  | onderAnderBewind (vervallen : Bool)
  /-- De kantonrechter stelde het onder bewind van een ander dan deze voogd (art. 1:369 of 1:370); `loopt`: `AnderBewind.looptOp`. -/
  | onderBewindKantonrechter (loopt : Bool)
  deriving DecidableEq, Repr

/-- Art. 1:337 lid 2 en 3, 1:369 lid 1 en 1:370 lid 1: valt het goed onder het bewind van de voogd? Een goed onder bewind van een ander pas als dat bewind voorbij is. -/
@[artikel "1:337" 2, artikel "1:337" 3, artikel "1:369" 1, artikel "1:370" 1]
def Voogdijgoed.onderVoogd : Voogdijgoed → Bool
  | .gewoon => true
  | .onderAnderBewind vervallen => vervallen
  | .onderBewindKantonrechter loopt => !loopt

/-- Art. 1:337 lid 3, eerste zin: kan de voogd van een bewindvoerder over dit goed "rekening en verantwoording" vorderen? De bewindvoerder van art. 1:370 legt haar uit zichzelf af (`art1_370_rekeningOp`). -/
@[artikel "1:337" 3]
def Voogdijgoed.rekeningVorderen : Voogdijgoed → Bool
  | .gewoon | .onderBewindKantonrechter _ => false
  | .onderAnderBewind _ => true

/-- Wat een voogd voor het kind kan doen. -/
@[artikel "1:337" 1, artikel "1:337" 2]
inductive Voogdbevoegdheid where
  /-- Lid 1: het kind vertegenwoordigen "in burgerlijke handelingen". -/
  | vertegenwoordigen
  /-- Lid 2: het bewind voeren over dit goed. -/
  | bewind (goed : Voogdijgoed)
  deriving DecidableEq, Repr

/-- Art. 1:337 lid 1 tot en met 3 en 1:337a lid 1: kan deze voogd dit zonder de ander doen? -/
@[artikel "1:337" 1, artikel "1:337" 2, artikel "1:337a" 1]
def Voogdbevoegdheid.magAlleen (b : Voogdbevoegdheid) (tweeVoogden bezwaarAnder : Bool) : Bool := art1_337a_alleenBevoegd tweeVoogden bezwaarAnder && match b with
  | .vertegenwoordigen => true
  | .bewind goed => goed.onderVoogd

/-- Art. 1:337 lid 2: de voogd voert het bewind "als een goed voogd". "Bij slecht bewind is hij voor de daardoor veroorzaakte schade aansprakelijk." -/
@[artikel "1:337" 2]
def art1_337_schadevergoeding (slechtBewind : Bool) (schadeDaardoor : Nat) : Nat := if slechtBewind then schadeDaardoor else 0

/-- Art. 1:337a lid 2: op wie een verplichting uit de paragrafen 10 en 11 rust: "op ieder van de voogden". -/
@[artikel "1:337a" 2]
def art1_337a_verplicht (voogden : List String) (wie : String) : Bool := voogden.contains wie

/-- **Maakt de ene voogd bezwaar, dan mag de ander niet meer alleen handelen, maar zijn plichten houdt hij.** -/
theorem art1_337a_bezwaar (b : Voogdbevoegdheid) (g : Bool) : b.magAlleen true true = false ∧ Voogdbevoegdheid.vertegenwoordigen.magAlleen true false = true ∧ Voogdbevoegdheid.vertegenwoordigen.magAlleen false g = true ∧
    art1_337a_verplicht ["Anna", "Bram"] "Anna" = true ∧ art1_337a_verplicht ["Anna", "Bram"] "Bram" = true ∧ art1_337a_verplicht ["Anna", "Bram"] "Cor" = false := by
  refine ⟨rfl, rfl, by cases g <;> rfl, by decide, by decide, by decide⟩

/-- **Over het huis dat oma onder bewind van een oom naliet, gaat de voogd pas als dat bewind vervalt; rekening vragen kan hij de oom wel.** -/
theorem art1_337_erfenis (g : Bool) (v : Bool) (s : Nat) : (Voogdbevoegdheid.bewind (.onderAnderBewind v)).magAlleen false g = v ∧ (Voogdbevoegdheid.bewind .gewoon).magAlleen false g = true ∧ (Voogdijgoed.onderAnderBewind v).rekeningVorderen = true ∧
    Voogdijgoed.gewoon.rekeningVorderen = false ∧ art1_337_schadevergoeding true s = s ∧ art1_337_schadevergoeding false s = 0 := by cases v <;> cases g <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Stelt de kantonrechter het huis onder bewind van een derde, dan beheert de voogd het niet meer tot dat bewind wordt opgeheven.** Het kind vertegenwoordigen kan hij nog wel. -/
theorem art1_370_huisWeg (v m : Option Dag) : let huis (op : Dag) := Voogdbevoegdheid.bewind (.onderBewindKantonrechter (AnderBewind.belangKind.looptOp none none (some 20) op))
    (huis 19).magAlleen false false = false ∧ (huis 20).magAlleen false false = true ∧ (Voogdbevoegdheid.bewind (.onderBewindKantonrechter (AnderBewind.gemeenschappelijk.looptOp none v m 5))).magAlleen false false = false ∧ Voogdbevoegdheid.vertegenwoordigen.magAlleen false false = true := ⟨rfl, rfl, rfl, rfl⟩

/-! ## De boedelbeschrijving (art. 1:338–1:342) -/

/-- "Zo spoedig mogelijk" of "onverwijld": gedaan op de eerste dag waarop het kon. Welke dag dat is (`kon`), is een oordeel over de feiten. -/
def zonderUitstel (kon : Dag) (gedaan : Option Dag) : Bool := gedaan.any fun d => decide (d ≤ kon)

/-- Art. 1:338 lid 1: heeft de voogd het vermogen "zo spoedig mogelijk" laten inventariseren? -/
@[artikel "1:338" 1]
def art1_338_geinventariseerd (kon : Dag) (gedaan : Option Dag) : Bool := zonderUitstel kon gedaan

/-- Wat de voogd na het begin van zijn voogdij moet inleveren. -/
@[artikel "1:338" 2, artikel "1:338" 3]
inductive Voogdopgave where
  /-- Lid 2: de schriftelijke opgave van gerede gelden, effecten aan toonder en spaarbankboekjes. -/
  | geldenEnEffecten
  /-- Lid 3: de boedelbeschrijving, of de verklaring van art. 1:339 die ervoor in de plaats komt. -/
  | boedelbeschrijving
  deriving DecidableEq, Repr

/-- Art. 1:340 lid 1: de kantonrechter stelt een langere termijn. -/
@[artikel "1:340" 1]
structure Boedeltermijnverlenging where
  tot : Dag
  /-- "Bij gebleken noodzakelijkheid". -/
  noodzakelijk : Bool := true
  deriving DecidableEq, Repr

/-- Art. 1:340 lid 1: de termijn na een verlenging: alleen als die nodig is, en alleen een "langere". -/
@[artikel "1:340" 1]
def art1_340_termijn (termijn : Dag) (verlenging : Option Boedeltermijnverlenging) : Dag := match verlenging with
  | some v => if v.noodzakelijk then max termijn v.tot else termijn
  | none => termijn

/-- Art. 1:338 lid 2 en 3 en 1:340 lid 1: de uiterste dag: acht weken voor de gelden, acht maanden voor de boedelbeschrijving. Alleen die laatste termijn kan de kantonrechter verlengen. -/
@[artikel "1:338" 2, artikel "1:338" 3, artikel "1:340" 1]
def Voogdopgave.uiterlijk (o : Voogdopgave) (begin' : Dag) (verlenging : Option Boedeltermijnverlenging := none) : Option Dag := match o with
  | .geldenEnEffecten => AlgemeneTermijnenwet.einddag begin' (.weken 8)
  | .boedelbeschrijving => (AlgemeneTermijnenwet.einddag begin' (.maanden 8)).map (art1_340_termijn · verlenging)

/-- **Een langere termijn is nooit korter dan acht maanden.** Een voogd die op 1 januari 2024 begint, heeft tot en met 1 september, ook als de kantonrechter 1 maart noemt; zonder noodzaak is er geen verlenging. -/
theorem art1_340_langer (t : Dag) (v : Option Boedeltermijnverlenging) : t ≤ art1_340_termijn t v ∧ art1_340_termijn t (some { tot := t + 30 }) = t + 30 ∧ art1_340_termijn t (some { tot := t + 30, noodzakelijk := false }) = t ∧
    Voogdopgave.boedelbeschrijving.uiterlijk (Datum.nr ⟨2024, 1, 1⟩) (some { tot := Datum.nr ⟨2024, 3, 1⟩ }) = some (Datum.nr ⟨2024, 9, 1⟩) ∧ Voogdopgave.boedelbeschrijving.uiterlijk (Datum.nr ⟨2024, 1, 1⟩) (some { tot := Datum.nr ⟨2024, 12, 2⟩ }) = some (Datum.nr ⟨2024, 12, 2⟩) ∧
    Voogdopgave.geldenEnEffecten.uiterlijk (Datum.nr ⟨2024, 2, 9⟩) (some { tot := Datum.nr ⟨2024, 12, 2⟩ }) = some (Datum.nr ⟨2024, 4, 5⟩) ∧ Voogdopgave.boedelbeschrijving.uiterlijk (Datum.nr ⟨2024, 2, 9⟩) = some (Datum.nr ⟨2024, 10, 9⟩) := by
  refine ⟨?_, by simp [art1_340_termijn], rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  unfold art1_340_termijn
  split
  · split
    · exact Nat.le_max_left _ _
    · exact Nat.le_refl _
  · exact Nat.le_refl _

/-- Art. 1:339 lid 1: volstaat een verklaring in plaats van de boedelbeschrijving? Tot en met € 11.250 per kind, en bij twee of meer kinderen van dezelfde ouders samen tot en met € 22.500; ondertekend en volgens het model van de minister. Lid 2: de kantonrechter kan "te allen tijde" alsnog een
beschrijving vragen. Gekozen lezing: de verklaring gaat over alle kinderen samen, dus komt een van hen boven zijn grens, dan volstaat zij voor geen van hen. Andere lezing: voor de andere kinderen wel. -/
@[artikel "1:339" 1, artikel "1:339" 2]
def art1_339_verklaringVolstaat (vermogens : List Nat) (rechterVraagtBeschrijving : Bool := false) (ondertekend volgensModel : Bool := true) : Bool :=
  ondertekend && volgensModel && vermogens.all (· ≤ 11250) && (vermogens.length ≤ 1 || decide (vermogens.sum ≤ 22500)) && !rechterVraagtBeschrijving

/-- Wat de voogd heeft ingeleverd. -/
@[artikel "1:338" 2, artikel "1:338" 3, artikel "1:338" 4, artikel "1:339" 1]
structure Voogdinlevering where
  soort : Voogdopgave
  op : Dag
  schriftelijk : Bool := true
  /-- "Ter bevestiging van haar deugdelijkheid door hem ondertekend." -/
  ondertekend : Bool := true
  /-- Bij de griffie van de rechtbank van het arrondissement van de woonplaats van het kind. -/
  juisteGriffie : Bool := true
  /-- De dag waarop de stukken zijn opgemaakt, en tot welke dag de wijzigingen in het vermogen erin staan. -/
  opgemaakt : Dag
  bijgewerktTot : Dag
  /-- In plaats van de boedelbeschrijving is de verklaring van art. 1:339 ingeleverd, over goederen met deze waarde per kind. -/
  verklaringOver : Option (List Nat) := none
  volgensModel : Bool := true
  deriving DecidableEq, Repr

/-- Art. 1:338 lid 2 tot en met 4: voldoet dit aan de plicht van de voogd? De boedelbeschrijving is ondertekend en bevat de wijzigingen "tot het ogenblik dat zij wordt opgemaakt"; een verklaring in plaats daarvan moet volgens art. 1:339 volstaan, dus niet als de kantonrechter alsnog een beschrijving vroeg (`rechterVraagtBeschrijving`); `begin'` is dan de dag van zijn beschikking (art. 1:339 lid 2, `art1_339_alsnogVoor`). -/
@[artikel "1:338" 2, artikel "1:338" 3, artikel "1:338" 4]
def Voogdinlevering.voldoet (i : Voogdinlevering) (begin' : Dag) (verlenging : Option Boedeltermijnverlenging := none) (rechterVraagtBeschrijving : Bool := false) : Bool :=
  i.schriftelijk && i.juisteGriffie && (i.soort.uiterlijk begin' verlenging).any (fun d => decide (i.op ≤ d)) && match i.soort with
    | .geldenEnEffecten => true
    | .boedelbeschrijving => match i.verklaringOver with
      | some waarden => !waarden.isEmpty && art1_339_verklaringVolstaat waarden rechterVraagtBeschrijving i.ondertekend i.volgensModel
      | none => i.ondertekend && decide (i.opgemaakt ≤ i.bijgewerktTot)

/-- **Een lijst van de stand bij het begin van de voogdij is niet genoeg**: wat er sindsdien bij kwam of af ging, hoort erin. De opgave van de gelden hoeft niet te worden ondertekend, en een verklaring volstaat alleen bij een klein vermogen. Vraagt de rechter op 1 december alsnog een beschrijving, dan is die op 1 maart op tijd. -/
theorem art1_338_bijgewerkt : let b := Datum.nr ⟨2024, 2, 9⟩; let i : Voogdinlevering := { soort := .boedelbeschrijving, op := Datum.nr ⟨2024, 10, 9⟩, opgemaakt := Datum.nr ⟨2024, 10, 1⟩, bijgewerktTot := Datum.nr ⟨2024, 10, 1⟩ }
    i.voldoet b = true ∧ { i with bijgewerktTot := b }.voldoet b = false ∧ { i with ondertekend := false }.voldoet b = false ∧ { i with op := Datum.nr ⟨2024, 10, 10⟩ }.voldoet b = false ∧ { i with juisteGriffie := false }.voldoet b = false ∧ { i with schriftelijk := false }.voldoet b = false ∧
      { i with verklaringOver := some [11250], bijgewerktTot := b }.voldoet b = true ∧ { i with verklaringOver := some [1000000] }.voldoet b = false ∧ { i with verklaringOver := some [5000] }.voldoet b none true = false ∧ { i with verklaringOver := some [] }.voldoet b = false ∧ { i with verklaringOver := some [11250], ondertekend := false }.voldoet b = false ∧ { i with verklaringOver := some [11250], volgensModel := false }.voldoet b = false ∧
      ({ soort := .geldenEnEffecten, op := Datum.nr ⟨2024, 4, 5⟩, ondertekend := false, opgemaakt := b + 1, bijgewerktTot := b } : Voogdinlevering).voldoet b = true ∧ art1_338_geinventariseerd (b + 7) (some (b + 7)) = true ∧
      art1_338_geinventariseerd (b + 7) (some (b + 8)) = false ∧ art1_338_geinventariseerd (b + 7) none = false ∧
      (let vraag := Datum.nr ⟨2024, 12, 1⟩; { i with op := Datum.nr ⟨2025, 3, 1⟩, opgemaakt := vraag, bijgewerktTot := vraag }.voldoet vraag none true) = true := by decide +kernel

/-- **Twee kinderen halen de gezamenlijke grens nooit als elk onder de zijne blijft; vanaf drie kinderen telt zij pas.** Heeft een van de twee € 12.000, dan moet er voor beiden een beschrijving komen. -/
theorem art1_339_tweeKinderen (a b : Nat) : art1_339_verklaringVolstaat [a, b] = (decide (a ≤ 11250) && decide (b ≤ 11250)) ∧ art1_339_verklaringVolstaat [8000, 8000, 8000] = false ∧ art1_339_verklaringVolstaat [12000, 1000] = false ∧
    art1_339_verklaringVolstaat [7500, 7500, 7500] = true ∧ art1_339_verklaringVolstaat [7500, 7500, 7501] = false ∧ art1_339_verklaringVolstaat [a] false false true = false ∧ art1_339_verklaringVolstaat [a] false true false = false := by
  refine ⟨?_, by decide, by decide, by decide, by decide, by simp [art1_339_verklaringVolstaat], by simp [art1_339_verklaringVolstaat]⟩
  rw [Bool.eq_iff_iff]
  simp [art1_339_verklaringVolstaat]
  exact fun ha hb => decide_eq_true (by omega)

/-- Art. 1:339 lid 2: bepaalt de kantonrechter dat er alsnog een beschrijving komt, dan gaat zij over het vermogen op de dag van zijn beschikking, "met overeenkomstige toepassing van het vorige artikel": de acht maanden lopen vanaf die dag. -/
@[artikel "1:339" 2]
def art1_339_alsnogVoor (beschikking : Dag) (verlenging : Option Boedeltermijnverlenging := none) : Option Dag := Voogdopgave.boedelbeschrijving.uiterlijk beschikking verlenging

/-- Art. 1:340 lid 2: is er binnen de termijn geen boedelbeschrijving en geen verklaring ingeleverd, dan doet de kantonrechter de voogd binnen tien dagen na het einde ervan oproepen. `none`: er is op tijd ingeleverd. -/
@[artikel "1:340" 2]
def art1_340_oproepenVoor (eindeTermijn : Dag) (ingeleverd : Option Dag) : Option Dag :=
  if ingeleverd.any fun d => decide (d ≤ eindeTermijn) then none else AlgemeneTermijnenwet.einddag eindeTermijn (.dagen 10)

/-- **Wie op tijd inlevert, wordt niet opgeroepen; wie een dag te laat is wel.** De tien dagen na 9 oktober 2024 eindigen op een zaterdag, dus loopt de termijn tot maandag. -/
theorem art1_340_opgeroepen (e d : Dag) (h : d ≤ e) : art1_340_oproepenVoor e (some d) = none ∧ art1_340_oproepenVoor e (some (e + 1)) = art1_340_oproepenVoor e none ∧ art1_340_oproepenVoor (Datum.nr ⟨2024, 10, 9⟩) none = some (Datum.nr ⟨2024, 10, 21⟩) ∧ art1_340_oproepenVoor (Datum.nr ⟨2024, 10, 1⟩) none = some (Datum.nr ⟨2024, 10, 11⟩) ∧
    art1_339_alsnogVoor (Datum.nr ⟨2024, 2, 9⟩) = some (Datum.nr ⟨2024, 10, 9⟩) := by
  refine ⟨by simp [art1_340_oproepenVoor, h], ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  have : ¬ e + 1 ≤ e := Nat.not_succ_le_self e
  simp [art1_340_oproepenVoor, this]

/-- Art. 1:341 lid 1: kan de voogd zijn vordering op het kind uitoefenen? Gaf hij haar niet op in de boedelbeschrijving of verklaring, dan "niet voor diens meerderjarigheid". Dat geldt voor wat hij toen "heeft te vorderen", niet voor een vordering die daarna ontstond (`naOpgave`): na de laatste beschrijving, want bij een erfenis of gift moet hij opnieuw opgeven (art. 1:342 lid 1). -/
@[artikel "1:341" 1]
def art1_341_vorderingOpeisbaar (opgegeven kindMeerderjarig : Bool) (naOpgave : Bool := false) : Bool := opgegeven || kindMeerderjarig || naOpgave

/-- Art. 1:341 lid 2: de rente over de tijd waarin de voogd zijn vordering wel of niet kon uitoefenen. -/
@[artikel "1:341" 2]
def art1_341_rente (opgegeven kindMeerderjarig : Bool) (rente : Nat) (naOpgave : Bool := false) : Nat := if art1_341_vorderingOpeisbaar opgegeven kindMeerderjarig naOpgave then rente else 0

/-- **Een voogd die vergeet te melden dat hij het kind geld leende, wacht tot het achttien is en krijgt over die jaren geen rente.** Een rekening van de tandarts die hij later voorschiet, kan hij gewoon terugvragen. -/
theorem art1_341_vergeten (r : Nat) (m : Bool) : art1_341_vorderingOpeisbaar false false = false ∧ art1_341_vorderingOpeisbaar false true = true ∧ art1_341_vorderingOpeisbaar true m = true ∧ art1_341_rente false false r = 0 ∧ art1_341_rente false true r = r ∧ art1_341_rente true m r = r ∧ art1_341_vorderingOpeisbaar false false true = true ∧ art1_341_rente false false r true = r :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Waardoor een kind vermogen krijgt. -/
@[artikel "1:342" 1]
inductive Vermogensaanwas where
  | schenking
  | erfopvolging
  | making
  /-- Bijvoorbeeld loon of rente; dat noemt het lid niet. -/
  | anders
  deriving DecidableEq, Repr

/-- Art. 1:342 lid 1: gelden art. 1:338 tot en met 1:341 opnieuw? Alleen bij een schenking, erfopvolging of making "gedurende de voogdij". -/
@[artikel "1:342" 1]
def Vermogensaanwas.opnieuwBeschrijven (a : Vermogensaanwas) (verkregen beginVoogdij : Dag) (eindeVoogdij : Option Dag := none) : Bool :=
  a != .anders && decide (beginVoogdij ≤ verkregen) && eindeVoogdij.all fun e => decide (verkregen < e)

/-- Art. 1:342 lid 1 met 1:338 en 1:340: de uiterste dag voor de opgave van wat het kind erbij kreeg, gerekend vanaf de verkrijging. -/
@[artikel "1:342" 1]
def Vermogensaanwas.opgaveVoor (a : Vermogensaanwas) (o : Voogdopgave) (verkregen beginVoogdij : Dag) (eindeVoogdij : Option Dag := none) (verlenging : Option Boedeltermijnverlenging := none) : Option Dag :=
  if a.opnieuwBeschrijven verkregen beginVoogdij eindeVoogdij then o.uiterlijk verkregen verlenging else none

/-- Art. 1:342 lid 2: moet de inspecteur de kantonrechter van de woonplaats van het kind inlichten? Als de aangifte voor successie, overgang of schenking bij hem moet worden ingediend en hij ambtshalve weet dat het kind vermogen kreeg. Dat geldt ook bij ouders (art. 1:253k). -/
@[artikel "1:342" 2]
def art1_342_inspecteurMeldt (aangifteBijHem ambtshalveBekend : Bool) : Bool := aangifteBijHem && ambtshalveBekend

/-- **Erft een kind tijdens de voogdij, dan begint de voogd opnieuw met opgeven; een bijbaan telt niet.** -/
theorem art1_342_erfenis (o : Voogdopgave) (v b : Dag) (b1 : Bool) : let begin' := Datum.nr ⟨2020, 1, 1⟩; let erfenis := Datum.nr ⟨2024, 2, 9⟩
    Vermogensaanwas.erfopvolging.opgaveVoor .boedelbeschrijving erfenis begin' = some (Datum.nr ⟨2024, 10, 9⟩) ∧ Vermogensaanwas.schenking.opgaveVoor .geldenEnEffecten erfenis begin' = some (Datum.nr ⟨2024, 4, 5⟩) ∧
    Vermogensaanwas.making.opgaveVoor .geldenEnEffecten erfenis erfenis = some (Datum.nr ⟨2024, 4, 5⟩) ∧ Vermogensaanwas.anders.opgaveVoor o v b = none ∧ Vermogensaanwas.making.opgaveVoor .boedelbeschrijving erfenis begin' (some erfenis) = none ∧ Vermogensaanwas.making.opgaveVoor .boedelbeschrijving (begin' - 1) begin' = none ∧
    art1_342_inspecteurMeldt true true = true ∧ art1_342_inspecteurMeldt true false = false ∧ art1_342_inspecteurMeldt false b1 = false := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by simp [Vermogensaanwas.opgaveVoor, Vermogensaanwas.opnieuwBeschrijven], by decide +kernel, by decide +kernel, rfl, rfl, rfl⟩

/-! ## Handelingen en de kantonrechter (art. 1:343–1:353) -/

/-- Art. 1:345 lid 1 onder a: wanneer beschikken geen machtiging vraagt. -/
@[artikel "1:345" 1]
inductive Beschikkingsuitzondering where
  | geld
  | gewoneBeheersdaad
  | rechterlijkBevel
  deriving DecidableEq, Repr

/-- Art. 1:350 lid 2: hoe geld van het kind wordt belegd. -/
@[artikel "1:350" 2]
structure Belegging where
  /-- "Ten name van de minderjarige." -/
  opNaamKind : Bool := false
  /-- Bij een bank, op een rekening "bestemd voor de belegging van gelden van minderjarigen". -/
  minderjarigenrekening : Bool := false
  /-- "Met het beding dat de gelden alleen worden terugbetaald met machtiging van de kantonrechter." -/
  geblokkeerd : Bool := false
  /-- De kantonrechter bepaalde voor deze belegging "anders": zij kan toch alleen met machtiging. -/
  kantonrechterBepaaltAnders : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:350 lid 2, tweede zin: kan het zonder machtiging? -/
@[artikel "1:350" 2]
def Belegging.vrij (b : Belegging) : Bool := b.opNaamKind && b.minderjarigenrekening && b.geblokkeerd && !b.kantonrechterBepaaltAnders

/-- Wat een voogd voor het kind wil doen. -/
@[artikel "1:343", artikel "1:345" 1, artikel "1:345" 2, artikel "1:345" 3, artikel "1:346" 1, artikel "1:348" 1, artikel "1:349" 1, artikel "1:349" 2, artikel "1:349" 3, artikel "1:350" 2, artikel "1:351" 1,
  artikel "1:351" 2, artikel "1:353"]
inductive Voogdhandeling where
  /-- Art. 1:345 lid 1 a: een overeenkomst om over een goed te beschikken, zoals verkopen of bezwaren. -/
  | beschikken (uitzondering : Option Beschikkingsuitzondering)
  /-- Onder b: vrij zijn alleen "gebruikelijke, niet bovenmatige" giften. -/
  | gift (gebruikelijk bovenmatig : Bool)
  /-- Onder c: een making of gift met lasten of voorwaarden aannemen. -/
  | aannemenMetLast
  /-- Onder d: geld lenen, of het kind "als borg of hoofdelijke medeschuldenaar" verbinden. -/
  | lenenOfBorg
  /-- Onder e: afspreken een boedel voor bepaalde tijd niet te verdelen. -/
  | onverdeeldAfspreken
  /-- Lid 2: een vordering innen of over een banksaldo beschikken; `aangewezen`: de kantonrechter heeft dat van zijn machtiging afhankelijk gemaakt. -/
  | innen (aangewezen : Bool)
  /-- Lid 3: een geschil over iets van deze waarde beëindigen; `rv87`: in het geval van art. 87 Rv. -/
  | schikken (waarde : Nat) (rv87 beheersdaad : Bool)
  /-- Art. 1:346: zelf goederen van het kind kopen, huren of pachten. -/
  | zelfKopenOfHuren
  /-- Art. 1:348: zelf een vordering op het kind of een beperkt recht op zijn goed van een derde overnemen. -/
  | inschuldOvernemen
  /-- Art. 1:349 lid 1: als eiser procederen of in beroep gaan. `onderhoud394`: een verzoek naar art. 1:394, dat art. 1:406a vrijstelt. -/
  | procederen (onderhoud394 : Bool)
  /-- Art. 1:349 lid 2: berusten. -/
  | berusten (onderhoud394 : Bool)
  /-- Art. 1:349 lid 3: verweer voeren, of verzet doen tegen een verstek. -/
  | verweer
  /-- Art. 1:350 lid 2: geld beleggen. -/
  | beleggen (b : Belegging)
  /-- Art. 1:351 lid 1: een onderneming voortzetten waarin het vermogen zit. -/
  | ondernemingVoortzetten
  /-- Art. 1:351 lid 2: een boedel onverdeeld laten. -/
  | boedelOnverdeeldLaten
  /-- Art. 1:353: afstand doen van een aandeel in een ontbonden huwelijksgemeenschap. -/
  | afstandGemeenschap
  | overig
  deriving DecidableEq, Repr

/-- Heeft de voogd een machtiging of goedkeuring van de kantonrechter nodig? Art. 1:343: in beginsel niet. -/
@[artikel "1:343", artikel "1:345" 1, artikel "1:345" 2, artikel "1:345" 3, artikel "1:346" 1, artikel "1:348" 1, artikel "1:349" 1, artikel "1:349" 2, artikel "1:349" 3, artikel "1:350" 2, artikel "1:351" 1,
  artikel "1:351" 2, artikel "1:353", artikel "1:406a"]
def Voogdhandeling.kantonrechterNodig : Voogdhandeling → Bool
  | .beschikken uitzondering => uitzondering.isNone
  | .gift gebruikelijk bovenmatig => !(gebruikelijk && !bovenmatig)
  | .innen aangewezen => aangewezen
  | .schikken waarde rv87 beheersdaad => !(rv87 || beheersdaad || decide (waarde ≤ 700))
  | .procederen onderhoud | .berusten onderhoud => !onderhoud
  | .beleggen b => !b.vrij
  | .verweer | .overig => false
  | .aannemenMetLast | .lenenOfBorg | .onverdeeldAfspreken | .zelfKopenOfHuren | .inschuldOvernemen | .ondernemingVoortzetten | .boedelOnverdeeldLaten | .afstandGemeenschap => true

/-- Kosten van een maatregel die ten behoeve van het kind is bevolen (art. 1:357). -/
@[artikel "1:357"]
structure Maatregelkosten where
  /-- "Bij rechterlijke beschikking te diens laste". -/
  tenLasteVanKind : Bool := true
  /-- "Dientengevolge moet het vermogen worden aangesproken." -/
  vermogenNodig : Bool := true
  /-- De kantonrechter ("diens aanwijzing") wees dit goed aan om te worden verkocht of bezwaard. -/
  aangewezenDoorKantonrechter : Bool := true
  deriving DecidableEq, Repr

/-- Art. 1:357: komt de aanwijzing "in de plaats van" de machtiging van art. 1:345? -/
@[artikel "1:357"]
def Maatregelkosten.aanwijzingVolstaat (k : Maatregelkosten) : Bool := k.tenLasteVanKind && k.vermogenNodig && k.aangewezenDoorKantonrechter

/-- Mag de voogd deze handeling verrichten? Met de vereiste machtiging of goedkeuring, of als hij een goed verkoopt of bezwaart dat de kantonrechter volgens art. 1:357 aanwees. -/
@[artikel "1:345" 1, artikel "1:357"]
def Voogdhandeling.toegestaan (h : Voogdhandeling) (gemachtigd : Bool) (maatregel : Option Maatregelkosten := none) : Bool :=
  !h.kantonrechterNodig || gemachtigd || (h == .beschikken none && maatregel.any (·.aanwijzingVolstaat))

/-- **Verkoopt de voogd het huis omdat de rechter dat beval, dan hoeft hij niet ook nog naar de kantonrechter.** Hetzelfde geldt voor geld en voor gewoon beheer, en voor een schikking ter zitting, van hoogstens € 700 of als beheersdaad. -/
theorem art1_345_uitzonderingen (u : Beschikkingsuitzondering) (w : Nat) (b : Bool) : (Voogdhandeling.beschikken none).kantonrechterNodig = true ∧ (Voogdhandeling.beschikken (some u)).kantonrechterNodig = false ∧ (Voogdhandeling.schikken w true b).kantonrechterNodig = false ∧
    (Voogdhandeling.schikken w b true).kantonrechterNodig = false ∧ (Voogdhandeling.schikken 700 false false).kantonrechterNodig = false ∧ (Voogdhandeling.schikken 701 false false).kantonrechterNodig = true := by
  refine ⟨rfl, rfl, rfl, by simp [Voogdhandeling.kantonrechterNodig], rfl, rfl⟩

/-- **Een verjaardagscadeau mag, een verjaardagscadeau van € 20.000 niet zonder de kantonrechter.** De gift moet gebruikelijk zijn én niet bovenmatig. -/
theorem art1_345_bovenmatig (g b : Bool) : (Voogdhandeling.gift g b).kantonrechterNodig = false ↔ g = true ∧ b = false := by cases g <;> cases b <;> decide

/-- **Een spaarrekening is alleen vrij als zij op naam van het kind staat, voor minderjarigen is bestemd en geblokkeerd is**, en de kantonrechter niet anders heeft bepaald. -/
theorem art1_350_vrij (b : Belegging) : (Voogdhandeling.beleggen b).kantonrechterNodig = false ↔ b = { opNaamKind := true, minderjarigenrekening := true, geblokkeerd := true, kantonrechterBepaaltAnders := false } := by
  obtain ⟨a, b, c, d⟩ := b; cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Wat er gebeurt met een handeling zonder de vereiste machtiging. -/
@[artikel "1:347" 1, artikel "1:348" 2, artikel "1:349" 1, artikel "1:352"]
inductive GevolgZonderMachtiging where
  /-- Art. 1:347: alleen van de kant van het kind. -/
  | vernietigbaar
  /-- Art. 1:348 lid 2. -/
  | nietig
  /-- Art. 1:349 lid 1. -/
  | nietOntvankelijk
  /-- Art. 1:352: de voogd is wel aansprakelijk. -/
  | geldig
  /-- De wet zegt het niet: berusting en afstand. -/
  | onbepaald
  deriving DecidableEq, Repr

/-- Het gevolg per handeling; `none` als er geen machtiging nodig was. -/
@[artikel "1:347" 1, artikel "1:348" 2, artikel "1:349" 1, artikel "1:349" 2, artikel "1:352", artikel "1:353"]
def Voogdhandeling.gevolg (h : Voogdhandeling) : Option GevolgZonderMachtiging := if !h.kantonrechterNodig then none else match h with
  | .inschuldOvernemen => some .nietig
  | .procederen _ => some .nietOntvankelijk
  | .beleggen _ | .ondernemingVoortzetten | .boedelOnverdeeldLaten => some .geldig
  | .berusten _ | .afstandGemeenschap => some .onbepaald
  | _ => some .vernietigbaar

/-- **Een huis verkopen zonder machtiging is aantastbaar, het hele vermogen riskant beleggen niet.** Art. 1:352 laat belegging, voortzetting van een onderneming en onverdeeldheid in stand; was dat slecht bewind, dan vergoedt de voogd de schade. -/
theorem art1_352_belegging (s : Nat) : (Voogdhandeling.beschikken none).gevolg = some .vernietigbaar ∧ (Voogdhandeling.beleggen {}).gevolg = some .geldig ∧
    Voogdhandeling.ondernemingVoortzetten.gevolg = some .geldig ∧ Voogdhandeling.boedelOnverdeeldLaten.gevolg = some .geldig ∧ art1_337_schadevergoeding true s = s := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Een boedel onverdeeld laten is geldig, dat voor een bepaalde tijd afspreken is vernietigbaar.** Beide vragen een machtiging. -/
theorem art1_351_onverdeeld : Voogdhandeling.boedelOnverdeeldLaten.gevolg = some .geldig ∧ Voogdhandeling.onverdeeldAfspreken.gevolg = some .vernietigbaar ∧ Voogdhandeling.boedelOnverdeeldLaten.kantonrechterNodig = true ∧
    Voogdhandeling.onverdeeldAfspreken.kantonrechterNodig = true := by decide

/-- Art. 1:347: is een handeling "in strijd met artikel 345 of 346" vernietigbaar? `gemachtigd`: de kantonrechter gaf zijn machtiging of goedkeuring; dan is er geen strijd, en ook niet als hij het goed volgens art. 1:357 aanwees (`maatregel`). Alleen van de zijde van het kind. Lid 2: niet tegenover een wederpartij te goeder trouw als de handeling niet om niet was, en niet als het kind geen
nadeel heeft. -/
@[artikel "1:347" 1, artikel "1:347" 2]
def art1_347_vernietigbaar (h : Voogdhandeling) (gemachtigd doorDeMinderjarige goedeTrouw omNiet nadeel : Bool) (maatregel : Option Maatregelkosten := none) : Bool :=
  !h.toegestaan gemachtigd maatregel && h.gevolg == some .vernietigbaar && doorDeMinderjarige && !(goedeTrouw && !omNiet) && nadeel

/-- **Bij een te grote gift zonder machtiging helpt goede trouw de ontvanger niet; bij een verkoop de koper wel.** Zonder nadeel, met machtiging of bij een gebruikelijke, niet bovenmatige gift is er niets te vernietigen, en de wederpartij kan het nooit. -/
theorem art1_347_gift (h : Voogdhandeling) (g t o n : Bool) : art1_347_vernietigbaar (.gift g true) false true t true true = true ∧ art1_347_vernietigbaar (.beschikken none) false true t false true = !t ∧ art1_347_vernietigbaar (.gift true false) false true t true n = false ∧
    art1_347_vernietigbaar h true g t o n = false ∧ art1_347_vernietigbaar h false false t o n = false ∧ art1_347_vernietigbaar h false g t o false = false := by
  refine ⟨by cases g <;> cases t <;> rfl, by cases t <;> rfl, rfl, by simp [art1_347_vernietigbaar, Voogdhandeling.toegestaan], by simp [art1_347_vernietigbaar], by simp [art1_347_vernietigbaar]⟩

/-- Art. 1:346 lid 2: bij een openbare verkoop, verhuur of verpachting moet de goedkeuring "binnen een maand daarna zijn aangevraagd". -/
@[artikel "1:346" 2]
def art1_346_goedkeuringVragenTot (gehouden : Dag) : Option Dag := AlgemeneTermijnenwet.einddag gehouden (.maanden 1)

/-- Een koop, huur of pacht door de voogd zelf (art. 1:346). -/
@[artikel "1:346" 1, artikel "1:346" 2]
structure Eigenvoogdkoop where
  /-- De dag van de overeenkomst, of van de verkoop, verhuur of verpachting. -/
  gesloten : Dag
  openbaar : Bool := false
  aangevraagd : Dag
  /-- De dag waarop de kantonrechter zijn goedkeuring gaf; `none`: niet. -/
  goedgekeurd : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 1:346: is dat in orde? De kantonrechter keurt "de te sluiten overeenkomst" goed, dus vooraf; alleen bij een openbare verkoop, verhuur of verpachting kan het daarna, als het op tijd is aangevraagd. Anders is de handeling in strijd met het artikel. -/
@[artikel "1:346" 1, artikel "1:346" 2]
def Eigenvoogdkoop.inOrde (k : Eigenvoogdkoop) : Bool :=
  k.goedgekeurd.any (fun d => decide (d ≤ k.gesloten)) || (k.openbaar && k.goedgekeurd.isSome && (art1_346_goedkeuringVragenTot k.gesloten).any fun t => decide (k.aangevraagd ≤ t))

/-- **Koopt de voogd op de veiling zelf het huis van het kind, dan moet hij binnen een maand naar de kantonrechter; koopt hij het onderhands, dan vooraf.** Anders is de koop vernietigbaar, al keurt die hem alsnog goed. -/
theorem art1_346_veiling : let dag := Datum.nr ⟨2024, 2, 9⟩; let grens := Datum.nr ⟨2024, 3, 11⟩; let koop : Eigenvoogdkoop := { gesloten := dag, openbaar := true, aangevraagd := grens, goedgekeurd := some (grens + 30) }
    let vernietigbaar (k : Eigenvoogdkoop) := art1_347_vernietigbaar .zelfKopenOfHuren k.inOrde true false false true
    art1_346_goedkeuringVragenTot dag = some grens ∧ vernietigbaar koop = false ∧ vernietigbaar { koop with aangevraagd := grens + 1 } = true ∧ vernietigbaar { koop with openbaar := false } = true ∧
      vernietigbaar { koop with openbaar := false, aangevraagd := dag - 9, goedgekeurd := some dag } = false ∧ vernietigbaar { koop with goedgekeurd := none } = true := by decide +kernel

/-- Art. 1:349 lid 1: zonder machtiging is de voogd die voor het kind als eiser optreedt of beroep instelt niet-ontvankelijk. Art. 8:21 lid 1 van de Algemene wet bestuursrecht stelt hem daarvan vrij. -/
@[artikel "1:349" 1]
def art1_349_ontvankelijk (gemachtigd onderhoud394 : Bool) : Bool := gemachtigd || !(Voogdhandeling.procederen onderhoud394).kantonrechterNodig

/-- Art. 1:349 lid 3: kan de voogd zich "te zijner verantwoording" laten machtigen, al hoeft het niet? Bij verweer of verzet, en alleen "alvorens" hij dat doet. -/
@[artikel "1:349" 3]
def art1_349_kanZichDekken (h : Voogdhandeling) (alGedaan : Bool) : Bool := h == .verweer && !alGedaan

/-- **Verweer voeren mag altijd, maar wie zich wil indekken, vraagt eerst een machtiging.** Eisen kan niet zonder. -/
theorem art1_349_verweer : Voogdhandeling.verweer.kantonrechterNodig = false ∧ art1_349_kanZichDekken .verweer false = true ∧ art1_349_kanZichDekken .verweer true = false ∧ art1_349_kanZichDekken (.procederen false) false = false ∧ art1_349_ontvankelijk false false = false ∧
    art1_349_ontvankelijk true false = true := by decide

/-- Waar iets van het kind wordt bewaard. -/
@[artikel "1:344" 1]
inductive Bewaarplaats where
  | nederlandscheBank
  /-- Een onderneming die volgens de Wet op het financieel toezicht in Nederland het bedrijf van bank mag uitoefenen. -/
  | bankInNederland
  | anders (waar : String)
  deriving DecidableEq, Repr

/-- Art. 1:344 lid 1: mogen effecten aan toonder daar in bewaring zijn? Bij een van de twee genoemde plaatsen, "voor zover de kantonrechter niet anders bepaalt"; `bepaald`: de plaatsen die hij voor deze effecten aanwees. -/
@[artikel "1:344" 1]
def Bewaarplaats.toegestaan (b : Bewaarplaats) (bepaald : Option (List Bewaarplaats) := none) : Bool := match bepaald with
  | some plaatsen => plaatsen.contains b
  | none => b == .nederlandscheBank || b == .bankInNederland

/-- Wat er te bewaren is. -/
@[artikel "1:344" 1, artikel "1:344" 2, artikel "1:344" 3]
inductive Bewaargoed where
  | effectenAanToonder
  | spaarbankboekje
  | gelden
  deriving DecidableEq, Repr

/-- Art. 1:344: is dit op de voorgeschreven wijze bewaard? Voor spaarbankboekjes en gelden geldt alleen wat de kantonrechter aanwees (lid 2). Is het ook van anderen (`gedeeld`), dan gelden de regels alleen als de voogd het "onder zijn berusting heeft" (lid 3). -/
@[artikel "1:344" 1, artikel "1:344" 2, artikel "1:344" 3]
def Bewaargoed.juistBewaard (g : Bewaargoed) (bij : Bewaarplaats) (bepaald : Option (List Bewaarplaats)) (gedeeld bijVoogd : Bool) : Bool :=
  (gedeeld && !bijVoogd) || match g with
    | .effectenAanToonder => bij.toegestaan bepaald
    | .spaarbankboekje | .gelden => bepaald.all (·.contains bij)

/-- De kantonrechter die over de bewaring aanwijzingen kan geven. -/
@[artikel "1:344" 2]
inductive Aanwijzingsrechter where
  /-- Onder wiens goedkeuring een verdeling tot stand komt. -/
  | vanDeVerdeling (terGelegenheidDaarvan : Bool)
  /-- De rechter van de tweede afdeling van de derde titel van het eerste boek Rv. -/
  | bevoegdInMinderjarigenzaken
  | andere
  deriving DecidableEq, Repr

/-- Art. 1:344 lid 2: welke kantonrechter bevoegd is. -/
@[artikel "1:344" 2]
def Aanwijzingsrechter.bevoegd : Aanwijzingsrechter → Bool
  | .vanDeVerdeling terGelegenheid => terGelegenheid
  | .bevoegdInMinderjarigenzaken => true
  | .andere => false

/-- **Wees de kantonrechter een notaris aan, dan mag de voogd de effecten niet naar een bank brengen.** Zonder zijn beslissing mag dat wel, en geld thuis bewaren ook, maar toondereffecten niet. Wat een broer onder zich heeft van wat zij samen bezitten, valt erbuiten. -/
theorem art1_344_notaris (g : Bewaargoed) (p : Bewaarplaats) (b : Option (List Bewaarplaats)) (t : Bool) : let notaris := Bewaarplaats.anders "notaris"
    Bewaarplaats.bankInNederland.toegestaan (some [notaris]) = false ∧ notaris.toegestaan (some [notaris]) = true ∧ (Bewaarplaats.anders "thuis").toegestaan (some [notaris]) = false ∧ notaris.toegestaan = false ∧ Bewaarplaats.nederlandscheBank.toegestaan = true ∧
    Bewaarplaats.bankInNederland.toegestaan = true ∧ Bewaargoed.gelden.juistBewaard (.anders "thuis") none false true = true ∧ Bewaargoed.effectenAanToonder.juistBewaard (.anders "thuis") none false true = false ∧
    Bewaargoed.gelden.juistBewaard (.anders "thuis") (some [.bankInNederland]) false true = false ∧ g.juistBewaard p b true false = true ∧ Bewaargoed.effectenAanToonder.juistBewaard (.anders "thuis") none true true = false ∧
    (Aanwijzingsrechter.vanDeVerdeling t).bevoegd = t ∧ Aanwijzingsrechter.bevoegdInMinderjarigenzaken.bevoegd = true ∧ Aanwijzingsrechter.andere.bevoegd = false := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, rfl, by decide, rfl, rfl, rfl⟩

vereist WetOpHetFinancieelToezicht art "1:1" voor Bewaarplaats omdat "art. 1:344 lid 1 en 1:345 lid 2: het begrip bank"
vereist WetboekVanBurgerlijkeRechtsvordering art "265" voor Aanwijzingsrechter omdat "art. 1:344 lid 2: de rechter in zaken over minderjarigen"

/-! ## Machtigen en aanwijzen (art. 1:356 en 1:357) -/

/-- Art. 1:356 lid 1: de kantonrechter geeft een aanwijzing of machtiging alleen als dit hem in het belang van het kind "noodzakelijk, nuttig of wenselijk" blijkt. -/
@[artikel "1:356" 1]
def art1_356_machtigen (noodzakelijk nuttig wenselijk : Bool) : Bool := noodzakelijk || nuttig || wenselijk

/-- Art. 1:346 en 1:348: hier keurt de kantonrechter "de te sluiten overeenkomst" goed; een machtiging vooraf voor van alles past daar niet. -/
@[artikel "1:346" 1, artikel "1:348" 1]
def Voogdhandeling.goedkeuringPerOvereenkomst : Voogdhandeling → Bool
  | .zelfKopenOfHuren | .inschuldOvernemen => true
  | _ => false

/-- Een machtiging van de kantonrechter. -/
@[artikel "1:356" 1, artikel "1:356" 2]
structure Voogdmachtiging where
  /-- De handeling waarvoor een bijzondere machtiging geldt en waarover zij gaat, zoals "huis"; `none`: een algemene machtiging. -/
  voor : Option (Voogdhandeling × String) := none
  vanaf : Dag
  /-- Lid 2: hij kan haar "te allen tijde intrekken". -/
  ingetrokken : Option Dag := none
  /-- De voorwaarden zoals zij op de dag van de handeling luiden, zijn vervuld; hij kan ze wijzigen (lid 2). -/
  voorwaardenVervuld : Bool := true
  deriving DecidableEq, Repr

/-- Art. 1:356: dekt deze machtiging de handeling over dit onderwerp op deze dag? -/
@[artikel "1:356" 1, artikel "1:356" 2]
def Voogdmachtiging.dekt (m : Voogdmachtiging) (h : Voogdhandeling) (onderwerp : String) (op : Dag) : Bool :=
  decide (m.vanaf ≤ op) && m.ingetrokken.all (fun d => decide (op < d)) && m.voorwaardenVervuld && match m.voor with
    | some g => g == (h, onderwerp)
    | none => !h.goedkeuringPerOvereenkomst

/-- **Trekt de kantonrechter een algemene machtiging in, dan heeft de voogd vanaf die dag weer voor elke lening toestemming nodig.** Zijn eigen aankoop van het huis valt er nooit onder, en een machtiging voor het huis dekt het bos niet. -/
theorem art1_356_ingetrokken (o : Dag) (w : String) (m : Voogdmachtiging) (n u s : Bool) : let algemeen : Voogdmachtiging := { vanaf := 10, ingetrokken := some 20 }; let huis : Voogdmachtiging := { algemeen with voor := some (.beschikken none, "huis") }
    algemeen.dekt .lenenOfBorg "auto" 19 = true ∧ algemeen.dekt .lenenOfBorg "auto" 20 = false ∧ algemeen.dekt .lenenOfBorg "auto" 9 = false ∧ algemeen.dekt .lenenOfBorg "auto" 10 = true ∧ { algemeen with ingetrokken := none }.dekt .lenenOfBorg "auto" 5000 = true ∧ { algemeen with voorwaardenVervuld := false }.dekt .lenenOfBorg "auto" 19 = false ∧ { m with voor := none }.dekt .zelfKopenOfHuren w o = false ∧
    huis.dekt (.beschikken none) "huis" 19 = true ∧ huis.dekt (.beschikken none) "bos" 19 = false ∧ huis.dekt .lenenOfBorg "huis" 19 = false ∧ (art1_356_machtigen n u s = false ↔ n = false ∧ u = false ∧ s = false) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by simp [Voogdmachtiging.dekt, Voogdhandeling.goedkeuringPerOvereenkomst], by decide, by decide, by decide, ?_⟩
  cases n <;> cases u <;> cases s <;> decide

/-- **Moet het huis worden verkocht om een maatregel voor het kind te betalen, dan is de aanwijzing van het huis door de kantonrechter genoeg.** Wijst de rechter van de maatregel het aan, of kan het uit het inkomen, dan niet; en voor een lening is het nooit genoeg. De verkoop is dan ook niet vernietigbaar. -/
theorem art1_357_aanwijzing (k : Maatregelkosten) (t : Bool) : (Voogdhandeling.beschikken none).toegestaan false (some {}) = true ∧ (Voogdhandeling.beschikken none).toegestaan false (some { aangewezenDoorKantonrechter := false }) = false ∧
    (Voogdhandeling.beschikken none).toegestaan false (some { vermogenNodig := false }) = false ∧ (Voogdhandeling.beschikken none).toegestaan false = false ∧ (Voogdhandeling.beschikken none).toegestaan true = true ∧ Voogdhandeling.lenenOfBorg.toegestaan false (some k) = false ∧
    (Voogdhandeling.beschikken none).toegestaan false (some { tenLasteVanKind := false }) = false ∧ art1_347_vernietigbaar (.beschikken none) false true t false true (some {}) = false ∧ art1_347_vernietigbaar (.beschikken none) false true false false true (some { vermogenNodig := false }) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Art. 1:343: kan de voogd dit doen? Alles wat hij "in diens belang noodzakelijk, nuttig of wenselijk acht, behoudens het bepaalde bij de volgende artikelen". -/
@[artikel "1:343"]
def art1_343_kan (h : Voogdhandeling) (noodzakelijk nuttig wenselijk gemachtigd : Bool) (maatregel : Option Maatregelkosten := none) : Bool := (noodzakelijk || nuttig || wenselijk) && h.toegestaan gemachtigd maatregel

/-- **Ook wie een machtiging heeft, blijft aansprakelijk voor slecht bewind** ("onverminderd zijn aansprakelijkheid"). Gewone handelingen vragen alleen dat de voogd ze voor het kind nuttig vindt. -/
theorem art1_343_aansprakelijk (h : Voogdhandeling) (g : Bool) (s : Nat) : art1_343_kan h false true false true = true ∧ art1_337_schadevergoeding true s = s ∧ art1_343_kan .overig false false true false = true ∧ art1_343_kan h false false false g = false ∧
    art1_343_kan .lenenOfBorg true true true false = false ∧ art1_343_kan (.beschikken none) true true true false (some {}) = true := by
  refine ⟨by simp [art1_343_kan, Voogdhandeling.toegestaan], rfl, rfl, rfl, rfl, rfl⟩

/-- Art. 1:350: voldoet een belegging aan beide leden? Zij is "doelmatig" (een oordeel), en gemachtigd voor zover dat nodig is. -/
@[artikel "1:350" 1, artikel "1:350" 2]
def Belegging.voldoet (b : Belegging) (doelmatig gemachtigd : Bool) : Bool := doelmatig && (Voogdhandeling.beleggen b).toegestaan gemachtigd

/-- **Een machtiging maakt een slechte belegging niet goed.** -/
theorem art1_350_doelmatig (b : Belegging) (m : Bool) : b.voldoet false m = false ∧ b.voldoet true true = true ∧ ({} : Belegging).voldoet true false = false := by
  refine ⟨rfl, by simp [Belegging.voldoet, Voogdhandeling.toegestaan], rfl⟩

/-! ## Toezicht en rekening (art. 1:354, 1:355 en 1:358–1:371a) -/

/-- Art. 1:354: de kantonrechter kan de voogd "te allen tijde" oproepen. Deed de voogd wat hij dan moet? Komen, en "alle door de kantonrechter gewenste inlichtingen" geven. -/
@[artikel "1:354"]
def art1_354_voldaan (opgeroepen verschenen : Bool) (gewenst gegeven : List String) : Bool := !opgeroepen || (verschenen && gewenst.all gegeven.contains)

/-- **Komen en zwijgen is niet genoeg.** -/
theorem art1_354_zwijgen (v : Bool) (w g : List String) : art1_354_voldaan true true ["saldo", "huur"] ["saldo"] = false ∧ art1_354_voldaan true true ["saldo"] ["saldo", "huur"] = true ∧ art1_354_voldaan true false w g = false ∧ art1_354_voldaan false v w g = true :=
  ⟨by decide, by decide, rfl, rfl⟩

/-- Waarvan een ouder aangifte deed (art. 1:355 lid 1). -/
@[artikel "1:355" 1]
inductive Oudervoornemen where
  | huwelijk
  | geregistreerdPartnerschap
  deriving DecidableEq, Repr

/-- Art. 1:355: de kantonrechter draagt een ouder op een beschrijving van het vermogen van de kinderen in te leveren. -/
@[artikel "1:355" 1, artikel "1:355" 2]
structure Ouderopdracht where
  heeftGezag : Bool
  /-- "Een ouder die alleen het bewind over het vermogen heeft." -/
  alleenBewind : Bool := false
  aangifte : Option Oudervoornemen
  /-- De "bepaalde termijn" die de kantonrechter gaf. -/
  termijn : Dag
  /-- Lid 2 met art. 1:340 lid 1. -/
  verlenging : Option Boedeltermijnverlenging := none
  deriving DecidableEq, Repr

/-- Art. 1:355 lid 1 en 2: de uiterste dag voor de beschrijving; `none`: de kantonrechter kan de opdracht niet geven. -/
@[artikel "1:355" 1, artikel "1:355" 2]
def Ouderopdracht.inleverenVoor (o : Ouderopdracht) : Option Dag := if (o.heeftGezag || o.alleenBewind) && o.aangifte.isSome then some (art1_340_termijn o.termijn o.verlenging) else none

/-- Art. 1:355 lid 2 met art. 1:340 lid 2: levert de ouder niets in, dan wordt hij opgeroepen. -/
@[artikel "1:355" 2]
def Ouderopdracht.oproepenVoor (o : Ouderopdracht) (ingeleverd : Option Dag) : Option Dag := o.inleverenVoor.bind (art1_340_oproepenVoor · ingeleverd)

/-- Art. 1:355 lid 2 met art. 1:339: volstaat de ouder met een verklaring? -/
@[artikel "1:355" 2]
def art1_355_verklaringVolstaat (vermogens : List Nat) (rechterVraagtBeschrijving : Bool := false) (ondertekend volgensModel : Bool := true) : Bool := art1_339_verklaringVolstaat vermogens rechterVraagtBeschrijving ondertekend volgensModel

/-- Art. 1:355 lid 2 met art. 1:341: kan de ouder een vordering op het kind uitoefenen die hij niet opgaf? -/
@[artikel "1:355" 2]
def art1_355_vorderingOpeisbaar (opgegeven kindMeerderjarig : Bool) (naOpgave : Bool := false) : Bool := art1_341_vorderingOpeisbaar opgegeven kindMeerderjarig naOpgave

/-- **Wil een ouder een geregistreerd partnerschap aangaan, dan kan de kantonrechter eerst een lijst van het vermogen van de kinderen vragen, net als bij een huwelijk.** Bezitten de kinderen weinig, dan is een verklaring genoeg. -/
theorem art1_355_partnerschap (g b : Bool) (i : Option Dag) : let o : Ouderopdracht := { heeftGezag := true, aangifte := some .geregistreerdPartnerschap, termijn := Datum.nr ⟨2024, 10, 9⟩ }
    o.inleverenVoor = some (Datum.nr ⟨2024, 10, 9⟩) ∧ { o with aangifte := some .huwelijk }.inleverenVoor = o.inleverenVoor ∧ { o with aangifte := none, heeftGezag := g, alleenBewind := b }.inleverenVoor = none ∧ { o with heeftGezag := false }.oproepenVoor i = none ∧
    { o with heeftGezag := false, alleenBewind := true }.inleverenVoor = o.inleverenVoor ∧ o.oproepenVoor none = some (Datum.nr ⟨2024, 10, 21⟩) ∧ o.oproepenVoor (some (Datum.nr ⟨2024, 10, 9⟩)) = none ∧ art1_355_verklaringVolstaat [11250] = true ∧
    art1_355_verklaringVolstaat [11251] = false ∧ art1_355_verklaringVolstaat [100] false false = false ∧ art1_355_verklaringVolstaat [100] false true false = false ∧ art1_355_vorderingOpeisbaar false false = false := by
  refine ⟨rfl, rfl, by cases g <;> cases b <;> rfl, rfl, rfl, by decide +kernel, by decide +kernel, by decide, by decide, by decide, by decide, rfl⟩

/-- Art. 1:358 lid 3: waaraan de voogd zijn loon ontleent. -/
@[artikel "1:358" 3]
inductive Loongrond where
  /-- De kantonrechter kent het toe, "indien hij dit gezien de zwaarte van de last van het bewind redelijk acht". -/
  | kantonrechter (toegekend redelijk : Bool)
  /-- "Bij de akte, waarbij hij door een ouder benoemd is." -/
  | benoemingsakte (toegekend : Bool)
  | geen
  deriving DecidableEq, Repr

/-- Art. 1:358 lid 3: heeft de voogd recht op loon? -/
@[artikel "1:358" 3]
def Loongrond.toegekend : Loongrond → Bool
  | .kantonrechter toegekend redelijk => toegekend && redelijk
  | .benoemingsakte toegekend => toegekend
  | .geen => false

/-- Art. 1:358: wat de voogd ten laste van het kind brengt. -/
@[artikel "1:358" 1, artikel "1:358" 2, artikel "1:358" 3]
inductive Voogduitgave where
  /-- Noodzakelijk, betamelijk en behoorlijk gerechtvaardigd. -/
  | verantwoord
  /-- Uit het jaarbedrag van de kantonrechter; `voorDoelVanLid2`: "voor de verzorging en opvoeding van de minderjarige of voor de kosten van het beheer van diens vermogen". -/
  | binnenJaarbedrag (voorDoelVanLid2 : Bool)
  /-- Loon voor zichzelf (`Loongrond.toegekend`). -/
  | loon (toegekend : Bool)
  | anders
  deriving DecidableEq, Repr

@[artikel "1:358" 1, artikel "1:358" 2, artikel "1:358" 3]
def Voogduitgave.mag : Voogduitgave → Bool
  | .verantwoord => true
  | .binnenJaarbedrag doel => doel
  | .loon toegekend => toegekend
  | .anders => false

/-- Art. 1:358 lid 2: welk deel van de uitgaven voor verzorging, opvoeding en beheer de voogd wel moet specificeren: wat boven het jaarbedrag uitkomt. `none`: de kantonrechter bepaalde geen bedrag. -/
@[artikel "1:358" 2]
def art1_358_teSpecificeren (jaarbedrag : Option Nat) (besteed : Nat) : Nat := besteed - jaarbedrag.getD 0

/-- **Het jaarbedrag spaart de voogd bonnetjes, maar is geen zakgeld voor hemzelf.** Van € 6.000 bij een jaarbedrag van € 5.000 verantwoordt hij € 1.000 in detail, en zijn eigen vakantie mag hij er niet uit betalen. -/
theorem art1_358_bonnetjes (n : Nat) (r : Bool) : art1_358_teSpecificeren (some 5000) 6000 = 1000 ∧ art1_358_teSpecificeren (some 5000) 5000 = 0 ∧ art1_358_teSpecificeren none n = n ∧ (Voogduitgave.binnenJaarbedrag false).mag = false ∧ (Voogduitgave.binnenJaarbedrag true).mag = true ∧
    Voogduitgave.verantwoord.mag = true ∧ Voogduitgave.anders.mag = false ∧ (Voogduitgave.loon (Loongrond.benoemingsakte true).toegekend).mag = true ∧ (Voogduitgave.loon (Loongrond.kantonrechter true false).toegekend).mag = false ∧
    (Voogduitgave.loon (Loongrond.kantonrechter true true).toegekend).mag = true ∧ (Voogduitgave.loon (Loongrond.kantonrechter false r).toegekend).mag = false ∧ (Voogduitgave.loon Loongrond.geen.toegekend).mag = false :=
  ⟨rfl, rfl, by simp [art1_358_teSpecificeren], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Van wie een maatregel over de rekening uitgaat (art. 1:359 lid 1 en 1:362). -/
@[artikel "1:359" 1, artikel "1:362"]
inductive Rekeninginitiatief where
  | andereVoogd
  | ambtshalve
  | iemandAnders
  deriving DecidableEq, Repr

/-- "Op verzoek van de andere voogd of ambtshalve." -/
@[artikel "1:359" 1, artikel "1:362"]
def Rekeninginitiatief.kan (r : Rekeninginitiatief) : Bool := r != .iemandAnders

/-- Art. 1:359 lid 1: "jaarlijks of eens in de twee of drie jaren". -/
@[artikel "1:359" 1]
def art1_359_periodeGeldig (jaren : Nat) : Bool := decide (1 ≤ jaren) && decide (jaren ≤ 3)

/-- De plicht om periodiek een rekening bij de griffie in te dienen, die de kantonrechter oplegt. -/
@[artikel "1:359" 1, artikel "1:359" 2]
structure Rekeningopdracht where
  door : Rekeninginitiatief := .ambtshalve
  /-- Eens in zoveel jaar. -/
  jaren : Nat := 1
  /-- Lid 2: de datum die de kantonrechter voor de eerste rekening bepaalde. -/
  eerste : Dag
  deriving DecidableEq, Repr

/-- Art. 1:359 lid 1 en 2: wanneer de volgende rekeningen komen, `n` rekeningen na de eerste; `none`: de opdracht kan zo niet. -/
@[artikel "1:359" 1, artikel "1:359" 2]
def Rekeningopdracht.indienenOp (o : Rekeningopdracht) (n : Nat) : Option Dag := if o.door.kan && art1_359_periodeGeldig o.jaren then some (Kalender.jarenLater o.eerste (n * o.jaren)) else none

/-- Art. 1:359 lid 1: wat de voogd tijdens zijn bewind aan periodieke rekeningen moet indienen: niets, zolang de kantonrechter het hem niet oplegt (`opdracht`). -/
@[artikel "1:359" 1]
def art1_359_periodiek (opdracht : Option Rekeningopdracht) (n : Nat) : Option Dag := opdracht.bind (·.indienenOp n)

/-- Art. 1:359 lid 3, eerste zin: diende een van twee voogden de rekening alleen in, dan stuurt hij de ander "gelijktijdig" een afschrift, dus uiterlijk op die dag. -/
@[artikel "1:359" 3]
def art1_359_afschriftVoldaan (alleenIngediend : Bool) (ingediend : Dag) (afschrift : Option Dag) : Bool := !alleenIngediend || afschrift.any fun d => decide (d ≤ ingediend)

/-- Art. 1:359 lid 3, tweede zin: de andere voogd kan "binnen twee maanden" bezwaren indienen. Gekozen lezing: vanaf de ontvangst van het afschrift, want de wet noemt geen begin en eerder kent hij de rekening niet. Andere lezing: vanaf de indiening. -/
@[artikel "1:359" 3]
def art1_359_bezwaarTot (afschriftOntvangen : Dag) : Option Dag := AlgemeneTermijnenwet.einddag afschriftOntvangen (.maanden 2)

/-- **De kantonrechter kan de voogd elk jaar of om de drie jaar rekening laten afleggen, maar niet om de vier jaar**, en de medevoogd krijgt op dezelfde dag een afschrift. Een oom kan het niet verzoeken. -/
theorem art1_359_periode : let o : Rekeningopdracht := { eerste := Datum.nr ⟨2024, 4, 1⟩, jaren := 3 }
    o.indienenOp 0 = some (Datum.nr ⟨2024, 4, 1⟩) ∧ o.indienenOp 2 = some (Datum.nr ⟨2030, 4, 1⟩) ∧ { o with jaren := 4 }.indienenOp 0 = none ∧ { o with jaren := 0 }.indienenOp 0 = none ∧ { o with door := .iemandAnders }.indienenOp 0 = none ∧
    { o with door := .andereVoogd, jaren := 1 }.indienenOp 1 = some (Datum.nr ⟨2025, 4, 1⟩) ∧ art1_359_afschriftVoldaan true 10 (some 11) = false ∧ art1_359_afschriftVoldaan true 10 (some 10) = true ∧ art1_359_afschriftVoldaan true 10 none = false ∧
    art1_359_afschriftVoldaan false 10 none = true ∧ art1_359_bezwaarTot (Datum.nr ⟨2024, 2, 9⟩) = some (Datum.nr ⟨2024, 4, 9⟩) := by decide +kernel

/-- Wat de kantonrechter met een ingediende rekening kan doen (art. 1:360). -/
@[artikel "1:360" 1, artikel "1:360" 2, artikel "1:360" 3, artikel "1:360" 5]
inductive Rekeningmaatregel where
  /-- Lid 1. -/
  | verbeteringGelasten
  /-- Lid 2. -/
  | deskundigenBenoemen
  /-- Lid 3: de kosten van het onderzoek ten laste van de voogd. -/
  | kostenVoorVoogd
  /-- Lid 5: ten laste van de voogden gezamenlijk. -/
  | kostenVoorVoogdenSamen
  deriving DecidableEq, Repr

/-- Art. 1:360: kan hij dat? `slechtBewind`: het is door het onderzoek "aan het licht gekomen". -/
@[artikel "1:360" 1, artikel "1:360" 2, artikel "1:360" 3, artikel "1:360" 5]
def Rekeningmaatregel.kan (m : Rekeningmaatregel) (verschilVanMening slechtBewind gezamenlijk : Bool) : Bool := match m with
  | .verbeteringGelasten => verschilVanMening
  | .deskundigenBenoemen => true
  | .kostenVoorVoogd => slechtBewind
  | .kostenVoorVoogdenSamen => slechtBewind && gezamenlijk

/-- Art. 1:360 lid 3: de kosten van het onderzoek die voor de voogd komen: bij slecht bewind "geheel of ten dele", zoveel als de kantonrechter oplegt (`opgelegd`). Hij hoeft niets op te leggen. -/
@[artikel "1:360" 3]
def art1_360_kostenVoorVoogd (slechtBewind : Bool) (kosten opgelegd : Nat) : Nat := if Rekeningmaatregel.kostenVoorVoogd.kan false slechtBewind false then min opgelegd kosten else 0

/-- Art. 1:360 lid 5: de kosten van het onderzoek die voor de voogden gezamenlijk komen: hetzelfde, maar alleen bij gezamenlijke voogdij. -/
@[artikel "1:360" 5]
def art1_360_kostenVoorVoogdenSamen (slechtBewind gezamenlijk : Bool) (kosten opgelegd : Nat) : Nat := if Rekeningmaatregel.kostenVoorVoogdenSamen.kan false slechtBewind gezamenlijk then min opgelegd kosten else 0

/-- Art. 1:360 lid 4 en 5: wie een afschrift van het bericht van de deskundigen krijgt: de voogd, en bij gezamenlijke voogdij beide voogden. -/
@[artikel "1:360" 4, artikel "1:360" 5]
def art1_360_afschriftAan (voogd : String) (medevoogd : Option String) : List String := voogd :: medevoogd.toList

/-- **Blijkt uit het onderzoek slecht bewind, dan kan de kantonrechter de voogd de helft laten betalen; blijkt het niet, dan niets.** -/
theorem art1_360_helft (k o : Nat) (v g : Bool) : art1_360_kostenVoorVoogd true 1000 500 = 500 ∧ art1_360_kostenVoorVoogd false k o = 0 ∧ art1_360_kostenVoorVoogd true k o ≤ k ∧ art1_360_kostenVoorVoogd true k 0 = 0 ∧ Rekeningmaatregel.kostenVoorVoogdenSamen.kan v true g = g ∧
    Rekeningmaatregel.verbeteringGelasten.kan v true g = v ∧ Rekeningmaatregel.deskundigenBenoemen.kan v false g = true ∧ art1_360_afschriftAan "Anna" (some "Bram") = ["Anna", "Bram"] ∧ art1_360_afschriftAan "Anna" none = ["Anna"] ∧
    art1_360_kostenVoorVoogdenSamen true true 1000 500 = 500 ∧ art1_360_kostenVoorVoogdenSamen true false k o = 0 ∧ art1_360_kostenVoorVoogdenSamen false g k o = 0 := by
  refine ⟨rfl, rfl, Nat.min_le_right _ _, by simp [art1_360_kostenVoorVoogd], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Wat er na een periodieke rekening bij de griffie ligt. -/
@[artikel "1:361"]
inductive Griffiestuk where
  | rekening
  | eensluidendAfschrift
  /-- Bijvoorbeeld een samenvatting, of niets. -/
  | geenVanBeide
  deriving DecidableEq, Repr

/-- Art. 1:361: "de periodiek door de voogd gedane rekening of een eensluidend afschrift daarvan blijft berusten ter griffie". -/
@[artikel "1:361"]
def Griffiestuk.voldoet (g : Griffiestuk) : Bool := g != .geenVanBeide

/-- Art. 1:362: tot welk bedrag de kantonrechter de voogd kan veroordelen: de schade "die blijkens de rekening de minderjarige door slecht bewind" heeft geleden. -/
@[artikel "1:362"]
def art1_362_veroordeling (door : Rekeninginitiatief) (slechtBewind : Bool) (schadeBlijkensRekening : Nat) : Nat := if door.kan then art1_337_schadevergoeding slechtBewind schadeBlijkensRekening else 0

/-- **De kantonrechter hoeft niet op een eis te wachten: blijkt de schade uit de rekening, dan veroordeelt hij de voogd uit zichzelf**, maar alleen als die door slecht bewind kwam. De griffie mag het origineel teruggeven als zij een eensluidend afschrift houdt. -/
theorem art1_362_uitZichzelf (d : Rekeninginitiatief) (s : Nat) : art1_362_veroordeling .ambtshalve true s = s ∧ art1_362_veroordeling .andereVoogd true s = s ∧ art1_362_veroordeling .iemandAnders true s = 0 ∧ art1_362_veroordeling d false s = 0 ∧
    [Griffiestuk.rekening, .eensluidendAfschrift, .geenVanBeide].map (·.voldoet) = [true, true, false] := by
  refine ⟨rfl, rfl, rfl, ?_, by decide⟩
  cases d <;> rfl

/-- Welke zekerheid (art. 1:363 lid 1 en 1:364 lid 2). -/
@[artikel "1:363" 1, artikel "1:364" 2]
inductive Zekerheidsaard where
  | hypotheek
  /-- Pand op effecten aan toonder van de voogd, bewaard op deze plaats. -/
  | pandToondereffecten (bij : Bewaarplaats)
  /-- Pand op een inschrijving in een schuldregister voor geldleningen ten laste van het Rijk. -/
  | pandSchuldregister
  | overig (wat : String)
  deriving DecidableEq, Repr

/-- Art. 1:363 lid 1, derde zin: "Inpandgeving van effecten aan toonder van de voogd geschiedt door hun inbewaargeving bij de Nederlandsche Bank." -/
@[artikel "1:363" 1]
def Zekerheidsaard.rechtsgeldig : Zekerheidsaard → Bool
  | .pandToondereffecten bij => bij == .nederlandscheBank
  | _ => true

/-- Het bevel van de kantonrechter om zekerheid te stellen: "bedrag en aard", en "een redelijke termijn". -/
@[artikel "1:363" 1, artikel "1:363" 2]
structure Zekerheidsbevel where
  bedrag : Nat
  aard : Zekerheidsaard
  /-- Lid 2: de laatste dag om aan te tonen dat de zekerheid is gesteld. -/
  termijn : Dag
  deriving DecidableEq, Repr

/-- Art. 1:363 lid 1 en 2: heeft de voogd aan het bevel voldaan? Hij toont het binnen de termijn aan, "te zijnen genoegen" (`genoegen`). -/
@[artikel "1:363" 1, artikel "1:363" 2]
def Zekerheidsbevel.nagekomen (z : Zekerheidsbevel) (bedrag : Nat) (aard : Zekerheidsaard) (aangetoond : Option Dag) (genoegen : Bool) : Bool :=
  decide (z.bedrag ≤ bedrag) && aard == z.aard && aard.rechtsgeldig && aangetoond.any (fun d => decide (d ≤ z.termijn)) && genoegen

/-- **Toondereffecten in de kluis van een gewone bank zijn geen zekerheid voor het bewind; zij moeten naar de Nederlandsche Bank.** -/
theorem art1_363_pand : let pand (b : Bewaarplaats) := Zekerheidsaard.pandToondereffecten b; let z : Zekerheidsbevel := { bedrag := 10000, aard := pand .nederlandscheBank, termijn := 50 }
    z.nagekomen 10000 (pand .nederlandscheBank) (some 50) true = true ∧ z.nagekomen 10000 (pand .bankInNederland) (some 50) true = false ∧ { z with aard := pand .bankInNederland }.nagekomen 10000 (pand .bankInNederland) (some 50) true = false ∧
    z.nagekomen 9999 (pand .nederlandscheBank) (some 50) true = false ∧ z.nagekomen 10000 (pand .nederlandscheBank) (some 51) true = false ∧ z.nagekomen 10000 (pand .nederlandscheBank) none true = false ∧ z.nagekomen 10000 (pand .nederlandscheBank) (some 50) false = false ∧
    z.nagekomen 10000 .hypotheek (some 50) true = false ∧ { z with aard := .hypotheek }.nagekomen 10000 .hypotheek (some 50) true = true := by decide

/-- Art. 1:363 lid 3, tweede zin: kan de kantonrechter de voogd machtigen namens het kind afstand te doen van de zekerheid? Als het belang van de voogd het vervallen "volstrekt eist", of als handhaving "niet nodig is". -/
@[artikel "1:363" 3]
def art1_363_afstandMogelijk (belangVoogdEistVolstrekt handhavingNodig : Bool) : Bool := belangVoogdEistVolstrekt || !handhavingNodig

/-- Art. 1:377: vorderingen "op grond van het gevoerde voogdijbewind" verjaren vijf jaar na de dag waarop de voogdij van deze voogd is geëindigd, van beide kanten. Hoe de vijf jaar worden geteld (`termijnEinde`),
stuiting en verlenging volgen Boek 3 (`verjaringMet`). Zolang de eindrekening niet is gesloten, loopt de termijn niet af (art. 3:321 lid 2): geef dat door met `voogdijverlenging`. -/
@[artikel "1:377"]
def art1_377_verjaard (eindeVoogdij op : Dag) (stuitingen : List Stuiting) (verlengingen : List Verlenging) : Bool := isVerjaard (verjaringMet (termijnEinde eindeVoogdij 5) 5 stuitingen verlengingen) op

/-- **Eindigt de voogdij op 28 februari 2023, dan telt de schrikkeldag van 2028 nog mee**: de vijf jaar beginnen op 1 maart. -/
theorem art1_377_schrikkeldag : let einde := Datum.nr ⟨2023, 2, 28⟩
    art1_377_verjaard einde (Datum.nr ⟨2028, 2, 29⟩) [] [] = false ∧ art1_377_verjaard einde (Datum.nr ⟨2028, 3, 1⟩) [] [] = true := by decide +kernel

/-- Wat er met een gestelde zekerheid gebeurde. -/
@[artikel "1:363" 3, artikel "1:364" 1]
structure Zekerheidsverloop where
  /-- De dag waarop "zijn rekening en verantwoording is goedgekeurd": de eindrekening van art. 1:372, niet een periodieke rekening (art. 1:359). -/
  eindrekeningGoedgekeurd : Option Dag := none
  /-- De dag waarop zijn voogdij eindigde. -/
  eindeVoogdij : Option Dag := none
  /-- Wat de verjaring van de vorderingen over zijn bewind stuitte of verlengde, voor de vordering die het langst blijft bestaan. -/
  stuitingen : List Stuiting := []
  /-- Ook of de eindrekening is gesloten (`voogdijverlenging`); daarom zonder standaardwaarde. -/
  verlengingen : List Verlenging
  /-- De dag waarop hij met machtiging afstand deed (`art1_363_afstandMogelijk`). -/
  afstand : Option Dag := none
  /-- De dag waarop de kantonrechter een andere zekerheid in de plaats liet komen. -/
  vervangen : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 1:364 lid 1: is de zekerheid uit zichzelf opgehouden? Zodra de rekening is goedgekeurd, of zodra de vorderingen over het bewind "overeenkomstig artikel 377" zijn verjaard. -/
@[artikel "1:364" 1]
def Zekerheidsverloop.opgehouden (z : Zekerheidsverloop) (op : Dag) : Bool := z.eindrekeningGoedgekeurd.any (fun d => decide (d ≤ op)) || z.eindeVoogdij.any (art1_377_verjaard · op z.stuitingen z.verlengingen)

/-- Art. 1:363 lid 3 en 1:364 lid 1: loopt deze zekerheid op deze dag nog? -/
@[artikel "1:363" 3, artikel "1:364" 1]
def art1_364_zekerheidLoopt (z : Zekerheidsverloop) (op : Dag) : Bool := !z.opgehouden op && z.afstand.all (fun d => decide (op < d)) && z.vervangen.all fun d => decide (op < d)

/-- Art. 1:364 lid 2: worden na het ophouden van lid 1 ("alsdan") inschrijvingen doorgehaald of opgeheven, "op kosten van de minderjarige"? Het lid noemt hypotheken en pandrechten op inschrijvingen in de schuldregisters van het Rijk. -/
@[artikel "1:364" 2]
def Zekerheidsverloop.doorhalenOpKostenVanKind (z : Zekerheidsverloop) (aard : Zekerheidsaard) (op : Dag) : Bool := z.opgehouden op && (aard == .hypotheek || aard == .pandSchuldregister)

/-- De voogdij als grond voor verlenging van de verjaring (art. 3:321 lid 1 onder b): zij duurt "voort totdat de eindrekening is gesloten" (lid 2); `gesloten := none`: dat is nooit gebeurd. -/
def voogdijverlenging (begin' einde : Dag) (gesloten : Option Dag) : Verlenging := { grond := .wettelijkeVertegenwoordiger, van := begin', tot := some einde, eindrekening := gesloten }

/-- **Is de eindrekening gesloten maar niet goedgekeurd, dan vervalt de hypotheek op het huis van de voogd vijf jaar na het einde; is zij nooit gesloten, dan blijft de hypotheek bestaan** (art. 3:321 lid 2), net als zolang er een geding over het bewind loopt. Zij vervalt eerder als de kantonrechter afstand of een andere
zekerheid toestaat. De doorhaling betaalt het kind alleen in de gevallen van art. 1:364. -/
theorem art1_364_einde (v n : Bool) : let einde := Datum.nr ⟨2019, 2, 9⟩; let vijf := Datum.nr ⟨2024, 2, 9⟩; let voogdij := voogdijverlenging (Datum.nr ⟨2010, 1, 1⟩) einde
    let z : Zekerheidsverloop := { eindeVoogdij := some einde, verlengingen := [voogdij (some (einde + 30))] }; let geding : Zekerheidsverloop := { z with stuitingen := [⟨Datum.nr ⟨2022, 1, 1⟩, .geenTermijn⟩] }; let open_ : Zekerheidsverloop := { z with verlengingen := [voogdij none] }
    art1_364_zekerheidLoopt { verlengingen := [] } vijf = true ∧ art1_364_zekerheidLoopt z vijf = true ∧ art1_364_zekerheidLoopt z (vijf + 1) = false ∧ art1_364_zekerheidLoopt { z with eindrekeningGoedgekeurd := some (einde + 90) } (einde + 90) = false ∧
    art1_364_zekerheidLoopt { afstand := some einde, verlengingen := [] } einde = false ∧ art1_364_zekerheidLoopt { vervangen := some einde, verlengingen := [] } einde = false ∧ z.doorhalenOpKostenVanKind .hypotheek (vijf + 1) = true ∧ z.doorhalenOpKostenVanKind .hypotheek vijf = false ∧
    z.doorhalenOpKostenVanKind .pandSchuldregister (vijf + 1) = true ∧ z.doorhalenOpKostenVanKind (.overig "borgtocht") (vijf + 1) = false ∧ { afstand := some einde, verlengingen := [] : Zekerheidsverloop }.doorhalenOpKostenVanKind .hypotheek einde = false ∧
    art1_364_zekerheidLoopt geding (vijf + 1) = true ∧ geding.doorhalenOpKostenVanKind .hypotheek (vijf + 1) = false ∧ art1_364_zekerheidLoopt open_ (vijf + 1000) = true ∧ open_.doorhalenOpKostenVanKind .hypotheek (vijf + 1000) = false ∧ art1_363_afstandMogelijk v n = (v || !n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;> decide +kernel

/-- Art. 1:365 en 1:366: waarover de kantonrechter de raad kan inlichten. -/
@[artikel "1:365", artikel "1:366"]
inductive Bewindsverzuim where
  /-- Art. 1:365 onder a. -/
  | verschijntNiet
  /-- Onder b: ook geen verklaring als in art. 1:339. -/
  | geenBoedelbeschrijving
  /-- Onder c: niet op de datum van de kantonrechter. -/
  | geenPeriodiekeRekening
  /-- Onder d: spaarbankboekjes, gelden of toondereffecten (`Bewaargoed.verzuim`). -/
  | bewaartNietZoalsVoorgeschreven
  /-- Onder e. -/
  | toontZekerheidNietAan
  /-- Onder f. -/
  | betaaltSchadeNiet
  /-- Art. 1:366 onder a: hij voert zijn bewind "eigenmachtig" waar hij een machtiging nodig heeft. -/
  | handeltZonderMachtiging
  /-- Onder b: "ontrouw, plichtsverzuim of misbruik van bevoegdheid". -/
  | ontrouw
  | plichtsverzuim
  | misbruikVanBevoegdheid
  deriving DecidableEq, Repr

/-- Art. 1:366 onder a: levert deze handeling een verzuim op? -/
@[artikel "1:366"]
def Voogdhandeling.verzuim (h : Voogdhandeling) (gemachtigd : Bool) (maatregel : Option Maatregelkosten := none) : Option Bewindsverzuim := if h.toegestaan gemachtigd maatregel then none else some .handeltZonderMachtiging

/-- Art. 1:365 onder d: levert deze bewaring een verzuim op? Niet bij toondereffecten "die hij [...] te diens name heeft doen stellen" (`opNaamKind`). Gekozen lezing: die woorden slaan alleen op de toondereffecten, waar zij direct achter staan. Andere lezing: ook op boekjes en gelden. -/
@[artikel "1:365"]
def Bewaargoed.verzuim (g : Bewaargoed) (bij : Bewaarplaats) (bepaald : Option (List Bewaarplaats)) (gedeeld bijVoogd opNaamKind : Bool) : Option Bewindsverzuim :=
  if (g == .effectenAanToonder && opNaamKind) || g.juistBewaard bij bepaald gedeeld bijVoogd then none else some .bewaartNietZoalsVoorgeschreven

/-- **Toondereffecten thuis bewaren is een verzuim, tenzij de voogd ze op naam van het kind liet zetten.** Een spaarbankboekje op naam van het kind moet wel liggen waar de kantonrechter zei. -/
theorem art1_365_opNaam (n : Bool) : let thuis := Bewaarplaats.anders "thuis"
    Bewaargoed.effectenAanToonder.verzuim thuis none false true false = some .bewaartNietZoalsVoorgeschreven ∧ Bewaargoed.effectenAanToonder.verzuim thuis none false true true = none ∧ Bewaargoed.spaarbankboekje.verzuim thuis (some [.bankInNederland]) false true n = some .bewaartNietZoalsVoorgeschreven ∧
    Bewaargoed.spaarbankboekje.verzuim thuis none false true n = none := by cases n <;> decide

/-- Art. 1:367: de raad legt binnen zes weken na de dagtekening aan de rechtbank de vraag voor of beëindiging van de voogdij "op grond van artikel 327" moet volgen, na onderzoek van de overige gedragingen van de voogd tegenover het kind. Hij heeft daarin geen keus. -/
@[artikel "1:367"]
def art1_367_voorleggenVoor (dagtekeningMelding : Dag) : Option Dag := AlgemeneTermijnenwet.einddag dagtekeningMelding (.weken 6)

/-- Art. 1:365 tot en met 1:367: de uiterste dag voor de raad; `none`: er was niets te melden, of de kantonrechter, die mag maar niet moet, meldde het niet. -/
@[artikel "1:365", artikel "1:366", artikel "1:367"]
def art1_365_raadLegtVoor (verzuimen : List Bewindsverzuim) (gemeld : Option Dag) : Option Dag := if verzuimen.isEmpty then none else gemeld.bind art1_367_voorleggenVoor

/-- **Verwaarloost een voogd het vermogen zonder zich te verrijken, dan is dat plichtsverzuim en kan de kantonrechter de raad inlichten.** Doet hij dat, dan ligt de zaak binnen zes weken bij de rechtbank. -/
theorem art1_366_plichtsverzuim (v : Bewindsverzuim) (vs : List Bewindsverzuim) (m : Option Dag) : let op := Datum.nr ⟨2024, 2, 9⟩
    art1_365_raadLegtVoor [.plichtsverzuim] (some op) = some (Datum.nr ⟨2024, 3, 22⟩) ∧ art1_365_raadLegtVoor (v :: vs) (some op) = some (Datum.nr ⟨2024, 3, 22⟩) ∧ art1_365_raadLegtVoor vs none = none ∧ art1_365_raadLegtVoor [] m = none ∧
    Voogdhandeling.lenenOfBorg.verzuim false = some .handeltZonderMachtiging ∧ Voogdhandeling.lenenOfBorg.verzuim true = none ∧ Voogdhandeling.overig.verzuim false = none := by
  refine ⟨by decide +kernel, by show art1_367_voorleggenVoor _ = _; decide +kernel, ?_, rfl, rfl, rfl, rfl⟩
  cases vs <;> rfl

/-- Een verzoek om iemand het bewind over gemeenschappelijke goederen te geven (art. 1:369). -/
@[artikel "1:369" 1, artikel "1:369" 2]
structure Gemeenschapsbewindverzoek where
  verschillendeVoogden : Bool := true
  goederenGemeen : Bool := true
  /-- De kantonrechter is die van de woonplaats van een van de kinderen. -/
  rechterVanEenKind : Bool := true
  /-- Lid 2: een andere bevoegde rechter heeft al een bewindvoerder aangewezen. -/
  andereRechterGingVoor : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:369 lid 1 en 2: kan deze kantonrechter een van de voogden of een derde aanwijzen? -/
@[artikel "1:369" 1, artikel "1:369" 2]
def Gemeenschapsbewindverzoek.kan (v : Gemeenschapsbewindverzoek) : Bool := v.verschillendeVoogden && v.goederenGemeen && v.rechterVanEenKind && !v.andereRechterGingVoor

/-- Art. 1:369 lid 1, tweede zin: heeft de bewindvoerder "de door de rechter van hem verlangde waarborgen" gesteld? -/
@[artikel "1:369" 1]
def art1_369_waarborgenGesteld (verlangd gesteld : List String) : Bool := verlangd.all gesteld.contains

/-- Wie een handeling van het kind wil vernietigen. -/
@[artikel "1:369" 3, artikel "1:370" 3]
inductive Vernietigingspartij where
  | bewindvoerder
  | voogd
  | minderjarige
  deriving DecidableEq, Repr

/-- Art. 1:369 lid 3 en 1:370 lid 3: laat deze regel hem toe? Over een handeling van het kind "strekkend tot beheer of beschikking" over een goed onder dit bewind gaat de bewindvoerder "bij uitsluiting"; over andere handelingen zegt hij niets. -/
@[artikel "1:369" 3, artikel "1:370" 3]
def Vernietigingspartij.magVernietigen (p : Vernietigingspartij) (goedOnderBewind beheerOfBeschikking : Bool) : Bool := !(goedOnderBewind && beheerOfBeschikking) || p == .bewindvoerder

/-- **Erven twee halfzusjes met elk een eigen voogd samen een huis, dan kan een van hun kantonrechters een bewindvoerder aanwijzen; daarna is de ander niet meer bevoegd.** Verkoopt een van hen haar deel, dan kan alleen die bewindvoerder dat vernietigen, tot het huis is verdeeld. -/
theorem art1_369_halfzusjes (m o : Option Dag) (p : Vernietigingspartij) (b : Bool) : ({} : Gemeenschapsbewindverzoek).kan = true ∧ ({ andereRechterGingVoor := true } : Gemeenschapsbewindverzoek).kan = false ∧ ({ verschillendeVoogden := false } : Gemeenschapsbewindverzoek).kan = false ∧
    ({ rechterVanEenKind := false } : Gemeenschapsbewindverzoek).kan = false ∧ ({ goederenGemeen := false } : Gemeenschapsbewindverzoek).kan = false ∧ AnderBewind.gemeenschappelijk.looptOp (some 10) m o 9 = true ∧ AnderBewind.gemeenschappelijk.looptOp (some 10) m o 10 = false ∧
    AnderBewind.belangKind.looptOp (some 10) (some 20) none 19 = true ∧ AnderBewind.belangKind.looptOp none (some 20) none 20 = false ∧ AnderBewind.belangKind.looptOp none (some 20) (some 15) 15 = false ∧ (p.magVernietigen true true = true ↔ p = .bewindvoerder) ∧
    p.magVernietigen false b = true ∧ p.magVernietigen b false = true ∧ art1_369_waarborgenGesteld ["hypotheek"] [] = false ∧ art1_369_waarborgenGesteld ["hypotheek"] ["hypotheek"] = true ∧ art1_369_waarborgenGesteld ["hypotheek", "borg"] ["hypotheek"] = false := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by cases p <;> decide, rfl, by cases b <;> rfl, by decide, by decide, by decide⟩

/-- Art. 1:369 lid 3 en 1:370 lid 3, eerste zin: op dit bewind zijn "de bepalingen omtrent het bewind van een voogd" van overeenkomstige toepassing. Mag deze bewindvoerder de handeling verrichten? Met dezelfde machtigingen als een voogd. -/
@[artikel "1:369" 3, artikel "1:370" 3]
def art1_370_bewindvoerderMag (h : Voogdhandeling) (gemachtigd : Bool) (maatregel : Option Maatregelkosten := none) : Bool := h.toegestaan gemachtigd maatregel

/-- Art. 1:369 lid 3 en 1:370 lid 3 met 1:337 lid 2: de schade door slecht bewind die deze bewindvoerder vergoedt. -/
@[artikel "1:369" 3, artikel "1:370" 3]
def art1_370_schadevergoeding (slechtBewind : Bool) (schadeDaardoor : Nat) : Nat := art1_337_schadevergoeding slechtBewind schadeDaardoor

/-- **Ook de bewindvoerder die de kantonrechter aanwijst, kan het huis niet zonder machtiging verkopen**, en hij staat zelf in voor slecht bewind. -/
theorem art1_370_lid3_zoalsVoogd (s : Nat) : art1_370_bewindvoerderMag (.beschikken none) false = false ∧ art1_370_bewindvoerderMag (.beschikken none) true = true ∧ art1_370_bewindvoerderMag .overig false = true ∧ art1_370_schadevergoeding true s = s ∧ art1_370_schadevergoeding false s = 0 := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Art. 1:370 lid 1: kan de kantonrechter het vermogen onder bewind stellen? Op verzoek van de voogd of ambtshalve; bij gezamenlijke voogdij alleen op verzoek van beide voogden, dus ook niet ambtshalve. -/
@[artikel "1:370" 1]
def art1_370_magInstellen (nodigVoorKind gezamenlijk verzoekVanAlleVoogden : Bool) : Bool := nodigVoorKind && (!gezamenlijk || verzoekVanAlleVoogden)

/-- Van wie een verandering in het bewind van art. 1:370 uitgaat (lid 4 en 9). -/
@[artikel "1:370" 4, artikel "1:370" 9]
inductive Bewindinitiatief where
  /-- "Een voogd": bij twee is een van hen genoeg. -/
  | eenVoogd
  | bewindvoerder
  | ambtshalve
  | iemandAnders
  deriving DecidableEq, Repr

/-- Art. 1:370 lid 4 en 9: kan de kantonrechter "te allen tijde" de uitkeringen wijzigen, het bewind opheffen, of de bewindvoerder ontslaan en vervangen? -/
@[artikel "1:370" 4, artikel "1:370" 9]
def Bewindinitiatief.kanWijzigen (i : Bewindinitiatief) : Bool := i != .iemandAnders

/-- **Een van twee voogden kan het bewind niet laten instellen, maar wel laten opheffen**, en opheffen kan de kantonrechter ook uit zichzelf. -/
theorem art1_370_eenrichting (v : Bool) : art1_370_magInstellen true true false = false ∧ art1_370_magInstellen true true true = true ∧ art1_370_magInstellen true false v = true ∧ art1_370_magInstellen false true true = false ∧ Bewindinitiatief.eenVoogd.kanWijzigen = true ∧
    Bewindinitiatief.ambtshalve.kanWijzigen = true ∧ Bewindinitiatief.bewindvoerder.kanWijzigen = true ∧ Bewindinitiatief.iemandAnders.kanWijzigen = false := by cases v <;> decide

/-- Art. 1:370 lid 2: wat de kantonrechter "bij de instelling van het bewind" ten laste van de voogd bepaalde. -/
@[artikel "1:370" 2]
structure Bewindlasten where
  /-- Beide voogden, bij gezamenlijke voogdij. -/
  voogden : List String
  bijInstelling : Bool := true
  /-- Hoeveel van de kosten, met het loon van de bewindvoerder, aan het kind moet worden vergoed ("geheel of gedeeltelijk"). -/
  teVergoeden : Nat := 0
  /-- De voogd is aansprakelijk voor de verrichtingen van de bewindvoerder. -/
  aansprakelijk : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:370 lid 2: wat deze persoon aan het kind moet vergoeden: van de kosten van het bewind en van de schade door de bewindvoerder. Dat laatste kan hij op de bewindvoerder verhalen. Gekozen lezing: de verplichtingen rusten op beide voogden voor het geheel, maar het kind krijgt het bedrag maar een keer. Andere lezing: ieder de helft (art. 6:6 lid 1). -/
@[artikel "1:370" 2]
def Bewindlasten.voor (b : Bewindlasten) (wie : String) (kosten schadeDoorBewindvoerder : Nat) : Nat × Nat :=
  if b.bijInstelling && b.voogden.contains wie then (min b.teVergoeden kosten, if b.aansprakelijk then schadeDoorBewindvoerder else 0) else (0, 0)

/-- **Zonder bepaling bij de instelling betaalt de voogd niets voor de bewindvoerder**; bepaalt de kantonrechter het wel, dan geldt het voor beide voogden. -/
theorem art1_370_lasten (w : String) (k s : Nat) : let b : Bewindlasten := { voogden := ["Anna", "Bram"], teVergoeden := 300, aansprakelijk := true }
    ({ voogden := [w] } : Bewindlasten).voor w k s = (0, 0) ∧ b.voor "Anna" 1000 50 = (300, 50) ∧ b.voor "Bram" 1000 50 = (300, 50) ∧ b.voor "Bram" 200 50 = (200, 50) ∧ b.voor "Cor" 1000 50 = (0, 0) ∧ { b with bijInstelling := false }.voor "Anna" 1000 50 = (0, 0) := by
  refine ⟨by simp [Bewindlasten.voor], by decide, by decide, by decide, by decide, by decide⟩

/-- Art. 1:370 lid 4: waarvoor de bewindvoerder een bedrag aan de voogd of voogden uitkeert. -/
@[artikel "1:370" 4]
inductive Uitkeringsdoel where
  | verzorgingEnOpvoeding
  /-- Het beheer van de goederen van het kind die niet onder het bewind staan. -/
  | beheerOverigeGoederen
  | anders
  deriving DecidableEq, Repr

/-- Art. 1:370 lid 4: wat de bewindvoerder uitkeert: wat de kantonrechter bepaalde, uit de goederen onder bewind en de vruchten daarvan, en alleen voor een van deze twee doelen. -/
@[artikel "1:370" 4]
def Uitkeringsdoel.uitkering (d : Uitkeringsdoel) (bepaald : Nat) : Nat := if d == .anders then 0 else bepaald

/-- Aan wie de bewindvoerder van art. 1:370 rekening aflegt. -/
@[artikel "1:370" 6]
inductive Bewindsrekeningontvanger where
  | voogd
  | voogden
  | meerderjarigGewordene
  | erfgenamen
  deriving DecidableEq, Repr

/-- Art. 1:370 lid 6: aan wie, "jaarlijks en aan het einde van zijn bewind", ten overstaan van de kantonrechter. -/
@[artikel "1:370" 6]
def art1_370_rekeningAan (kindOverleden kindMeerderjarig gezamenlijk : Bool) : Bewindsrekeningontvanger :=
  if kindOverleden then .erfgenamen else if kindMeerderjarig then .meerderjarigGewordene else if gezamenlijk then .voogden else .voogd

/-- Art. 1:370 lid 6: op welke dagen: elk jaar en aan het einde. `hoogstens`: hoeveel jaren worden doorgerekend. -/
@[artikel "1:370" 6]
def art1_370_rekeningOp (begin' einde : Dag) (hoogstens : Nat) : List Dag := (((List.range hoogstens).map fun i => Kalender.jarenLater begin' (i + 1)).filter fun d => decide (d < einde)) ++ [einde]

/-- Art. 1:370 lid 5: "alle door deze gewenste inlichtingen", te allen tijde. -/
@[artikel "1:370" 5]
def art1_370_ingelicht (gewenst gegeven : List String) : Bool := art1_354_voldaan true true gewenst gegeven

/-- **De bewindvoerder legt elk jaar rekening af zonder dat iemand erom vraagt; een voogd alleen als de kantonrechter het oplegt.** -/
theorem art1_370_rekening (g m : Bool) (b n : Nat) : art1_370_rekeningAan false false true = .voogden ∧ art1_370_rekeningAan false false false = .voogd ∧ art1_370_rekeningAan false true g = .meerderjarigGewordene ∧ art1_370_rekeningAan true m g = .erfgenamen ∧
    art1_370_rekeningOp (Datum.nr ⟨2024, 2, 9⟩) (Datum.nr ⟨2026, 6, 1⟩) 5 = [Datum.nr ⟨2025, 2, 9⟩, Datum.nr ⟨2026, 2, 9⟩, Datum.nr ⟨2026, 6, 1⟩] ∧ art1_370_rekeningOp (Datum.nr ⟨2024, 2, 9⟩) (Datum.nr ⟨2025, 2, 9⟩) 5 = [Datum.nr ⟨2025, 2, 9⟩] ∧ art1_370_ingelicht ["saldo"] [] = false ∧ art1_370_ingelicht ["saldo"] ["saldo"] = true ∧
    Uitkeringsdoel.verzorgingEnOpvoeding.uitkering b = b ∧ Uitkeringsdoel.beheerOverigeGoederen.uitkering b = b ∧ Uitkeringsdoel.anders.uitkering b = 0 ∧
    art1_359_periodiek none n = none ∧ art1_359_periodiek (some { eerste := Datum.nr ⟨2024, 2, 9⟩ }) 1 = some (Datum.nr ⟨2025, 2, 9⟩) := by
  refine ⟨rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel, by decide, by decide, rfl, rfl, rfl, rfl, by decide +kernel⟩

/-- Hoe het verder gaat als de rekening en verantwoording niet vlot verloopt. -/
@[artikel "1:370" 7, artikel "1:370" 8, artikel "1:374" 2, artikel "1:374" 3]
inductive Rekeningvervolg where
  | geen
  | kantonrechterBeslist
  /-- Art. 771 en volgende Rv. -/
  | rekenprocedure
  deriving DecidableEq, Repr

/-- Art. 1:370 lid 7 en 8 en 1:374 lid 2 en 3: geschillen beslist de kantonrechter; werkt een partij niet mee, dan geldt de rekenprocedure van het Wetboek van Burgerlijke Rechtsvordering. -/
@[artikel "1:370" 7, artikel "1:370" 8, artikel "1:374" 2, artikel "1:374" 3]
def art1_374_vervolg (geschil partijWerktNietMee : Bool) : Rekeningvervolg := if partijWerktNietMee then .rekenprocedure else if geschil then .kantonrechterBeslist else .geen

/-- Art. 1:371: moet de voogd de griffie inlichten? Bij "elke verandering in zijn woonplaats", ook binnen het arrondissement. -/
@[artikel "1:371"]
def art1_371_kennisgeven (oudeWoonplaats nieuweWoonplaats : String) : Bool := oudeWoonplaats != nieuweWoonplaats

/-- Art. 1:371a lid 1: de griffier van het gerecht dat een voogd benoemt, meldt dat "onverwijld" aan de kantonrechter van het arrondissement waar de voogd woont. Is dat gebeurd? `gemeld`: aan welk arrondissement en op welke dag. -/
@[artikel "1:371a" 1]
def art1_371a_benoemingGemeld (arrondissementVoogd : String) (kon : Dag) (gemeld : Option (String × Dag)) : Bool := gemeld.any (·.1 == arrondissementVoogd) && zonderUitstel kon (gemeld.map (·.2))

/-- Art. 1:371a lid 2: woont de voogd niet meer in het arrondissement of is zijn opvolger van elders, dan gaan de stukken naar de griffier van het arrondissement van de voogd. -/
@[artikel "1:371a" 2]
def art1_371a_stukkenDoorzenden (arrondissementStukken arrondissementVoogd : String) : Bool := arrondissementStukken != arrondissementVoogd

/-- Art. 1:371a lid 2: zond de griffier de stukken "onverwijld" naar het juiste arrondissement, "onder opgave van diens adres"? `gezonden`: waarheen en op welke dag. -/
@[artikel "1:371a" 2]
def art1_371a_doorgezonden (arrondissementStukken arrondissementVoogd : String) (kon : Dag) (gezonden : Option (String × Dag)) (adresOpgegeven : Bool) : Bool :=
  !art1_371a_stukkenDoorzenden arrondissementStukken arrondissementVoogd || (gezonden.any (·.1 == arrondissementVoogd) && zonderUitstel kon (gezonden.map (·.2)) && adresOpgegeven)

/-- **Verhuist de voogd van Den Haag naar Leiden, dan meldt hij dat, maar het dossier blijft in hetzelfde arrondissement.** -/
theorem art1_371_leiden : art1_371_kennisgeven "Den Haag" "Leiden" = true ∧ art1_371_kennisgeven "Leiden" "Leiden" = false ∧ art1_371a_stukkenDoorzenden "Den Haag" "Den Haag" = false ∧ art1_371a_stukkenDoorzenden "Den Haag" "Utrecht" = true ∧
    art1_371a_benoemingGemeld "Utrecht" 10 (some ("Utrecht", 10)) = true ∧ art1_371a_benoemingGemeld "Utrecht" 10 (some ("Den Haag", 10)) = false ∧ art1_371a_benoemingGemeld "Utrecht" 10 (some ("Utrecht", 11)) = false ∧ art1_371a_benoemingGemeld "Utrecht" 10 none = false ∧
    art1_371a_doorgezonden "Den Haag" "Utrecht" 10 (some ("Utrecht", 10)) true = true ∧ art1_371a_doorgezonden "Den Haag" "Utrecht" 10 (some ("Utrecht", 11)) true = false ∧ art1_371a_doorgezonden "Den Haag" "Utrecht" 10 (some ("Utrecht", 10)) false = false ∧
    art1_371a_doorgezonden "Den Haag" "Utrecht" 10 (some ("Zwolle", 10)) true = false ∧ art1_371a_doorgezonden "Den Haag" "Den Haag" 10 none false = true := by decide

/-! ## Het einde (art. 1:372–1:377) -/

/-- Art. 1:372, eerste zin: deed de voogd na het einde van zijn bewind "onverwijld" rekening en verantwoording? -/
@[artikel "1:372"]
def art1_372_afgelegd (kon : Dag) (afgelegd : Option Dag) : Bool := zonderUitstel kon afgelegd

/-- Wie de kosten van de eindrekening draagt. -/
@[artikel "1:372"]
inductive Kostendrager where
  | minderjarige
  | ouders
  | staat
  deriving DecidableEq, Repr

/-- Art. 1:372: de voogd schiet de kosten voor; welk deel elk daarna draagt: het kind "voor zover" zij op hem kunnen worden verhaald, dan zo ook de ouders, en de rest de Staat. -/
@[artikel "1:372"]
def art1_372_kosten (kosten verhaalbaarOpKind verhaalbaarOpOuders : Nat) : Kostendrager → Nat
  | .minderjarige => min kosten verhaalbaarOpKind
  | .ouders => min (kosten - verhaalbaarOpKind) verhaalbaarOpOuders
  | .staat => kosten - verhaalbaarOpKind - verhaalbaarOpOuders

/-- **Kost de eindrekening € 1.000 en is er bij het kind € 400 en bij de ouders € 300 te halen, dan betaalt de Staat de laatste € 300.** Samen dragen zij altijd precies de kosten, dus de voogd krijgt zijn voorschot terug. -/
theorem art1_372_verdeling (k a b : Nat) (d : Dag) : art1_372_kosten 1000 400 300 .minderjarige = 400 ∧ art1_372_kosten 1000 400 300 .ouders = 300 ∧ art1_372_kosten 1000 400 300 .staat = 300 ∧
    art1_372_kosten k a b .minderjarige + art1_372_kosten k a b .ouders + art1_372_kosten k a b .staat = k ∧ (k ≤ a → art1_372_kosten k a b .ouders = 0) ∧ art1_372_afgelegd d (some d) = true ∧ art1_372_afgelegd d (some (d + 1)) = false ∧ art1_372_afgelegd d none = false := by
  refine ⟨rfl, rfl, rfl, by simp only [art1_372_kosten]; omega, fun h => by simp only [art1_372_kosten]; omega, by simp [art1_372_afgelegd, zonderUitstel], by simp [art1_372_afgelegd, zonderUitstel], rfl⟩

/-- Aan wie de voogd rekening aflegt. -/
@[artikel "1:373" 1, artikel "1:373" 2]
inductive Rekeningontvanger where
  | meerderjarigGewordene
  | erfgenamen
  | opvolger
  | overblijvendeVoogd
  deriving DecidableEq, Repr

/-- Art. 1:373: de eindrekening gaat naar het meerderjarig geworden kind, zijn erfgenamen, de opvolger, of de voogd die alleen verdergaat. -/
@[artikel "1:373" 1, artikel "1:373" 2]
def art1_373_aan (kindOverleden kindMeerderjarig medevoogdGaatDoor : Bool) : Rekeningontvanger :=
  if kindOverleden then .erfgenamen else if kindMeerderjarig then .meerderjarigGewordene else if medevoogdGaatDoor then .overblijvendeVoogd else .opvolger

/-- Art. 1:374 lid 1: ten overstaan van welke kantonrechter: die van de woonplaats van "de voogd wiens bewind eindigt", niet die van het kind of de opvolger. -/
@[artikel "1:374" 1]
def art1_374_bij (woonplaatsGewezenVoogd _woonplaatsKind : String) : String := woonplaatsGewezenVoogd

/-- **De eindrekening volgt de oude voogd, ook als het kind al bij zijn opvolger woont.** Geschillen beslist de kantonrechter; wie weigert mee te werken, krijgt de rekenprocedure van het Wetboek van Burgerlijke Rechtsvordering. -/
theorem art1_373_eindrekening (m v g : Bool) : art1_374_bij "Zwolle" "Utrecht" = "Zwolle" ∧ art1_373_aan true m v = .erfgenamen ∧ art1_373_aan false true v = .meerderjarigGewordene ∧ art1_373_aan false false true = .overblijvendeVoogd ∧ art1_373_aan false false false = .opvolger ∧
    art1_374_vervolg true false = .kantonrechterBeslist ∧ art1_374_vervolg g true = .rekenprocedure ∧ art1_374_vervolg false false = .geen := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Een rechtshandeling van een kind dat meerderjarig is geworden, zoals een kwijting (art. 1:375). -/
@[artikel "1:375"]
structure Voogdafspraak where
  /-- "Betreffende de voogdij of de voogdijrekening." -/
  betreftVoogdij : Bool := true
  /-- Gericht tot of verricht met de voogd, niet met een ander. -/
  metVoogd : Bool := true
  /-- Een overeenkomst "met" de voogd, of `.eenzijdigGericht`: een verklaring die hij "richt tot" de voogd, zoals een eenzijdige kwijting. De voogd geldt dan mede als partij (art. 3:56 onder a). -/
  zijdigheid : Zijdigheid := .meerzijdig
  op : Dag
  /-- De dag waarop de rekening en verantwoording is afgelegd; `none`: nog niet. -/
  rekeningAfgelegd : Option Dag := none
  /-- Art. 3:55 lid 1: de dag waarop hij de handeling tegenover de voogd heeft bevestigd. Voor het afleggen van de rekening is dat zelf een vernietigbare handeling, en telt het niet. -/
  bevestigdOp : Option Dag := none
  /-- Art. 3:321 lid 2: de dag waarop de eindrekening van de voogd is gesloten; `none`: nog niet. -/
  eindrekeningGesloten : Option Dag := none
  /-- Stuitingen van de verjaring, op volgorde (art. 3:316–3:319). -/
  stuitingen : List Stuiting := []
  /-- De dag waarop een eerder beroep slaagde; daarna valt er niets meer te bevestigen (art. 3:55). -/
  eerderVernietigdOp : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 1:375: is zij vernietigbaar? Als zij is verricht "vóór het afleggen van de rekening en verantwoording", ook als die later alsnog kwam. Alleen "van de zijde van de meerderjarig gewordene" (`beroepDoorMeerderjarige`), dus niet door de voogd. -/
@[artikel "1:375"]
def art1_375_vernietigbaar (a : Voogdafspraak) (beroepDoorMeerderjarige : Bool) : Bool := a.betreftVoogdij && a.metVoogd && a.rekeningAfgelegd.all (fun d => decide (a.op < d)) && beroepDoorMeerderjarige

/-- Het beroep van art. 1:375 als poging in de zin van Boek 3. De drie jaar van art. 3:52 lid 1 onder d lopen vanaf de handeling zelf: dan was hij al meerderjarig en kon hij haar aantasten. Tussen de voogd en het kind bestaat een grond voor
verlenging tot de eindrekening is gesloten (art. 3:320 en 3:321 lid 1 onder b en lid 2). De voogdij begon en eindigde voor de handeling; de precieze dagen maken daarom niet uit, en 0 en de dag van de handeling staan ervoor in de plaats. -/
@[artikel "1:375", artikel "3:321" 2]
def Voogdafspraak.poging (a : Voogdafspraak) (weg : Vernietigingsweg) (op : Dag) : Vernietigingspoging :=
  { weg := weg, grond := .andere (some a.op), op := op, zijdigheid := a.zijdigheid, stuitingen := a.stuitingen, verlengingen := [voogdijverlenging 0 a.op a.eindrekeningGesloten],
    bevestigdOp := a.bevestigdOp.filter fun b => a.rekeningAfgelegd.any fun d => decide (d ≤ b), eerderVernietigdOp := a.eerderVernietigdOp }

/-- Art. 1:375 met 3:49 tot en met 3:52: slaagt het beroep langs deze weg op deze dag? -/
@[artikel "1:375"]
def Voogdafspraak.beroepSlaagt (a : Voogdafspraak) (door : Bool) (weg : Vernietigingsweg) (op : Dag) : Bool := art1_375_vernietigbaar a door && (a.poging weg op).slaagt

/-- **Wie voor akkoord tekende voordat de rekening er was, kan daarop terugkomen, ook als zij daarna alsnog kwam; de voogd kan dat niet.** -/
theorem art1_375_kwijting (d : Dag) (o : Option Dag) (b : Bool) : art1_375_vernietigbaar { op := d } true = true ∧ art1_375_vernietigbaar { op := d, rekeningAfgelegd := some (d + 28) } true = true ∧ art1_375_vernietigbaar { op := d, rekeningAfgelegd := some d } true = false ∧
    art1_375_vernietigbaar { op := d, rekeningAfgelegd := o } false = false ∧ art1_375_vernietigbaar { op := d, metVoogd := false } b = false ∧ art1_375_vernietigbaar { op := d, betreftVoogdij := false } b = false := by
  refine ⟨rfl, by simp [art1_375_vernietigbaar], by simp [art1_375_vernietigbaar], by simp [art1_375_vernietigbaar], rfl, rfl⟩

/-- Art. 1:376: het kind betaalt over wat het de voogd schuldig is pas rente als het na het sluiten van de rekening in verzuim is. -/
@[artikel "1:376"]
def art1_376_rente (rekeningGesloten inVerzuim : Bool) : Bool := rekeningGesloten && inVerzuim

/-- **Zonder gesloten eindrekening verjaart de vernietiging niet; daarna tot drie jaar na de handeling, en nooit eerder dan zes maanden na het sluiten** (art. 3:320 en 3:321 lid 2). -/
theorem art1_375_laatsteDag (a : Voogdafspraak) (w : Vernietigingsweg) (op : Dag) (hs : a.stuitingen = []) :
    (a.poging w op).laatsteDag = a.eindrekeningGesloten.map fun g => max (termijnEinde a.op 3) (Kalender.maandenLater (max a.op g) 6) := by
  cases h : a.eindrekeningGesloten <;>
    simp [Voogdafspraak.poging, Vernietigingspoging.laatsteDag, Vernietigingsgrond.laatsteDag, Vernietigingsgrond.begint, verjaringMet, verlengMet, Verlenging.verleng, Verlengingsgrond.geldt, Verlenging.einde, voogdijverlenging, h, hs]

/-- **Een vernietigbare kwijting kun je aanvallen tot de termijn van `art1_375_laatsteDag` om is, en zonder gesloten eindrekening altijd; als verweer blijft art. 1:375 daarna werken.** De voogd kan er nooit een beroep op doen. -/
theorem art1_375_termijn (a : Voogdafspraak) (op : Dag) (h : art1_375_vernietigbaar a true = true) (hb : a.bevestigdOp = none) (hs : a.stuitingen = []) (hz : a.zijdigheid = .meerzijdig) (w : Vernietigingsweg) :
    let teLaat := a.eindrekeningGesloten.any fun g => decide (max (termijnEinde a.op 3) (Kalender.maandenLater (max a.op g) 6) < op)
    a.beroepSlaagt true (.verklaring { partijen := true }) op = !teLaat ∧ a.beroepSlaagt true (.vordering { partijen := true }) op = !teLaat ∧ a.beroepSlaagt true .verweer op = true ∧ a.beroepSlaagt false w op = false := by
  have hl (w : Vernietigingsweg) := art1_375_laatsteDag a w op hs
  have hv (w : Vernietigingsweg) : (a.poging w op).vervallen = false := by simp [Voogdafspraak.poging, Vernietigingspoging.vervallen, Vernietigingspoging.bevestigingen, Vernietigingspoging.nadeelOpgeheven, hb]
  have hk (w : Vernietigingsweg) : (a.poging w op).weg = w ∧ (a.poging w op).op = op ∧ (a.poging w op).doorBeschermde = true ∧ (a.poging w op).zijdigheid = .meerzijdig ∧ (a.poging w op).registergoedMetAkteOfInschrijving = false := ⟨rfl, rfl, rfl, hz, rfl⟩
  refine ⟨?_, ?_, ?_, by simp [Voogdafspraak.beroepSlaagt, art1_375_vernietigbaar]⟩ <;>
    cases hg : a.eindrekeningGesloten <;> simp [Voogdafspraak.beroepSlaagt, h, Vernietigingspoging.slaagt, hv, hk, hl, hg, isVerjaard, Partijkring.volledig, Zijdigheid.medePartij]

/-- **Een eenzijdige kwijting vernietig je met een brief of vordering die de voogd bereikt**: hij is er geen partij bij, maar geldt mede als partij omdat zij tot hem is gericht (art. 3:56 onder a). -/
theorem art1_375_eenzijdig (d : Dag) (voogd : Bool) : let k : Voogdafspraak := { op := d, zijdigheid := .eenzijdigGericht }
    k.beroepSlaagt true (.verklaring { partijen := true, geadresseerden := voogd }) d = voogd ∧ k.beroepSlaagt true (.vordering { partijen := true, geadresseerden := voogd }) d = voogd := by
  have hl (w : Vernietigingsweg) := art1_375_laatsteDag { op := d, zijdigheid := .eenzijdigGericht } w d rfl
  simp [Voogdafspraak.poging] at hl
  simp [Voogdafspraak.beroepSlaagt, art1_375_vernietigbaar, Voogdafspraak.poging, Vernietigingspoging.slaagt, hl, Vernietigingspoging.vervallen, Vernietigingspoging.bevestigingen, Vernietigingspoging.nadeelOpgeheven, Partijkring.volledig, Zijdigheid.medePartij, isVerjaard]

/-- **Wie de kwijting al heeft vernietigd, kan haar daarna niet meer bevestigen**, ook niet als de rekening er dan is. Een dagvaarding binnen de drie jaar geeft een nieuwe termijn van drie jaar. -/
theorem art1_375_eerderVernietigd :
    (let k : Voogdafspraak := { op := 10, rekeningAfgelegd := some 30, bevestigdOp := some 40 }
     { k with eerderVernietigdOp := some 20 }.beroepSlaagt true .verweer 50 = true ∧ k.beroepSlaagt true .verweer 50 = false) ∧
    (let dag := Datum.nr ⟨2018, 2, 8⟩; let k (gestuit : Bool) : Voogdafspraak := { op := dag, eindrekeningGesloten := some (dag + 30), stuitingen := if gestuit then [⟨Datum.nr ⟨2020, 1, 1⟩, .nieuweTermijn (Datum.nr ⟨2020, 1, 1⟩)⟩] else [] }
     let brief (gestuit : Bool) (op : Datum) := (k gestuit).beroepSlaagt true (.verklaring { partijen := true }) op.nr
     brief true ⟨2023, 1, 1⟩ = true ∧ brief true ⟨2023, 1, 2⟩ = false ∧ brief false ⟨2023, 1, 1⟩ = false) := by decide +kernel

/-- **Is de eindrekening gesloten, dan kan de kwijting al niet meer met een verklaring worden vernietigd voordat de vordering verjaart; is zij nooit gesloten, dan loopt geen van beide termijnen af** (art. 3:321 lid 2). Wie op de dag dat hij achttien werd kwijting gaf en een maand later de rekening kreeg, kan drie jaar lang
vernietigen; als verweer blijft het beroep daarna mogelijk (`art1_375_termijn`). Zijn vordering op de voogd verjaart vijf jaar na het einde. Sluit de rekening pas laat, dan kan hij nog zes maanden vernietigen. Een tweede handtekening helpt de voogd pas als er een rekening is. Rente loopt pas na het sluiten van de rekening. -/
theorem art1_377_teLaat (v : Bool) : let achttien := Datum.nr ⟨2018, 2, 8⟩; let verjaard (gesloten : Option Dag) (op : Datum) := art1_377_verjaard achttien op.nr [] [voogdijverlenging (Datum.nr ⟨2010, 1, 1⟩) achttien gesloten]
    let k (gesloten : Option Dag) : Voogdafspraak := { op := achttien, rekeningAfgelegd := gesloten, eindrekeningGesloten := gesloten }; let brief (gesloten : Option Dag) (op : Datum) := (k gesloten).beroepSlaagt true (.verklaring { partijen := true }) op.nr
    let maand := some (achttien + 30); let laat := some (Datum.nr ⟨2021, 1, 1⟩)
    brief maand ⟨2021, 2, 8⟩ = true ∧ brief maand ⟨2021, 2, 9⟩ = false ∧ verjaard maand ⟨2023, 2, 8⟩ = false ∧ verjaard maand ⟨2023, 2, 9⟩ = true ∧ brief none ⟨2022, 2, 8⟩ = true ∧ brief none ⟨2040, 2, 9⟩ = true ∧ verjaard none ⟨2040, 2, 9⟩ = false ∧
      brief laat ⟨2021, 7, 1⟩ = true ∧ brief laat ⟨2021, 7, 2⟩ = false ∧ art1_377_verjaard achttien (Datum.nr ⟨2023, 2, 8⟩) [] [] = false ∧ art1_377_verjaard achttien (Datum.nr ⟨2023, 2, 9⟩) [] [] = true ∧
      (let na : Voogdafspraak := { k maand with bevestigdOp := maand }
       na.beroepSlaagt true .verweer (achttien + 30) = false ∧ na.beroepSlaagt true .verweer (achttien + 29) = true ∧ { na with bevestigdOp := some (achttien + 29) }.beroepSlaagt true .verweer (achttien + 90) = true ∧ { na with rekeningAfgelegd := none }.beroepSlaagt true .verweer (achttien + 90) = true) ∧
      art1_376_rente false v = false ∧ art1_376_rente true v = v := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, rfl, rfl⟩

vereist WetboekVanBurgerlijkeRechtsvordering art "771" voor art1_374_vervolg omdat "art. 1:374 lid 3 en 1:370 lid 8: de rekenprocedure"
vereist WetboekVanBurgerlijkeRechtsvordering art "87" voor Voogdhandeling.kantonrechterNodig omdat "art. 1:345 lid 3: de schikking ter zitting"

end Wetgeving.BurgerlijkWetboek
