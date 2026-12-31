import Basis.Kalender
import Basis.Verwijzing

/-!
# Burgerlijk Wetboek Boek 3, titel 11: verjaring van rechtsvorderingen (art. 3:306–3:325)

Bron: BWBR0005291, toestand 1 juli 2025 (`BWBR0005291_2025-07-01_0.xml`).
<https://wetten.overheid.nl/BWBR0005291/2025-07-01>

Voor andere boeken en regelingen:
* `termijnEinde` telt een termijn in jaren, `termijnEindeMaanden` een in maanden, `Verjaringstermijn` is zo'n termijn, `Vordering` geeft per soort vordering haar termijnen, en `Vordering.laatsteDag` de laatste dag waarop zij nog niet is verjaard.
* `stuitingenVan` maakt van handelingen (een eis, een brief) een lijst stuitingen. `verjaringMet` rekent daarna stuiting (art. 3:316–3:319) en verlenging (art. 3:320 en 3:321) door. Het werkt met elke einddag, dus ook voor een termijn uit een ander boek.

Een termijn die "met de aanvang van de dag, volgende op" dag `d` begint en vijf jaar duurt, loopt tot en met dezelfde datum vijf jaar later (`termijnEinde_zelfdeDatum`). Alleen 28 februari kan een dag schelen: begint de termijn op 1 maart 2023, dan is zij pas om bij de aanvang van 1 maart 2028, dus 29 februari 2028 telt nog mee (`termijnEinde_schrikkeldag`). De Algemene termijnenwet verlengt termijnen in jaren niet (art. 4 onder a van die wet).
Art. 3:326 staat bij `Schakelbepaling` in `Goederen.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater maandenLater)

/-! ## Eén termijn -/

/-- De laatste dag van een termijn van `jaren` jaar die begint "met de aanvang van de dag, volgende op" dag `feit`. De termijn is om bij de aanvang van de dag die zoveel jaar na zijn eerste dag valt. Bestaat die dag niet (een termijn die op 29 februari begint), dan loopt hij in elk geval tot en met de datum van `feit`. -/
def termijnEinde (feit : Dag) (jaren : Nat) : Dag := max (jarenLater feit jaren) (jarenLater (feit + 1) jaren - 1)

/-- Dezelfde telling voor een termijn van `maanden` maanden die begint "met de aanvang van de dag, volgende op" dag `feit`. -/
def termijnEindeMaanden (feit : Dag) (maanden : Nat) : Dag := max (maandenLater feit maanden) (maandenLater (feit + 1) maanden - 1)

/-- **Twaalf maanden zijn een jaar, en na de laatste dag van een korte maand telt de hele laatste maand mee.** Na 28 februari 2023 lopen drie maanden van 1 maart tot en met 31 mei. Na 30 november eindigen zij op de laatste dag van februari. -/
theorem termijnEindeMaanden_telling : (∀ (d : Dag) (n : Nat), termijnEindeMaanden d (12 * n) = termijnEinde d n) ∧ termijnEindeMaanden (Datum.nr ⟨2023, 2, 28⟩) 3 = Datum.nr ⟨2023, 5, 31⟩ ∧ termijnEindeMaanden (Datum.nr ⟨2023, 3, 15⟩) 3 = Datum.nr ⟨2023, 6, 15⟩ ∧
    termijnEindeMaanden (Datum.nr ⟨2023, 11, 29⟩) 3 = Datum.nr ⟨2024, 2, 29⟩ ∧ termijnEindeMaanden (Datum.nr ⟨2023, 11, 30⟩) 3 = Datum.nr ⟨2024, 2, 29⟩ := ⟨fun _ _ => rfl, by decide +kernel⟩

theorem jarenLater_nr (d : Datum) (n : Nat) (h : d.geldig = true) : jarenLater d.nr n = (⟨d.jaar + n, d.maand, min d.dag (Kalender.maandLengte (d.jaar + n) d.maand)⟩ : Datum).nr := by
  have hm : 1 ≤ d.maand ∧ d.maand ≤ 12 := by
    simp only [Datum.geldig, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1.1.2, h.1.1.2⟩
  have e1 : (d.maand - 1 + 12 * n) / 12 = n := by omega
  have e2 : (d.maand - 1 + 12 * n) % 12 + 1 = d.maand := by omega
  simp only [jarenLater, Kalender.datumVan_nr d h, Datum.plusJaren, Datum.plusMaanden, e1, e2]

/-- **Een termijn in jaren loopt tot en met dezelfde datum zoveel jaar later**, behalve na 28 februari. -/
theorem termijnEinde_zelfdeDatum (d : Datum) (n : Nat) (h : d.geldig = true) (hf : d.maand = 2 → d.dag ≠ 28) : termijnEinde d.nr n = jarenLater d.nr n := by
  have hg := h
  obtain ⟨j, m, g⟩ := d
  simp only [Datum.geldig, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
  simp only at hf
  unfold termijnEinde
  apply Nat.max_eq_left
  rcases Nat.lt_or_ge g (Kalender.maandLengte j m) with hl | hl
  · have hv : (⟨j, m, g + 1⟩ : Datum).geldig = true := by
      simp only [Datum.geldig, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨⟨h0, h1⟩, h2⟩, by omega⟩, hl⟩
    have e : @Eq Nat ((⟨j, m, g⟩ : Datum).nr + 1) (⟨j, m, g + 1⟩ : Datum).nr := by simp only [Datum.nr]; omega
    rw [e, jarenLater_nr _ n hg, jarenLater_nr _ n hv]
    simp only [Datum.nr]
    omega
  · have hgm : g = Kalender.maandLengte j m := Nat.le_antisymm h4 hl
    rcases Nat.lt_or_ge m 12 with hm | hm
    · have hv : (⟨j, m + 1, 1⟩ : Datum).geldig = true := by
        simp only [Datum.geldig, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨⟨⟨h0, by omega⟩, by omega⟩, by omega⟩, ?_⟩
        unfold Kalender.maandLengte
        split <;> (try split) <;> omega
      have hsom (k : Nat) : Kalender.dagenVoorMaand k (m + 1) = Kalender.dagenVoorMaand k m + Kalender.maandLengte k m := by
        have : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hs : Kalender.schrikkel k <;> simp [Kalender.dagenVoorMaand, Kalender.maandLengte, hs]
      have hle : Kalender.maandLengte (j + n) m ≤ g := by
        have : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Kalender.maandLengte] at hgm ⊢ <;> (try omega)
        have h28 := hf rfl
        cases h5 : Kalender.schrikkel j <;> cases Kalender.schrikkel (j + n) <;> simp [h5] at hgm ⊢ <;> omega
      have e : @Eq Nat ((⟨j, m, g⟩ : Datum).nr + 1) (⟨j, m + 1, 1⟩ : Datum).nr := by
        simp only [Datum.nr, hsom]; omega
      rw [e, jarenLater_nr _ n hg, jarenLater_nr _ n hv]
      have hp : 1 ≤ Kalender.maandLengte (j + n) (m + 1) := by unfold Kalender.maandLengte; split <;> (try split) <;> omega
      have hq : 1 ≤ Kalender.maandLengte (j + n) m := by unfold Kalender.maandLengte; split <;> (try split) <;> omega
      simp only [Datum.nr, hsom, Nat.min_eq_right hle, Nat.min_eq_left hp]
      omega
    · obtain rfl : m = 12 := by omega
      have hv : (⟨j + 1, 1, 1⟩ : Datum).geldig = true := by
        simp [Datum.geldig, Kalender.maandLengte]
      have e31 : g = 31 := hgm
      subst e31
      have hj := Kalender.beginJaar_succ j h0
      have hjn := Kalender.beginJaar_succ (j + n) (by omega)
      have e : (⟨j, 12, 31⟩ : Datum).nr + 1 = (⟨j + 1, 1, 1⟩ : Datum).nr := by
        simp only [Datum.nr, hj, Kalender.jaarLengte, Kalender.dagenVoorMaand]
        cases Kalender.schrikkel j <;> simp
      rw [e, jarenLater_nr _ n hg, jarenLater_nr _ n hv]
      simp only [Datum.nr, show j + 1 + n = j + n + 1 by omega, hjn, Kalender.jaarLengte, Kalender.dagenVoorMaand, Kalender.maandLengte]
      cases Kalender.schrikkel (j + n) <;> simp

/-- **Na 28 februari telt de schrikkeldag mee.** Opeisbaar op 28 februari 2023: de vijf jaar beginnen op 1 maart 2023 en 29 februari 2028 is de laatste dag. Vanuit een schrikkeljaar en naar een gewoon jaar blijft het dezelfde datum. -/
theorem termijnEinde_schrikkeldag : termijnEinde (Datum.nr ⟨2023, 2, 28⟩) 5 = Datum.nr ⟨2028, 2, 29⟩ ∧ termijnEinde (Datum.nr ⟨2024, 2, 28⟩) 5 = Datum.nr ⟨2029, 2, 28⟩ ∧
    termijnEinde (Datum.nr ⟨2024, 2, 29⟩) 5 = Datum.nr ⟨2029, 2, 28⟩ ∧ termijnEinde (Datum.nr ⟨2024, 2, 28⟩) 4 = Datum.nr ⟨2028, 2, 28⟩ ∧ termijnEinde (Datum.nr ⟨2024, 2, 29⟩) 4 = Datum.nr ⟨2028, 2, 29⟩ := by decide +kernel

/-- Een verjaringstermijn van een aantal jaren. -/
structure Verjaringstermijn where
  /-- De dag waarop het feit zich voordeed; de termijn begint de dag erna. -/
  feit : Dag
  jaren : Nat
  /-- De tekst laat de termijn beginnen met de aanvang van de dag van het feit zelf (art. 3:310b en 3:310d). -/
  dagZelfTeltMee : Bool := false
  deriving DecidableEq, Repr

/-- De laatste dag van de termijn. Telt de dag van het feit zelf mee, dan is dat een termijn vanaf de dag ervoor. -/
def Verjaringstermijn.laatsteDag (t : Verjaringstermijn) : Dag := termijnEinde (if t.dagZelfTeltMee then t.feit - 1 else t.feit) t.jaren

/-- **Telt de dag zelf mee, dan eindigt de termijn gewoonlijk een dag eerder.** Rond de schrikkeldag kan het anders zijn: vanaf 29 februari 2024 eindigen vijf jaar in beide gevallen op 28 februari 2029, en vanaf 28 februari 2023 scheelt het twee dagen. Telt 1 maart 2023 zelf mee, dan is 29 februari 2028 de laatste dag. -/
theorem Verjaringstermijn.dagZelf : let t (d : Datum) (zelf : Bool) : Dag := ({ feit := d.nr, jaren := 5, dagZelfTeltMee := zelf } : Verjaringstermijn).laatsteDag
    t ⟨2024, 6, 1⟩ false = Datum.nr ⟨2029, 6, 1⟩ ∧ t ⟨2024, 6, 1⟩ true = Datum.nr ⟨2029, 5, 31⟩ ∧ t ⟨2024, 2, 29⟩ false = Datum.nr ⟨2029, 2, 28⟩ ∧ t ⟨2024, 2, 29⟩ true = Datum.nr ⟨2029, 2, 28⟩ ∧
    t ⟨2023, 2, 28⟩ false = Datum.nr ⟨2028, 2, 29⟩ ∧ t ⟨2023, 2, 28⟩ true = Datum.nr ⟨2028, 2, 27⟩ ∧ t ⟨2023, 3, 1⟩ false = Datum.nr ⟨2028, 3, 1⟩ ∧ t ⟨2023, 3, 1⟩ true = Datum.nr ⟨2028, 2, 29⟩ := by decide +kernel

/-- Van twee termijnen telt de eerste die afloopt; `none` is een termijn die (nog) niet loopt. -/
def eerste : Option Dag → Option Dag → Option Dag
  | some a, some b => some (min a b)
  | some a, none | none, some a => some a
  | none, none => none

/-- De eerste termijn die afloopt, van een korte (die pas loopt bij bekendheid) en een lange. -/
def eersteTermijn (kort lang : Option Verjaringstermijn) : Option Dag := eerste (kort.map (·.laatsteDag)) (lang.map (·.laatsteDag))

/-- De verjaring treedt niet in voordat `ondergrens` voorbij is (art. 3:310b lid 2 en 3:323 lid 3); `none`: er is geen ondergrens. -/
def nietVoor (ondergrens : Option Dag) (einde : Dag) : Dag := ondergrens.elim einde (max einde)

/-! ## Termijnen per vordering (art. 3:306–3:315) -/

/-- Waarom een verdragsstaat 75 jaar heeft (art. 3:310c lid 2): van wie de openbare collectie is. -/
@[artikel "3:310c" 2]
inductive Collectiehouder where
  | verdragsstaat
  | lokaleOfRegionaleOverheid
  /-- Een instelling. `openbaarVolgensWet`: de wet van de verdragsstaat merkt haar als openbaar aan. `eigendomVanOverheid` en `groteMateGefinancierd`: door die staat of een lokale of regionale overheid daarvan. -/
  | instelling (opGrondgebied openbaarVolgensWet eigendomVanOverheid groteMateGefinancierd : Bool)
  | ander
  deriving DecidableEq, Repr

/-- Art. 3:310c lid 2, tweede zin: is de collectie van deze houder een openbare collectie? -/
@[artikel "3:310c" 2]
def Collectiehouder.openbaar : Collectiehouder → Bool
  | .verdragsstaat | .lokaleOfRegionaleOverheid => true
  | .instelling opGrondgebied openbaarVolgensWet eigendom gefinancierd => opGrondgebied && openbaarVolgensWet && (eigendom || gefinancierd)
  | .ander => false

/-- Art. 3:310c lid 2, eerste zin: in welke inventaris de zaak staat. -/
@[artikel "3:310c" 2]
inductive Inventarisvermelding where
  | geen
  /-- De inventaris van een museum, een archief of de vaste collectie van een bibliotheek. -/
  | museumArchiefOfBibliotheek (houder : Collectiehouder)
  /-- De inventaris van een kerkelijke instelling. -/
  | kerkelijkeInstelling
  deriving DecidableEq, Repr

/-- Art. 3:310c lid 2: geldt de termijn van 75 jaar? Leeskeuze: "of van de inventaris van een kerkelijke instelling" staat naast "deel uitmaken van openbare collecties", dus kerkelijk bezit hoeft geen openbare collectie te zijn. Andere lezing: ook dan. -/
@[artikel "3:310c" 2]
def Inventarisvermelding.vijfenzeventigJaar : Inventarisvermelding → Bool
  | .geen => false
  | .museumArchiefOfBibliotheek h => h.openbaar
  | .kerkelijkeInstelling => true

/-- De rechtsvorderingen waarvoor titel 11 een termijn geeft, met de dagen die daarvoor tellen. `bekend`, als de constructor niets anders zegt: de dag waarop de eiser alles wist wat het artikel noemt; `none` zolang hij dat niet weet. -/
@[artikel "3:306", artikel "3:307" 1, artikel "3:307" 2, artikel "3:308", artikel "3:309", artikel "3:310" 1, artikel "3:310" 2, artikel "3:310" 5, artikel "3:310a" 1, artikel "3:310b" 1, artikel "3:310b" 2, artikel "3:310c" 1, artikel "3:310d",
  artikel "3:311" 1, artikel "3:311" 2, artikel "3:313", artikel "3:314" 1, artikel "3:314" 2, artikel "3:315"]
inductive Vordering where
  /-- Art. 3:306 met 3:313 en 3:314 lid 1: geen eigen termijn. `vanaf`: de dag waarop nakoming of opheffing kon worden gevorderd. -/
  | algemeen (vanaf : Dag)
  /-- Art. 3:307 lid 1: een geven of doen uit overeenkomst. -/
  | nakomingOvereenkomst (opeisbaar : Dag)
  /-- Art. 3:307 lid 2: nakoming na onbepaalde tijd, zoals een lening zonder einddatum. `opgeeistTegen`: de dag waartegen is opgeëist; `vroegstMogelijk`: de dag waartegen dat op zijn vroegst kon. -/
  | naOnbepaaldeTijd (opgeeistTegen : Option Dag) (vroegstMogelijk : Dag)
  /-- Art. 3:308: rente, huur, pacht, dividend en wat verder per jaar of korter wordt betaald. -/
  | periodiek (opeisbaar : Dag)
  /-- Art. 3:309. -/
  | onverschuldigdeBetaling (bekend : Option Dag) (ontstaan : Dag)
  /-- Art. 3:310 lid 1: schadevergoeding. `bekend`: met de schade en de aansprakelijke persoon; `gebeurtenis`: waardoor de schade is veroorzaakt. -/
  | schade (bekend : Option Dag) (gebeurtenis : Dag)
  /-- Art. 3:310 lid 1: een bedongen boete. `bekend`: met de opeisbaarheid en de aansprakelijke persoon; `opeisbaar`: de dag waarop de boete opeisbaar werd, niet die van de overtreding. -/
  | bedongenBoete (bekend : Option Dag) (opeisbaar : Dag)
  /-- Art. 3:310 lid 2 en 3: verontreiniging, een gevaarlijke stof (art. 6:175) of bodembeweging (art. 6:177). `gebeurtenis`: bij een voortdurend feit de dag waarop het ophield, bij een reeks het laatste feit. -/
  | milieuschade (bekend : Option Dag) (gebeurtenis : Dag)
  /-- Art. 3:310 lid 5: letsel of overlijden. `meerderjarigOp`: bij een benadeelde die minderjarig was toen hij het wist. -/
  | letselschade (bekend : Option Dag) (meerderjarigOp : Option Dag)
  /-- Art. 3:310a: een EER-staat eist een cultuurgoed op. `bekend`: de dag waarop de plaats en de bezitter of houder bij de centrale autoriteit van die staat bekend werden; wat een andere dienst weet, telt niet. `beschermdeCollectie`: lid 2, een openbare collectie in de zin van de richtlijn, of kerkelijke goederen waar die onder speciale nationale bescherming staan. -/
  | cultuurgoedEER (bekend : Option Dag) (buitenGebracht : Dag) (beschermdeCollectie : Bool)
  /-- Art. 3:310b: de eigenaar eist een cultuurgoed op dat hij kwijtraakte terwijl de Erfgoedwet het beschermde; `opeisingCultuurgoed` toetst dat. `anderBezitter`: de dag waarop een niet-rechthebbende bezitter werd. `vorderingStaatTot`: lid 2, de laatste dag van de vordering tot teruggave die de Staat in een andere EER-staat kan instellen; `none` als hij die niet heeft. -/
  | cultuurgoedErfgoedwet (bekend : Option Dag) (anderBezitter : Dag) (vorderingStaatTot : Option Dag := none)
  /-- Art. 3:310c: teruggave op grond van art. 6.7 Erfgoedwet (het Unesco-verdrag van 1970). `vermelding`: voor lid 2. -/
  | cultuurgoedVerdrag (bekend : Option Dag) (buitenGebracht : Dag) (vermelding : Inventarisvermelding)
  /-- Art. 3:310d. -/
  | bedrijfsgeheim (bekend : Option Dag) (inbreukBegonnen : Dag)
  /-- Art. 3:311 lid 1: ontbinding wegens een tekortkoming, of herstel daarvan. -/
  | ontbindingOfHerstel (bekend : Option Dag) (tekortkoming : Dag)
  /-- Art. 3:311 lid 2: ongedaanmaking na ontbinding (art. 6:271). -/
  | ongedaanmaking (ontbonden : Dag)
  /-- Art. 3:314 lid 2 met 3:306: beëindiging van het bezit van een niet-rechthebbende. `toestandVanaf`: de dag waarop opheffing kon worden gevorderd van de toestand die dat bezit voortzet; `none` als er zo'n toestand niet was. -/
  | beeindigingBezit (niethebbendeBezitter : Dag) (toestandVanaf : Option Dag := none)
  /-- Art. 3:315 met 3:306: opeising van een nalatenschap. -/
  | nalatenschap (overlijden : Dag)
  deriving DecidableEq, Repr

/-- De korte termijn van een vordering, die meestal pas bij bekendheid begint. -/
@[artikel "3:307" 1, artikel "3:307" 2, artikel "3:308", artikel "3:309", artikel "3:310" 1, artikel "3:310" 5, artikel "3:310a" 1, artikel "3:310b" 1, artikel "3:310c" 1, artikel "3:310d", artikel "3:311" 1, artikel "3:311" 2]
def Vordering.korteTermijn : Vordering → Option Verjaringstermijn
  | .algemeen _ | .beeindigingBezit .. | .nalatenschap _ => none
  | .nakomingOvereenkomst d | .periodiek d | .ongedaanmaking d => some { feit := d, jaren := 5 }
  | .naOnbepaaldeTijd d _ | .onverschuldigdeBetaling d _ | .schade d _ | .bedongenBoete d _ | .milieuschade d _ | .cultuurgoedVerdrag d _ _ | .bedrijfsgeheim d _ | .ontbindingOfHerstel d _ => d.map ({ feit := ·, jaren := 5 })
  | .letselschade d m => d.map fun d => { feit := m.elim d (max d), jaren := 5 }
  | .cultuurgoedEER d _ _ => d.map ({ feit := ·, jaren := 3 })
  | .cultuurgoedErfgoedwet d .. => d.map ({ feit := ·, jaren := 5, dagZelfTeltMee := true })

/-- De lange termijn ("in ieder geval"), die niet op bekendheid wacht. Art. 3:307 lid 1, 3:308 en 3:311 lid 2 hebben er geen nodig; letselschade heeft er bewust geen. Leeskeuze bij art. 3:314 lid 2: van het begin van het bezit en de voorafgaande toestand telt de eerste dag, want anders had het tweede beginpunt geen zin. -/
@[artikel "3:306", artikel "3:307" 2, artikel "3:309", artikel "3:310" 1, artikel "3:310" 2, artikel "3:310" 3, artikel "3:310a" 1, artikel "3:310a" 2, artikel "3:310b" 1, artikel "3:310c" 1, artikel "3:310c" 2, artikel "3:310d",
  artikel "3:311" 1, artikel "3:313", artikel "3:314" 1, artikel "3:314" 2, artikel "3:315"]
def Vordering.langeTermijn : Vordering → Option Verjaringstermijn
  | .algemeen d | .nalatenschap d | .naOnbepaaldeTijd _ d | .onverschuldigdeBetaling _ d | .schade _ d | .bedongenBoete _ d | .ontbindingOfHerstel _ d => some { feit := d, jaren := 20 }
  | .beeindigingBezit d toestand => some { feit := toestand.elim d (min d), jaren := 20 }
  | .milieuschade _ d => some { feit := d, jaren := 30 }
  | .cultuurgoedEER _ d beschermd => some { feit := d, jaren := if beschermd then 75 else 30 }
  | .cultuurgoedVerdrag _ d vermelding => some { feit := d, jaren := if vermelding.vijfenzeventigJaar then 75 else 30 }
  | .cultuurgoedErfgoedwet _ d _ => some { feit := d, jaren := 30, dagZelfTeltMee := true }
  | .bedrijfsgeheim _ d => some { feit := d, jaren := 20, dagZelfTeltMee := true }
  | .nakomingOvereenkomst _ | .periodiek _ | .ongedaanmaking _ | .letselschade _ _ => none

/-- Art. 3:310b lid 2: de verjaring treedt niet in voordat de vordering van de Staat is verjaard. -/
@[artikel "3:310b" 2]
def Vordering.ondergrens : Vordering → Option Dag
  | .cultuurgoedErfgoedwet _ _ vorderingStaatTot => vorderingStaatTot
  | _ => none

/-- De laatste dag waarop de vordering zonder stuiting of verlenging nog niet is verjaard; `none`: er loopt (nog) geen termijn. -/
@[artikel "3:306", artikel "3:307" 1, artikel "3:308", artikel "3:309", artikel "3:310" 1, artikel "3:310b" 2]
def Vordering.laatsteDag (v : Vordering) : Option Dag := (eersteTermijn v.korteTermijn v.langeTermijn).map (nietVoor v.ondergrens)

/-- Het aantal jaren dat voor een nieuwe termijn na stuiting telt (art. 3:319 lid 2). Leeskeuze: bij een korte en een lange termijn is de korte "de oorspronkelijke"; door het maximum van vijf jaar maakt dat alleen bij art. 3:310a uit. -/
def Vordering.duur : Vordering → Nat
  | .cultuurgoedEER .. => 3
  | .algemeen _ | .beeindigingBezit .. | .nalatenschap _ => 20
  | _ => 5

/-- `Vordering.duur` is de duur van de korte termijn, en zonder korte termijn die van de lange. -/
theorem Vordering.duur_klopt (v : Vordering) (t : Verjaringstermijn) (h : v.korteTermijn = some t ∨ (∃ d, v = .algemeen d ∨ v = .nalatenschap d ∨ ∃ s, v = .beeindigingBezit d s) ∧ v.langeTermijn = some t) : v.duur = t.jaren := by
  rcases h with h | ⟨⟨d, rfl | rfl | ⟨s, rfl⟩⟩, h⟩
  · cases v <;> simp only [korteTermijn, Option.map_eq_some_iff, Option.some.injEq, reduceCtorEq] at h <;> first | (obtain ⟨_, _, rfl⟩ := h; rfl) | (subst h; rfl)
  all_goals (simp only [langeTermijn, Option.some.injEq] at h; subst h; rfl)

/-- **Hoe lang wie heeft.** Alles begon op 1 maart 2000. Eerst wie een jaar later alles wist, dan wie nooit iets hoorde, dan wie het pas in 2018 hoorde: dan is de lange termijn eerder om. -/
theorem Vordering.termijnen : let d (j : Nat) : Dag := Datum.nr ⟨j, 3, 1⟩; let b := d 2000; let w := some (d 2001); let laat := some (d 2018)
    ((Vordering.algemeen b).laatsteDag = some (d 2020) ∧ (Vordering.nalatenschap b).laatsteDag = some (d 2020) ∧ (Vordering.nakomingOvereenkomst b).laatsteDag = some (d 2005) ∧ (Vordering.periodiek b).laatsteDag = some (d 2005) ∧ (Vordering.ongedaanmaking b).laatsteDag = some (d 2005)) ∧
    (∀ v ∈ [Vordering.naOnbepaaldeTijd, .onverschuldigdeBetaling, .schade, .bedongenBoete, .ontbindingOfHerstel], (v w b).laatsteDag = some (d 2006) ∧ (v none b).laatsteDag = some (d 2020) ∧ (v laat b).laatsteDag = some (d 2020)) ∧
    ((Vordering.milieuschade w b).laatsteDag = some (d 2006) ∧ (Vordering.milieuschade none b).laatsteDag = some (d 2030) ∧ (Vordering.letselschade laat none).laatsteDag = some (d 2023)) ∧
    ((Vordering.cultuurgoedEER w b false).laatsteDag = some (d 2004) ∧ (Vordering.cultuurgoedEER none b false).laatsteDag = some (d 2030) ∧ (Vordering.cultuurgoedEER none b true).laatsteDag = some (d 2075)) ∧
    ((Vordering.cultuurgoedErfgoedwet w b).laatsteDag = some (d 2006 - 1) ∧ (Vordering.cultuurgoedErfgoedwet none b).laatsteDag = some (d 2030 - 1)) ∧
    ((Vordering.cultuurgoedVerdrag w b .geen).laatsteDag = some (d 2006) ∧ (Vordering.cultuurgoedVerdrag none b .geen).laatsteDag = some (d 2030) ∧ (Vordering.cultuurgoedVerdrag none b .kerkelijkeInstelling).laatsteDag = some (d 2075)) ∧
    ((Vordering.bedrijfsgeheim w b).laatsteDag = some (d 2006) ∧ (Vordering.bedrijfsgeheim none b).laatsteDag = some (d 2020 - 1)) := by decide +kernel

/-- **Wie niet weet wie hem schade deed, verliest zijn vordering toch na twintig jaar; bij letsel nooit.** -/
theorem art3_310_onbekend (d : Dag) (m : Option Dag) : (Vordering.schade none d).laatsteDag = some (termijnEinde d 20) ∧ (Vordering.letselschade none m).laatsteDag = none := ⟨rfl, rfl⟩

/-- **Bij een boete telt niet de overtreding maar de opeisbaarheid.** Overtreden in 2020 en opeisbaar op 1 maart 2022: wie er niet van weet, heeft tot en met 1 maart 2042. -/
theorem art3_310_lid1_boete : (Vordering.bedongenBoete none (Datum.nr ⟨2022, 3, 1⟩)).laatsteDag = some (Datum.nr ⟨2042, 3, 1⟩) := by decide +kernel

/-- **Wie een onrechtmatige toestand tot bezit laat uitgroeien, begint niet opnieuw** (art. 3:314 lid 2). Opheffing kon vanaf 1 maart 2000 worden gevorderd, het bezit begon op 1 maart 2005: verjaard na 1 maart 2020 en niet pas na 2025. Een toestand van later verandert niets. -/
theorem art3_314_lid2_voortzetting : let bezit := Datum.nr ⟨2005, 3, 1⟩
    (Vordering.beeindigingBezit bezit (some (Datum.nr ⟨2000, 3, 1⟩))).laatsteDag = some (Datum.nr ⟨2020, 3, 1⟩) ∧ (Vordering.beeindigingBezit bezit).laatsteDag = some (Datum.nr ⟨2025, 3, 1⟩) ∧
    (Vordering.beeindigingBezit bezit (some (Datum.nr ⟨2007, 3, 1⟩))).laatsteDag = some (Datum.nr ⟨2025, 3, 1⟩) := by decide +kernel

/-- **Een particulier museum zonder overheidsgeld krijgt geen 75 jaar, ook niet met een keurige inventaris** (art. 3:310c lid 2). Het hangt af van de wet van de verdragsstaat, de plaats, en van eigendom of geld van de overheid. Een zaak die in geen inventaris staat, heeft altijd de gewone 30 jaar. -/
theorem art3_310c_lid2_openbaar (g o e f : Bool) : let v (h : Collectiehouder) := Inventarisvermelding.vijfenzeventigJaar (.museumArchiefOfBibliotheek h)
    v (.instelling true true false false) = false ∧ v (.instelling true true true false) = true ∧ v (.instelling true true false true) = true ∧ v (.instelling false o e f) = false ∧ v (.instelling g false e f) = false ∧
    v .verdragsstaat = true ∧ v .lokaleOfRegionaleOverheid = true ∧ v .ander = false ∧ Inventarisvermelding.geen.vijfenzeventigJaar = false := by
  cases g <;> cases o <;> cases e <;> cases f <;> decide

/-- **Een kind dat letsel opliep, houdt tijd tot vijf jaar na zijn meerderjarigheid; bij gewone schade loopt de termijn door.** Bekend op 1 juni 2010, meerderjarig op 1 maart 2022. Hoort hij het pas na zijn meerderjarigheid, dan telt die latere dag. -/
theorem art3_310_lid5_kind :
    ((Vordering.letselschade (some (Datum.nr ⟨2010, 6, 1⟩)) (some (Datum.nr ⟨2022, 3, 1⟩))).laatsteDag.map Kalender.datumVan) = some ⟨2027, 3, 1⟩ ∧
      (Vordering.letselschade (some (Datum.nr ⟨2023, 6, 1⟩)) (some (Datum.nr ⟨2022, 3, 1⟩))).laatsteDag = some (Datum.nr ⟨2028, 6, 1⟩) ∧
      ((Vordering.schade (some (Datum.nr ⟨2010, 6, 1⟩)) (Datum.nr ⟨2010, 6, 1⟩)).laatsteDag.map Kalender.datumVan) = some ⟨2015, 6, 1⟩ := by decide +kernel

/-- **Een lening zonder einddatum verjaart twintig jaar na de eerst mogelijke opeising, ook als nooit is opgeëist.** Laat opeisen verlengt dat niet: wie opeist tegen 31 december 2023, een dag voor het einde van de twintig jaar, krijgt geen vijf jaar extra. -/
theorem art3_307_lid2_lening (d : Dag) : (Vordering.naOnbepaaldeTijd none d).laatsteDag = some (termijnEinde d 20) ∧
    (Vordering.naOnbepaaldeTijd (some (Datum.nr ⟨2023, 12, 31⟩)) (Datum.nr ⟨2004, 1, 1⟩)).laatsteDag = some (Datum.nr ⟨2024, 1, 1⟩) := ⟨rfl, by decide +kernel⟩

/-- **Bij twee bijna gelijke artikelen over cultuurgoederen scheelt één dag.** Art. 3:310c begint op "de dag volgende op die waarop", art. 3:310b op "de dag waarop". -/
theorem art3_310b_eenDag : (Vordering.cultuurgoedErfgoedwet (some (Datum.nr ⟨2024, 2, 9⟩)) (Datum.nr ⟨2024, 1, 1⟩)).laatsteDag = some (Datum.nr ⟨2029, 2, 8⟩) ∧
    (Vordering.cultuurgoedVerdrag (some (Datum.nr ⟨2024, 2, 9⟩)) (Datum.nr ⟨2024, 1, 1⟩) .geen).laatsteDag = some (Datum.nr ⟨2029, 2, 9⟩) := by decide +kernel

/-- Art. 3:310b lid 1: hoe de Erfgoedwet de zaak beschermt, en wanneer. -/
@[artikel "3:310b" 1]
inductive Erfgoedbescherming where
  /-- Aangewezen als beschermd cultuurgoed. -/
  | aanwijzing (op : Dag)
  /-- Deel van een openbare collectie of een inventarislijst (art. 4.22 lid 2 Erfgoedwet); `tot`: de laatste dag daarvan, `none` als het nog zo is. -/
  | collectieOfInventarislijst (van : Dag) (tot : Option Dag)
  deriving DecidableEq, Repr

/-- Art. 3:310b lid 1: raakte de eigenaar het bezit kwijt "na die aanwijzing of gedurende dit deel uitmaken"? Leeskeuze: verlies op de dag van de aanwijzing telt als erna. -/
@[artikel "3:310b" 1]
def Erfgoedbescherming.goldBijVerlies (verloren : Dag) : Erfgoedbescherming → Bool
  | .aanwijzing op => decide (op ≤ verloren)
  | .collectieOfInventarislijst van tot => decide (van ≤ verloren) && tot.all (verloren ≤ ·)

/-- Art. 3:310b lid 1: de vordering waarmee een eigenaar een roerende zaak opeist. Was zij bij het verlies niet beschermd, dan gelden art. 3:306 en 3:314 lid 2. -/
@[artikel "3:310b" 1, artikel "3:314" 2]
def opeisingCultuurgoed (bescherming : Option Erfgoedbescherming) (verloren : Dag) (bekend : Option Dag) (anderBezitter : Dag) (vorderingStaatTot : Option Dag := none) : Vordering :=
  if bescherming.any (·.goldBijVerlies verloren) then .cultuurgoedErfgoedwet bekend anderBezitter vorderingStaatTot else .beeindigingBezit anderBezitter

/-- **Een schilderij dat pas na de diefstal wordt aangewezen, heeft de gewone twintig jaar.** Gestolen op 1 maart 2000: aangewezen in 2010 geeft tot en met 1 maart 2020, op tijd aangewezen tot en met 28 februari 2030. Een stuk dat de openbare collectie voor de diefstal had verlaten, valt er ook buiten. -/
theorem art3_310b_lid1_naAanwijzing : let weg := Datum.nr ⟨2000, 3, 1⟩; let tot (b : Option Erfgoedbescherming) : Option Dag := (opeisingCultuurgoed b weg none weg).laatsteDag
    let gewoon := some (Datum.nr ⟨2020, 3, 1⟩); let lang := some (Datum.nr ⟨2030, 2, 28⟩)
    tot (some (.aanwijzing (Datum.nr ⟨2010, 1, 1⟩))) = gewoon ∧ tot (some (.aanwijzing (weg + 1))) = gewoon ∧ tot (some (.aanwijzing weg)) = lang ∧ tot none = gewoon ∧
    tot (some (.collectieOfInventarislijst weg none)) = lang ∧ tot (some (.collectieOfInventarislijst (weg + 1) none)) = gewoon ∧
    tot (some (.collectieOfInventarislijst (weg - 9) (some weg))) = lang ∧ tot (some (.collectieOfInventarislijst (weg - 9) (some (weg - 1)))) = gewoon := by decide +kernel

/-- **Zolang de Staat het stuk in het buitenland nog kan terugvragen, kan de eigenaar het ook** (art. 3:310b lid 2). Een vordering van de Staat die eerder verjaart, kort niets in. -/
theorem art3_310b_lid2_staat (bekend staat : Dag) (bezitter : Dag) : ∃ e, (Vordering.cultuurgoedErfgoedwet (some bekend) bezitter (some staat)).laatsteDag = some e ∧ staat ≤ e ∧
    (Vordering.cultuurgoedErfgoedwet (some bekend) bezitter).laatsteDag = some (min (termijnEinde (bekend - 1) 5) (termijnEinde (bezitter - 1) 30)) ∧ e = max (min (termijnEinde (bekend - 1) 5) (termijnEinde (bezitter - 1) 30)) staat :=
  ⟨_, rfl, Nat.le_max_right _ _, rfl, rfl⟩

/-- Art. 3:310 lid 3: wanneer de gebeurtenis van lid 2 telt. -/
@[artikel "3:310" 3]
inductive Schadegebeurtenis where
  | plotseling (dag : Dag)
  /-- `opgehouden`: `none` zolang het feit duurt. -/
  | voortdurend (opgehouden : Option Dag)
  /-- Opeenvolgende feiten met dezelfde oorzaak. `laatste`: `none` zolang er nog feiten volgen. -/
  | reeks (laatste : Option Dag)
  /-- Lid 2, slot (sinds 1 mei 2024): bodembeweging door de gaswinning uit het Groningenveld; `laatste`: de laatste beweging die de winning veroorzaakte, `none` zolang er nog bewegingen komen. Leeskeuze: ook als juist die beweging dit huis niet raakte. -/
  | groningenveld (laatste : Option Dag)
  deriving DecidableEq, Repr

@[artikel "3:310" 3]
def Schadegebeurtenis.vanaf : Schadegebeurtenis → Option Dag
  | .plotseling d => some d
  | .voortdurend d | .reeks d | .groningenveld d => d

/-- Art. 3:310 lid 1–3: de laatste dag van de vordering wegens milieuschade. De vijf jaar lopen vanaf bekendheid, ook als het feit nog voortduurt; de dertig jaar vanaf de gebeurtenis van lid 3. -/
@[artikel "3:310" 2, artikel "3:310" 3]
def Schadegebeurtenis.laatsteDag (g : Schadegebeurtenis) (bekend : Option Dag) : Option Dag :=
  eersteTermijn (bekend.map ({ feit := ·, jaren := 5 })) (g.vanaf.map ({ feit := ·, jaren := 30 }))

/-- Zodra de gebeurtenis voorbij is, is dit de termijn van `Vordering.milieuschade`. -/
theorem Schadegebeurtenis.laatsteDag_milieuschade (g : Schadegebeurtenis) (b : Option Dag) (d : Dag) (h : g.vanaf = some d) : g.laatsteDag b = (Vordering.milieuschade b d).laatsteDag := by
  cases b <;> simp [Schadegebeurtenis.laatsteDag, h, Vordering.laatsteDag, Vordering.korteTermijn, Vordering.langeTermijn, Vordering.ondergrens, nietVoor, eersteTermijn, eerste]

/-- **Zolang de vervuiling, de reeks of de bevingen doorgaan, lopen de dertig jaar niet.** Wie zijn schade niet kent, verliest dan niets. Een plotseling feit wacht niet. -/
theorem art3_310_lid3_nogBezig (d : Dag) : (Schadegebeurtenis.voortdurend none).laatsteDag none = none ∧ (Schadegebeurtenis.reeks none).laatsteDag none = none ∧ (Schadegebeurtenis.groningenveld none).laatsteDag none = none ∧
    (Schadegebeurtenis.plotseling d).laatsteDag none = some (termijnEinde d 30) ∧ (Schadegebeurtenis.reeks (some d)).laatsteDag none = some (termijnEinde d 30) ∧ (Schadegebeurtenis.voortdurend (some d)).laatsteDag none = some (termijnEinde d 30) := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Schade door een beving in Groningen verjaart dertig jaar na de laatste beving, niet na de beving die haar veroorzaakte.** Een beving van 16 augustus 2012, en als voorbeeld een laatste op 1 juni 2030: tot en met 2060 in plaats van 2042. -/
theorem art3_310_lid2_groningen :
    (Schadegebeurtenis.plotseling (Datum.nr ⟨2012, 8, 16⟩)).laatsteDag none = some (Datum.nr ⟨2042, 8, 16⟩) ∧
      (Schadegebeurtenis.groningenveld (some (Datum.nr ⟨2030, 6, 1⟩))).laatsteDag none = some (Datum.nr ⟨2060, 6, 1⟩) := by decide +kernel

/-- **Voor wie zijn schade en de veroorzaker kent, helpt dat niet**: na hoogstens vijf jaar is hij te laat, ook in Groningen en ook als de bodem nog beweegt. -/
theorem art3_310_lid2_bekend (g : Schadegebeurtenis) (b : Dag) : ∃ e, g.laatsteDag (some b) = some e ∧ e ≤ termijnEinde b 5 := by
  unfold Schadegebeurtenis.laatsteDag eersteTermijn
  cases g.vanaf with
  | none => exact ⟨_, rfl, by simp [Verjaringstermijn.laatsteDag]⟩
  | some d => exact ⟨_, rfl, by simp only [Verjaringstermijn.laatsteDag]; exact Nat.min_le_left _ _⟩

/-- Strekt deze vordering tot vergoeding van schade? Een bedongen boete niet, al staat zij in hetzelfde lid. -/
@[artikel "3:310" 4]
def Vordering.vergoedtSchade : Vordering → Bool
  | .schade .. | .milieuschade .. | .letselschade .. => true
  | _ => false

/-- Art. 3:310 lid 4: is de schade veroorzaakt door een strafbaar feit, dan verjaart de vordering tegen de dader niet zolang het recht tot strafvordering niet is vervallen. `strafTot`: de laatste dag van dat recht volgens de strafrechtelijke
verjaring, `none` als het feit niet verjaart. `overledenOp`: door de dood van de dader vervalt het recht ook. Wat het eerst komt, telt; de dag van overlijden zelf hoort er nog bij. `VerjaringStrafbaarFeit.lean` haalt `strafTot` uit het Wetboek van Strafrecht. -/
@[artikel "3:310" 4]
def art3_310_lid4_laatsteDag (gewoon strafTot overledenOp : Option Dag) : Option Dag := match gewoon, eerste strafTot overledenOp with
  | some g, some s => some (max g s)
  | _, _ => none

/-- **De dood van de dader werkt niet terug.** De gewone termijn liep tot dag 5. Tot het overlijden op dag 20 was de vordering niet verjaard, ook niet bij een feit dat nooit verjaart; daarna wel. Was de strafvordering al op dag 10 verjaard, dan verandert het overlijden niets, en een nog lopende gewone termijn blijft. -/
theorem art3_310_lid4_doodWerktNietTerug : art3_310_lid4_laatsteDag (some 5) none (some 20) = some 20 ∧ art3_310_lid4_laatsteDag (some 5) (some 10) (some 20) = some 10 ∧ art3_310_lid4_laatsteDag (some 5) (some 30) (some 20) = some 20 ∧
    art3_310_lid4_laatsteDag (some 25) (some 30) (some 20) = some 25 ∧ art3_310_lid4_laatsteDag (some 5) (some 10) none = some 10 ∧ art3_310_lid4_laatsteDag (some 5) none none = none ∧ art3_310_lid4_laatsteDag none (some 10) none = none := by decide

vereist RichtlijnCultuurgoederen art "2" voor Vordering.cultuurgoedEER omdat "art. 3:310a: cultuurgoed en openbare collectie"
vereist Erfgoedwet art "4.22" lid 2 voor Erfgoedbescherming omdat "art. 3:310b: de inventarislijst"
vereist Erfgoedwet art "6.7" voor Vordering.cultuurgoedVerdrag omdat "art. 3:310c: de vordering tot teruggave"
vereist WetBeschermingBedrijfsgeheimen art "5" voor Vordering.bedrijfsgeheim omdat "art. 3:310d: de vorderingen van de houder"
vereist WetBeschermingBedrijfsgeheimen art "6" voor Vordering.bedrijfsgeheim omdat "art. 3:310d: de vorderingen van de houder"
vereist WetBeschermingBedrijfsgeheimen art "9" voor Vordering.bedrijfsgeheim omdat "art. 3:310d: de vorderingen van de houder"

/-! ## Stuiten (art. 3:316–3:319) -/

/-- De uitkomst van een stuitingspoging. -/
inductive Stuitingsgevolg where
  /-- Geen stuiting. -/
  | geen
  /-- Een nieuwe termijn, die begint op de dag na deze (art. 3:319). -/
  | nieuweTermijn (vanaf : Dag)
  /-- Er loopt geen termijn: de eis loopt nog of is toegewezen. Daarna geldt art. 3:324. -/
  | geenTermijn
  deriving DecidableEq, Repr

/-- Waarom de arbiter of rechter zich onbevoegd verklaarde (art. 3:316 lid 4, met het Wetboek van Burgerlijke Rechtsvordering). -/
@[artikel "3:316" 4]
inductive Onbevoegdheidsgrond where
  /-- a: het scheidsgerecht, op grond van art. 1052 lid 5 Rv. -/
  | scheidsgerecht1052lid5
  /-- b: de rechter, op grond van art. 1022 lid 1 Rv: er is arbitrage overeengekomen. -/
  | rechter1022lid1
  /-- b: de rechter, op grond van art. 1067 Rv: na vernietiging van het arbitrale vonnis bleef de arbitrageovereenkomst in stand. -/
  | rechter1067
  /-- b: de rechter, op grond van art. 1074d Rv: een voorlopige maatregel terwijl arbitrage buiten Nederland is overeengekomen. -/
  | rechter1074d
  /-- Elke andere reden, zoals de verkeerde rechtbank. -/
  | andere
  deriving DecidableEq, Repr

@[artikel "3:316" 4]
def Onbevoegdheidsgrond.genoemd : Onbevoegdheidsgrond → Bool
  | .scheidsgerecht1052lid5 | .rechter1022lid1 | .rechter1067 | .rechter1074d => true
  | .andere => false

/-- Hoe het met de nieuwe eis van art. 3:316 lid 2 gaat. -/
@[artikel "3:316" 2]
inductive NieuweEisafloop where
  | looptNog
  | toegewezen
  | mislukt
  deriving DecidableEq, Repr

/-- Hoe een ingestelde eis is afgelopen (art. 3:316 lid 2 en 4). -/
@[artikel "3:316" 2, artikel "3:316" 4]
inductive Eisafloop where
  | looptNog
  | toegewezen
  /-- Lid 2: niet toegewezen, maar er is een nieuwe eis ingesteld. `gedingGeeindigd`: de dag waarop het eerste geding eindigde, door een uitspraak die in kracht van gewijsde ging of op andere wijze. -/
  | nieuweEis (gedingGeeindigd ingesteld : Dag) (afloop : NieuweEisafloop)
  /-- Lid 4: het scheidsgerecht of de rechter verklaarde zich onbevoegd; de dag van de uitspraak die in kracht van gewijsde is gegaan. -/
  | onbevoegd (uitspraak : Dag) (grond : Onbevoegdheidsgrond)
  /-- Afgewezen, niet-ontvankelijk of ingetrokken, zonder nieuwe eis. -/
  | mislukt
  deriving DecidableEq, Repr

/-- Art. 3:316 lid 2: is de tweede poging "binnen zes maanden, nadat het geding ... is geëindigd" gedaan? Leeskeuze: een poging van voor dat einde telt niet, want de tekst rekent vanaf het einde. Andere lezing: wie eerder is, is ook op tijd. Tweede leeskeuze: "binnen zes maanden, nadat" noemt geen aanvang van de volgende dag, dus de laatste dag heeft dezelfde datum zes maanden later (na 28 februari: 28 augustus). Bij "drie jaren nadat" (art. 3:52) en "een jaar nadat" (art. 4:54) rekent Lean wel vanaf de volgende dag, met `termijnEinde`. Andere lezing: `termijnEindeMaanden`, dan is het 31 augustus. -/
@[artikel "3:316" 2]
def art3_316_lid2_opTijd (geeindigd ingesteld : Dag) : Bool := decide (geeindigd ≤ ingesteld) && decide (ingesteld ≤ maandenLater geeindigd 6)

/-- Art. 3:316 lid 2 en 4 en 3:319 lid 3: het gevolg van een eis naar zijn afloop. -/
@[artikel "3:316" 1, artikel "3:316" 2, artikel "3:316" 4, artikel "3:319" 1, artikel "3:319" 3]
def Eisafloop.gevolg : Eisafloop → Stuitingsgevolg
  | .looptNog | .toegewezen => .geenTermijn
  | .nieuweEis geeindigd ingesteld afloop => if afloop != .mislukt && art3_316_lid2_opTijd geeindigd ingesteld then .geenTermijn else .geen
  | .onbevoegd d grond => if grond.genoemd then .nieuweTermijn d else .geen
  | .mislukt => .geen

/-- Hoe een verzoek om bindend advies is afgelopen (art. 3:316 lid 3). -/
@[artikel "3:316" 3]
inductive Adviesafloop where
  | looptNog
  /-- Het advies is op deze dag uitgebracht. -/
  | uitgebracht (op : Dag)
  /-- Lid 3, tweede zin, met lid 2: het eerste verzoek leidde niet tot advies en er kwam een nieuw verzoek. `uitgebracht`: de dag van het advies daarop, `none` zolang dat verzoek loopt. -/
  | nieuwVerzoek (geeindigd gedaan : Dag) (uitgebracht : Option Dag)
  /-- Geen advies en geen nieuw verzoek dat daartoe leidde. -/
  | mislukt
  deriving DecidableEq, Repr

/-- Art. 3:316 lid 3 en 3:319 lid 1, tweede zin: de nieuwe termijn loopt vanaf de dag na het advies. -/
@[artikel "3:316" 3, artikel "3:319" 1]
def Adviesafloop.gevolg : Adviesafloop → Stuitingsgevolg
  | .looptNog => .geenTermijn
  | .uitgebracht d => .nieuweTermijn d
  | .nieuwVerzoek geeindigd gedaan advies => if art3_316_lid2_opTijd geeindigd gedaan then advies.elim .geenTermijn .nieuweTermijn else .geen
  | .mislukt => .geen

/-- De stuitingshandelingen van art. 3:316. Zij gaan uit van de gerechtigde. -/
@[artikel "3:316" 1, artikel "3:316" 3]
inductive Vervolgingsdaad where
  /-- Lid 1: de gerechtigde stelt een eis in. -/
  | eis (afloop : Eisafloop)
  /-- Lid 1: een andere daad van rechtsvervolging in de vereiste vorm, zoals een beslag. Lid 2: ingetrokken telt niet. `vanGerechtigde`: zij gaat uit van de gerechtigde en niet van een ander. -/
  | rechtsvervolging (inVereisteVorm ingetrokken : Bool) (vanGerechtigde : Bool := true)
  /-- Lid 3: om bindend advies vragen, met spoedige mededeling aan de wederpartij. -/
  | bindendAdvies (spoedigMeegedeeld : Bool) (afloop : Adviesafloop)
  deriving DecidableEq, Repr

/-- Art. 3:316: het gevolg van zo'n handeling op dag `op`. -/
@[artikel "3:316" 1, artikel "3:316" 2, artikel "3:316" 3, artikel "3:319" 1]
def Vervolgingsdaad.gevolg (op : Dag) : Vervolgingsdaad → Stuitingsgevolg
  | .eis a => a.gevolg
  | .rechtsvervolging vorm ingetrokken vanGerechtigde => if vorm && !ingetrokken && vanGerechtigde then .nieuweTermijn op else .geen
  | .bindendAdvies meegedeeld a => if meegedeeld then a.gevolg else .geen

/-- Wat de schuldeiser of schuldenaar kan doen om de verjaring te stuiten. -/
@[artikel "3:316" 1, artikel "3:316" 3, artikel "3:317" 1, artikel "3:317" 2, artikel "3:318"]
inductive Stuitingshandeling where
  /-- Art. 3:316; ook te schrijven als `.eis`, `.rechtsvervolging` en `.bindendAdvies`. -/
  | vervolging (d : Vervolgingsdaad)
  /-- Art. 3:317: een schriftelijke aanmaning. `gevolgdDoor`: de handeling van art. 3:316 daarna, met haar dag. -/
  | aanmaning (schriftelijk : Bool) (gevolgdDoor : Option (Dag × Vervolgingsdaad))
  /-- Art. 3:317 lid 1: een schriftelijke mededeling waarin de schuldeiser zich ondubbelzinnig zijn recht voorbehoudt. -/
  | voorbehoud (schriftelijk ondubbelzinnig : Bool)
  /-- Art. 3:318: erkenning, in welke vorm ook. Zij werkt alleen tegen wie erkent; `doorDezeSchuldenaar`: het gaat om de vordering tegen hem. -/
  | erkenning (doorDezeSchuldenaar : Bool := true)
  deriving DecidableEq, Repr

@[match_pattern] abbrev Stuitingshandeling.eis (afloop : Eisafloop) : Stuitingshandeling := .vervolging (.eis afloop)
@[match_pattern] abbrev Stuitingshandeling.rechtsvervolging (inVereisteVorm ingetrokken : Bool) (vanGerechtigde : Bool := true) : Stuitingshandeling := .vervolging (.rechtsvervolging inVereisteVorm ingetrokken vanGerechtigde)
@[match_pattern] abbrev Stuitingshandeling.bindendAdvies (spoedigMeegedeeld : Bool) (afloop : Adviesafloop) : Stuitingshandeling := .vervolging (.bindendAdvies spoedigMeegedeeld afloop)

/-- Art. 3:317 lid 2: volgt binnen zes maanden na de aanmaning op dag `op` een handeling van art. 3:316 die zelf stuit? Zes maanden is dezelfde datum zes maanden later, zoals bij `art3_316_lid2_opTijd`. -/
@[artikel "3:317" 2]
def art3_317_lid2_gevolgd (op : Dag) (gevolgdDoor : Option (Dag × Vervolgingsdaad)) : Bool :=
  gevolgdDoor.any fun (d, daad) => decide (op ≤ d) && decide (d ≤ maandenLater op 6) && daad.gevolg d != .geen

/-- Art. 3:316–3:319 lid 1: het gevolg van een stuitingshandeling op dag `op`. `nakoming`: het gaat om nakoming van een verbintenis; bij andere vorderingen volstaat een aanmaning alleen als binnen zes maanden een stuitende daad van art. 3:316 volgt, en
een voorbehoud nooit (art. 3:317). Dit is alleen het gevolg van de handeling zelf. De daad die op een aanmaning volgt, stuit daarnaast op haar eigen dag; `stuitingenVan` telt beide. -/
@[artikel "3:316" 1, artikel "3:316" 2, artikel "3:316" 3, artikel "3:317" 1, artikel "3:317" 2, artikel "3:318", artikel "3:319" 1]
def Stuitingshandeling.gevolg (s : Stuitingshandeling) (nakoming : Bool) (op : Dag) : Stuitingsgevolg := match s with
  | .vervolging d => d.gevolg op
  | .aanmaning schriftelijk gevolgd => if schriftelijk && (nakoming || art3_317_lid2_gevolgd op gevolgd) then .nieuweTermijn op else .geen
  | .voorbehoud schriftelijk ondubbelzinnig => if schriftelijk && ondubbelzinnig && nakoming then .nieuweTermijn op else .geen
  | .erkenning doorDezeSchuldenaar => if doorDezeSchuldenaar then .nieuweTermijn op else .geen

/-- **Een eis die wordt afgewezen, stuit slechter dan een brief.** Dagvaarden en verliezen, bijvoorbeeld op een vormfout, stuit niet zonder nieuwe eis binnen zes maanden; een aanmaning per brief stuit de nakomingsvordering altijd. -/
theorem art3_316_briefOfEis (d : Dag) : (Stuitingshandeling.eis .mislukt).gevolg true d = .geen ∧ (Stuitingshandeling.aanmaning true none).gevolg true d = .nieuweTermijn d := ⟨rfl, rfl⟩

/-- **Een voorbehoud per brief helpt niet bij een eigendomsvordering.** Tegen een bezitter moet een aanmaning binnen zes maanden door een echte daad van rechtsvervolging worden gevolgd. -/
theorem art3_317_revindicatie (s o : Bool) (d : Dag) : (Stuitingshandeling.voorbehoud s o).gevolg false d = .geen ∧ (Stuitingshandeling.aanmaning true none).gevolg false d = .geen := by
  simp [Stuitingshandeling.gevolg, art3_317_lid2_gevolgd]

/-- **Bij nakoming telt een brief alleen als hij op papier staat, en een voorbehoud alleen als het ondubbelzinnig is.** Een erkenning hoeft niet op papier, maar die van de ene hoofdelijke schuldenaar stuit niet tegen de andere (art. 3:318). -/
theorem art3_317_en_318 (d : Dag) (b : Bool) : (Stuitingshandeling.aanmaning false none).gevolg true d = .geen ∧ (Stuitingshandeling.voorbehoud true true).gevolg true d = .nieuweTermijn d ∧ (Stuitingshandeling.voorbehoud false b).gevolg true d = .geen ∧ (Stuitingshandeling.voorbehoud b false).gevolg true d = .geen ∧
    Stuitingshandeling.erkenning.gevolg b d = .nieuweTermijn d ∧ (Stuitingshandeling.erkenning false).gevolg b d = .geen := by cases b <;> simp [Stuitingshandeling.gevolg]

/-- **Een aanmaning tegen een bezitter die door een ingetrokken eis wordt gevolgd, stuit niet** (art. 3:317 lid 2). Aangemaand op 1 januari 2024: de eis moet er uiterlijk op 1 juli zijn en mag niet zijn mislukt. Op papier moet de aanmaning ook dan. -/
theorem art3_317_lid2_ingetrokken : let op := Datum.nr ⟨2024, 1, 1⟩; let g (schriftelijk : Bool) (dag : Datum) (d : Vervolgingsdaad) := (Stuitingshandeling.aanmaning schriftelijk (some (dag.nr, d))).gevolg false op
    g true ⟨2024, 3, 1⟩ (.eis .mislukt) = .geen ∧ g true ⟨2024, 3, 1⟩ (.eis .looptNog) = .nieuweTermijn op ∧ g true ⟨2024, 7, 1⟩ (.rechtsvervolging true false) = .nieuweTermijn op ∧ g true ⟨2024, 7, 2⟩ (.rechtsvervolging true false) = .geen ∧
    g true ⟨2024, 1, 1⟩ (.eis .looptNog) = .nieuweTermijn op ∧ g true ⟨2023, 12, 31⟩ (.eis .looptNog) = .geen ∧ g false ⟨2024, 3, 1⟩ (.eis .looptNog) = .geen := by decide +kernel

/-- **Een beslag stuit alleen als het in de juiste vorm is gelegd, niet is ingetrokken en van de gerechtigde zelf komt** (art. 3:316 lid 1 en 2). -/
theorem art3_316_rechtsvervolging (v i g n : Bool) (d : Dag) : (Stuitingshandeling.rechtsvervolging v i g).gevolg n d = .nieuweTermijn d ↔ v = true ∧ i = false ∧ g = true := by
  cases v <;> cases i <;> cases g <;> simp [Stuitingshandeling.gevolg, Vervolgingsdaad.gevolg]

/-- **Na een verloren zaak is er een half jaar voor een nieuwe eis** (art. 3:316 lid 2). Geëindigd op 1 maart 2024: tot en met 1 september. Zolang de nieuwe eis loopt, is er niets verjaard; mislukt ook die, dan heeft de eerste nooit gestuit. -/
theorem art3_316_lid2_nieuweEis : let g (d : Datum) (a : NieuweEisafloop) := (Eisafloop.nieuweEis (Datum.nr ⟨2024, 3, 1⟩) d.nr a).gevolg
    g ⟨2024, 9, 1⟩ .toegewezen = .geenTermijn ∧ g ⟨2024, 9, 1⟩ .looptNog = .geenTermijn ∧ g ⟨2024, 9, 1⟩ .mislukt = .geen ∧ g ⟨2024, 9, 2⟩ .toegewezen = .geen ∧ g ⟨2024, 3, 1⟩ .toegewezen = .geenTermijn ∧ g ⟨2024, 2, 29⟩ .toegewezen = .geen ∧
    Eisafloop.looptNog.gevolg = .geenTermijn ∧ Eisafloop.toegewezen.gevolg = .geenTermijn := by decide +kernel

/-- **Een bindend advies geeft een nieuwe termijn vanaf het advies, ook als het pas na een tweede verzoek komt** (art. 3:316 lid 3 en 3:319 lid 1). Zonder spoedige mededeling, of als er geen advies komt, is er niets gestuit. -/
theorem art3_316_lid3_advies (n : Bool) (op d : Dag) (a : Adviesafloop) : let g (a : Adviesafloop) := (Stuitingshandeling.bindendAdvies true a).gevolg n op; let eind := Datum.nr ⟨2024, 3, 1⟩
    g (.uitgebracht d) = .nieuweTermijn d ∧ g .looptNog = .geenTermijn ∧ g .mislukt = .geen ∧ (Stuitingshandeling.bindendAdvies false a).gevolg n op = .geen ∧
    g (.nieuwVerzoek eind (Datum.nr ⟨2024, 9, 1⟩) (some d)) = .nieuweTermijn d ∧ g (.nieuwVerzoek eind (Datum.nr ⟨2024, 9, 1⟩) none) = .geenTermijn ∧ g (.nieuwVerzoek eind (Datum.nr ⟨2024, 9, 2⟩) (some d)) = .geen := by
  have h1 : art3_316_lid2_opTijd (Datum.nr ⟨2024, 3, 1⟩) (Datum.nr ⟨2024, 9, 1⟩) = true := by decide +kernel
  have h2 : art3_316_lid2_opTijd (Datum.nr ⟨2024, 3, 1⟩) (Datum.nr ⟨2024, 9, 2⟩) = false := by decide +kernel
  simp [Stuitingshandeling.gevolg, Vervolgingsdaad.gevolg, Adviesafloop.gevolg, h1, h2]

/-- **Wie door een arbitragebeding bij de verkeerde aanklopt, krijgt een nieuwe termijn; wie de verkeerde rechtbank kiest niet** (art. 3:316 lid 4 en 3:319 lid 3). -/
theorem art3_316_lid4_onbevoegd (d : Dag) : (∀ g ∈ [Onbevoegdheidsgrond.scheidsgerecht1052lid5, .rechter1022lid1, .rechter1067, .rechter1074d], (Eisafloop.onbevoegd d g).gevolg = .nieuweTermijn d) ∧ (Eisafloop.onbevoegd d .andere).gevolg = .geen := by
  simp [Eisafloop.gevolg, Onbevoegdheidsgrond.genoemd]

/-! ## Verlengen (art. 3:320 en 3:321) -/

/-- De verhoudingen die de verjaring verlengen (art. 3:321 lid 1). -/
@[artikel "3:321" 1]
inductive Verlengingsgrond where
  /-- a en g: echtgenoten die niet van tafel en bed zijn gescheiden, en geregistreerde partners. -/
  | echtgenotenOfPartners
  /-- b -/
  | wettelijkeVertegenwoordiger
  /-- c: "ter zake van vorderingen die dit bewind betreffen"; een privélening van de bewindvoerder hoort daar niet bij. -/
  | bewindvoerder (betreftBewind : Bool)
  /-- d -/
  | rechtspersoonEnBestuurder
  /-- e -/
  | beneficiairAanvaardeNalatenschap
  /-- f: de schuldenaar verbergt opzettelijk de schuld of haar opeisbaarheid. -/
  | verborgenSchuld
  /-- Art. 2:19a lid 8 en 2:23c lid 2: de rechtspersoon bestaat tijdelijk niet. -/
  | tijdelijkNietBestaandeRechtspersoon
  /-- Art. 6:193t lid 1: overleg buiten de rechter om over kartelschade, tussen de partijen die eraan deelnemen. -/
  | buitengerechtelijkOverleg
  deriving DecidableEq, Repr

/-- Is dit voor deze vordering een grond? Alleen een bewind telt niet voor elke vordering. -/
@[artikel "3:321" 1]
def Verlengingsgrond.geldt : Verlengingsgrond → Bool
  | .bewindvoerder betreftBewind => betreftBewind
  | _ => true

/-- Een verlengingsgrond in de tijd. -/
@[artikel "3:320", artikel "3:321" 1, artikel "3:321" 2]
structure Verlenging where
  grond : Verlengingsgrond
  van : Dag
  /-- De laatste dag waarop de verhouding bestond. -/
  tot : Option Dag := none
  /-- Lid 2: de dag waarop de eindrekening van de vertegenwoordiger of bewindvoerder is gesloten. -/
  eindrekening : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 3:321 lid 2: bij een vertegenwoordiger en een bewindvoerder duurt de grond tot de eindrekening is gesloten. -/
@[artikel "3:321" 2]
def Verlenging.einde (v : Verlenging) : Option Dag := match v.grond with
  | .wettelijkeVertegenwoordiger | .bewindvoerder _ => v.tot.bind fun t => v.eindrekening.map (max t)
  | _ => v.tot

/-- Art. 3:320 voor een tijdvak van `van` tot `einde` (`none`: het duurt nog). Zou de termijn `e` aflopen tijdens het tijdvak of binnen zes maanden na het einde ervan, dan loopt zij door tot zes maanden na het einde. Leeskeuze: "zes maanden na" noemt geen aanvang van de volgende dag, dus het is dezelfde datum zes maanden later, anders dan bij "jaren nadat" (zie `art3_316_lid2_opTijd`); andere lezing: `termijnEindeMaanden`. Dit geldt voor elk tijdvak dat een verlengingsgrond vormt, ook als een andere bepaling het aanwijst (zoals art. 7:761 lid 3, dat zelf alleen een termijn verlengt die tijdens het tijdvak zou aflopen); art. 3:321 telt alleen de gronden van die titel op. `none`: het tijdvak duurt nog, dus er is nog geen einde. -/
@[artikel "3:320", simp]
def verlengTijdvak (van : Dag) (einde : Option Dag) (e : Dag) : Option Dag := match einde with
  | none => if van ≤ e then none else some e
  | some t => if van ≤ e then some (max e (maandenLater t 6)) else some e

/-- Art. 3:320 voor een verlengingsgrond van art. 3:321: het tijdvak van de grond, zie `verlengTijdvak`. -/
@[artikel "3:320"]
def Verlenging.verleng (v : Verlenging) (e : Dag) : Option Dag := if v.grond.geldt then verlengTijdvak v.van v.einde e else some e

/-- Verlenging maakt een termijn nooit korter. -/
theorem Verlenging.verleng_nietKorter (v : Verlenging) (e f : Dag) (h : v.verleng e = some f) : e ≤ f := by
  unfold verleng at h
  split at h
  case isFalse => cases h; exact Nat.le_refl _
  unfold verlengTijdvak at h
  repeat' split at h
  all_goals first | cases h | skip
  all_goals first | exact Nat.le_max_left _ _ | exact Nat.le_refl _

def verlengMet (vs : List Verlenging) (e : Dag) : Option Dag := vs.foldl (fun uit v => uit.bind v.verleng) (some e)

theorem verlengMet_nietKorter (vs : List Verlenging) (e f : Dag) (h : verlengMet vs e = some f) : e ≤ f := by
  have aux : ∀ (vs : List Verlenging) (o : Option Dag) (f : Dag), vs.foldl (fun uit v => uit.bind v.verleng) o = some f → ∃ e, o = some e ∧ e ≤ f := by
    intro vs
    induction vs with
    | nil => intro o f h; exact ⟨f, h, Nat.le_refl _⟩
    | cons v t ih =>
      intro o f h
      obtain ⟨m, hm, hmf⟩ := ih _ _ h
      cases o with
      | none => cases hm
      | some e => exact ⟨e, rfl, Nat.le_trans (v.verleng_nietKorter e m hm) hmf⟩
  obtain ⟨e', he, hf⟩ := aux vs (some e) f h
  cases he; exact hf

/-- **Een huwelijk verlengt niet jaar voor jaar, het geeft alleen een half jaar na afloop.** Voorbeeld: 40 jaar getrouwd en gescheiden op 1 maart 2024, dan verjaart een vordering uit 1990 op 1 september 2024. Liep de termijn van een
latere vordering pas in 2027 af, dan verandert er niets. -/
theorem art3_320_scheiding :
    let huwelijk : Verlenging := { grond := .echtgenotenOfPartners, van := Datum.nr ⟨1984, 3, 1⟩, tot := some (Datum.nr ⟨2024, 3, 1⟩) }
    huwelijk.verleng (Datum.nr ⟨1995, 1, 1⟩) = some (Datum.nr ⟨2024, 9, 1⟩) ∧ huwelijk.verleng (Datum.nr ⟨2027, 1, 1⟩) = some (Datum.nr ⟨2027, 1, 1⟩) := by decide +kernel

/-- **De grens van art. 3:320.** Een grond die pas de dag na het einde begint, komt te laat; begint hij op de laatste dag, dan verlengt hij, en zolang hij duurt loopt de termijn niet af. Loopt de termijn binnen het half jaar na de scheiding van 1 maart 2024 af, dan wordt het 1 september. -/
theorem art3_320_grens (e : Dag) : ({ grond := .echtgenotenOfPartners, van := e } : Verlenging).verleng e = none ∧ ({ grond := .echtgenotenOfPartners, van := e + 1 } : Verlenging).verleng e = some e ∧ ({ grond := .echtgenotenOfPartners, van := e + 1, tot := some (e + 9) } : Verlenging).verleng e = some e ∧
    (let v : Verlenging := { grond := .verborgenSchuld, van := Datum.nr ⟨2020, 1, 1⟩, tot := some (Datum.nr ⟨2024, 3, 1⟩) }
     v.verleng (Datum.nr ⟨2024, 8, 31⟩) = some (Datum.nr ⟨2024, 9, 1⟩) ∧ v.verleng (Datum.nr ⟨2024, 9, 2⟩) = some (Datum.nr ⟨2024, 9, 2⟩)) := by
  refine ⟨by simp [Verlenging.verleng, Verlengingsgrond.geldt, Verlenging.einde], by simp [Verlenging.verleng, Verlengingsgrond.geldt, Verlenging.einde], by simp [Verlenging.verleng, Verlengingsgrond.geldt, Verlenging.einde]; exact fun h => absurd h (Nat.not_succ_le_self e), by decide +kernel⟩

/-- **Een voogd of bewindvoerder die zijn eindrekening niet sluit, houdt de verjaring open** (art. 3:321 lid 2); een bestuurder of echtgenoot niet. Het bewind eindigde op dag 10. -/
theorem art3_321_lid2_eindrekening : let einde (g : Verlengingsgrond) (r : Option Dag) := ({ grond := g, van := 1, tot := some 10, eindrekening := r } : Verlenging).einde
    einde .wettelijkeVertegenwoordiger none = none ∧ einde .wettelijkeVertegenwoordiger (some 40) = some 40 ∧ einde (.bewindvoerder true) none = none ∧ einde (.bewindvoerder true) (some 40) = some 40 ∧ einde (.bewindvoerder true) (some 5) = some 10 ∧
    einde .rechtspersoonEnBestuurder none = some 10 ∧ einde .echtgenotenOfPartners (some 40) = some 10 := by decide

/-- **Een bewindvoerder die privé geld leende van de rechthebbende, kan zich gewoon op verjaring beroepen** (art. 3:321 lid 1 onder c); voor wat hij in het bewind schuldig is niet. -/
theorem art3_321_bewindvoerder (e : Dag) : ({ grond := .bewindvoerder false, van := 0 } : Verlenging).verleng e = some e ∧ ({ grond := .bewindvoerder true, van := 0 } : Verlenging).verleng e = none := by
  simp [Verlenging.verleng, Verlengingsgrond.geldt, Verlenging.einde]

/-! ## Alles samen (art. 3:319 en 3:320) -/

/-- Een stuiting op een dag. -/
structure Stuiting where
  op : Dag
  gevolg : Stuitingsgevolg
  deriving DecidableEq, Repr

/-- Zet een stuiting op volgorde van dag in een lijst. -/
def Stuiting.voegIn (s : Stuiting) : List Stuiting → List Stuiting
  | [] => [s]
  | t :: rest => if s.op ≤ t.op then s :: t :: rest else t :: s.voegIn rest

/-- Een handeling, met de daad die op een aanmaning volgde als eigen handeling: ook die stuit zelf (art. 3:316 lid 1). -/
@[artikel "3:316" 1, artikel "3:317" 2]
def Stuitingshandeling.metVervolgdaad (op : Dag) (s : Stuitingshandeling) : List (Dag × Stuitingshandeling) := (op, s) :: match s with
  | .aanmaning _ (some (d, daad)) => [(d, .vervolging daad)]
  | _ => []

/-- De stuitingen die uit een reeks handelingen volgen, op volgorde van dag. `telt`: welke handelingen voor deze termijn stuiten (art. 3:86 lid 4 sluit art. 3:317 uit). -/
@[artikel "3:316" 1, artikel "3:317" 1, artikel "3:317" 2, artikel "3:318"]
def stuitingenVan (nakoming : Bool) (handelingen : List (Dag × Stuitingshandeling)) (telt : Stuitingshandeling → Bool := fun _ => true) : List Stuiting :=
  (((handelingen.flatMap fun h => h.2.metVervolgdaad h.1).filter fun h => telt h.2).map fun h => { op := h.1, gevolg := h.2.gevolg nakoming h.1 }).foldr Stuiting.voegIn []

/-- Eén stuiting verwerken. Te laat stuiten helpt niet; een geldige stuiting geeft een nieuwe termijn van ten hoogste vijf jaar (art. 3:319 lid 2), die nooit eerder afloopt dan de oude. -/
@[artikel "3:319" 1, artikel "3:319" 2, artikel "3:319" 3]
def Stuiting.verwerk (duur : Nat) (vs : List Verlenging) (einde : Option Dag) (s : Stuiting) : Option Dag := match einde with
  | none => none
  | some e => if s.op ≤ e then match s.gevolg with
      | .geen => some e
      | .geenTermijn => none
      | .nieuweTermijn v => (verlengMet vs (termijnEinde v (min duur 5))).map (max e)
    else some e

/-- **De laatste dag waarop een vordering niet is verjaard, met stuiting en verlenging.** `basis` is het gewone einde (zoals `Vordering.laatsteDag`), `duur` de lengte van de termijn. Stuitingen en gronden staan op volgorde. `none`: zij is
niet verjaard en er loopt geen termijn die afloopt. -/
@[artikel "3:319" 1, artikel "3:319" 2, artikel "3:320"]
def verjaringMet (basis : Dag) (duur : Nat) (stuitingen : List Stuiting) (verlengingen : List Verlenging := []) : Option Dag :=
  stuitingen.foldl (Stuiting.verwerk duur verlengingen) (verlengMet verlengingen basis)

/-- Is de vordering op dag `op` verjaard? -/
def isVerjaard (laatste : Option Dag) (op : Dag) : Bool := laatste.any (· < op)

/-- **Op de laatste dag is er nog niets verjaard, de dag erna wel**, en zonder lopende termijn nooit. -/
theorem isVerjaard_grens (e op : Dag) : isVerjaard (some e) e = false ∧ isVerjaard (some e) (e + 1) = true ∧ isVerjaard none op = false := by simp [isVerjaard]

/-- **Stuiten is nooit nadelig** (art. 3:319 lid 2, laatste zin): de verjaring treedt met stuitingen niet eerder in dan zonder, ook als er een verlenging loopt, en een verlenging bekort de gewone termijn niet. -/
theorem verjaringMet_nietKorter (basis : Dag) (duur : Nat) (ss : List Stuiting) (vs : List Verlenging) (f : Dag) (h : verjaringMet basis duur ss vs = some f) : ∃ e, verjaringMet basis duur [] vs = some e ∧ basis ≤ e ∧ e ≤ f := by
  have aux : ∀ (ss : List Stuiting) (o : Option Dag) (f : Dag), ss.foldl (Stuiting.verwerk duur vs) o = some f → ∃ e, o = some e ∧ e ≤ f := by
    intro ss
    induction ss with
    | nil => intro o f h; exact ⟨f, h, Nat.le_refl _⟩
    | cons s t ih =>
      intro o f h
      obtain ⟨m, hm, hmf⟩ := ih _ _ h
      cases o with
      | none => cases hm
      | some e =>
        refine ⟨e, rfl, Nat.le_trans ?_ hmf⟩
        simp only [Stuiting.verwerk] at hm
        split at hm
        · split at hm
          · cases hm; exact Nat.le_refl _
          · cases hm
          · simp only [Option.map_eq_some_iff] at hm
            obtain ⟨a, _, rfl⟩ := hm
            exact Nat.le_max_left _ _
        · cases hm; exact Nat.le_refl _
  obtain ⟨e, he, hf⟩ := aux ss _ f h
  exact ⟨e, he, verlengMet_nietKorter vs basis e he, hf⟩

/-- **Te laat stuiten helpt niet, op de laatste dag wel**, en de nieuwe termijn is zo lang als de oude, met een maximum van vijf jaar (art. 3:319 lid 2). Een lopende of toegewezen eis houdt de verjaring tegen; na een mislukte eis geldt het oude einde. -/
theorem art3_319_nieuweTermijn : let e := Datum.nr ⟨2024, 3, 1⟩; let met (duur : Nat) (op : Dag) (g : Stuitingsgevolg) := verjaringMet e duur [⟨op, g⟩]
    met 20 e (.nieuweTermijn e) = some (Datum.nr ⟨2029, 3, 1⟩) ∧ met 20 (e + 1) (.nieuweTermijn (e + 1)) = some e ∧ met 3 e (.nieuweTermijn e) = some (Datum.nr ⟨2027, 3, 1⟩) ∧
    met 20 e .geenTermijn = none ∧ met 20 (e + 1) .geenTermijn = some e ∧ met 20 e .geen = some e ∧ met 5 (Datum.nr ⟨2023, 2, 28⟩) (.nieuweTermijn (Datum.nr ⟨2023, 2, 28⟩)) = some (Datum.nr ⟨2028, 2, 29⟩) := by decide +kernel

/-- **Een termijn van twintig jaar wordt door een stuiting in het begin niet langer.** Stuiting in 2010 van een termijn tot 2024 geeft maar vijf jaar vanaf 2010, en die is dan allang om. Wie in 2023 stuit, wint wel tijd. -/
theorem art3_319_vroegStuiten :
    let vanaf := Datum.nr ⟨2004, 1, 1⟩
    let stuit (d : Datum) : Option Dag := verjaringMet (termijnEinde vanaf 20) 20 [⟨d.nr, .nieuweTermijn d.nr⟩]
    stuit ⟨2010, 1, 1⟩ = some (Datum.nr ⟨2024, 1, 1⟩) ∧ stuit ⟨2023, 1, 1⟩ = some (Datum.nr ⟨2028, 1, 1⟩) := by decide +kernel

/-- **Na de brief telt ook de eis of het beslag zelf** (art. 3:317 lid 2 met 3:316 lid 1). Een vordering die geen nakoming is, loopt af na 1 maart 2024; de brief is van 1 februari. Met een beslag op 1 juli zijn het vijf jaar vanaf het beslag, en zolang een eis loopt, verjaart er niets. Komt het beslag na het halve jaar, dan stuit de brief niet en is ook het beslag te laat;
een beslag binnen de gewone termijn telt altijd. De volgorde waarin de handelingen zijn opgegeven, maakt niet uit. -/
theorem art3_317_lid2_vervolgdaad : let brief := Datum.nr ⟨2024, 2, 1⟩; let e := Datum.nr ⟨2024, 3, 1⟩; let beslag := Vervolgingsdaad.rechtsvervolging true false
    let na (hs : List (Dag × Stuitingshandeling)) := verjaringMet e 5 (stuitingenVan false hs); let met (dag : Datum) (d : Vervolgingsdaad) := na [(brief, .aanmaning true (some (dag.nr, d)))]
    met ⟨2024, 7, 1⟩ beslag = some (Datum.nr ⟨2029, 7, 1⟩) ∧ met ⟨2024, 7, 1⟩ (.eis .looptNog) = none ∧ met ⟨2024, 7, 1⟩ (.eis .mislukt) = some e ∧ met ⟨2024, 8, 2⟩ beslag = some e ∧
    na [(brief, .aanmaning false (some (Datum.nr ⟨2024, 2, 10⟩, beslag)))] = some (Datum.nr ⟨2029, 2, 10⟩) ∧
    na [(Datum.nr ⟨2029, 1, 1⟩, .erkenning), (brief, .erkenning)] = some (Datum.nr ⟨2034, 1, 1⟩) := by decide +kernel

/-! ## Nevenvorderingen (art. 3:312) -/

/-- Art. 3:312: tot wanneer een nevenvordering hoogstens loopt: de vordering tot nakoming van de hoofdverplichting, of die tot herstel als de tekortkoming vatbaar is voor herstel. Beide met hun eigen stuiting en verlenging; `none`: die vordering loopt (nog) niet af. -/
@[artikel "3:312"]
def art3_312_grens (nakomingTot herstelTot : Option Dag) (vatbaarVoorHerstel : Bool) : Option Dag := if vatbaarVoorHerstel then herstelTot else nakomingTot

/-- Art. 3:312: de laatste dag van een nevenvordering: schade of een andere vordering wegens een tekortkoming, rente, of afgifte van vruchten. Zij verjaart niet later dan de hoofdvordering, "behoudens stuiting of verlenging" van de nevenvordering zelf. -/
@[artikel "3:312"]
def art3_312_laatsteDag (neven : Vordering) (hoofdTot : Option Dag) (stuitingen : List Stuiting := []) (verlengingen : List Verlenging := []) : Option Dag :=
  (eerste neven.laatsteDag hoofdTot).bind (verjaringMet · neven.duur stuitingen verlengingen)

/-- **Schadevergoeding verjaart mee met de hoofdvordering, tenzij zij zelf is gestuit.** De nakoming verjaart na 1 maart 2026, de schade zou tot 1 juni 2028 lopen: het wordt 1 maart 2026. Een brief over de schade op 1 februari 2025 geeft tot 1 februari 2030, en een huwelijk houdt haar open. Kan de fout nog worden hersteld, dan telt de vordering tot herstel. -/
theorem art3_312_eigenStuiting : let hoofd := (Vordering.nakomingOvereenkomst (Datum.nr ⟨2021, 3, 1⟩)).laatsteDag; let schade := Vordering.schade (some (Datum.nr ⟨2023, 6, 1⟩)) (Datum.nr ⟨2023, 6, 1⟩)
    let herstel := (Vordering.ontbindingOfHerstel (some (Datum.nr ⟨2022, 5, 1⟩)) (Datum.nr ⟨2022, 5, 1⟩)).laatsteDag; let brief := Datum.nr ⟨2025, 2, 1⟩
    art3_312_laatsteDag schade (art3_312_grens hoofd herstel false) = some (Datum.nr ⟨2026, 3, 1⟩) ∧ art3_312_laatsteDag schade (art3_312_grens hoofd herstel true) = some (Datum.nr ⟨2027, 5, 1⟩) ∧ art3_312_laatsteDag schade none = some (Datum.nr ⟨2028, 6, 1⟩) ∧
    art3_312_laatsteDag schade hoofd [⟨brief, (Stuitingshandeling.aanmaning true none).gevolg true brief⟩] = some (Datum.nr ⟨2030, 2, 1⟩) ∧ art3_312_laatsteDag schade hoofd [] [{ grond := .echtgenotenOfPartners, van := brief }] = none := by decide +kernel

/-! ## Gevolgen (art. 3:322 en 3:323) -/

/-- Art. 3:322 lid 1: de rechter past verjaring niet uit zichzelf toe. Lid 2 en 3: wie haar kan inroepen, kan er afstand van doen, maar pas nadat zij is voltooid. `voltooidOp`: de dag na de laatste dag van de termijn; `afstandOp`: de dag van de verklaring van wie de verjaring kan inroepen. -/
@[artikel "3:322" 1, artikel "3:322" 2, artikel "3:322" 3]
def art3_322_afgewezen (verjaard ingeroepen : Bool) (afstandOp : Option Dag) (voltooidOp : Dag) : Bool := verjaard && ingeroepen && !afstandOp.any (voltooidOp ≤ ·)

/-- **"Ik zal mij nooit op verjaring beroepen" bindt niet als het vooraf is gezegd.** -/
theorem art3_322_vooraf (a v : Dag) (h : a < v) : art3_322_afgewezen true true (some a) v = true := by simp [art3_322_afgewezen, Nat.not_le.2 h]

/-- **De rechter begint er niet zelf over, en wie na de voltooiing afstand doet, is zijn beroep kwijt**, ook op de dag van de voltooiing. -/
theorem art3_322_afstand (v : Dag) : art3_322_afgewezen true false none v = false ∧ art3_322_afgewezen true true none v = true ∧ art3_322_afgewezen false true none v = false ∧ art3_322_afgewezen true true (some v) v = false := by simp [art3_322_afgewezen]

/-- De zekerheid voor een verbintenis (art. 3:323 lid 1 en 2). -/
@[artikel "3:323" 1, artikel "3:323" 2]
inductive Verjaringszekerheid where
  /-- `roerendOfToonder`: het goed is een roerende zaak of een recht aan toonder of order. `inMacht`: de zaak of het papier is in de macht van de pandhouder of een derde gebracht. -/
  | pand (roerendOfToonder inMacht : Bool)
  | hypotheek
  deriving DecidableEq, Repr

/-- Art. 3:323 lid 1 en 2: na verjaring van de vordering tot nakoming gaan pand en hypotheek teniet. Alleen een vuistpand kan nog worden uitgeoefend. -/
@[artikel "3:323" 1, artikel "3:323" 2]
def art3_323_zekerheidUitwinbaar (vorderingVerjaard : Bool) : Verjaringszekerheid → Bool
  | .pand roerendOfToonder inMacht => !vorderingVerjaard || (roerendOfToonder && inMacht)
  | .hypotheek => !vorderingVerjaard

/-- **Na de verjaring houdt alleen de vuistpandhouder zijn zekerheid.** Een hypotheek vervalt altijd, ook die op een schip dat bij een derde ligt. -/
theorem art3_323_vuistpand (z : Verjaringszekerheid) : (art3_323_zekerheidUitwinbaar true z = true ↔ z = .pand true true) ∧ art3_323_zekerheidUitwinbaar false z = true := by
  cases z with
  | hypotheek => decide
  | pand r m => cases r <;> cases m <;> decide

/-- Art. 3:323 lid 3: een vordering met hypotheek verjaart niet voordat twintig jaar om zijn, te rekenen vanaf de dag na die waarop de hypotheek aan de verbintenis is verbonden. `none`: er is geen hypotheek. -/
@[artikel "3:323" 3]
def art3_323_lid3_laatsteDag (gewoon : Dag) (hypotheekVerbonden : Option Dag) : Dag := nietVoor (hypotheekVerbonden.map (termijnEinde · 20)) gewoon

/-- Art. 3:323 lid 3 met stuiting en verlenging, voor een termijn van `duur` jaar die gewoon op `gewoon` eindigt. De twintig jaar zijn het gewone einde, dus wie daarbinnen stuit, is op tijd. Leeskeuze: dit geldt alleen als de hypotheek er kwam voordat de verjaring, met stuiting en verlenging, was voltooid. "Verjaart niet voordat" maakt een voltooide verjaring niet ongedaan. -/
@[artikel "3:323" 3, artikel "3:319" 1]
def verjaringMetHypotheek (gewoon : Dag) (duur : Nat) (hypotheekVerbonden : Option Dag) (stuitingen : List Stuiting) (verlengingen : List Verlenging) : Option Dag :=
  let zonder := verjaringMet gewoon duur stuitingen verlengingen
  if hypotheekVerbonden.any (isVerjaard zonder ·) then zonder else verjaringMet (art3_323_lid3_laatsteDag gewoon hypotheekVerbonden) duur stuitingen verlengingen

/-- Een hypotheek, een stuiting of een verlenging maakt de termijn nooit korter. -/
theorem verjaringMetHypotheek_nietKorter (gewoon : Dag) (duur : Nat) (h : Option Dag) (ss : List Stuiting) (vs : List Verlenging) (f : Dag) (hf : verjaringMetHypotheek gewoon duur h ss vs = some f) : gewoon ≤ f := by
  unfold verjaringMetHypotheek at hf
  simp only at hf
  split at hf
  · obtain ⟨e, _, h1, h2⟩ := verjaringMet_nietKorter _ _ _ _ _ hf
    exact Nat.le_trans h1 h2
  · obtain ⟨e, _, h1, h2⟩ := verjaringMet_nietKorter _ _ _ _ _ hf
    refine Nat.le_trans ?_ (Nat.le_trans h1 h2)
    cases h with
    | none => exact Nat.le_refl _
    | some d => exact Nat.le_max_left _ _

/-- Art. 3:323 lid 3: de laatste dag van een vordering tot nakoming waarvoor een hypotheek strekt, met stuiting en verlenging (`verjaringMetHypotheek`). -/
@[artikel "3:323" 3, artikel "3:319" 1]
def Vordering.metHypotheek (v : Vordering) (hypotheekVerbonden : Option Dag) (stuitingen : List Stuiting := []) (verlengingen : List Verlenging := []) : Option Dag :=
  v.laatsteDag.bind fun e => verjaringMetHypotheek e v.duur hypotheekVerbonden stuitingen verlengingen

/-- **Met een hypotheek is een aanmaning na achttien jaar nog op tijd.** Opeisbaar op 1 maart 2011, hypotheek van 1 maart 2010: tot en met 1 maart 2030 in plaats van 2016. Een aanmaning in 2028 geeft tot 2033; zonder hypotheek was zij te laat. -/
theorem art3_323_lid3_aanmaning : let v := Vordering.nakomingOvereenkomst (Datum.nr ⟨2011, 3, 1⟩); let h := some (Datum.nr ⟨2010, 3, 1⟩); let op := Datum.nr ⟨2028, 6, 1⟩
    let brief : List Stuiting := [⟨op, (Stuitingshandeling.aanmaning true none).gevolg true op⟩]
    v.metHypotheek h = some (Datum.nr ⟨2030, 3, 1⟩) ∧ v.metHypotheek h brief = some (Datum.nr ⟨2033, 6, 1⟩) ∧ v.metHypotheek none brief = some (Datum.nr ⟨2016, 3, 1⟩) ∧ v.metHypotheek (some (Datum.nr ⟨1990, 3, 1⟩)) = v.laatsteDag ∧
    v.metHypotheek h [] [{ grond := .echtgenotenOfPartners, van := op }] = none := by decide +kernel

/-- **Een hypotheek van na de verjaring wekt de vordering niet weer tot leven** (art. 3:323 lid 3). Opeisbaar op 1 maart 2005, dus verjaard na 1 maart 2010. Een hypotheek van 1 juni 2015 verandert niets, en een brief uit 2012 blijft te laat. Een hypotheek op de laatste dag geeft wel twintig jaar, net als een van 2013 als er in 2009 was gestuit. -/
theorem art3_323_lid3_naVerjaring : let v := Vordering.nakomingOvereenkomst (Datum.nr ⟨2005, 3, 1⟩); let brief (d : Datum) : List Stuiting := stuitingenVan true [(d.nr, .aanmaning true none)]; let om := some (Datum.nr ⟨2010, 3, 1⟩)
    let h (d : Datum) := some d.nr
    v.metHypotheek (h ⟨2015, 6, 1⟩) = om ∧ v.metHypotheek (h ⟨2015, 6, 1⟩) (brief ⟨2012, 6, 1⟩) = om ∧ v.metHypotheek (h ⟨2010, 3, 2⟩) = om ∧ v.metHypotheek (h ⟨2010, 3, 1⟩) = some (Datum.nr ⟨2030, 3, 1⟩) ∧
    v.metHypotheek (h ⟨2013, 6, 1⟩) (brief ⟨2009, 6, 1⟩) = some (Datum.nr ⟨2033, 6, 1⟩) ∧ v.metHypotheek (h ⟨2015, 6, 1⟩) (brief ⟨2009, 6, 1⟩) = some (Datum.nr ⟨2014, 6, 1⟩) ∧
    v.metHypotheek (h ⟨2015, 6, 1⟩) [] [{ grond := .echtgenotenOfPartners, van := Datum.nr ⟨2008, 1, 1⟩, tot := some (Datum.nr ⟨2016, 1, 1⟩) }] = some (Datum.nr ⟨2035, 6, 1⟩) := by decide +kernel

/-! ## Een uitspraak ten uitvoer leggen (art. 3:324 en 3:325) -/

/-- Art. 3:324 lid 1: vereisten voor de tenuitvoerlegging die niet afhangen van de wil van wie de uitspraak kreeg. -/
@[artikel "3:324" 1]
inductive Vereistenstand where
  | geen
  | nogNietVervuld
  | vervuld (op : Dag)
  deriving DecidableEq, Repr

/-- Art. 3:324 lid 2: een rechtsmiddel of eis van een van de partijen om de veroordeling aan te tasten. `geeindigd`: `none` zolang het geding loopt. -/
@[artikel "3:324" 2]
structure Uitspraakaantasting where
  ingesteld : Dag
  geeindigd : Option Dag := none
  deriving DecidableEq, Repr

/-- De verjaring van de bevoegdheid om een uitspraak ten uitvoer te leggen. -/
@[artikel "3:324" 1, artikel "3:324" 2, artikel "3:324" 3, artikel "3:324" 4]
structure Tenuitvoerlegging where
  uitspraak : Dag
  vereisten : Vereistenstand := .geen
  /-- De dag waarop deze termijn vervalt, als dat na de uitspraak is, zoals alimentatie voor een latere maand. -/
  vervaldag : Option Dag := none
  aantasting : Option Uitspraakaantasting := none
  /-- Lid 3: te betalen per jaar of kortere termijn. -/
  periodiek : Bool := false
  /-- Lid 4: bij rente, boete, dwangsom of een andere bijkomende veroordeling de laatste dag van de hoofdveroordeling. -/
  hoofdveroordelingTot : Option Dag := none
  /-- Lid 1 van art. 3:325 met 3:323 lid 3: de dag waarop een hypotheek aan de verbintenis is verbonden. -/
  hypotheekVerbonden : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 3:324 lid 1 en 3: twintig jaar, bij periodieke betalingen vijf. -/
@[artikel "3:324" 1, artikel "3:324" 3]
def Tenuitvoerlegging.jaren (t : Tenuitvoerlegging) : Nat := if t.periodiek then 5 else 20

/-- Art. 3:324 lid 1: de dag waarna de termijn begint: de uitspraak, of de latere dag waarop de vereisten zijn vervuld; `none` zolang dat niet zo is. Leeskeuze: dat een later bedrag vervalt, telt als zo'n vereiste. Anders was alimentatie voor 2030 uit een uitspraak van 2020 al verjaard voordat zij opeisbaar werd. Andere lezing: de tekst rekent ook dan vanaf de uitspraak. -/
@[artikel "3:324" 1, artikel "3:324" 3]
def Tenuitvoerlegging.begint (t : Tenuitvoerlegging) : Option Dag :=
  let vanaf := max t.uitspraak (t.vervaldag.getD t.uitspraak)
  match t.vereisten with
  | .geen => some vanaf
  | .nogNietVervuld => none
  | .vervuld d => some (max vanaf d)

/-- De laatste dag van een termijn die na `begin_` begint. Lid 4 begrenst het gewone einde door dat van de hoofdveroordeling, "behoudens stuiting of verlenging"; die komen dus daarna (art. 3:325 lid 1 met 3:319–3:321). -/
@[artikel "3:324" 4, artikel "3:325" 1]
def Tenuitvoerlegging.eindeVanaf (t : Tenuitvoerlegging) (stuitingen : List Stuiting) (verlengingen : List Verlenging) (begin_ : Dag) : Option Dag :=
  let gewoon := termijnEinde begin_ t.jaren
  verjaringMetHypotheek (t.hoofdveroordelingTot.elim gewoon (min gewoon)) t.jaren t.hypotheekVerbonden stuitingen verlengingen

/-- Art. 3:324 lid 2 met lid 4: vervalt de grens van de hoofdveroordeling voor de termijn die na het geding begint? Alleen als die grens dan al voorbij is, en de bijkomende veroordeling toen het geding begon door eigen stuiting of verlenging al langer liep. Anders was haar nieuwe termijn om voordat zij begon.
Ligt de grens later, dan geldt zij gewoon, "behoudens stuiting of verlenging". Leeskeuze: een stuiting of verlengingsgrond van na het begin van het geding telt hiervoor niet. Een hypotheek is geen stuiting of verlenging en telt ook niet. -/
@[artikel "3:324" 4]
def Tenuitvoerlegging.grensDoorbroken (t : Tenuitvoerlegging) (stuitingen : List Stuiting) (verlengingen : List Verlenging) (begin_ gedingBegonnen nieuwBegin : Dag) : Bool := t.hoofdveroordelingTot.any fun grens => decide (grens < nieuwBegin) &&
  (({ t with hypotheekVerbonden := none } : Tenuitvoerlegging).eindeVanaf (stuitingen.filter (·.op ≤ gedingBegonnen)) (verlengingen.filter (·.van ≤ gedingBegonnen)) begin_).all (grens < ·)

/-- Art. 3:324 en 3:325 lid 1: de laatste dag waarop de uitspraak ten uitvoer kan worden gelegd, met stuiting en verlenging; `none`: er loopt (nog) geen termijn. Een aantasting van voor de voltooiing laat de termijn "eerst" na het geding beginnen (lid 2), en niet voordat de vereisten van lid 1 zijn vervuld. Een aantasting van daarna verandert niets. Wanneer lid 4 de termijn na het geding niet meer begrenst, zegt `Tenuitvoerlegging.grensDoorbroken`. -/
@[artikel "3:324" 1, artikel "3:324" 2, artikel "3:324" 3, artikel "3:324" 4, artikel "3:325" 1]
def Tenuitvoerlegging.laatsteDag (t : Tenuitvoerlegging) (stuitingen : List Stuiting := []) (verlengingen : List Verlenging := []) : Option Dag :=
  let zonder := t.begint.bind (t.eindeVanaf stuitingen verlengingen)
  match t.aantasting with
  | none => zonder
  | some a => if isVerjaard zonder a.ingesteld then zonder else t.begint.bind fun b => a.geeindigd.bind fun g =>
      (if t.grensDoorbroken stuitingen verlengingen b a.ingesteld (max b g) then { t with hoofdveroordelingTot := none } else t).eindeVanaf stuitingen verlengingen (max b g)

/-- Of een daad van tenuitvoerlegging op tijd aan de wederpartij is meegedeeld (art. 3:325 lid 2 onder c). -/
@[artikel "3:325" 2]
structure Executiemededeling where
  /-- De dag van de mededeling; `none` als die uitbleef. -/
  op : Option Dag
  /-- De laatste dag die de wet voor de mededeling geeft; `none` als de wet geen tijd voorschrijft. -/
  uiterlijk : Option Dag := none
  /-- Zij gebeurde met bekwame spoed. Dat telt alleen als de wet geen tijd voorschrijft. -/
  bekwameSpoed : Bool := false
  deriving DecidableEq, Repr

@[artikel "3:325" 2]
def Executiemededeling.tijdig (m : Executiemededeling) : Bool := m.op.any fun d => m.uiterlijk.elim m.bekwameSpoed (decide <| d ≤ ·)

/-- Wat de verjaring van art. 3:324 stuit (art. 3:325 lid 2). -/
@[artikel "3:325" 2]
inductive StuitingTenuitvoerlegging where
  /-- a -/
  | betekeningOfSchriftelijkeAanmaning
  /-- b -/
  | erkenning
  /-- c -/
  | tenuitvoerlegging (mededeling : Executiemededeling)
  deriving DecidableEq, Repr

/-- Art. 3:325 lid 2: het gevolg van zo'n stuiting; `Tenuitvoerlegging.laatsteDag` rekent haar door. -/
@[artikel "3:325" 2]
def StuitingTenuitvoerlegging.gevolg (op : Dag) : StuitingTenuitvoerlegging → Stuitingsgevolg
  | .betekeningOfSchriftelijkeAanmaning | .erkenning => .nieuweTermijn op
  | .tenuitvoerlegging m => if m.tijdig then .nieuweTermijn op else .geen

/-- **Een ongemelde daad van executie stuit de verjaring niet.** Schrijft de wet een termijn voor, dan is een mededeling daarna te laat, hoe vlot ook; zonder zo'n termijn beslist bekwame spoed. Erkenning en een schriftelijke aanmaning werken meteen. -/
theorem art3_325_executieMoetGemeld (d : Dag) (s : Bool) : let g (m : Executiemededeling) := (StuitingTenuitvoerlegging.tenuitvoerlegging m).gevolg d
    g { op := none, bekwameSpoed := s } = .geen ∧ g { op := some 8, uiterlijk := some 8, bekwameSpoed := s } = .nieuweTermijn d ∧ g { op := some 9, uiterlijk := some 8, bekwameSpoed := s } = .geen ∧
    g { op := some 9, bekwameSpoed := true } = .nieuweTermijn d ∧ g { op := some 9, bekwameSpoed := false } = .geen ∧
    StuitingTenuitvoerlegging.erkenning.gevolg d = .nieuweTermijn d ∧ StuitingTenuitvoerlegging.betekeningOfSchriftelijkeAanmaning.gevolg d = .nieuweTermijn d := by
  simp [StuitingTenuitvoerlegging.gevolg, Executiemededeling.tijdig]

/-- **Zolang niet is voldaan aan een vereiste dat de winnaar niet in de hand heeft, loopt er geen termijn** (art. 3:324 lid 1). Uitspraak van 1 maart 2004: zonder vereisten tot 2024, vervuld in 2006 tot 2026. -/
theorem art3_324_lid1_vereisten : let t (v : Vereistenstand) := Tenuitvoerlegging.laatsteDag { uitspraak := Datum.nr ⟨2004, 3, 1⟩, vereisten := v }
    t .geen = some (Datum.nr ⟨2024, 3, 1⟩) ∧ t .nogNietVervuld = none ∧ t (.vervuld (Datum.nr ⟨2006, 3, 1⟩)) = some (Datum.nr ⟨2026, 3, 1⟩) ∧ t (.vervuld (Datum.nr ⟨2003, 3, 1⟩)) = some (Datum.nr ⟨2024, 3, 1⟩) := by decide +kernel

/-- **Een rechtsmiddel telt alleen als het voor de voltooiing is ingesteld** (art. 3:324 lid 2). Uitspraak van 1 maart 2000. Loopt het geding nog, dan loopt er geen termijn; eindigde het op 1 maart 2012, dan is het 2032, en is een vereiste pas in 2015 vervuld, dan 2035. Een eis van 2 maart 2020 komt een dag te laat, tenzij de verjaring was gestuit. -/
theorem art3_324_lid2_aantasting : let u : Tenuitvoerlegging := { uitspraak := Datum.nr ⟨2000, 3, 1⟩ }; let eind := some (Datum.nr ⟨2012, 3, 1⟩); let op := Datum.nr ⟨2010, 3, 1⟩
    let laat : Tenuitvoerlegging := { u with aantasting := some ⟨Datum.nr ⟨2020, 3, 2⟩, some (Datum.nr ⟨2023, 3, 1⟩)⟩ }; let brief := Datum.nr ⟨2019, 3, 1⟩
    ({ u with aantasting := some ⟨op, none⟩ } : Tenuitvoerlegging).laatsteDag = none ∧ ({ u with aantasting := some ⟨op, eind⟩ } : Tenuitvoerlegging).laatsteDag = some (Datum.nr ⟨2032, 3, 1⟩) ∧
    ({ u with aantasting := some ⟨op, eind⟩, vereisten := .vervuld (Datum.nr ⟨2015, 3, 1⟩) } : Tenuitvoerlegging).laatsteDag = some (Datum.nr ⟨2035, 3, 1⟩) ∧ ({ u with aantasting := some ⟨op, eind⟩, vereisten := .nogNietVervuld } : Tenuitvoerlegging).laatsteDag = none ∧
    laat.laatsteDag = some (Datum.nr ⟨2020, 3, 1⟩) ∧ ({ u with aantasting := some ⟨Datum.nr ⟨2020, 3, 1⟩, some (Datum.nr ⟨2023, 3, 1⟩)⟩ } : Tenuitvoerlegging).laatsteDag = some (Datum.nr ⟨2043, 3, 1⟩) ∧
    laat.laatsteDag [⟨brief, StuitingTenuitvoerlegging.erkenning.gevolg brief⟩] = some (Datum.nr ⟨2043, 3, 1⟩) := by decide +kernel

/-- **Alimentatie voor 2030 is niet al in 2025 verjaard** (art. 3:324 lid 3, met de leeskeuze bij `Tenuitvoerlegging.begint`). Uitspraak van 1 maart 2020: wat meteen moest worden betaald, verjaart na 1 maart 2025, de termijn van 1 maart 2030 na 1 maart 2035. -/
theorem art3_324_lid3_latereTermijn : let t (v : Option Dag) := Tenuitvoerlegging.laatsteDag { uitspraak := Datum.nr ⟨2020, 3, 1⟩, periodiek := true, vervaldag := v }
    t none = some (Datum.nr ⟨2025, 3, 1⟩) ∧ t (some (Datum.nr ⟨2030, 3, 1⟩)) = some (Datum.nr ⟨2035, 3, 1⟩) ∧ t (some (Datum.nr ⟨2019, 3, 1⟩)) = some (Datum.nr ⟨2025, 3, 1⟩) := by decide +kernel

/-- **Een dwangsom verjaart mee met de hoofdveroordeling, tenzij hij zelf is gestuit** (art. 3:324 lid 4). De hoofdveroordeling verjaart hier na 1 maart 2015. -/
theorem art3_324_lid4_dwangsom : let t (tot : Datum) : Tenuitvoerlegging := { uitspraak := Datum.nr ⟨2000, 3, 1⟩, hoofdveroordelingTot := some tot.nr }; let brief := Datum.nr ⟨2014, 6, 1⟩
    (t ⟨2015, 3, 1⟩).laatsteDag = some (Datum.nr ⟨2015, 3, 1⟩) ∧ (t ⟨2025, 3, 1⟩).laatsteDag = some (Datum.nr ⟨2020, 3, 1⟩) ∧
    (t ⟨2015, 3, 1⟩).laatsteDag [⟨brief, StuitingTenuitvoerlegging.betekeningOfSchriftelijkeAanmaning.gevolg brief⟩] = some (Datum.nr ⟨2019, 6, 1⟩) := by decide +kernel

/-- **Na een tijdige aantasting is er altijd de volle termijn vanaf het einde van het geding** (art. 3:324 lid 2), als lid 4 geen grens stelt of die grens is vervallen (`Tenuitvoerlegging.grensDoorbroken`). -/
theorem art3_324_lid2_volleTermijn (t : Tenuitvoerlegging) (ss : List Stuiting) (vs : List Verlenging) (a : Uitspraakaantasting) (b g e : Dag) (ha : t.aantasting = some a) (hb : t.begint = some b) (hg : a.geeindigd = some g)
    (hop : isVerjaard (t.eindeVanaf ss vs b) a.ingesteld = false) (hd : t.hoofdveroordelingTot = none ∨ t.grensDoorbroken ss vs b a.ingesteld (max b g) = true) (he : t.laatsteDag ss vs = some e) : termijnEinde (max b g) t.jaren ≤ e := by
  have vol (u : Tenuitvoerlegging) (hu : u.hoofdveroordelingTot = none) (x : Dag) (h : u.eindeVanaf ss vs x = some e) : termijnEinde x u.jaren ≤ e := by
    simp only [Tenuitvoerlegging.eindeVanaf, hu, Option.elim] at h
    exact verjaringMetHypotheek_nietKorter _ _ _ _ _ _ h
  simp only [Tenuitvoerlegging.laatsteDag, ha, hb, hg, Option.bind_some, hop, Bool.false_eq_true, ite_false] at he
  split at he
  · exact vol { t with hoofdveroordelingTot := none } rfl _ he
  · rename_i hn
    exact vol t (hd.resolve_right hn) _ he

/-- **Een gestuite dwangsom is niet verjaard voordat haar termijn na het geding begint** (art. 3:324 lid 2 en 4). Uitspraak van 1 maart 2000, de hoofdveroordeling verjaart na 1 maart 2015. Een aanmaning van 1 juni 2014 geeft tijd tot 1 juni 2019; wordt de veroordeling in 2016 aangevochten tot 1 juni 2022, dan is het 2042. Een huwelijk tot eind 2014 doet hetzelfde.
Zonder eigen stuiting of verlenging blijft de grens van 2015 gelden, en een hypotheek doorbreekt haar niet. -/
theorem art3_324_lid4_naAantasting : let t (van tot : Datum) : Tenuitvoerlegging := { uitspraak := Datum.nr ⟨2000, 3, 1⟩, hoofdveroordelingTot := some (Datum.nr ⟨2015, 3, 1⟩), aantasting := some ⟨van.nr, some tot.nr⟩ }
    let op := Datum.nr ⟨2014, 6, 1⟩; let brief : List Stuiting := [⟨op, StuitingTenuitvoerlegging.betekeningOfSchriftelijkeAanmaning.gevolg op⟩]; let laat := t ⟨2016, 6, 1⟩ ⟨2022, 6, 1⟩
    laat.laatsteDag brief = some (Datum.nr ⟨2042, 6, 1⟩) ∧ laat.laatsteDag = some (Datum.nr ⟨2015, 3, 1⟩) ∧ (t ⟨2010, 3, 1⟩ ⟨2012, 3, 1⟩).laatsteDag = some (Datum.nr ⟨2015, 3, 1⟩) ∧
    (t ⟨2015, 5, 1⟩ ⟨2022, 6, 1⟩).laatsteDag [] [{ grond := .echtgenotenOfPartners, van := Datum.nr ⟨2005, 1, 1⟩, tot := some (Datum.nr ⟨2014, 12, 1⟩) }] = some (Datum.nr ⟨2042, 6, 1⟩) ∧
    ({ laat with hypotheekVerbonden := some (Datum.nr ⟨2001, 3, 1⟩) } : Tenuitvoerlegging).laatsteDag = some (Datum.nr ⟨2021, 3, 1⟩) := by decide +kernel

/-- **Een brief van na het geding heft de grens van de hoofdveroordeling niet op** (art. 3:324 lid 2 en 4). Zelfde uitspraak, aangevochten van 2010 tot 2012: de nieuwe termijn eindigt met de hoofdveroordeling op 1 maart 2015, een aanmaning van 1 juni 2014 geeft vijf jaar en een huwelijk tot 1 december 2014 zes maanden.
Eindigt het geding in 2022, dan helpt de aanmaning van 2014 alleen als het geding daarna begon; op dezelfde dag is genoeg. Is het geding uit voordat de grens voorbij is, dan blijft zij gelden, en zonder stuiting of verlenging ook. -/
theorem art3_324_lid4_grensBlijft : let t (van tot : Datum) : Tenuitvoerlegging := { uitspraak := Datum.nr ⟨2000, 3, 1⟩, hoofdveroordelingTot := some (Datum.nr ⟨2015, 3, 1⟩), aantasting := some ⟨van.nr, some tot.nr⟩ }
    let op := Datum.nr ⟨2014, 6, 1⟩; let brief : List Stuiting := [⟨op, StuitingTenuitvoerlegging.betekeningOfSchriftelijkeAanmaning.gevolg op⟩]
    let huwelijk (van : Datum) : List Verlenging := [{ grond := .echtgenotenOfPartners, van := van.nr, tot := some (Datum.nr ⟨2014, 12, 1⟩) }]
    (t ⟨2010, 3, 1⟩ ⟨2012, 3, 1⟩).laatsteDag brief = some (Datum.nr ⟨2019, 6, 1⟩) ∧ (t ⟨2010, 3, 1⟩ ⟨2012, 3, 1⟩).laatsteDag [] (huwelijk ⟨2005, 1, 1⟩) = some (Datum.nr ⟨2015, 6, 1⟩) ∧
    (t ⟨2014, 5, 31⟩ ⟨2022, 6, 1⟩).laatsteDag brief = some (Datum.nr ⟨2019, 6, 1⟩) ∧ (t ⟨2014, 6, 1⟩ ⟨2022, 6, 1⟩).laatsteDag brief = some (Datum.nr ⟨2042, 6, 1⟩) ∧
    (t ⟨2014, 5, 31⟩ ⟨2022, 6, 1⟩).laatsteDag [] (huwelijk ⟨2014, 6, 1⟩) = some (Datum.nr ⟨2015, 6, 1⟩) ∧ (t ⟨2014, 6, 1⟩ ⟨2022, 6, 1⟩).laatsteDag [] (huwelijk ⟨2014, 6, 1⟩) = some (Datum.nr ⟨2042, 6, 1⟩) ∧
    (t ⟨2014, 7, 1⟩ ⟨2015, 3, 1⟩).laatsteDag brief = some (Datum.nr ⟨2019, 6, 1⟩) ∧ (t ⟨2014, 7, 1⟩ ⟨2015, 3, 2⟩).laatsteDag brief = some (Datum.nr ⟨2035, 3, 2⟩) ∧ (t ⟨2014, 7, 1⟩ ⟨2022, 6, 1⟩).laatsteDag = some (Datum.nr ⟨2015, 3, 1⟩) := by decide +kernel

/-- **Een hypotheek maakt de tijd voor een gestuite dwangsom niet korter** (art. 3:323 lid 3 en 3:324 lid 4). Aanmaning van 1 juni 2014, aangevochten van 2018 tot 1 juni 2022: met en zonder hypotheek is het 1 juni 2042. -/
theorem art3_324_lid4_metHypotheek : let t (h : Option Dag) : Tenuitvoerlegging := { uitspraak := Datum.nr ⟨2000, 3, 1⟩, hoofdveroordelingTot := some (Datum.nr ⟨2015, 3, 1⟩), aantasting := some ⟨Datum.nr ⟨2018, 6, 1⟩, some (Datum.nr ⟨2022, 6, 1⟩)⟩, hypotheekVerbonden := h }
    let op := Datum.nr ⟨2014, 6, 1⟩; let brief : List Stuiting := [⟨op, StuitingTenuitvoerlegging.betekeningOfSchriftelijkeAanmaning.gevolg op⟩]
    (t none).laatsteDag brief = some (Datum.nr ⟨2042, 6, 1⟩) ∧ (t (some (Datum.nr ⟨2001, 3, 1⟩))).laatsteDag brief = some (Datum.nr ⟨2042, 6, 1⟩) := by decide +kernel

/-- **Wat voor een vordering geldt, geldt ook voor een vonnis** (art. 3:325 lid 1). Vonnis van 1 maart 2004. Een aanmaning in 2022 geeft vijf jaar en geen twintig (3:319), een huwelijk houdt de verjaring tegen (3:320 en 3:321), afstand vooraf bindt niet (3:322), na de voltooiing vervalt de hypotheek, en een periodiek bedrag met een hypotheek van 1 maart 2004 houdt twintig jaar, maar een hypotheek van 2010 komt te laat (3:323). -/
theorem art3_325_lid1_overeenkomstig : let v : Tenuitvoerlegging := { uitspraak := Datum.nr ⟨2004, 3, 1⟩ }; let brief := Datum.nr ⟨2022, 6, 1⟩; let voltooid := Datum.nr ⟨2024, 3, 2⟩
    v.laatsteDag [⟨brief, StuitingTenuitvoerlegging.betekeningOfSchriftelijkeAanmaning.gevolg brief⟩] = some (Datum.nr ⟨2027, 6, 1⟩) ∧
    v.laatsteDag [] [{ grond := .echtgenotenOfPartners, van := Datum.nr ⟨2000, 1, 1⟩ }] = none ∧ v.laatsteDag [] [{ grond := .echtgenotenOfPartners, van := Datum.nr ⟨2000, 1, 1⟩, tot := some (Datum.nr ⟨2024, 1, 1⟩) }] = some (Datum.nr ⟨2024, 7, 1⟩) ∧
    art3_322_afgewezen (isVerjaard v.laatsteDag voltooid) true (some (Datum.nr ⟨2023, 1, 1⟩)) voltooid = true ∧ art3_322_afgewezen (isVerjaard v.laatsteDag voltooid) true (some voltooid) voltooid = false ∧
    art3_323_zekerheidUitwinbaar (isVerjaard v.laatsteDag voltooid) .hypotheek = false ∧ art3_323_zekerheidUitwinbaar (isVerjaard v.laatsteDag (Datum.nr ⟨2024, 3, 1⟩)) .hypotheek = true ∧
    ({ v with periodiek := true, hypotheekVerbonden := some (Datum.nr ⟨2004, 3, 1⟩) } : Tenuitvoerlegging).laatsteDag = some (Datum.nr ⟨2024, 3, 1⟩) ∧
    ({ v with periodiek := true, hypotheekVerbonden := some (Datum.nr ⟨2010, 3, 1⟩) } : Tenuitvoerlegging).laatsteDag = some (Datum.nr ⟨2009, 3, 1⟩) := by decide +kernel

/-- **Winnen maakt de termijn langer, behalve voor alimentatie en huur**: de vordering tot betaling verjaart na vijf jaar, het vonnis na twintig, maar maandbedragen in een vonnis weer na vijf. -/
theorem art3_324_vonnis (d : Dag) : (Vordering.nakomingOvereenkomst d).laatsteDag = some (termijnEinde d 5) ∧ Tenuitvoerlegging.laatsteDag { uitspraak := d } = some (termijnEinde d 20) ∧
    Tenuitvoerlegging.laatsteDag { uitspraak := d, periodiek := true } = some (termijnEinde d 5) := by
  simp [Tenuitvoerlegging.laatsteDag, Tenuitvoerlegging.begint, Tenuitvoerlegging.eindeVanaf, Tenuitvoerlegging.jaren, verjaringMetHypotheek, art3_323_lid3_laatsteDag, nietVoor, verjaringMet, verlengMet]
  rfl

vereist WetboekVanBurgerlijkeRechtsvordering art "1052" lid 5 voor Eisafloop.gevolg omdat "art. 3:316 lid 4 onder a: het scheidsgerecht verklaart zich onbevoegd"
vereist WetboekVanBurgerlijkeRechtsvordering art "1022" lid 1 voor Eisafloop.gevolg omdat "art. 3:316 lid 4 onder b: de rechter verklaart zich onbevoegd wegens arbitrage"
vereist WetboekVanBurgerlijkeRechtsvordering art "1067" voor Eisafloop.gevolg omdat "art. 3:316 lid 4 onder b: na vernietiging van het arbitrale vonnis blijft de arbitrageovereenkomst van kracht"
vereist WetboekVanBurgerlijkeRechtsvordering art "1074d" voor Eisafloop.gevolg omdat "art. 3:316 lid 4 onder b: de rechter bij arbitrage buiten Nederland"

end Wetgeving.BurgerlijkWetboek
