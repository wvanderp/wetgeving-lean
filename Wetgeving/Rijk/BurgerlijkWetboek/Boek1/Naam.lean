import Basis.Verwijzing
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H01.Begrippen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Afstamming
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.LatereVermeldingen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Minderjarigheid

/-!
# Burgerlijk Wetboek Boek 1, titel 2: het recht op de naam (art. 1:4–1:8)

Bron: BWBR0002656, toestand 5 juli 2025 (`BWBR0002656_2025-07-05_0.xml`).
<https://wetten.overheid.nl/BWBR0002656/2025-07-05>

De naam van de partner gebruiken (art. 1:9) staat in `Boek1/Naamgebruik.lean`. De naamskeuze is die van na 1 januari 2024: ouders
kunnen ook beide namen geven.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Voornamen (art. 1:4) -/

/-- Art. 1:4 lid 2: de ambtenaar weigert ongepaste voornamen, en geslachtsnamen die niet ook als voornaam gebruikelijk zijn. -/
@[artikel "1:4" 2]
def art1_4_weigeren (ongepast isGeslachtsnaam ookGebruikelijkeVoornaam : Bool) : Bool :=
  ongepast || (isGeslachtsnaam && !ookGebruikelijkeVoornaam)

/-- Een voornaam die de aangever opgeeft. -/
@[artikel "1:4" 2]
structure Voornaam where
  naam : String
  ongepast : Bool := false
  /-- Hij stemt overeen met een bestaande geslachtsnaam. -/
  isGeslachtsnaam : Bool := false
  ookGebruikelijkeVoornaam : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:4 lid 2: weigert de ambtenaar deze voornaam? -/
@[artikel "1:4" 2]
def Voornaam.geweigerd (v : Voornaam) : Bool := art1_4_weigeren v.ongepast v.isGeslachtsnaam v.ookGebruikelijkeVoornaam

/-- Art. 1:4 lid 1 en 3: de voornamen in de geboorteakte. `opgegeven`: ook de namen waarmee de aangever een geweigerde naam vervangt. Blijft er
niets over, dan geeft de ambtenaar er zelf "een of meer" (`eerste`, `meer`). De tweede waarde zegt of de akte dat laatste vermeldt. -/
@[artikel "1:4" 1, artikel "1:4" 3]
def art1_4_voornamen (opgegeven : List Voornaam) (eerste : String) (meer : List String := []) : List String × Bool :=
  match (opgegeven.filter (!·.geweigerd)).map (·.naam) with
  | [] => (eerste :: meer, true)
  | ns => (ns, false)

/-- **Niemand blijft zonder voornaam.** -/
theorem art1_4_nooitZonder (o : List Voornaam) (e : String) (m : List String) : (art1_4_voornamen o e m).1 ≠ [] := by
  unfold art1_4_voornamen; split <;> simp_all

/-- **De ambtenaar kiest alleen zelf een naam als er geen is opgegeven of alle zijn geweigerd.** -/
theorem art1_4_lid3_ambtshalve (o : List Voornaam) (e : String) (m : List String) :
    (art1_4_voornamen o e m).2 = true ↔ ∀ v ∈ o, v.geweigerd = true := by
  unfold art1_4_voornamen; split
  · rename_i h; simpa using h
  · rename_i h; simp only [Bool.false_eq_true, false_iff]; intro a; apply h; simpa using a

/-- **Jansen mag niet als voornaam, Thomas wel**, al heten er ook families Thomas. -/
theorem art1_4_lid2_geslachtsnaam :
    let jansen : Voornaam := { naam := "Jansen", isGeslachtsnaam := true }
    let thomas : Voornaam := { naam := "Thomas", isGeslachtsnaam := true, ookGebruikelijkeVoornaam := true }
    art1_4_voornamen [jansen, thomas] "Jan" = (["Thomas"], false) ∧ art1_4_voornamen [jansen] "Jan" = (["Jan"], true) ∧
      art1_4_voornamen [{ thomas with ongepast := true }] "Jan" = (["Jan"], true) := by decide

/-- Wie om een naam verzoekt (art. 1:4 lid 4 en 1:7 lid 1). -/
@[artikel "1:4" 4, artikel "1:7" 1]
inductive Naamverzoeker where
  | persoonZelf
  | wettelijkeVertegenwoordiger
  | ander
  deriving DecidableEq, Repr

/-- Art. 1:4 lid 4: een wijziging van de voornamen. -/
@[artikel "1:4" 4]
structure Voornamenwijziging where
  door : Naamverzoeker
  /-- De nieuwe voornamen die de rechtbank gelast; `none`: afgewezen. -/
  gelast : Option (List String)
  beschikking : Dag
  /-- De dag waarop de latere vermelding aan de geboorteakte is toegevoegd. -/
  vermeld : Option Dag := none
  deriving DecidableEq, Repr

/-- Lid 4, eerste zin: gelast door de rechtbank, op verzoek van de betrokkene of zijn wettelijke vertegenwoordiger. -/
@[artikel "1:4" 4]
def Voornamenwijziging.toegewezen (w : Voornamenwijziging) : Bool := w.door != .ander && w.gelast.isSome

/-- Lid 4, tweede zin: op `op` mag de ambtenaar de beschikking vermelden, en aan welke akte ("overeenkomstig artikel 20a, eerste lid"). -/
@[artikel "1:4" 4, artikel "1:20" 1, artikel "1:20a" 1]
def Voornamenwijziging.vermelden (w : Voornamenwijziging) (op : Dag) : Option Moederakte :=
  let v := LatereVermelding.uitspraakNaamOfAfstamming
  if w.toegewezen && v.uitspraakRijp w.beschikking op false then some v.akte else none

/-- Lid 1 en 4: de voornamen op een dag. "De wijziging geschiedt doordat" de latere vermelding wordt toegevoegd, dus niet al door de beschikking, en "overeenkomstig artikel 20a, eerste
lid", dus op een dag waarop de ambtenaar haar mocht vermelden. Gekozen lezing: een te vroege vermelding werkt nooit, ook niet als de drie maanden later om zijn; de ambtenaar moet haar dan opnieuw
toevoegen. Andere lezing: zij werkt vanaf de dag dat de drie maanden om zijn. -/
@[artikel "1:4" 1, artikel "1:4" 4]
def Voornamenwijziging.voornamen (w : Voornamenwijziging) (inAkte : List String) (op : Dag) : List String :=
  if w.vermeld.any fun dag => decide (dag ≤ op) && (w.vermelden dag).isSome then w.gelast.getD inAkte else inAkte

/-- **Zolang de ambtenaar de beschikking niet heeft vermeld, houd je je oude voornamen**, en wat een buitenstaander verzoekt, verandert niets. De
vermelding komt bij de geboorteakte. -/
theorem art1_4_lid4_pasNaVermelding (w : Voornamenwijziging) (oud : List String) (op : Dag) :
    ({ w with vermeld := none } : Voornamenwijziging).voornamen oud op = oud ∧ ({ w with door := .ander } : Voornamenwijziging).voornamen oud op = oud ∧
      ({ w with door := .ander } : Voornamenwijziging).vermelden op = none ∧ (∀ a, w.vermelden op = some a → a = .geboorteakte) := by
  refine ⟨by simp [Voornamenwijziging.voornamen], by simp [Voornamenwijziging.voornamen, Voornamenwijziging.vermelden, Voornamenwijziging.toegewezen],
    by simp [Voornamenwijziging.vermelden, Voornamenwijziging.toegewezen], fun a h => ?_⟩
  simp only [Voornamenwijziging.vermelden] at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

/-- **Tussen de beschikking en de nieuwe naam zitten ten minste drie maanden** (art. 1:20 lid 1): op een dag waarop iemand anders heet dan in de akte stond, is de beschikking zo oud. -/
theorem art1_4_lid4_drieMaanden (w : Voornamenwijziging) (oud : List String) (op : Dag) (h : w.voornamen oud op ≠ oud) :
    Kalender.maandenLater w.beschikking 3 ≤ op := by
  unfold Voornamenwijziging.voornamen at h
  split at h
  · rename_i hv
    cases hd : w.vermeld with
    | none => simp [hd] at hv
    | some dag =>
      simp only [hd, Option.any_some, Bool.and_eq_true, decide_eq_true_eq, Voornamenwijziging.vermelden, LatereVermelding.uitspraakRijp] at hv
      obtain ⟨h1, h2⟩ := hv
      split at h2
      · rename_i h3; exact Nat.le_trans h3.2 h1
      · cases h2
  · exact absurd rfl h

/-- **Een beschikking van 15 januari verandert de naam op zijn vroegst op 15 april.** Een vermelding die daags na de beschikking al is toegevoegd, telt niet, ook jaren later niet. -/
theorem art1_4_lid4_eersteDag :
    let w : Voornamenwijziging := { door := .persoonZelf, gelast := some ["Sam"], beschikking := Datum.nr ⟨2026, 1, 15⟩, vermeld := some (Datum.nr ⟨2026, 4, 15⟩) }
    w.vermelden (Datum.nr ⟨2026, 4, 14⟩) = none ∧ w.vermelden (Datum.nr ⟨2026, 4, 15⟩) = some .geboorteakte ∧
      w.voornamen ["Kim"] (Datum.nr ⟨2026, 4, 14⟩) = ["Kim"] ∧ w.voornamen ["Kim"] (Datum.nr ⟨2026, 4, 15⟩) = ["Sam"] ∧
      { w with vermeld := some (Datum.nr ⟨2026, 1, 16⟩) }.voornamen ["Kim"] (Datum.nr ⟨2026, 1, 16⟩) = ["Kim"] ∧
      { w with vermeld := some (Datum.nr ⟨2026, 1, 16⟩) }.voornamen ["Kim"] (Datum.nr ⟨2030, 1, 1⟩) = ["Kim"] := by decide +kernel

/-- Wat er over een geboorte buiten Nederland is. -/
@[artikel "1:4" 4]
inductive Buitenlandsgeboortestuk where
  /-- Een geboorteakte volgens de plaatselijke voorschriften (art. 1:25). -/
  | geboorteakte
  /-- Een akte of uitspraak van art. 1:25g lid 1; `strijdMetOpenbareOrde` staat inschrijving in de weg. -/
  | gelijkwaardig (strijdMetOpenbareOrde : Bool)
  | geen
  deriving DecidableEq, Repr

/-- Wat de rechtbank dan ambtshalve toevoegt (art. 1:4 lid 4, derde zin). -/
@[artikel "1:4" 4]
inductive Geboortelast where
  | lastTotInschrijving
  /-- De beschikking van art. 1:25c, waarin de geboortegegevens worden vastgesteld. -/
  | vaststelling
  deriving DecidableEq, Repr

/-- Art. 1:4 lid 4, derde zin: wijzigt de rechtbank de voornamen (`w`) van een buiten Nederland geboren persoon, dan geeft zij "voor zoveel nodig ambtshalve"
een last tot inschrijving of de beschikking van art. 1:25c. Niet nodig is dat als er al een akte in de Nederlandse registers staat. De wijziging vraagt een
latere vermelding, dus ook een vreemdeling valt onder art. 1:25 en 1:25c. -/
@[artikel "1:4" 4, artikel "1:25" 2, artikel "1:25c" 1, artikel "1:25g" 1]
def art1_4_lid4_ambtshalve (w : Voornamenwijziging) (buitenNederlandGeboren alIngeschreven : Bool) (stuk : Buitenlandsgeboortestuk) (b : Aktebetrokkene) (dag : Dag) : Option Geboortelast :=
  let b := { b with latereVermeldingNodig := true }
  if !w.toegewezen || !buitenNederlandGeboren || alIngeschreven then none
  else
    let ingeschreven := match stuk with
      | .geboorteakte => b.inschrijven true dag
      | .gelijkwaardig strijd => art1_25g_inschrijven true b dag strijd
      | .geen => false
    if ingeschreven then some .lastTotInschrijving
    else if art1_25c_vaststellen (stuk == .geboorteakte) b dag then some .vaststelling else none

/-- **Een vreemdeling zonder geboorteakte die zijn voornaam wijzigt, krijgt er een in Den Haag bij.** Met een buitenlandse akte wordt die ingeschreven, en
wie al in de registers staat, heeft niets nodig. Wijst de rechtbank het verzoek af, dan gelast zij niets. -/
theorem art1_4_lid4_buitenland (w : Voornamenwijziging) (h : w.toegewezen = true) (b : Aktebetrokkene) (dag : Dag) (s : Buitenlandsgeboortestuk) (x y : Bool) :
    art1_4_lid4_ambtshalve w true false .geen b dag = some .vaststelling ∧ art1_4_lid4_ambtshalve w true false .geboorteakte b dag = some .lastTotInschrijving ∧
      art1_4_lid4_ambtshalve w true false (.gelijkwaardig false) b dag = some .lastTotInschrijving ∧
      art1_4_lid4_ambtshalve w true false (.gelijkwaardig true) b dag = some .vaststelling ∧
      art1_4_lid4_ambtshalve w true true s b dag = none ∧ art1_4_lid4_ambtshalve w false false s b dag = none ∧
      art1_4_lid4_ambtshalve { w with gelast := none } x y s b dag = none := by
  have h' : ({ w with gelast := none } : Voornamenwijziging).toegewezen = false := by simp [Voornamenwijziging.toegewezen]
  simp [h, h', art1_4_lid4_ambtshalve, Aktebetrokkene.inschrijven, art1_25g_inschrijven, art1_25c_vaststellen]

/-! ## De geslachtsnaam van een kind (art. 1:5) -/

/-- Een geslachtsnaam: een of twee delen. Een naam die van oudsher uit meer woorden bestaat, is hier één deel; twee delen betekent een
combinatie van namen van ouders in de zin van lid 14. -/
abbrev Geslachtsnaam := List String

/-- Lid 14: een combinatie neemt van elke kant hoogstens één deel. Gekozen lezing: heten beide ouders Smit, dan mag het kind Smit Smit heten; het lid
sluit dat niet uit. -/
@[artikel "1:5" 14]
def combinatie (a b k : Geslachtsnaam) : Bool :=
  match k with
  | [x, y] => (a.contains x && b.contains y) || (b.contains x && a.contains y)
  | _ => false

/-- **In een combinatie zit van elke ouder een naam, en geen naam van een derde.** -/
theorem art1_5_lid14_vanElkeKant (a b k : Geslachtsnaam) (h : combinatie a b k = true) :
    (∃ x ∈ k, x ∈ a) ∧ (∃ y ∈ k, y ∈ b) ∧ ∀ z ∈ k, z ∈ a ∨ z ∈ b := by
  unfold combinatie at h
  split at h
  · simp only [Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2]
  · cases h

/-- Hoe de familierechtelijke betrekking met de ouders ontstaat. -/
@[artikel "1:5" 1, artikel "1:5" 2, artikel "1:5" 3, artikel "1:5" 4, artikel "1:5" 6]
inductive Naamgeval where
  /-- Lid 1: alleen een moeder. -/
  | eenOuder
  /-- Lid 2, eerste tot en met vijfde zin: erkenning, ook van een ongeboren kind (derde zin). -/
  | erkenning
  /-- Lid 2, zesde zin: gerechtelijke vaststelling van het vaderschap. -/
  | vaststelling
  /-- Lid 3, eerste zin: adoptie door gehuwden van verschillend geslacht. -/
  | adoptieGehuwdManVrouw
  /-- Lid 3, tweede zin: adoptie door ongehuwden of door gehuwden van hetzelfde geslacht. -/
  | adoptieOverig
  /-- Lid 3, derde zin: adoptie door één persoon. -/
  | adoptieAlleen
  /-- Lid 3, vierde zin: adoptie door de partner van een ouder. -/
  | partneradoptie
  /-- Lid 4 en 5 onder a: geboorte met twee ouders. -/
  | geboorteTweeOuders
  /-- Lid 4 en 5 onder b: gezamenlijk gezag van rechtswege met een partner die geen ouder is (art. 1:253sa). -/
  | gezagArt253sa
  /-- Lid 6: de hertrouwde moeder ontkent het ouderschap van haar overleden partner (`Geboortesituatie.naamgevalLid6`). -/
  | ontkenningHertrouwd
  deriving DecidableEq, Repr

/-- Hoe een kind naast de moeder een tweede ouder krijgt, buiten adoptie. -/
@[artikel "1:5" 2, artikel "1:5" 4]
inductive Tweedeouderweg where
  | geboorte
  | erkenning (kindOngeboren : Bool)
  | vaststelling
  deriving DecidableEq, Repr

/-- Lid 2 en 4: welke naamregel bij die weg hoort. Lid 2, derde zin: erkenning van een ongeboren kind valt onder lid 2, ook al heeft het kind bij de
geboorte dan al twee ouders. -/
@[artikel "1:5" 2, artikel "1:5" 4]
def Tweedeouderweg.naamgeval : Tweedeouderweg → Naamgeval
  | .geboorte => .geboorteTweeOuders
  | .erkenning _ => .erkenning
  | .vaststelling => .vaststelling

/-- Lid 6: de moeder ontkent na de geboorte het ouderschap van haar overleden partner (art. 1:198 lid 2 en 1:199 onder b), en zij had zowel bij de
geboorte (`g.partner`) als bij de ontkenning een nieuwe echtgenoot of partner. Anders `none`: dan zegt lid 6 niets. -/
@[artikel "1:5" 6]
def Geboortesituatie.naamgevalLid6 (g : Geboortesituatie) (nieuweBandBijOntkenning : Bool) : Option Naamgeval :=
  if g.partner.isSome && nieuweBandBijOntkenning && g.overledenPartner.any (fun o => g.overledeneIsOuder { o with verklaring := none } &&
      o.uitgesloten g.geboren && o.verklaring.any (decide <| g.geboren ≤ ·)) then some .ontkenningHertrouwd else none

/-- **Wie bij de ontkenning alweer gescheiden is, kan niet met de nieuwe man een naam kiezen**; ook niet wie pas na de geboorte hertrouwde. -/
theorem art1_5_lid6_tweeMomenten :
    let g : Geboortesituatie :=
      { geboren := Datum.nr ⟨2024, 1, 1⟩, partner := some .man,
        overledenPartner := some ⟨.man, Datum.nr ⟨2023, 8, 1⟩, true, some (Datum.nr ⟨2024, 2, 9⟩)⟩ }
    g.naamgevalLid6 true = some .ontkenningHertrouwd ∧ g.naamgevalLid6 false = none ∧ { g with partner := none }.naamgevalLid6 true = none ∧
      { g with overledenPartner := some ⟨.man, Datum.nr ⟨2023, 8, 1⟩, true, none⟩ }.naamgevalLid6 true = none := by decide +kernel

/-- **Lid 6 geldt alleen als de moeder "na de geboorte" ontkent, en die ontkenning ook werkt.** Een ontkenning op de geboortedag zelf telt; een van tijdens de zwangerschap niet, en ook niet een van
wie tot het overlijden met haar man samenleefde. Zonder overleden partner is er niets te ontkennen. -/
theorem art1_5_lid6_naGeboorte :
    let g (o : Option OverledenPartner) : Geboortesituatie := { geboren := Datum.nr ⟨2024, 1, 1⟩, partner := some .man, overledenPartner := o }
    let man (gescheiden : Bool) (verklaring : Datum) : Option OverledenPartner := some ⟨.man, Datum.nr ⟨2023, 8, 1⟩, gescheiden, some (Datum.nr verklaring)⟩
    (g (man true ⟨2024, 1, 1⟩)).naamgevalLid6 true = some .ontkenningHertrouwd ∧ (g (man true ⟨2023, 12, 1⟩)).naamgevalLid6 true = none ∧
      (g (man false ⟨2024, 2, 9⟩)).naamgevalLid6 true = none ∧ (g none).naamgevalLid6 true = none := by decide +kernel

/-- Is het adoptie? Dan mag ook de eigen naam van het kind in de keuze. -/
def Naamgeval.adoptie : Naamgeval → Bool
  | .adoptieGehuwdManVrouw | .adoptieOverig | .adoptieAlleen | .partneradoptie => true
  | _ => false

/-- De namen waaruit gekozen wordt. -/
structure Naambronnen where
  /-- Naam van de moeder uit wie het kind is geboren, of van de enige of eerste (adoptief)ouder. -/
  moeder : Geslachtsnaam
  /-- Naam van de vader; lid 13 stelt de moeder die het kind niet heeft gebaard met hem gelijk. Bij lid 4 b en lid 6 de partner. -/
  vader : Geslachtsnaam
  /-- De naam die het kind al had. -/
  oorspronkelijk : Geslachtsnaam := []
  deriving DecidableEq, Repr

/-- De naam als niemand iets kiest. Lid 2, 3 en 5: bij geboorte met twee ouders en bij adoptie door man en vrouw die getrouwd zijn die van de
vader; bij erkenning die van de moeder; bij adoptie door één persoon die van de adoptant. -/
@[artikel "1:5" 1, artikel "1:5" 2, artikel "1:5" 3, artikel "1:5" 5, artikel "1:5" 6, artikel "1:5" 13]
def Naamgeval.zonderKeuze (n : Naambronnen) : Naamgeval → Geslachtsnaam
  | .eenOuder | .erkenning | .vaststelling | .gezagArt253sa | .adoptieAlleen => n.moeder
  | .adoptieGehuwdManVrouw | .geboorteTweeOuders | .ontkenningHertrouwd => n.vader
  | .adoptieOverig | .partneradoptie => n.oorspronkelijk

/-- Lid 2–4, 6 en 14: de namen die gekozen mogen worden. Wie alleen adopteert, kiest uit zijn eigen naam (`moeder`) en die van het kind; een tweede ouder is er niet. -/
@[artikel "1:5" 2, artikel "1:5" 3, artikel "1:5" 4, artikel "1:5" 6, artikel "1:5" 14]
def Naamgeval.keuzeToegestaan (n : Naambronnen) (g : Naamgeval) (k : Geslachtsnaam) : Bool :=
  g != .eenOuder &&
    (k == n.moeder || (g != .adoptieAlleen && (k == n.vader || combinatie n.moeder n.vader k)) ||
      (g.adoptie && (k == n.oorspronkelijk || combinatie n.moeder n.oorspronkelijk k ||
        (g != .adoptieAlleen && combinatie n.vader n.oorspronkelijk k))))

/-- Lid 14: heten beide ouders Smit, dan sluit de tekst Smit Smit niet uit, en ook niet Smit alleen. -/
@[artikel "1:5" 14]
theorem art1_5_lid14_zelfdeNaam :
    Naamgeval.geboorteTweeOuders.keuzeToegestaan ⟨["Smit"], ["Smit"], []⟩ ["Smit", "Smit"] = true ∧
      Naamgeval.geboorteTweeOuders.keuzeToegestaan ⟨["Smit"], ["Smit"], []⟩ ["Smit"] = true := by decide

/-! ### Wanneer, door wie en hoe wordt gekozen -/

/-- Wanneer de verklaring wordt afgelegd. -/
@[artikel "1:5" 2, artikel "1:5" 3, artikel "1:5" 4, artikel "1:5" 6]
inductive Keuzemoment where
  /-- Lid 4: vóór de aangifte van de geboorte. -/
  | voorAangifte
  /-- Lid 4: ter gelegenheid van de aangifte. -/
  | aangifte
  | erkenning
  | vaststelling
  /-- Lid 2, vierde zin: ter gelegenheid van de voltrekking van het huwelijk of de registratie van het partnerschap van de ouders. -/
  | huwelijkOfPartnerschap
  | adoptie
  | ontkenning
  /-- Elk ander moment, zoals een week na de aangifte. -/
  | anders
  deriving DecidableEq, Repr

/-- Lid 2, 3, 4, 5 en 6: op dit moment kunnen de ouders in dit geval kiezen. Gekozen lezing: alsnog kiezen bij het huwelijk (lid 2, vierde zin) kan na
een erkenning; de zin staat vóór de gerechtelijke vaststelling. Andere lezing: ook daarna, want de zin spreekt van "hun kind" zonder beperking. -/
@[artikel "1:5" 2, artikel "1:5" 3, artikel "1:5" 4, artikel "1:5" 5, artikel "1:5" 6]
def Naamgeval.keuzemoment : Naamgeval → Keuzemoment → Bool
  | .eenOuder, _ => false
  | .erkenning, m => m == .erkenning || m == .huwelijkOfPartnerschap
  | .vaststelling, m => m == .vaststelling
  | .adoptieGehuwdManVrouw, m | .adoptieOverig, m | .adoptieAlleen, m | .partneradoptie, m => m == .adoptie
  | .geboorteTweeOuders, m | .gezagArt253sa, m => m == .voorAangifte || m == .aangifte
  | .ontkenningHertrouwd, m => m == .ontkenning

/-- **Bij één ouder valt er nooit iets te kiezen, en op een moment dat de wet niet noemt ook niet.** Met twee ouders of adoptanten is er altijd een moment. -/
theorem art1_5_keuzemoment_ooit (g : Naamgeval) :
    g.keuzemoment .anders = false ∧ ((∃ m, g.keuzemoment m = true) ↔ g ≠ .eenOuder) := by
  refine ⟨by cases g <;> rfl, ⟨fun ⟨m, h⟩ e => (by subst e; cases h), fun h => ?_⟩⟩
  cases g
  case eenOuder => exact absurd rfl h
  case erkenning => exact ⟨.erkenning, rfl⟩
  case vaststelling => exact ⟨.vaststelling, rfl⟩
  case geboorteTweeOuders => exact ⟨.aangifte, rfl⟩
  case gezagArt253sa => exact ⟨.aangifte, rfl⟩
  case ontkenningHertrouwd => exact ⟨.ontkenning, rfl⟩
  all_goals exact ⟨.adoptie, rfl⟩

/-- Een verklaring welke naam het kind zal hebben. -/
@[artikel "1:5" 2, artikel "1:5" 4]
structure Naamskeuze where
  naam : Geslachtsnaam
  moment : Keuzemoment
  deriving DecidableEq, Repr

/-- Lid 9: hoe het staat met de ouder die niet meeverklaart. -/
@[artikel "1:5" 9]
structure Andereouder where
  /-- Overleden "voorafgaand aan het tijdstip waarop de naamskeuze uiterlijk moet zijn gedaan". -/
  overleden : Bool := false
  /-- Onder curatele wegens zijn "lichamelijke of geestelijke toestand", dus niet wegens drank of drugs. -/
  curateleWegensToestand : Bool := false
  mentorschap : Bool := false
  deriving DecidableEq, Repr

/-- Lid 9: een ouder verklaart alleen als de naamskeuze nog niet is gedaan (`gekozen`) en de ander is overleden, wegens zijn toestand onder curatele staat
of een mentor heeft. "Hetzelfde geldt" neemt de eis dat nog niet is gekozen mee naar curatele en mentorschap. Gekozen lezing: "de ouders" omvat hier ook de partner die volgens
lid 4 of 6 meekiest; letterlijk is die geen ouder. -/
@[artikel "1:5" 9]
def art1_5_lid9_alleen (gekozen : Bool) (ander : Andereouder) : Bool :=
  !gekozen && (ander.overleden || ander.curateleWegensToestand || ander.mentorschap)

/-- Een stuk waarin de verklaring komt te staan. -/
@[artikel "1:5" 2, artikel "1:5" 3, artikel "1:5" 4, artikel "1:5" 6, artikel "1:5" 7]
inductive Naamstuk where
  | akteVanErkenning
  | akteVanNaamskeuze
  | rechterlijkeUitspraak
  /-- De geboorteakte, of bij een levenloos geboren kind de akte van art. 1:19i lid 1. -/
  | standakte (s : Standakte)
  deriving DecidableEq, Repr

/-- Lid 2, 3, 4 en 6, en lid 8, laatste zin: welke stukken de verklaring van de ouders vermelden. -/
@[artikel "1:5" 2, artikel "1:5" 3, artikel "1:5" 4, artikel "1:5" 6, artikel "1:5" 8]
def Keuzemoment.stukken (levenloos : Bool := false) : Keuzemoment → List Naamstuk
  | .voorAangifte => .akteVanNaamskeuze :: if levenloos then [.standakte .levenloosGeboren] else []
  | .aangifte => [.standakte (if levenloos then .levenloosGeboren else .geboorte)]
  | .erkenning => [.akteVanErkenning]
  | .vaststelling | .adoptie => [.rechterlijkeUitspraak]
  | .huwelijkOfPartnerschap | .ontkenning => [.akteVanNaamskeuze]
  | .anders => []

/-- **Een eigen akte van naamskeuze is er alleen als er geen ander stuk is dat de keuze kan dragen**: vóór de aangifte, bij een huwelijk en bij een ontkenning. Zij komt
als latere vermelding op de geboorteakte (art. 1:20a lid 1). Bij een levenloos geboren kind staat de keuze in de akte die art. 1:19i daarvoor geeft. -/
theorem art1_5_akteVanNaamskeuze (m : Keuzemoment) :
    (m.stukken.contains .akteVanNaamskeuze = true ↔ m = .voorAangifte ∨ m = .huwelijkOfPartnerschap ∨ m = .ontkenning) ∧
      LatereVermelding.naamskeuze.akte = .geboorteakte ∧
      (∀ a ∈ art1_19i_akten false false, (Keuzemoment.voorAangifte.stukken true).contains (.standakte a) = true ∧
        Keuzemoment.aangifte.stukken true = [.standakte a]) := by
  cases m <;> decide

/-- Voor wie een verklaring wordt afgelegd. -/
@[artikel "1:5" 4, artikel "1:5" 7]
inductive Naamautoriteit where
  | ambtenaar
  | notaris
  | rechter
  deriving DecidableEq, Repr

/-- Lid 4, laatste zin: een verklaring die niet bij de aangifte wordt afgelegd, "kan ten overstaan van iedere ambtenaar", ook in een andere gemeente. -/
@[artikel "1:5" 4]
def Keuzemoment.iedereAmbtenaar (m : Keuzemoment) : Bool := Naamgeval.geboorteTweeOuders.keuzemoment m && m != .aangifte

/-- Lid 7: voor wie een kind van zestien zelf verklaart, en welk stuk dat vermeldt. Leeg als het kind niet zelf verklaart: dan ontstaat er geen betrekking met een tweede ouder, of ontstaat
die al bij de geboorte. -/
@[artikel "1:5" 7]
def Naamgeval.kindVerklaart : Naamgeval → List Naamautoriteit × List Naamstuk
  | .erkenning => ([.ambtenaar, .notaris], Keuzemoment.erkenning.stukken)
  | .vaststelling => ([.rechter], Keuzemoment.vaststelling.stukken)
  | .adoptieGehuwdManVrouw | .adoptieOverig | .partneradoptie => ([.rechter], Keuzemoment.adoptie.stukken)
  | .eenOuder | .adoptieAlleen | .geboorteTweeOuders | .gezagArt253sa | .ontkenningHertrouwd => ([], [])

/-- **Een kind van zestien kan bij een erkenning naar de notaris, bij een adoptie moet het naar de rechter**; de ouders kunnen vóór de geboorte bij elke gemeente terecht,
maar bij de aangifte alleen bij die van de akte. Bij een geboorte verklaart het kind niets, en een partner die geen ouder is, geeft het ook geen keuze. -/
theorem art1_5_vanWie :
    Naamgeval.erkenning.kindVerklaart = ([.ambtenaar, .notaris], [.akteVanErkenning]) ∧
      Naamgeval.partneradoptie.kindVerklaart = ([.rechter], [.rechterlijkeUitspraak]) ∧ Naamgeval.vaststelling.kindVerklaart = ([.rechter], [.rechterlijkeUitspraak]) ∧
      Keuzemoment.voorAangifte.iedereAmbtenaar = true ∧ Keuzemoment.aangifte.iedereAmbtenaar = false ∧
      ([Naamgeval.eenOuder, .adoptieAlleen, .geboorteTweeOuders, .gezagArt253sa, .ontkenningHertrouwd].all fun g => g.kindVerklaart == ([], [])) = true := by decide

/-- Lid 5, eerste zin: bij een keuze vóór of bij de aangifte heeft het kind de naam "vanaf de geboorte". Lid 2, vierde zin: bij het huwelijk "voortaan". Voor de andere
momenten zegt art. 1:5 het niet (`none`). -/
@[artikel "1:5" 2, artikel "1:5" 5]
def Keuzemoment.werktVanaf (geboren verklaring : Dag) : Keuzemoment → Option Dag
  | .voorAangifte | .aangifte => some geboren
  | .huwelijkOfPartnerschap => some (max geboren verklaring)
  | _ => none

/-- **Kiezen de ouders bij de aangifte, dan heeft het kind nooit anders geheten; kiezen zij pas bij hun huwelijk, dan wel.** -/
theorem art1_5_lid5_vanafGeboorte (geboren verklaring : Dag) (h : geboren < verklaring) :
    Keuzemoment.aangifte.werktVanaf geboren verklaring = some geboren ∧ Keuzemoment.voorAangifte.werktVanaf geboren verklaring = some geboren ∧
      Keuzemoment.huwelijkOfPartnerschap.werktVanaf geboren verklaring = some verklaring := by
  simp [Keuzemoment.werktVanaf, Nat.max_eq_right (Nat.le_of_lt h)]

/-! ### Volgende kinderen (lid 8) -/

/-- Een eerder kind van dezelfde ouders, of over wie dezelfde ouder en dezelfde partner van rechtswege samen het gezag hebben. -/
@[artikel "1:5" 8]
structure Eerderkind where
  naam : Geslachtsnaam
  /-- De oorspronkelijke naam van een geadopteerd kind, als die bij de adoptie is gekozen, los of in een combinatie. Leeg als dat niet is gebeurd, ook als het kind zijn oude naam zonder
  keuze houdt (lid 3, tweede en vierde zin). -/
  gekozenOorspronkelijk : Geslachtsnaam := []
  /-- Levenloos ter wereld gekomen: een keuze geldt "alleen ten aanzien van dit kind". -/
  levenloos : Bool := false
  deriving DecidableEq, Repr

/-- Lid 8: het deel van de naam dat voor volgende kinderen telt. "De gekozen oorspronkelijke geslachtsnaam van het kind werkt niet door", tenzij een van de `ouders` zelf zo
heet (gekozen lezing; letterlijk kent de zin die uitzondering niet). Heeft het kind een combinatie, dan werkt dus de naam van de adoptant door. Een oude naam die het kind zonder keuze
houdt, is niet "gekozen" en werkt wel door. -/
@[artikel "1:5" 8]
def Eerderkind.doorwerkend (e : Eerderkind) (ouders : List String) : Geslachtsnaam :=
  if e.levenloos then [] else e.naam.filter fun x => ouders.contains x || !e.gekozenOorspronkelijk.contains x

/-- Alles wat de naam bepaalt. -/
@[artikel "1:5" 7, artikel "1:5" 8, artikel "1:5" 9]
structure Naamsituatie where
  geval : Naamgeval
  bronnen : Naambronnen
  /-- De gezamenlijke verklaring; bij adoptie door één persoon die van de adoptant. Kozen de ouders al bij de erkenning, dan is dat deze: bij hun huwelijk kunnen zij alleen "alsnog"
  kiezen (lid 2, vierde zin), dus niet opnieuw. -/
  keuzeOuders : Option Naamskeuze := none
  /-- De verklaring van één ouder. Zij telt alleen als lid 9 dat toestaat (`andereOuder`). -/
  keuzeEenOuder : Option Naamskeuze := none
  andereOuder : Andereouder := {}
  /-- Lid 8: de eerdere kinderen, het oudste eerst. -/
  eerdere : List Eerderkind := []
  /-- Lid 8, derde zin: de naam die het kind "blijkens de geboorteakte of krachtens toepasselijk recht" heeft. Alleen van belang als die afwijkt van die van het eerste kind. -/
  afwijkend : Option Geslachtsnaam := none
  /-- Lid 8, derde zin: de ouders verklaren dat dit kind dezelfde naam zal hebben als het eerste. -/
  verklaardZelfdeNaam : Bool := false
  /-- Lid 7: de leeftijd "op het tijdstip van het ontstaan van de familierechtelijke betrekking met beide ouders", niet die bij de verklaring. -/
  leeftijd : Nat := 0
  /-- Lid 7: wat een kind van zestien of ouder zelf verklaart, en wanneer. -/
  keuzeKind : Option Naamskeuze := none
  deriving Repr

/-- De naamdelen van de ouders of adoptanten die in dit geval meedoen. -/
def Naamsituatie.ouderdelen (s : Naamsituatie) : List String :=
  if s.geval == .adoptieAlleen then s.bronnen.moeder else s.bronnen.moeder ++ s.bronnen.vader

/-- Lid 8: de naam die het kind van de eerdere kinderen meekrijgt; `none`: er is geen eerder kind met een naam die doorwerkt. -/
@[artikel "1:5" 8]
def Naamsituatie.naamEerste (s : Naamsituatie) : Option Geslachtsnaam := (s.eerdere.map (·.doorwerkend s.ouderdelen)).find? (!·.isEmpty)

/-- Lid 2–6 en 9: de keuze die telt. Zij is op tijd, noemt een naam die mag (`mag`) en is gezamenlijk, of van één ouder als lid 9 dat toestaat. -/
@[artikel "1:5" 2, artikel "1:5" 3, artikel "1:5" 4, artikel "1:5" 5, artikel "1:5" 6, artikel "1:5" 9]
def Naamsituatie.keuze (s : Naamsituatie) (mag : Geslachtsnaam → Bool) : Option Geslachtsnaam :=
  let telt (k : Naamskeuze) := s.geval.keuzemoment k.moment && mag k.naam
  let samen := s.keuzeOuders.filter telt
  (samen <|> if art1_5_lid9_alleen samen.isSome s.andereOuder then s.keuzeEenOuder.filter telt else none).map (·.naam)

/-- Lid 7: het kind verklaart zelf; de ouders kunnen dan geen naam voor hem kiezen. -/
@[artikel "1:5" 7]
def Naamsituatie.kiestZelf (s : Naamsituatie) : Bool := decide (16 ≤ s.leeftijd) && !s.geval.kindVerklaart.2.isEmpty

/-- Lid 7: de verklaring van het kind die telt. Zij noemt een naam die mag en is afgelegd op het moment van het stuk dat haar moet vermelden, dus bij de erkenning of in de procedure bij de
rechter, en niet later bij het huwelijk van de ouders. -/
@[artikel "1:5" 7]
def Naamsituatie.eigenKeuze (s : Naamsituatie) : Option Geslachtsnaam :=
  if s.kiestZelf then
    (s.keuzeKind.filter fun k => s.geval.keuzemoment k.moment && s.geval.kindVerklaart.2.any k.moment.stukken.contains &&
      s.geval.keuzeToegestaan s.bronnen k.naam).map (·.naam)
  else none

/-- Lid 8, vierde zin: bij adoptie mag in afwijking van het eerste kind steeds de eigen naam van het kind, los of met een naam van een adoptant. Alle kinderen
"met een combinatie van geslachtsnamen" moeten dan "tenminste een zelfde geslachtsnaam van de adoptant" delen; een eerder kind met een enkele naam telt daarvoor niet, en
een eerder kind met een dubbele naam waar geen naam van een adoptant in zit ook niet. -/
@[artikel "1:5" 8]
def Naamsituatie.afwijkendBijAdoptie (s : Naamsituatie) (k : Geslachtsnaam) : Bool :=
  let eigen := s.bronnen.oorspronkelijk
  let combinaties := (s.eerdere.filter (·.naam.length == 2)).map (fun e => (e.doorwerkend s.ouderdelen).filter s.ouderdelen.contains) |>.filter (!·.isEmpty)
  s.geval.adoptie && (k == eigen ||
    ((combinatie s.bronnen.moeder eigen k || (s.geval != .adoptieAlleen && combinatie s.bronnen.vader eigen k)) &&
      k.any fun x => s.ouderdelen.contains x && combinaties.all (·.contains x)))

/-- **Art. 1:5: de geslachtsnaam van het kind.** Een kind van zestien kiest zelf (lid 7), een volgend kind volgt het eerste (lid 8), en anders
geldt een toegestane keuze van de ouders of de naam zonder keuze.

Gekozen lezingen:
- Lid 7 spreekt van een betrekking "met beide ouders" en geldt dus niet bij adoptie door één persoon. Andere lezing: ook dan kiest een kind van zestien zelf, omdat
  lid 7 naar heel lid 3 verwijst.
- Lid 7 zet ook de keuze opzij die de ouders volgens lid 2, vierde zin, bij hun huwelijk doen: "verklaart het zelf". Andere lezing: die zin kent geen uitzondering, dus dan kunnen zij alsnog
  kiezen voor een kind dat bij de erkenning zestien was.
- Verklaart een kind van zestien niets dat telt, dan geldt voor een volgend kind lid 8: het heet zoals het eerste kind. "Onverminderd het zevende lid" laat alleen de verklaring van het kind
  voorgaan. Andere lezing: lid 7 zet lid 8 geheel opzij, en dan geldt de naam zonder keuze.
- Heeft een volgend kind "blijkens de geboorteakte" al een andere naam (`afwijkend`), dan houdt het die tot de ouders verklaren dat het heet zoals het eerste kind. Dat geldt ook voor de naam
  van de moeder die een kind voor zijn erkenning had, en de verklaring kan ook voor een kind van zestien dat zelf niets verklaart. Andere lezing: de zin ziet niet op de naam van voor de
  erkenning, en dan volgt het kind het eerste vanzelf.
- Is voor het eerste, geadopteerde kind alleen zijn oude naam gekozen, dan mogen de ouders voor het volgende kind weer kiezen: hun eigen naam is nog niet bepaald. Andere lezing: dan
  geldt de naam zonder keuze, omdat lid 8 de keuze alleen voor "hun eerste kind" geeft. -/
@[artikel "1:5"]
def Naamsituatie.naam (s : Naamsituatie) : Geslachtsnaam :=
  let standaard := s.geval.zonderKeuze s.bronnen
  let ouders (mag : Geslachtsnaam → Bool) := if s.kiestZelf then none else s.keuze mag
  if s.geval == .eenOuder then standaard
  else s.eigenKeuze.getD <| match s.naamEerste with
    | some e => (ouders s.afwijkendBijAdoptie).getD (if s.verklaardZelfdeNaam then e else s.afwijkend.getD e)
    | none => (ouders (s.geval.keuzeToegestaan s.bronnen)).getD standaard

/-- **Wie te laat kiest, kiest niet**: een verklaring op een ander moment dan de wet noemt, verandert de naam niet. -/
theorem art1_5_lid5_teLaat (s : Naamsituatie) (k : Naamskeuze) (h : s.geval.keuzemoment k.moment = false) :
    ({ s with keuzeOuders := some k } : Naamsituatie).naam = ({ s with keuzeOuders := none } : Naamsituatie).naam := by
  simp only [Naamsituatie.naam, Naamsituatie.naamEerste, Naamsituatie.keuze, Naamsituatie.ouderdelen, Option.filter, h, Bool.false_and, Bool.false_eq_true, ite_false]
  rfl

/-- **Een week na de aangifte is te laat, bij het huwelijk na een erkenning niet.** De Vries is de moeder, Smit de vader. -/
theorem art1_5_momenten :
    let n : Naambronnen := ⟨["De Vries"], ["Smit"], []⟩
    let naam (g : Naamgeval) (k : Geslachtsnaam) (m : Keuzemoment) := ({ geval := g, bronnen := n, keuzeOuders := some ⟨k, m⟩ } : Naamsituatie).naam
    naam .geboorteTweeOuders ["De Vries"] .aangifte = ["De Vries"] ∧ naam .geboorteTweeOuders ["De Vries"] .voorAangifte = ["De Vries"] ∧
      naam .geboorteTweeOuders ["De Vries"] .anders = ["Smit"] ∧ naam .geboorteTweeOuders ["De Vries"] .huwelijkOfPartnerschap = ["Smit"] ∧
      naam .erkenning ["Smit"] .erkenning = ["Smit"] ∧ naam .erkenning ["Smit"] .huwelijkOfPartnerschap = ["Smit"] ∧ naam .erkenning ["Smit"] .anders = ["De Vries"] ∧
      naam .vaststelling ["Smit"] .vaststelling = ["Smit"] ∧ naam .vaststelling ["Smit"] .huwelijkOfPartnerschap = ["De Vries"] := by decide

/-- **Een ouder kan niet in zijn eentje kiezen** zolang de ander leeft en niet onder curatele of mentorschap staat. -/
theorem art1_5_lid9_nietAlleen (s : Naamsituatie) (k : Option Naamskeuze) (h : s.andereOuder = {}) :
    ({ s with keuzeEenOuder := k } : Naamsituatie).naam = ({ s with keuzeEenOuder := none } : Naamsituatie).naam := by
  simp [Naamsituatie.naam, Naamsituatie.naamEerste, Naamsituatie.keuze, Naamsituatie.ouderdelen, art1_5_lid9_alleen, h]
  rfl

/-- **Is de vader overleden, onder curatele of heeft hij een mentor, dan kiest de moeder alleen, maar een keuze die zij al samen deden blijft staan.** -/
theorem art1_5_lid9_gevallen :
    let s : Naamsituatie := { geval := .geboorteTweeOuders, bronnen := ⟨["De Vries"], ["Smit"], []⟩, keuzeEenOuder := some ⟨["De Vries"], .aangifte⟩ }
    s.naam = ["Smit"] ∧ ([{ overleden := true }, { curateleWegensToestand := true }, { mentorschap := true }].all fun (o : Andereouder) =>
        { s with andereOuder := o }.naam == ["De Vries"] &&
          { s with andereOuder := o, keuzeOuders := some ⟨["Smit", "De Vries"], .voorAangifte⟩ }.naam == ["Smit", "De Vries"]) = true := by decide

/-- **Kinderen van dezelfde ouders heten hetzelfde**: buiten adoptie en onder de zestien telt een andere keuze voor het tweede kind niet. `e` is het eerste kind. -/
theorem art1_5_lid8_zelfdeNaam (s : Naamsituatie) (e : Eerderkind) (rest : List Eerderkind) (h : s.eerdere = e :: rest) (hn : e.naam ≠ [])
    (he : e.gekozenOorspronkelijk = []) (hl : e.levenloos = false) (a : s.geval.adoptie = false) (o : s.geval ≠ .eenOuder) (l : s.leeftijd < 16)
    (w : s.afwijkend = none) : s.naam = e.naam := by
  have hf : e.doorwerkend s.ouderdelen = e.naam := by simp [Eerderkind.doorwerkend, he, hl]
  have h1 : s.naamEerste = some e.naam := by simp [Naamsituatie.naamEerste, h, hf, hn]
  have h2 : s.keuze s.afwijkendBijAdoptie = none := by
    simp only [Naamsituatie.keuze, Naamsituatie.afwijkendBijAdoptie, a, Bool.false_and, Bool.and_false]
    cases s.keuzeOuders <;> cases s.keuzeEenOuder <;> simp [Option.filter]
  simp [Naamsituatie.naam, Naamsituatie.eigenKeuze, Naamsituatie.kiestZelf, h1, h2, o, Nat.not_le.2 l, w]

/-- **Een gekozen oude naam van een geadopteerd kind werkt niet door**: werkt van geen eerder kind de naam door, dan is de naam dezelfde als wanneer dit het eerste kind was. -/
theorem art1_5_lid8_werktNietDoor (s : Naamsituatie) (h : ∀ e ∈ s.eerdere, e.doorwerkend s.ouderdelen = []) :
    s.naam = ({ s with eerdere := [] } : Naamsituatie).naam := by
  have h1 : s.naamEerste = none := by
    simp only [Naamsituatie.naamEerste, List.find?_eq_none, List.mem_map]
    rintro _ ⟨e, he, rfl⟩; simp [h e he]
  have h2 : ({ s with eerdere := [] } : Naamsituatie).naamEerste = none := rfl
  simp only [Naamsituatie.naam, h1, h2]
  rfl

/-- **Kozen de adoptanten voor het eerste kind zijn oude naam Jansen, dan werkt Jansen niet door.** De Vries en Smit krijgen daarna zelf een kind (dat heet Smit), of adopteren
Pietersen. Kozen zij de combinatie De Vries Jansen, dan werkt alleen De Vries door. Adopteren zij ongehuwd ook het broertje Jansen, dan houdt dat zijn eigen naam. -/
theorem art1_5_lid8_jansen :
    let zelf : Naamsituatie := { geval := .geboorteTweeOuders, bronnen := ⟨["De Vries"], ["Smit"], []⟩, eerdere := [{ naam := ["Jansen"], gekozenOorspronkelijk := ["Jansen"] }] }
    let adoptie : Naamsituatie := { zelf with geval := .adoptieOverig, bronnen := ⟨["De Vries"], ["Smit"], ["Pietersen"]⟩ }
    zelf.naam = ["Smit"] ∧ adoptie.naam = ["Pietersen"] ∧ { adoptie with geval := .adoptieGehuwdManVrouw }.naam = ["Smit"] ∧
      { zelf with eerdere := [{ naam := ["De Vries", "Jansen"], gekozenOorspronkelijk := ["Jansen"] }] }.naam = ["De Vries"] ∧
      { adoptie with bronnen := ⟨["De Vries"], ["Smit"], ["Jansen"]⟩ }.naam = ["Jansen"] := by decide

/-- **Alleen een gekozen oude naam werkt niet door.** Twee ongehuwden adopteren Jansen en verklaren niets, zodat hij zo blijft heten; hun volgende eigen kind heet dan ook Jansen (lid 8, derde
zin). Hadden zij die naam gekozen, dan mochten zij voor hun eigen kind De Vries of Smit kiezen. Heet een van hen zelf Jansen, dan werkt de naam ook na een keuze door, en kunnen zij geen Smit
meer kiezen. -/
theorem art1_5_lid8_nietGekozen :
    let kind (moeder keuze : String) (eerste : Eerderkind) := (
      { geval := .geboorteTweeOuders, bronnen := ⟨[moeder], ["Smit"], []⟩, eerdere := [eerste],
        keuzeOuders := some ⟨[keuze], .aangifte⟩ } : Naamsituatie).naam
    let gekozen : Eerderkind := { naam := ["Jansen"], gekozenOorspronkelijk := ["Jansen"] }
    kind "De Vries" "De Vries" { naam := ["Jansen"] } = ["Jansen"] ∧ kind "De Vries" "De Vries" gekozen = ["De Vries"] ∧ kind "De Vries" "Smit" gekozen = ["Smit"] ∧
      kind "Jansen" "Smit" gekozen = ["Jansen"] := by decide

/-- **Alleen kinderen met een dubbele naam moeten een naam van een adoptant delen.** Het tweede adoptiekind Pietersen mag Smit Pietersen heten als het eerste Jansen of De Vries heet, maar
niet als het eerste De Vries Jansen heet; dan mag De Vries Pietersen wel. Hield het eerste zijn eigen dubbele naam García López, dan staat die niet in de weg. De eigen naam alleen mag altijd, de naam van de
andere adoptant alleen niet. -/
theorem art1_5_lid8_combinaties :
    let kind (eerste : Eerderkind) (k : Geslachtsnaam) := (
      { geval := .adoptieGehuwdManVrouw, bronnen := ⟨["De Vries"], ["Smit"], ["Pietersen"]⟩,
        eerdere := [eerste], keuzeOuders := some ⟨k, .adoptie⟩ } : Naamsituatie).naam
    let combi : Eerderkind := { naam := ["De Vries", "Jansen"], gekozenOorspronkelijk := ["Jansen"] }
    kind { naam := ["Jansen"], gekozenOorspronkelijk := ["Jansen"] } ["De Vries", "Pietersen"] = ["De Vries", "Pietersen"] ∧
      kind { naam := ["García", "López"] } ["De Vries", "Pietersen"] = ["De Vries", "Pietersen"] ∧
      kind { naam := ["De Vries"] } ["Smit", "Pietersen"] = ["Smit", "Pietersen"] ∧ kind { naam := ["De Vries"] } ["Smit"] = ["De Vries"] ∧
      kind combi ["Smit", "Pietersen"] = ["De Vries"] ∧ kind combi ["De Vries", "Pietersen"] = ["De Vries", "Pietersen"] ∧
      kind combi ["Pietersen"] = ["Pietersen"] ∧ kind combi ["Smit"] = ["De Vries"] := by decide

/-- **Heeft een volgend kind al een andere naam, dan krijgt het die van het eerste pas als de ouders dat verklaren** (lid 8, derde zin). -/
theorem art1_5_lid8_afwijkend :
    let s : Naamsituatie := { geval := .geboorteTweeOuders, bronnen := ⟨["De Vries"], ["Smit"], []⟩, eerdere := [{ naam := ["De Vries"] }], afwijkend := some ["García"] }
    s.naam = ["García"] ∧ { s with verklaardZelfdeNaam := true }.naam = ["De Vries"] ∧ { s with afwijkend := none }.naam = ["De Vries"] := by decide

/-- **Een naamskeuze voor een levenloos geboren kind bindt een volgend kind niet** (lid 8, laatste zin). -/
theorem art1_5_lid8_levenloos (s : Naamsituatie) (e : Eerderkind) (h : e.levenloos = true) :
    ({ s with eerdere := e :: s.eerdere } : Naamsituatie).naam = s.naam := by
  have d (o : List String) : e.doorwerkend o = [] := by simp [Eerderkind.doorwerkend, h]
  have h1 : ({ s with eerdere := e :: s.eerdere } : Naamsituatie).naamEerste = s.naamEerste := by
    simp [Naamsituatie.naamEerste, Naamsituatie.ouderdelen, d]
  have h2 : ({ s with eerdere := e :: s.eerdere } : Naamsituatie).afwijkendBijAdoptie = s.afwijkendBijAdoptie := by
    funext k
    by_cases hl : e.naam.length = 2 <;> simp [Naamsituatie.afwijkendBijAdoptie, Naamsituatie.ouderdelen, d, hl]
  simp only [Naamsituatie.naam, h1, h2]
  rfl

/-- **Namen worden niet langer met elke generatie** (lid 14): uit namen van hoogstens twee delen komt een naam van hoogstens twee delen. -/
theorem art1_5_lid14_hoogstensTwee (n : Naambronnen) (g : Naamgeval) (k : Geslachtsnaam) (m : n.moeder.length ≤ 2) (v : n.vader.length ≤ 2)
    (o : n.oorspronkelijk.length ≤ 2) (h : g.keuzeToegestaan n k = true) : k.length ≤ 2 := by
  have c (a b : Geslachtsnaam) (h : combinatie a b k = true) : k.length ≤ 2 := by
    unfold combinatie at h; split at h <;> simp_all
  simp only [Naamgeval.keuzeToegestaan, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h.2 with (h | ⟨_, h | h⟩) | ⟨_, (h | h) | ⟨_, h⟩⟩
  · exact h ▸ m
  · exact h ▸ v
  · exact c _ _ h
  · exact h ▸ o
  · exact c _ _ h
  · exact c _ _ h

/-- **Zwijgen kiest voor de vader als de ouders getrouwd zijn, en voor de moeder als hij heeft erkend.** Dezelfde ouders, dezelfde stilte, een
andere naam. -/
theorem art1_5_zwijgen (n : Naambronnen) :
    ({ geval := .geboorteTweeOuders, bronnen := n } : Naamsituatie).naam = n.vader ∧
      ({ geval := .erkenning, bronnen := n } : Naamsituatie).naam = n.moeder := ⟨rfl, rfl⟩

/-- **Erkent een man het kind al voor de geboorte, dan heet het bij zwijgen toch naar de moeder** (lid 2, derde zin), niet naar hem zoals bij getrouwde ouders. -/
theorem art1_5_lid2_ongeboren (n : Naambronnen) (b : Bool) :
    ({ geval := (Tweedeouderweg.erkenning b).naamgeval, bronnen := n } : Naamsituatie).naam = n.moeder ∧
      ({ geval := Tweedeouderweg.geboorte.naamgeval, bronnen := n } : Naamsituatie).naam = n.vader := ⟨rfl, rfl⟩

/-- **Wie alleen adopteert, geeft het kind zijn naam tenzij hij iets anders verklaart; adopteren twee ongehuwden, dan houdt het kind zijn eigen naam.** Sinds 1 juli 2025 kan ook de
enige adoptant de oude naam van het kind laten staan. -/
theorem art1_5_lid3_alleen (n : Naambronnen) :
    ({ geval := .adoptieAlleen, bronnen := n } : Naamsituatie).naam = n.moeder ∧
      ({ geval := .adoptieOverig, bronnen := n } : Naamsituatie).naam = n.oorspronkelijk ∧
      ({ geval := .adoptieAlleen, bronnen := n, keuzeOuders := some ⟨n.oorspronkelijk, .adoptie⟩ } : Naamsituatie).naam = n.oorspronkelijk := by
  simp [Naamsituatie.naam, Naamsituatie.eigenKeuze, Naamsituatie.kiestZelf, Naamsituatie.naamEerste, Naamsituatie.keuze, Naamgeval.keuzemoment, Naamgeval.zonderKeuze, Naamgeval.keuzeToegestaan, Naamgeval.adoptie, Option.filter]

/-- **Wie alleen adopteert, kan geen naam van een ander doorgeven, ook niet van een partner die niet mee adopteert.** Alleen zijn eigen naam en die van het kind doen mee, los of samen. -/
theorem art1_5_lid3_geenDerde :
    let n : Naambronnen := ⟨["De Vries"], ["Smit"], ["Jansen"]⟩
    ([["Smit"], ["De Vries", "Smit"], ["Smit", "Jansen"]].any (Naamgeval.adoptieAlleen.keuzeToegestaan n)) = false ∧
      ([["De Vries"], ["Jansen"], ["De Vries", "Jansen"], ["Jansen", "De Vries"]].all (Naamgeval.adoptieAlleen.keuzeToegestaan n)) = true := by decide

/-- **Een kind van zeventien kiest zelf zijn naam als twee mensen het adopteren, maar niet als één persoon dat doet**: lid 7 noemt alleen de betrekking "met beide ouders". -/
theorem art1_5_lid7_eenAdoptant :
    let s : Naamsituatie := { geval := .adoptieGehuwdManVrouw, bronnen := ⟨["De Vries"], ["Smit"], ["Jansen"]⟩, leeftijd := 17, keuzeKind := some ⟨["Jansen"], .adoptie⟩ }
    s.naam = ["Jansen"] ∧ { s with geval := .adoptieAlleen }.naam = ["De Vries"] := by decide

/-- **Vanaf zestien kiest het kind, en niet zijn ouders.** De Vries is de moeder, Smit erkent. Het kind kiest bij de erkenning De Vries Smit; jaren later, bij het huwelijk van zijn ouders, is
te laat. Wat de ouders voor hem kiezen, telt niet, ook niet bij hun huwelijk. Een kind van vijftien krijgt juist de keuze van zijn ouders. -/
theorem art1_5_lid7_zelf :
    let s : Naamsituatie := { geval := .erkenning, bronnen := ⟨["De Vries"], ["Smit"], []⟩, leeftijd := 16, keuzeOuders := some ⟨["Smit"], .erkenning⟩ }
    let k (m : Keuzemoment) : Option Naamskeuze := some ⟨["De Vries", "Smit"], m⟩
    { s with keuzeKind := k .erkenning }.naam = ["De Vries", "Smit"] ∧ { s with keuzeKind := k .huwelijkOfPartnerschap }.naam = ["De Vries"] ∧
      { s with keuzeKind := k .anders }.naam = ["De Vries"] ∧ s.naam = ["De Vries"] ∧ { s with leeftijd := 15, keuzeKind := k .erkenning }.naam = ["Smit"] ∧
      { s with keuzeOuders := some ⟨["Smit"], .huwelijkOfPartnerschap⟩ }.naam = ["De Vries"] ∧
      { s with leeftijd := 15, keuzeOuders := some ⟨["Smit"], .huwelijkOfPartnerschap⟩ }.naam = ["Smit"] := by decide

/-- **Een volgend kind van zestien dat niets verklaart, heet zoals het eerste kind** (lid 8, "onverminderd het zevende lid"); verklaart het zelf iets, dan gaat dat voor. Staat in zijn geboorteakte al
De Vries, dan houdt het die naam tot de ouders verklaren dat het heet zoals het eerste kind. -/
theorem art1_5_lid7_zwijgendVolgendKind :
    let s : Naamsituatie := { geval := .erkenning, bronnen := ⟨["De Vries"], ["Smit"], []⟩, leeftijd := 16, eerdere := [{ naam := ["Smit"] }] }
    s.naam = ["Smit"] ∧ { s with leeftijd := 15 }.naam = ["Smit"] ∧ { s with keuzeKind := some ⟨["De Vries"], .erkenning⟩ }.naam = ["De Vries"] ∧
      { s with leeftijd := 15, keuzeKind := some ⟨["De Vries"], .erkenning⟩ }.naam = ["Smit"] ∧
      ([15, 16].all fun l => { s with leeftijd := l, afwijkend := some ["De Vries"] }.naam == ["De Vries"] &&
        { s with leeftijd := l, afwijkend := some ["De Vries"], verklaardZelfdeNaam := true }.naam == ["Smit"]) = true ∧
      { s with keuzeKind := some ⟨["De Vries"], .erkenning⟩, verklaardZelfdeNaam := true }.naam = ["De Vries"] := by decide

/-- **Van een dubbele naam gaat hoogstens één deel mee in een combinatie** (lid 14). Vader heet Smit Bakker: De Vries Bakker mag, De Vries Smit Bakker niet, en dan geldt zijn hele naam. -/
theorem art1_5_lid14_eenDeel :
    let s (k : Geslachtsnaam) : Naamsituatie := { geval := .geboorteTweeOuders, bronnen := ⟨["De Vries"], ["Smit", "Bakker"], []⟩, keuzeOuders := some ⟨k, .aangifte⟩ }
    (s ["De Vries", "Bakker"]).naam = ["De Vries", "Bakker"] ∧ (s ["De Vries", "Smit", "Bakker"]).naam = ["Smit", "Bakker"] := by decide

/-! ### Naam bij koninklijk besluit, en adeldom (lid 10–12) -/

/-- Waar de geslachtsnaam vandaan komt. -/
@[artikel "1:5" 10, artikel "1:5" 12]
inductive Naambepaling where
  /-- Volgens lid 1–9. -/
  | volgensArt1_5 (s : Naamsituatie)
  /-- Lid 10: vader en moeder onbekend. De ambtenaar neemt een voorlopige voornaam en geslachtsnaam op, tot het koninklijk besluit ze vaststelt (`besluit`: voornamen en geslachtsnaam). -/
  | oudersOnbekend (voorlopigeVoornaam : String) (voorlopig : Geslachtsnaam) (besluit : Option (List String × Geslachtsnaam))
  /-- Lid 12: geboren uit een huwelijk met een lid van het koninklijk huis; een koninklijk besluit bepaalt de naam. -/
  | koninklijkHuis (besluit : Option Geslachtsnaam)
  deriving Repr

vereist WetLidmaatschapKoninklijkHuis voor Naambepaling omdat "art. 1:5 lid 12: wie lid is van het koninklijk huis"

/-- De geslachtsnaam; `none`: het koninklijk besluit van lid 12 is er nog niet. -/
@[artikel "1:5" 10, artikel "1:5" 12]
def Naambepaling.geslachtsnaam : Naambepaling → Option Geslachtsnaam
  | .volgensArt1_5 s => some s.naam
  | .oudersOnbekend _ v b => some ((b.map (·.2)).getD v)
  | .koninklijkHuis b => b

/-- De voornamen: die in de geboorteakte, en bij een vondeling de voorlopige tot het koninklijk besluit (lid 10). -/
@[artikel "1:5" 10]
def Naambepaling.voornamen (inAkte : List String) : Naambepaling → List String
  | .oudersOnbekend v _ b => (b.map (·.1)).getD [v]
  | _ => inAkte

/-- **Een vondeling heeft vanaf de eerste dag een naam, maar pas het koninklijk besluit geeft hem zijn echte.** -/
theorem art1_5_lid10_voorlopig (v : String) (n n' : Geslachtsnaam) (vs a : List String) :
    (Naambepaling.oudersOnbekend v n none).geslachtsnaam = some n ∧ (Naambepaling.oudersOnbekend v n none).voornamen a = [v] ∧
      (Naambepaling.oudersOnbekend v n (some (vs, n'))).geslachtsnaam = some n' ∧ (Naambepaling.oudersOnbekend v n (some (vs, n'))).voornamen a = vs :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Lid 11: verkrijgt een kind "wiens vader van adel is" op grond van lid 2–9 "niet zijn geslachtsnaam", dan gaat de adeldom niet over. `adellijkeVader`: de naam van die vader;
`none`: hij is niet van adel. Lid 1 en een koninklijk besluit vallen buiten lid 11. `false` zegt alleen dat lid 11 niet in de weg staat. **Bij een combinatienaam zegt de tekst niet of dat
"zijn geslachtsnaam" is.** Hier: nee, alleen de hele naam telt; ruim gelezen (`ookDeel`) telt een deel ook. -/
@[artikel "1:5" 11]
def Naambepaling.adeldomGaatNietOver (b : Naambepaling) (adellijkeVader : Option Geslachtsnaam) (ookDeel : Bool := false) : Bool :=
  match b with
  | .volgensArt1_5 s => s.geval != .eenOuder && adellijkeVader.any fun v => !(s.naam == v || (ookDeel && s.naam.any v.contains))
  | _ => false

/-- **Alleen een adellijke vader heeft adeldom die niet kan overgaan, en alleen een naam volgens lid 2–9 houdt haar tegen**, geen koninklijk besluit. -/
theorem art1_5_lid11_voorwaarden (b : Naambepaling) (v : Option Geslachtsnaam) (d : Bool) :
    b.adeldomGaatNietOver none d = false ∧ (∀ k, (Naambepaling.koninklijkHuis k).adeldomGaatNietOver v d = false) := by
  cases b <;> simp [Naambepaling.adeldomGaatNietOver]

/-- **Kiezen de ouders de naam van de moeder, dan erft het kind de titel van zijn vader niet; zwijgen zij, dan wel.** De twee lezingen lopen uiteen bij een combinatienaam, die pas sinds
2024 kan. -/
theorem art1_5_lid11_lezingen :
    let b (k : Option Geslachtsnaam) : Naambepaling := .volgensArt1_5
      { geval := .geboorteTweeOuders, bronnen := ⟨["De Vries"], ["Van Hogendorp"], []⟩,
        keuzeOuders := k.map (⟨·, .aangifte⟩) }
    let vader := some ["Van Hogendorp"]
    (b none).adeldomGaatNietOver vader = false ∧ (b (some ["De Vries"])).adeldomGaatNietOver vader = true ∧ (b (some ["De Vries"])).adeldomGaatNietOver vader true = true ∧
      (b (some ["De Vries", "Van Hogendorp"])).adeldomGaatNietOver vader = true ∧ (b (some ["De Vries", "Van Hogendorp"])).adeldomGaatNietOver vader true = false := by decide

/-! ## Bewijs, wijziging en misbruik (art. 1:6–1:8) -/

open WetboekVanBurgerlijkeRechtsvordering (Bewijskracht)

/-- Art. 1:6: de geboorteakte bewijst de geslachtsnaam dwingend, "ten aanzien van een ieder". Tegenbewijs staat vrij, want de wet sluit het niet uit (art. 151 lid 2
Rv). Uitkomst: de naam waarvan de rechter uitgaat. `ander`: de naam waarvan ander bewijs hem overtuigt; die telt als er geen akte is of als het `tegenbewijs` slaagt. -/
@[artikel "1:6"]
def art1_6_bewezenNaam (akte : Option Geslachtsnaam) (tegenbewijs : Bool) (ander : Option Geslachtsnaam) : Option Geslachtsnaam :=
  match akte with
  | some n => if Bewijskracht.dwingend.aangenomen false tegenbewijs then some n else ander
  | none => ander

/-- **De naam in de geboorteakte staat vast tot het tegendeel is bewezen**: twijfel is niet genoeg, geslaagd tegenbewijs wel. -/
theorem art1_6_tegenbewijs (n : Geslachtsnaam) (a : Option Geslachtsnaam) :
    art1_6_bewezenNaam (some n) false a = some n ∧ art1_6_bewezenNaam (some n) true a = a ∧ art1_6_bewezenNaam none false a = a := by
  simp [art1_6_bewezenNaam, Bewijskracht.aangenomen]

/-- **Art. 1:6 geeft de geslachtsnaam meer bewijskracht dan de rest van de akte**: volgens art. 1:22 lid 3 zou wat de aangever zei, een derde niet binden. -/
theorem art1_6_meerDanArt1_22 (n : Geslachtsnaam) (vrij : Bool) :
    (Aktefeit.overig.kracht (.partijverklaring vrij) .derde).aangenomen false false = false ∧ art1_6_bewezenNaam (some n) false none = some n := by
  cases vrij <;> exact ⟨rfl, rfl⟩

/-- Wat voor naam. -/
@[artikel "1:7" 1, artikel "1:7" 2]
inductive Naamsoort where
  | geslachtsnaam
  | voornamen
  deriving DecidableEq, Repr

/-- Wat de Koning wordt gevraagd. -/
@[artikel "1:7" 1, artikel "1:7" 2]
inductive Naamverzoekdoel where
  | wijziging (van : Naamsoort)
  /-- Lid 2: een naam vaststellen die niet bekend is; `onbekend`: dat is zo. -/
  | vaststelling (van : Naamsoort) (onbekend : Bool)
  deriving DecidableEq, Repr

/-- Lid 5: waarover de algemene maatregel van bestuur gaat. -/
@[artikel "1:7" 5]
inductive Naamregelonderwerp where
  | gronden
  | indieningEnBehandeling
  | verschuldigdRecht
  deriving DecidableEq, Repr

/-- Lid 5: de gronden en het verschuldigde recht gaan alleen over de wijziging van de geslachtsnaam, de indiening en behandeling ook over lid 2. Over een wijziging van voornamen gaat het
lid niet; die valt onder art. 1:4 lid 4. -/
@[artikel "1:7" 5]
def Naamregelonderwerp.geldtVoor : Naamregelonderwerp → Naamverzoekdoel → Bool
  | _, .wijziging soort => soort == .geslachtsnaam
  | o, .vaststelling .. => o == .indieningEnBehandeling

/-- **Voor een nieuwe voornaam bij de rechter gelden geen van deze regels, voor een nieuwe achternaam alle drie**; wie een onbekende naam laat vaststellen, heeft alleen met de wijze van
indiening te maken. -/
theorem art1_7_lid5_waarvoor (o : Naamregelonderwerp) (n : Naamsoort) (b : Bool) :
    o.geldtVoor (.wijziging .voornamen) = false ∧ o.geldtVoor (.wijziging .geslachtsnaam) = true ∧
      (o.geldtVoor (.vaststelling n b) = true ↔ o = .indieningEnBehandeling) := by cases o <;> simp [Naamregelonderwerp.geldtVoor]

/-- Een verzoek aan de Koning. -/
@[artikel "1:7" 1, artikel "1:7" 2, artikel "1:7" 5]
structure Naamverzoek where
  doel : Naamverzoekdoel
  door : Naamverzoeker
  /-- Aan welke regels van de algemene maatregel van bestuur is voldaan (invoer: die staat niet in Lean). -/
  voldaan : Naamregelonderwerp → Bool

/-- Art. 1:7 lid 1, 2 en 5: kan de Koning het verzoek inwilligen? Lid 1: wijziging van de geslachtsnaam, op verzoek van de persoon of zijn wettelijke vertegenwoordiger. Lid 2:
vaststelling van een onbekende geslachtsnaam of voornamen, op verzoek van "hij wiens" naam onbekend is. Gekozen lezing: ook dan kan de wettelijke vertegenwoordiger het verzoek doen. Lid 2
noemt hem niet, maar het gezag omvat de vertegenwoordiging van een minderjarige in burgerlijke handelingen (art. 1:245 lid 4 en 1:337 lid 1), en lid 6 rekent ook bij lid 2 op minderjarigen.
Andere lezing: alleen de persoon zelf. -/
@[artikel "1:7" 1, artikel "1:7" 2, artikel "1:7" 5]
def Naamverzoek.koningKan (v : Naamverzoek) : Bool :=
  v.door != .ander &&
  (match v.doel with
    | .wijziging soort => soort == .geslachtsnaam
    | .vaststelling _ onbekend => onbekend) &&
  [Naamregelonderwerp.gronden, .indieningEnBehandeling, .verschuldigdRecht].all fun o => !o.geldtVoor v.doel || v.voldaan o

/-- **Een buurman kan jouw naam niet laten wijzigen, en voor je voornaam moet je niet bij de Koning zijn** maar bij de rechtbank (art. 1:4 lid 4). -/
theorem art1_7_wie (d : Naamverzoekdoel) (p : Naamverzoeker) (f : Naamregelonderwerp → Bool) :
    ({ doel := d, door := .ander, voldaan := f } : Naamverzoek).koningKan = false ∧ ({ doel := .wijziging .voornamen, door := p, voldaan := f } : Naamverzoek).koningKan = false := by
  cases d <;> simp [Naamverzoek.koningKan]

/-- **Wie geen bekende naam heeft, hoeft geen grond te noemen en niet te betalen; wie zijn naam wil veranderen wel.** Voor een vondeling kan de voogd om een naam vragen. -/
theorem art1_7_lid5_gronden :
    let alleenIndiening : Naamregelonderwerp → Bool := (· == .indieningEnBehandeling)
    let kan (d : Naamverzoekdoel) (p : Naamverzoeker) (f : Naamregelonderwerp → Bool) := ({ doel := d, door := p, voldaan := f } : Naamverzoek).koningKan
    kan (.vaststelling .voornamen true) .persoonZelf alleenIndiening = true ∧ kan (.vaststelling .geslachtsnaam false) .persoonZelf alleenIndiening = false ∧
      kan (.vaststelling .geslachtsnaam true) .wettelijkeVertegenwoordiger alleenIndiening = true ∧
      kan (.wijziging .geslachtsnaam) .wettelijkeVertegenwoordiger (fun _ => true) = true ∧ kan (.wijziging .geslachtsnaam) .persoonZelf (· != .gronden) = false ∧
      kan (.wijziging .geslachtsnaam) .persoonZelf (· != .verschuldigdRecht) = false ∧ kan (.vaststelling .voornamen true) .persoonZelf (fun _ => false) = false := by decide

/-- Art. 1:7 lid 3: een wijziging of vaststelling "heeft geen invloed op" de geslachtsnaam van kinderen "die voor de datum van het besluit meerderjarig zijn geworden of die niet onder zijn gezag staan". Wie op de
dag zelf achttien wordt, valt niet onder de eerste groep, maar staat dan niet meer onder gezag (art. 1:245 lid 1). `false` zegt alleen dat lid 3 niet in de weg staat, niet dat het kind meegaat: het kan de naam van de andere ouder dragen. -/
@[artikel "1:7" 3]
def art1_7_lid3_geenInvloed (geboren besluit : Datum) (onderZijnGezag : Bool) (eerderMeerderjarigVerklaard : Bool := false) : Bool :=
  !art1_233_minderjarig geboren (Kalender.datumVan (besluit.nr - 1)) eerderMeerderjarigVerklaard || !onderZijnGezag

/-- **Een kind dat de dag voor het besluit achttien werd, houdt zijn oude naam, en een kind onder andermans gezag ook.** Voor wie op de dag zelf achttien wordt, beslist het gezag. -/
theorem art1_7_lid3_achttien :
    art1_7_lid3_geenInvloed ⟨2010, 6, 1⟩ ⟨2028, 6, 2⟩ true = true ∧ art1_7_lid3_geenInvloed ⟨2010, 6, 1⟩ ⟨2028, 6, 1⟩ true = false ∧
      art1_7_lid3_geenInvloed ⟨2010, 6, 1⟩ ⟨2020, 6, 1⟩ false = true ∧ art1_7_lid3_geenInvloed ⟨2010, 6, 1⟩ ⟨2027, 6, 1⟩ true true = true := by decide +kernel

/-- Art. 1:7 lid 4: een naam van de Koning (`vanDeKoning`) "blijft in stand niettegenstaande een latere erkenning of een gerechtelijke vaststelling van het ouderschap". `s`: de betrekking
die na het besluit ontstaat. Een adoptie noemt het lid niet; dan geldt art. 1:5 lid 3. Gekozen lezing: na zo'n erkenning kunnen de ouders ook bij hun huwelijk niet meer kiezen (art. 1:5 lid 2,
vierde zin), want die keuze bouwt op de erkenning voort. Andere lezing: dat kan wel, omdat lid 4 het huwelijk niet noemt. -/
@[artikel "1:7" 4, artikel "1:5"]
def art1_7_lid4_naam (vanDeKoning : Option Geslachtsnaam) (s : Naamsituatie) : Geslachtsnaam :=
  if s.geval == .erkenning || s.geval == .vaststelling then vanDeKoning.getD s.naam else s.naam

/-- **Heeft de Koning de naam gewijzigd, dan kunnen de ouders bij een latere erkenning of vaststelling niet meer kiezen**, wat art. 1:5 ook zou geven, en ook niet als zij daarna trouwen. -/
theorem art1_7_lid4_erkenning (k : Geslachtsnaam) (s : Naamsituatie) (h : s.geval = .erkenning ∨ s.geval = .vaststelling) :
    art1_7_lid4_naam (some k) s = k ∧ art1_7_lid4_naam none s = s.naam := by
  rcases h with h | h <;> simp [art1_7_lid4_naam, h]

/-- **Een adoptie verandert ook een naam van de Koning.** Het kind heet Koning bij koninklijk besluit; adopteren de echtgenoten De Vries en Smit het zonder iets te verklaren, dan heet het
Smit. -/
theorem art1_7_lid4_adoptie :
    let s : Naamsituatie := { geval := .adoptieGehuwdManVrouw, bronnen := ⟨["De Vries"], ["Smit"], ["Koning"]⟩ }
    art1_7_lid4_naam (some ["Koning"]) s = ["Smit"] ∧ art1_7_lid4_naam (some ["Koning"]) { s with geval := .erkenning } = ["Koning"] := by decide

/-- Art. 1:7 lid 6: wie het voornemen tot inwilliging hoort. -/
@[artikel "1:7" 6]
inductive Naamvoornemenontvanger where
  | verzoeker
  /-- Degene wiens geslachtsnaam is verzocht. -/
  | naamgever
  | ouders
  /-- Degene aan wie de minderjarige zijn huidige naam rechtstreeks ontleent. -/
  | huidigeNaamgever
  deriving DecidableEq, Repr

/-- Art. 1:7 lid 6: wie bericht krijgt van het voornemen een verzoek van lid 1 of 2 in te willigen (`doel`). De ouders alleen "indien het verzoek op de geslachtsnaam van een minderjarige
betrekking heeft", en de huidige naamgever alleen als van die naam "wijziging is verzocht". Voornamen wijzigt de Koning niet, en een naam die wel bekend is, stelt hij niet vast; dan is er geen
voornemen tot inwilliging. -/
@[artikel "1:7" 6]
def Naamvoornemenontvanger.krijgtBericht (doel : Naamverzoekdoel) (minderjarig : Bool) (o : Naamvoornemenontvanger) : Bool :=
  match doel with
  | .wijziging .geslachtsnaam => o == .verzoeker || o == .naamgever || minderjarig
  | .vaststelling .geslachtsnaam onbekend => onbekend && (o == .verzoeker || o == .naamgever || (o == .ouders && minderjarig))
  | .vaststelling .voornamen onbekend => onbekend && o == .verzoeker
  | .wijziging .voornamen => false

/-- **Krijgt een kind een andere achternaam, dan horen ook zijn ouders het, en degene wiens naam het nu draagt.** Bij een volwassene hoort alleen de verzoeker het en degene wiens naam wordt
gevraagd. -/
theorem art1_7_lid6_ouders (o : Naamvoornemenontvanger) :
    o.krijgtBericht (.wijziging .geslachtsnaam) true = true ∧
      (o.krijgtBericht (.wijziging .geslachtsnaam) false = true ↔ o = .verzoeker ∨ o = .naamgever) := by cases o <;> decide

/-- **Gaat het alleen om de voornamen van een kind, dan krijgen zijn ouders op grond van lid 6 geen bericht**; bij een onbekende achternaam wel, maar dan is er geen huidige naamgever. -/
theorem art1_7_lid6_vaststelling (o : Naamvoornemenontvanger) (m : Bool) :
    (o.krijgtBericht (.vaststelling .voornamen true) m = true ↔ o = .verzoeker) ∧ (o.krijgtBericht (.vaststelling .geslachtsnaam true) true = true ↔ o ≠ .huidigeNaamgever) ∧
      (o.krijgtBericht (.vaststelling .geslachtsnaam true) false = true ↔ o = .verzoeker ∨ o = .naamgever) := by
  cases o <;> simp [Naamvoornemenontvanger.krijgtBericht]

/-- **Wat de Koning niet kan inwilligen, wordt ook niet aangekondigd**: er is precies dan een voornemen als lid 1 of 2 het verzoek toelaat. -/
theorem art1_7_lid6_alleenInwilligbaar (doel : Naamverzoekdoel) (m : Bool) :
    Naamvoornemenontvanger.verzoeker.krijgtBericht doel m = ({ doel := doel, door := .persoonZelf, voldaan := fun _ => true } : Naamverzoek).koningKan ∧
      (∀ o : Naamvoornemenontvanger, o.krijgtBericht doel m = true → Naamvoornemenontvanger.verzoeker.krijgtBericht doel m = true) := by
  refine ⟨?_, fun o => ?_⟩
  · rcases doel with (_ | _) | ⟨_ | _, _ | _⟩ <;> cases m <;> decide
  · rcases doel with (_ | _) | ⟨_ | _, _ | _⟩ <;> cases m <;> cases o <;> decide

/-- Art. 1:7 lid 6: de minister deelt een voornemen tot inwilliging schriftelijk mee, en die mededeling "geldt als een beschikking". `f`: de mededeling zelf. Een andere mededeling is alleen een
beschikking als zij aan art. 1:3 Awb voldoet. -/
@[artikel "1:7" 6]
def art1_7_lid6_beschikking (voornemenTotInwilliging : Bool) (f : Awb.Besluitfeiten) : Prop :=
  (voornemenTotInwilliging = true ∧ f.schriftelijk) ∨ Awb.art1_3_beschikking f

/-- **Een voornemen is geen beschikking, behalve hier**: het heeft nog geen rechtsgevolg, maar tegen het voornemen een naam te geven kan toch worden opgekomen. Dat moet wel op papier staan. -/
theorem art1_7_lid6_alleenHier (f : Awb.Besluitfeiten) (t : Bool) (h : ¬ f.publiekrechtelijkeRechtshandeling) :
    ¬ Awb.art1_3_beschikking f ∧ (art1_7_lid6_beschikking t f ↔ t = true ∧ f.schriftelijk) := by
  have g : ¬ Awb.art1_3_beschikking f := fun b => h b.1.2.2
  exact ⟨g, by simp [art1_7_lid6_beschikking, g]⟩

/-- Art. 1:7 lid 7: twintig weken voor de mededeling. Gekozen lezing: zij lopen vanaf het `verzoek`; het lid noemt geen begin. Andere lezing: vanaf de dag dat het verzoek volledig is. -/
@[artikel "1:7" 7]
def art1_7_lid7_uiterlijk (verzoek : Dag) : Dag := verzoek + weken 20

/-- **Een weekend rekt de twintig weken niet op**: art. 4 van de Algemene termijnenwet zondert termijnen van meer dan twaalf weken uit. -/
theorem art1_7_lid7_termijnenwet (d : Dag) : AlgemeneTermijnenwet.einddag d (.weken 20) = some (art1_7_lid7_uiterlijk d) := by
  simp [AlgemeneTermijnenwet.einddag, AlgemeneTermijnenwet.nominaleEinddag, AlgemeneTermijnenwet.art4_uitgesloten, AlgemeneTermijnenwet.art4_a_uitgeslotenDuur, art1_7_lid7_uiterlijk, weken]

/-- Art. 1:8: andermans naam voeren is onrechtmatig jegens hem als het zonder zijn toestemming is en "daardoor de schijn wekt die ander te zijn of tot diens geslacht of gezin te behoren". -/
@[artikel "1:8"]
def art1_8_onrechtmatig (voertNaamVanAnder toestemming wektSchijn : Bool) : Bool := voertNaamVanAnder && !toestemming && wektSchijn

/-- **Alleen dezelfde naam hebben is niet genoeg, en alleen de schijn wekken ook niet**: de schijn moet van de gebruikte naam komen. -/
theorem art1_8_allesNodig (n t s : Bool) : art1_8_onrechtmatig n t s = true ↔ n = true ∧ t = false ∧ s = true := by
  cases n <;> cases t <;> cases s <;> decide

end Wetgeving.BurgerlijkWetboek
