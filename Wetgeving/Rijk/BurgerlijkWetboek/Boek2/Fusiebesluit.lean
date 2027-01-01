import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Fusie
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.HerstructureringBesluit

/-!
# Burgerlijk Wetboek Boek 2, titel 7 afdeling 2: fusie, van stukken tot vernietiging (art. 2:314–2:318 en 2:323)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

Hier staat hoe de gedeelde regels van `Herstructurering.lean` en `HerstructureringBesluit.lean` voor een fusie gelden, met wat alleen in afdeling 2 staat: de
instemming van art. 2:315 lid 3, het plafond voor beleggingsfondsen van art. 2:317 lid 6 en de hoofdelijkheid van art. 2:323 lid 7. De gekozen lezingen staan in
de koppen van die bestanden.

Gekozen lezing.
- Art. 2:317 lid 6: eisen de statuten van een icbe meer dan drie vierden, dan is drie vierden genoeg. Andere lezing: die statutaire eis geldt dan helemaal niet.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## De stukken en het nieuws (art. 2:314 en 2:315) -/

/-- Art. 2:314 lid 1 en 2: "Elke te fuseren rechtspersoon" legde alles neer, met de stukken van alle partijen. `cijfers` en `neerlegging`: per partij. -/
@[artikel "2:314" 1, artikel "2:314" 2]
def Fusie.stukkenNeergelegd (f : Fusie) (cijfers : Nat → Titel7Cijfers) (neerlegging : Nat → Titel7Neerlegging) : Bool :=
  f.partijen.all fun p => (neerlegging p.nummer).inOrde p.vorm (f.partijen.map (cijfers ·.nummer))

/-- Art. 2:314 lid 2, tweede zin: deze persoon kan de stukken bij partij `n` inzien op dag `op`. Alleen bij de verkrijger liggen zij na de fusie nog zes maanden. -/
@[artikel "2:314" 2]
def Fusie.inzage (f : Fusie) (n : Nat) (wie : Titel7Inzager) (kring : List Titel7Inzager) (neergelegd : Dag) (akteOp : Option Dag) (op : Dag) : Bool :=
  f.partijen.any (fun p => p.nummer == n && p.vorm != .stichting) && wie.mag kring neergelegd (f.verkrijger == .partij n) (akteOp.map titel7VanKracht) op

/-- Art. 2:315: wie het bestuur van partij `p` over belangrijk nieuws inlicht. Lid 3: niemand als alle leden of aandeelhouders van de partijen daarmee instemmen. -/
@[artikel "2:315" 1, artikel "2:315" 2, artikel "2:315" 3]
def Fusie.inTeLichten (f : Fusie) (p : Fusiepartij) (instemming : List Bool) (naVoorstelGebleken belangrijk beinvloedtVoorstel beinvloedtToelichting : Bool) : List Titel7Ontvanger :=
  if fusieAllenStemmenIn instemming then []
  else titel7InTeLichten p.vorm ((f.partijen.filter (·.nummer != p.nummer)).map (·.nummer)) naVoorstelGebleken belangrijk beinvloedtVoorstel beinvloedtToelichting

/-- **Na een akte van 30 juni 2026 liggen de stukken bij de bv die blijft nog tot en met 31 december**, en bij de verdwenen bv tot en met de dag van de akte. Bij een
stichting is er niets in te zien. -/
theorem art2_314_lid2_perPartij : let f := fusieVoorbeeld; let n := Datum.nr ⟨2026, 4, 1⟩; let a := some (Datum.nr ⟨2026, 6, 30⟩); let lid := Titel7Inzager.lidOfAandeelhouder
    let st : Fusie := { partijen := [{ nummer := 1, vorm := .stichting }, { nummer := 2, vorm := .stichting }], verkrijger := .partij 1 }
    f.inzage 1 lid [] n a (Datum.nr ⟨2026, 12, 31⟩) = true ∧ f.inzage 1 lid [] n a (Datum.nr ⟨2027, 1, 1⟩) = false ∧ f.inzage 2 lid [] n a (Datum.nr ⟨2026, 6, 30⟩) = true ∧
    f.inzage 2 lid [] n a (Datum.nr ⟨2026, 7, 1⟩) = false ∧ f.inzage 7 lid [] n a n = false ∧ st.inzage 1 lid [] n a n = false := by decide +kernel

/-- **Elke partij legt ook de stukken van de ander neer**; doet één van de twee dat niet, dan is het niet in orde. -/
theorem art2_314_lid1_elkePartij : let f := fusieVoorbeeld; let d := Datum.nr ⟨2026, 5, 1⟩
    let c (n : Nat) : Titel7Cijfers := { partij := n, boekjaren := [], stand := ⟨none, d, false⟩, jaarrekeningMoetTerInzage := true }
    let goed : Titel7Neerlegging := { registerOp := d, bijRegister := [.voorstel], kantoorOp := some d, opKantoor := [.voorstel, .toelichting 1, .toelichting 2] }
    f.stukkenNeergelegd c (fun _ => goed) = true ∧ f.stukkenNeergelegd c (fun n => if n = 2 then { goed with opKantoor := [.voorstel, .toelichting 2] } else goed) = false := by decide +kernel

/-- **Stemmen alle aandeelhouders ermee in, dan hoeft het bestuur hen niet bij te praten**; één weigeraar is genoeg om dat wel te moeten. -/
theorem art2_315_lid3_instemming : let f := fusieVoorbeeld; let p : Fusiepartij := { nummer := 2, vorm := .beslotenVennootschap, houders := [9] }
    f.inTeLichten p [] true true true false = [.algemeneVergadering, .anderePartij 1] ∧ f.inTeLichten p [true, true] true true true false = [] ∧
    f.inTeLichten p [true, false] true true true false = [.algemeneVergadering, .anderePartij 1] ∧ f.inTeLichten p [] true false true false = [] := by decide

/-! ## Besluit en akte (art. 2:316–2:318) -/

/-- Art. 2:317 lid 6: is de rechtspersoon een icbe, dan "mogen de statuten voor het besluit tot fusie niet meer dan drie vierden van de uitgebrachte stemmen vereisen". -/
@[artikel "2:317" 6]
def art2_317_lid6_plafond (icbe : Bool) : Option Titel7Meerderheid := if icbe then some ⟨3, 4⟩ else none

vereist WetOpHetFinancieelToezicht art "1:1" voor art2_317_lid6_plafond omdat "art. 2:317 lid 6: wat een icbe is"

/-- De rechtbank en de statuten van een stichting (art. 2:317 lid 5). -/
@[artikel "2:317" 5]
structure Fusiestichting where
  alleBepalingenWijzigbaar : Bool := false
  goedkeuringVerzocht : Bool := false
  gegrondeRedenenStrijdMetBelang : Bool := false
  deriving DecidableEq, Repr

/-- De weg van voorstel tot akte. Een functie geeft per partij het antwoord. -/
@[artikel "2:316" 4, artikel "2:317" 1, artikel "2:318" 1]
structure Fusietraject where
  fusie : Fusie
  /-- De rondes van nederlegging en aankondiging, de oudste eerst (art. 2:314 lid 3 en 5). -/
  rondes : List (List Titel7Ronde)
  verzetten : List Titel7Verzet := []
  besluit : Nat → Titel7Besluit
  icbe : Nat → Bool := fun _ => false
  stichting : Nat → Fusiestichting := fun _ => {}

/-- Art. 2:317 lid 1–6: deze partij besloot op dag `op` of eerder goed tot de fusie, en de rechtbank keurde dat zo nodig goed. -/
@[artikel "2:317" 1, artikel "2:317" 2, artikel "2:317" 3, artikel "2:317" 5, artikel "2:317" 6]
def Fusietraject.besloten (t : Fusietraject) (p : Fusiepartij) (op : Dag) : Bool :=
  let b := t.besluit p.nummer; let s := t.stichting p.nummer
  b.vorm == p.vorm && decide (b.op ≤ op) && b.inOrde (titel7Aangekondigd t.rondes) (art2_317_lid6_plafond (t.icbe p.nummer)) &&
    (!titel7RechtbankNodig p.vorm s.alleBepalingenWijzigbaar || titel7RechtbankKeurtGoed s.goedkeuringVerzocht s.gegrondeRedenenStrijdMetBelang)

/-- Art. 2:310 en 2:316–2:318: de akte van fusie mag op deze dag worden verleden. -/
@[artikel "2:310" 5, artikel "2:310" 6, artikel "2:316" 4, artikel "2:317" 1, artikel "2:318" 1]
def Fusietraject.akteMag (t : Fusietraject) (op : Dag) : Bool :=
  t.fusie.toegestaan && t.fusie.partijen.all (t.besloten · op) && titel7AkteMag (titel7Aangekondigd t.rondes) t.verzetten op

/-- Twee bv's kondigen op 1 september 2026 aan en besluiten op 2 oktober. -/
def fusieVoorbeeldtraject : Fusietraject :=
  { fusie := fusieVoorbeeld
    rondes := [[⟨.beslotenVennootschap, Datum.nr ⟨2026, 9, 1⟩, some { op := Datum.nr ⟨2026, 9, 1⟩ }⟩, ⟨.beslotenVennootschap, Datum.nr ⟨2026, 9, 1⟩, some { op := Datum.nr ⟨2026, 9, 1⟩ }⟩]]
    besluit := fun _ => { titel7Ledenbesluit with vorm := .beslotenVennootschap } }

/-- **Van aankondiging tot fusie duurt minstens een maand en een dag.** Na een aankondiging op 1 september 2026 kunnen besluit en akte op 2 oktober, en vanaf 3 oktober is
er één bv. De akte kan tot en met 1 maart 2027. Wordt het voorstel op 20 september gewijzigd en weer aangekondigd, dan begint alles opnieuw. -/
theorem art2_318_lid1_heleWeg : let t := fusieVoorbeeldtraject; let twee := Datum.nr ⟨2026, 10, 2⟩; let twintig := Datum.nr ⟨2026, 9, 20⟩
    t.akteMag twee = true ∧ titel7VanKracht twee = Datum.nr ⟨2026, 10, 3⟩ ∧ t.akteMag (twee - 1) = false ∧ t.akteMag (Datum.nr ⟨2027, 3, 1⟩) = true ∧ t.akteMag (Datum.nr ⟨2027, 3, 2⟩) = false ∧
    { t with rondes := t.rondes ++ [List.replicate 2 (Titel7Ronde.mk .beslotenVennootschap twintig (some { op := twintig }))] }.akteMag twee = false ∧
    { t with verzetten := [{ ingediend := twintig }] }.akteMag twee = false ∧ { t with verzetten := [{ ingediend := twintig, stand := .ingetrokken twee }] }.akteMag twee = true ∧
    { t with besluit := fun n => if n = 2 then { t.besluit 2 with op := twee + 1 } else t.besluit n }.akteMag twee = false ∧
    { t with besluit := fun n => { t.besluit n with vorm := .naamlozeVennootschap } }.akteMag twee = false ∧
    { t with fusie := { fusieVoorbeeld with verkrijger := .partij 7 } }.akteMag twee = false := by decide +kernel

/-- **Twee stichtingen die hun statuten niet helemaal mogen wijzigen, hebben voor de akte de rechtbank nodig.** Een beleggingsfonds haalt zijn fusie met drie vierden van de
stemmen, ook als zijn statuten vier vijfden eisen; een ander niet. -/
theorem art2_317_lid5_6_inTraject : let t := fusieVoorbeeldtraject; let twee := Datum.nr ⟨2026, 10, 2⟩
    let st (s : Fusiestichting) : Fusietraject := { t with
      fusie := { partijen := [{ nummer := 1, vorm := .stichting }, { nummer := 2, vorm := .stichting }], verkrijger := .partij 1 }
      besluit := fun _ => { titel7Ledenbesluit with vorm := .stichting, door := .bestuur }, stichting := fun _ => s }
    let fonds (voor : Nat) (icbe : Bool) : Fusietraject := { t with
      besluit := fun _ => { titel7Ledenbesluit with vorm := .beslotenVennootschap, stemming := { voor, uitgebracht := 20 }, algemeneEis := some ⟨4, 5⟩ }, icbe := fun _ => icbe }
    (st {}).akteMag twee = false ∧ (st { alleBepalingenWijzigbaar := true }).akteMag twee = true ∧ (st { goedkeuringVerzocht := true }).akteMag twee = true ∧
    (st { goedkeuringVerzocht := true, gegrondeRedenenStrijdMetBelang := true }).akteMag twee = false ∧
    (fonds 15 true).akteMag twee = true ∧ (fonds 15 false).akteMag twee = false ∧ (fonds 14 true).akteMag twee = false ∧ (fonds 16 false).akteMag twee = true := by decide +kernel

/-! ## Vernietiging (art. 2:323) -/

/-- Art. 2:323 lid 7: wie hoofdelijk aansprakelijk is voor een verbintenis van na de fusie en van voor de inschrijving van de vernietiging, "ten laste van de
rechtspersoon waarin zij gefuseerd zijn geweest": alle gefuseerde rechtspersonen. `tenLasteVan`: wie de schuld aanging. -/
@[artikel "2:323" 7]
def art2_323_lid7_hoofdelijk (f : Fusie) (tenLasteVan : Nat) (vanKracht : Dag) (vernietigingIngeschreven : Option Dag) (ontstaanOp : Dag) : List Nat :=
  if tenLasteVan == f.verkrijger.nummer && titel7Tussentijds vanKracht vernietigingIngeschreven ontstaanOp then f.partijen.map (·.nummer) else []

/-- **Leverde iemand aan de gefuseerde bv, en gaat de fusie daarna niet door, dan kan hij bij allebei de bv's aankloppen.** Voor een levering van voor de fusie of van na
de inschrijving geldt dat niet. -/
theorem art2_323_lid7_leverancier (d : Dag) : let f := fusieVoorbeeld
    art2_323_lid7_hoofdelijk f 1 d (some (d + 100)) (d + 50) = [1, 2] ∧ art2_323_lid7_hoofdelijk f 2 d (some (d + 100)) (d + 50) = [] ∧ art2_323_lid7_hoofdelijk f 1 d (some (d + 100)) (d + 100) = [] ∧
    art2_323_lid7_hoofdelijk f 1 (d + 1) (some (d + 100)) d = [] := by
  simp [art2_323_lid7_hoofdelijk, titel7Tussentijds, fusieVoorbeeld, Fusieverkrijger.nummer]

/-- **Wie zich aan art. 2:310 en 2:316 houdt, hoeft voor die punten geen vernietiging te vrezen.** Mocht de akte op die dag worden verleden, dan doen de gronden "uitgekeerd na
ontbinding", "insolventie" en "akte tijdens verzet" van art. 2:323 lid 1 onder b zich niet voor. -/
theorem art2_323_lid1_naGeldigeWeg (t : Fusietraject) (v : Titel7Totstandkoming) (h : t.akteMag v.akteOp = true) (ha : titel7Aangekondigd t.rondes = some v.aangekondigd)
    (hv : v.verzetten = t.verzetten) (ht : v.toestanden = t.fusie.partijen.map (·.toestand)) :
    .uitgekeerdNaOntbinding ∉ v.gronden ∧ .insolventie ∉ v.gronden ∧ .akteTijdensVerzet ∉ v.gronden := by
  simp only [Fusietraject.akteMag, Fusie.toegestaan, titel7AkteMag, ha, Option.any_some, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨_, hp⟩, _⟩, _⟩, hz, _⟩ := h
  have h1 : v.toestanden.any (·.uitgekeerdNaOntbinding) = false := by
    rw [ht, List.any_eq_false]; intro x hx; obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hx; simp [(hp p hp').1.2]
  have h2 : v.toestanden.any (·.insolvent) = false := by
    rw [ht, List.any_eq_false]; intro x hx; obtain ⟨p, hp', rfl⟩ := List.mem_map.1 hx; simp [(hp p hp').2]
  simp [Titel7Totstandkoming.gronden, h1, h2, hv, hz]

/-- **Een te late akte is verboden maar geen reden om de fusie te vernietigen.** De akte van 2 maart 2027 mag niet meer, en toch staat er geen grond in de lijst van
art. 2:323 lid 1. -/
theorem art2_323_lid1_teLateAkte : let laat := Datum.nr ⟨2027, 3, 2⟩
    fusieVoorbeeldtraject.akteMag laat = false ∧ { titel7Gaaf with akteOp := laat }.gronden = [] := by decide +kernel

end Wetgeving.BurgerlijkWetboek
