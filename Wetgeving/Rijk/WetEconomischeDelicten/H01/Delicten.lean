import Wetgeving.Rijk.WetEconomischeDelicten.H01.Artikel1a
import Wetgeving.Rijk.Omgevingswet.H22.Overgangsrecht
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Straffen

/-!
# Wet op de economische delicten, titel I: wat een economisch delict is

Bron: BWBR0002063, toestand 2024-01-01_0, geldend op 9 februari 2024. Art. 1–4.

Koppelpunten voor andere regelingen:

* `Voorschrift.categorieen`: onder welke categorieën van art. 1 en 1a de overtreding van een voorschrift valt;
* `Voorschrift.vindplaatsen`: hetzelfde, met de voorwaarden die de wet daarbij stelt;
* `Voorschrift.feitsoort`: misdrijf, overtreding of niet strafbaar volgens deze wet.
-/

namespace Wetgeving.WetEconomischeDelicten

open Wetgeving.WetboekVanStrafrecht

/-! ## De categorieën -/

/-- De categorieën van art. 1. -/
@[artikel "1"]
inductive Art1_Categorie where
  | onder1
  | onder2
  | onder3
  | onder4
  /-- De delicten van art. 26, 33 en 34. -/
  | onder5
  deriving DecidableEq, Repr

/-- De categorieën van art. 1a. -/
@[artikel "1a"]
inductive Art1a_Categorie where
  | onder1
  | onder2
  | onder3
  deriving DecidableEq, Repr

/-- Een categorie van art. 1 of art. 1a. -/
inductive Categorie where
  | art1 (c : Art1_Categorie)
  | art1a (c : Art1a_Categorie)
  deriving DecidableEq, Repr

instance : Coe Art1_Categorie Categorie := ⟨.art1⟩
instance : Coe Art1a_Categorie Categorie := ⟨.art1a⟩

/-- De lijst van een categorie. Art. 1 onder 5° noemt geen andere regelingen. -/
def Categorie.lijst : Categorie → List Vermelding
  | .art1 .onder1 => art1_onder1
  | .art1 .onder2 => art1_onder2
  | .art1 .onder3 => art1_onder3
  | .art1 .onder4 => art1_onder4
  | .art1 .onder5 => []
  | .art1a .onder1 => art1a_onder1
  | .art1a .onder2 => art1a_onder2
  | .art1a .onder3 => art1a_onder3

/-- De categorieën met een lijst, de zwaarste straf eerst. -/
def lijstcategorieen : List Categorie :=
  [.art1 .onder1, .art1a .onder1, .art1 .onder2, .art1a .onder2, .art1 .onder3, .art1 .onder4,
    .art1a .onder3]

/-! ## Opzoeken -/

/-- Het overtreden voorschrift. Een voorschrift dat krachtens een artikel is gesteld, krijgt het nummer van
dat artikel. -/
structure Voorschrift where
  wet : Wet
  artikel : Nummer
  lid : Option Nat := none
  onder : Option Char := none
  /-- Gesteld krachtens het artikel, dus in een lagere regeling. Van belang voor art. 2 lid 2 en 6 lid 3. -/
  krachtens : Bool := false
  /-- De voorwaarden uit de lijst waaraan dit geval voldoet, letterlijk zoals `vindplaatsen` ze geeft. -/
  vervuld : List String := []
  deriving DecidableEq, Repr

/-- De voorwaarden van elke bepaling uit deze vermelding die het voorschrift omvat. -/
def Vermelding.treffers (m : Vermelding) (v : Voorschrift) : List (List String) :=
  if m.wet = v.wet then
    (m.bepalingen.filter (·.omvat v.artikel v.lid v.onder)).map
      fun b => m.mits.toList ++ b.voorwaarde.toList
  else []

/-- Waar art. 1 en 1a het voorschrift noemen, en onder welke voorwaarden. -/
@[artikel "1", artikel "1a"]
def Voorschrift.vindplaatsen (v : Voorschrift) : List (Categorie × List String) :=
  lijstcategorieen.flatMap fun c => (c.lijst.flatMap (·.treffers v)).map (c, ·)

/-- De categorieën waarvan alle voorwaarden zijn vervuld. Leeg: geen economisch delict. -/
@[artikel "1", artikel "1a"]
def Voorschrift.categorieen (v : Voorschrift) : List Categorie :=
  (v.vindplaatsen.filter fun p => p.2.all v.vervuld.contains).map (·.1)

/-- Een voorschrift valt alleen onder een categorie waarvan de lijst zijn regeling noemt. -/
theorem categorie_noemtWet (v : Voorschrift) (c : Categorie) (h : c ∈ v.categorieen) :
    c ∈ lijstcategorieen ∧ c.lijst.any (·.wet = v.wet) = true := by
  simp only [Voorschrift.categorieen, Voorschrift.vindplaatsen, List.mem_map, List.mem_filter,
    List.mem_flatMap] at h
  obtain ⟨⟨c', vs⟩, ⟨⟨d, hd, ws, ⟨m, hm, ht⟩, he⟩, _⟩, rfl⟩ := h
  cases he
  refine ⟨hd, List.any_eq_true.2 ⟨m, hm, ?_⟩⟩
  unfold Vermelding.treffers at ht
  split at ht
  · simpa
  · simp at ht

/-! ## Art. 2: misdrijf of overtreding -/

/-- Art. 2 leden 1 en 3–5. Onder 3° beslist het overtreden voorschrift zelf (`gekenmerktAlsMisdrijf`). -/
@[artikel "2"]
def art2_feitsoort (c : Categorie) (opzettelijk : Bool) (gekenmerktAlsMisdrijf : Bool := false) :
    Feitsoort :=
  match c with
  | .art1 .onder1 | .art1 .onder2 | .art1a .onder1 | .art1a .onder2 =>
      if opzettelijk then .misdrijf else .overtreding
  | .art1 .onder3 => if gekenmerktAlsMisdrijf then .misdrijf else .overtreding
  | .art1 .onder4 | .art1a .onder3 => .overtreding
  | .art1 .onder5 => .misdrijf

/-- Art. 2 lid 2: voorschriften krachtens de Distributiewet waarvan de overtreding nooit een misdrijf is:
die op grond van art. 15 lid 2, en alle andere als die wet in werking is getreden op grond van art. 2 van de
Wet uitvoering Internationaal Energieprogramma. -/
@[artikel "2" 2]
def art2_lid2_altijdOvertreding (v : Voorschrift) (inWerkingWegensEnergieprogramma : Bool) : Bool :=
  v.wet == .distributiewet && v.krachtens &&
    ((v.artikel == nr!"15" && v.lid == some 2) || inWerkingWegensEnergieprogramma)

/-- Is overtreding van het voorschrift volgens deze wet strafbaar, en als wat? `none`: geen economisch
delict. Noemen twee categorieën het voorschrift, dan telt de zwaarste. -/
@[artikel "2"]
def Voorschrift.feitsoort (v : Voorschrift) (opzettelijk : Bool) (gekenmerktAlsMisdrijf : Bool := false)
    (inWerkingWegensEnergieprogramma : Bool := false) : Option Feitsoort :=
  v.categorieen.head?.map fun c =>
    if art2_lid2_altijdOvertreding v inWerkingWegensEnergieprogramma then .overtreding
    else art2_feitsoort c opzettelijk gekenmerktAlsMisdrijf

/-- Zonder opzet is een delict uit de lijsten alleen een misdrijf als het voorschrift zelf dat zegt. -/
theorem art2_zonderOpzet (c : Categorie) (h : c ∈ lijstcategorieen) :
    art2_feitsoort c false = .overtreding := by
  revert c; decide

/-! ## Art. 3 en 4: deelneming, medeplichtigheid en poging -/

/-- Art. 3: deelneming aan een delict dat binnen het Rijk in Europa is gepleegd, is ook strafbaar als de
deelnemer in het buitenland was. Is het delict elders gepleegd, dan zegt dit artikel niets. -/
@[artikel "3"]
def art3_deelnemingStrafbaar (gepleegdBinnenRijkInEuropa _deelnemerInBuitenland : Bool) : Bool :=
  gepleegdBinnenRijkInEuropa

/-- Art. 4: de vormen die bij een misdrijf meetellen. -/
@[artikel "4"]
inductive Verschijningsvorm where
  | voltooid | medeplichtigheid | poging
  deriving DecidableEq, Repr

/-- Art. 4: medeplichtigheid en poging tellen alleen bij een misdrijf mee, "voor zover niet uit enige
bepaling het tegendeel volgt". -/
@[artikel "4"]
def art4_economischDelict (soort : Feitsoort) (tegendeelBepaald : Bool) : Verschijningsvorm → Bool
  | .voltooid => true
  | .medeplichtigheid | .poging => soort == .misdrijf && !tegendeelBepaald

/-! ## De Omgevingswet: handelen zonder omgevingsvergunning

APV 6:1 lid 3 verklaart art. 1a "van toepassing" op overtreding van APV 2:10 lid 2 onder d, 2:11 lid 2 en
2:12. Art. 1a noemt geen verordening van een gemeente. De weg loopt via de Omgevingswet: een
vergunningplicht uit de APV die volgens art. 22.8 Omgevingswet als verbod van art. 5.1 lid 1 onder a
geldt, valt onder art. 1a. -/

/-- Art. 1a onder 1°: de belangen waarmee het verbod van Omgevingswet 5.1 lid 1 onder a is gesteld. -/
@[artikel "1a"]
inductive Belang where
  | veiligheid
  | gezondheid
  | milieu
  | watersystemen
  | zuiveringtechnischWerk
  | monumenten
  /-- Een ander belang, bijvoorbeeld uiterlijk aanzien of bruikbaarheid van de weg. -/
  | ander
  deriving DecidableEq, Repr

/-- Art. 1a onder 1° en 2°: Omgevingswet 5.1 lid 1 onder a. Met een genoemd belang valt het verbod onder
1°, "in overige gevallen" onder 2°. -/
@[artikel "1a"]
def art1a_ow5_1_lid1_a (belangen : List Belang) : Art1a_Categorie :=
  if belangen.any (· != .ander) then .onder1 else .onder2

/-- De lijsten noemen Omgevingswet 5.1 lid 1 onder a precies in de twee categorieën waaruit
`art1a_ow5_1_lid1_a` kiest. -/
theorem art1a_ow5_1_lid1_a_inLijst :
    ({ wet := .omgevingswet, artikel := nr!"5.1", lid := some 1, onder := some 'a' } :
      Voorschrift).vindplaatsen.map (·.1) = [.art1a .onder1, .art1a .onder2] := by decide +kernel

/-- Koppelpunt: de categorie voor het handelen zonder een vergunning die de APV eist. `none` als de
vergunningplicht geen omgevingsvergunningplicht is; dan is art. 1a niet van toepassing. -/
@[artikel "1a"]
def art1a_lokaleVergunning (vergunningVereist alleenInOmgevingsplan : Bool) (belangen : List Belang) :
    Option Art1a_Categorie :=
  if Omgevingswet.art22_8_isOmgevingsvergunning vergunningVereist alleenInOmgevingsplan then
    some (art1a_ow5_1_lid1_a belangen)
  else none

/-- Is de vergunning geen omgevingsvergunning, dan levert art. 1a niets op. -/
theorem art1a_buitenOmgevingsplan (v : Bool) (b : List Belang) :
    art1a_lokaleVergunning v false b = none := by
  cases v <;> rfl

/-! ## Alcoholwet en Wet arbeid vreemdelingen -/

/-- Een economisch delict uit de Alcoholwet is nooit een misdrijf. -/
theorem alcoholwet_nooitMisdrijf (v : Voorschrift) (h : v.wet = .alcoholwet) (o : Bool) :
    v.feitsoort o ≠ some .misdrijf := by
  intro hm
  simp only [Voorschrift.feitsoort, Option.map_eq_some_iff] at hm
  obtain ⟨c, hc, hs⟩ := hm
  obtain ⟨h1, h2⟩ := categorie_noemtWet v c (List.mem_of_head? hc)
  rw [h] at h2
  have k : c = .art1 .onder4 := by
    revert c
    intro c _ _ h1 h2
    exact (by decide +kernel : ∀ c ∈ lijstcategorieen,
      c.lijst.any (·.wet = .alcoholwet) = true → c = .art1 .onder4) c h1 h2
  subst k
  split at hs <;> simp [art2_feitsoort] at hs

/-- Art. 45 en 45a Alcoholwet (toestand 1 januari 2024) stellen zelf straf op drank bij iemand onder de 18
en op drank geven aan zo iemand op een voor publiek toegankelijke plaats. Beide zijn overtredingen. -/
def alcoholwet_eigenStrafbepaling (v : Voorschrift) : Bool :=
  v.wet == .alcoholwet && v.lid == some 1 && (v.artikel == nr!"45" || v.artikel == nr!"45a")

/-- Strafbaar volgens deze wet of volgens de eigen strafbepaling van de Alcoholwet, en als wat. -/
def Voorschrift.strafbaarAls (v : Voorschrift) (opzettelijk : Bool) : Option Feitsoort :=
  if alcoholwet_eigenStrafbepaling v then some .overtreding else v.feitsoort opzettelijk

/-- Werken laten verrichten zonder tewerkstellingsvergunning (art. 2 lid 1 Wav) is niet strafbaar: daar
staat alleen een bestuurlijke boete op. Een stilleggingsbevel negeren is dat wel. Schenken aan een
minderjarige (art. 20 lid 1 Alcoholwet) is een overtreding. -/
example :
    let wav (a : Nummer) (l : Nat) : Voorschrift := { wet := .wetArbeidVreemdelingen, artikel := a, lid := l }
    let aw (a : Nummer) (l : Nat) : Voorschrift := { wet := .alcoholwet, artikel := a, lid := l }
    (wav nr!"2" 1).strafbaarAls true = none ∧
    (wav nr!"17b" 6).strafbaarAls true = some .misdrijf ∧
    (wav nr!"17b" 6).strafbaarAls false = some .overtreding ∧
    (aw nr!"20" 1).strafbaarAls true = some .overtreding ∧
    (aw nr!"45" 1).strafbaarAls true = some .overtreding ∧
    (aw nr!"8" 1).strafbaarAls true = none := by decide +kernel

/-! ## Voorbeelden -/

/-- Een voorwaarde telt pas als zij is vervuld: strategische goederen uitvoeren in strijd met art. 3:1
Algemene douanewet valt onder 1°, andere goederen onder 2°. -/
example :
    let v (s : List String) : Voorschrift := { wet := .algemeneDouanewet, artikel := nr!"3:1", vervuld := s }
    (v []).categorieen = [] ∧
    (v ["voor goederen die als strategische goederen zijn aangemerkt"]).categorieen = [.art1 .onder1] ∧
    (v ["voor goederen die niet als strategische goederen zijn aangemerkt"]).categorieen =
      [.art1 .onder2] := by decide +kernel

/-- Afvalstoffen storten buiten een stortplaats (art. 10.2 lid 1 Wet milieubeheer): met opzet een misdrijf.
De winkel openen in strijd met art. 2 Winkeltijdenwet is altijd een overtreding. -/
example :
    ({ wet := .wetMilieubeheer, artikel := nr!"10.2", lid := some 1 } : Voorschrift).feitsoort true =
      some .misdrijf ∧
    ({ wet := .winkeltijdenwet, artikel := nr!"2", lid := some 1 } : Voorschrift).feitsoort true =
      some .overtreding := by decide +kernel

end Wetgeving.WetEconomischeDelicten
