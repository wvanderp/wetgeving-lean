import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H08.Bevoegdheid
import Wetgeving.Rijk.Gemeentewet.H17.Vernietiging
import Wetgeving.Rijk.Waterschapswet.H01.Waterschap

/-!
# Waterschapswet, hoofdstuk XXI: schorsing en vernietiging (art. 156, 158 en 161–163)

Bron: BWBR0005108, toestand van 1 januari 2026.
<https://wetten.overheid.nl/BWBR0005108/2026-01-01>

Hoofdstuk XIX (goedkeuring) en XX (beroep) en art. 157, 159 en 160 zijn vervallen. Bij gemeenten en provincies vernietigt alleen de Kroon; hier doen gedeputeerde staten dat.
-/

namespace Wetgeving.Waterschapswet

/-- Wie een besluit wil vernietigen. -/
@[artikel "156" 1]
inductive Vernietiger where
  | gedeputeerdeStaten | minister | kroon
  deriving DecidableEq, Repr

/-- Art. 156: kan de beslissing van het waterschapsbestuur worden vernietigd? Door gedeputeerde staten en volgens de Awb: een besluit, of een niet-schriftelijke beslissing die op rechtsgevolg is gericht. -/
@[artikel "156" 1, artikel "156" 2]
def art156_kanVernietigen (s : Gemeentewet.Beslissingssoort) (door : Vernietiger) (b : Awb.TeVernietigen) (g : Awb.Vernietigingsgrond) (dag : Dag) : Bool :=
  door == .gedeputeerdeStaten && b.kan g dag && match s with
    | .besluit => true
    | .nietSchriftelijk opRechtsgevolg => opRechtsgevolg
    | .feitelijk => false

/-- **Een besluit van een waterschap vernietigt de provincie, dat van een gemeente alleen de Kroon.** Feitelijk handelen, zoals baggeren, kan niemand vernietigen. -/
theorem art156_wie (b : Awb.TeVernietigen) (g : Awb.Vernietigingsgrond) (d : Dag) (r : Bool) : art156_kanVernietigen .besluit .gedeputeerdeStaten b g d = b.kan g d ∧ art156_kanVernietigen .besluit .kroon b g d = false ∧ art156_kanVernietigen .besluit .minister b g d = false ∧
    art156_kanVernietigen .feitelijk .gedeputeerdeStaten b g d = false ∧ art156_kanVernietigen (.nietSchriftelijk r) .gedeputeerdeStaten b g d = (b.kan g d && r) := by simp [art156_kanVernietigen]

/-! ## Art. 158: de voorzitter meldt -/

/-- Art. 158 lid 1: doet de voorzitter de mededeling op tijd? Interpretatiekeuze: binnen twee dagen, zoals art. 266 Provinciewet zegt; hier ontbreekt het woord "binnen". -/
@[artikel "158" 1]
def art158_tijdig (kennis mededeling : Dag) : Bool := decide (kennis ≤ mededeling) && (AlgemeneTermijnenwet.einddag kennis (.dagen 2)).any (mededeling ≤ ·)

/-- Art. 158 lid 1 naar de letter: "twee dagen nadat het te zijner kennis is gekomen", niet eerder en niet later. -/
@[artikel "158" 1]
def art158_letterlijk (kennis mededeling : Dag) : Bool := mededeling == kennis + 2

/-- **Naar de letter mag de voorzitter een onrechtmatig besluit pas na twee dagen melden.** Wie de volgende dag al belt, zou te vroeg zijn. Dat kan niet de bedoeling zijn. -/
theorem art158_binnenOntbreekt : let k := Datum.nr ⟨2026, 11, 3⟩
    art158_letterlijk k (k + 1) = false ∧ art158_tijdig k (k + 1) = true ∧ art158_letterlijk k (k + 2) = true ∧ art158_tijdig k (k + 2) = true ∧ art158_tijdig k (k + 3) = false ∧ art158_tijdig k (k - 1) = false := by decide +kernel

/-- Art. 158 lid 1: aan wie de voorzitter het meldt: gedeputeerde staten (`minister`), het orgaan dat besloot, en zo nodig wie het uitvoert. -/
@[artikel "158" 1]
def art158_meldtAan (uitvoerendOrgaanNodig : Bool) : List Gemeentewet.Kennisnemer := [.minister, .orgaanVanBesluit] ++ if uitvoerendOrgaanNodig then [.uitvoerendOrgaan] else []

/-- Art. 158 lid 2: de laatste dag van de vier weken na de dagtekening van de mededeling. -/
@[artikel "158" 2]
def art158_vierWeken (dagtekening : Dag) : Option Dag := AlgemeneTermijnenwet.einddag dagtekening (.weken 4)

/-- Art. 158 lid 2: hoe het na de mededeling met de uitvoering staat: zij staakt, tot gedeputeerde staten geen redenen zien of de vier weken voorbij zijn; bij schorsing of vernietiging binnen die tijd bepaalt dat besluit het. -/
@[artikel "158" 2]
def art158_uitvoering (m : Gemeentewet.Vernietigingsmededeling) (dag : Dag) : Gemeentewet.Uitvoering :=
  if m.geschorstOfVernietigd.any fun d => decide (d ≤ dag) && decide (d ≤ m.einde) then .volgensKoninklijkBesluit
  else if m.geenRedenen.any (· ≤ dag) || decide (m.einde < dag) then .gaatDoor
  else .staakt

/-- **Ook hier hoort de burger niet dat zijn besluit stilligt.** Vier weken zijn genoeg: daarna gaat het door als de provincie zwijgt. -/
theorem art158_burger (u : Bool) : Gemeentewet.Kennisnemer.geadresseerde ∉ art158_meldtAan u ∧ (Gemeentewet.Kennisnemer.uitvoerendOrgaan ∈ art158_meldtAan u ↔ u = true) ∧ Gemeentewet.Kennisnemer.minister ∈ art158_meldtAan u ∧ art158_uitvoering ⟨0, 28, none, none⟩ 28 = .staakt ∧
    art158_uitvoering ⟨0, 28, none, none⟩ 29 = .gaatDoor ∧ art158_uitvoering ⟨0, 28, some 5, none⟩ 5 = .gaatDoor ∧ art158_uitvoering ⟨0, 28, none, some 28⟩ 30 = .volgensKoninklijkBesluit ∧ art158_uitvoering ⟨0, 28, none, some 29⟩ 30 = .gaatDoor ∧
    art158_vierWeken (Datum.nr ⟨2026, 11, 2⟩) = some (Datum.nr ⟨2026, 11, 30⟩) := by cases u <;> decide +kernel

/-! ## Art. 161–163: na de vernietiging -/

/-- Art. 161: moet het waterschapsbestuur dit in het waterschapsblad melden? Als een bekendgemaakt besluit is vernietigd, of niet is vernietigd binnen de tijd van de schorsing. -/
@[artikel "161"]
def art161_kennisgevingNodig (bekendgemaakt : Bool) (schorsing : Option Awb.Schorsing) (vernietigd : Bool) (dag : Dag) : Bool :=
  bekendgemaakt && (vernietigd || schorsing.any fun s => decide (s.begin_ ≤ dag) && !s.geldt dag)

/-- **Het waterschap moet ook een vernietiging zelf melden**; bij een provincie staat die in de Staatscourant. Na een afgelopen schorsing is het besluit veilig: vernietigen kan dan niet meer (art. 10:40 Awb). -/
theorem art161_daarnaVeilig (b : Awb.TeVernietigen) (s : Awb.Schorsing) (g : Awb.Vernietigingsgrond) (dag : Dag) (hs : b.schorsing = some s) (h : art161_kennisgevingNodig true (some s) false dag = true) (x : Option Awb.Schorsing) :
    art156_kanVernietigen .besluit .gedeputeerdeStaten b g dag = false ∧ art161_kennisgevingNodig true x true dag = true ∧ art161_kennisgevingNodig false x true dag = false ∧ art161_kennisgevingNodig true none false dag = false := by
  have hv : b.schorsingVoorbij dag = true := by
    simp only [art161_kennisgevingNodig, Bool.true_and, Bool.false_or, Option.any_some] at h
    simpa [Awb.TeVernietigen.schorsingVoorbij, hs] using h
  refine ⟨by simp [art156_kanVernietigen, b.naSchorsingNooit g dag hv], by simp [art161_kennisgevingNodig], by simp [art161_kennisgevingNodig], by simp [art161_kennisgevingNodig]⟩

/-- Een toezichtsbesluit van gedeputeerde staten (art. 162). -/
@[artikel "162"]
inductive Toezichtsbesluit where
  | vernietiging | schorsing
  deriving DecidableEq, Repr

/-- Art. 162: kan een belanghebbende beroep instellen? Tegen een vernietiging, in afwijking van art. 8:4 lid 1 onder d Awb. Schorsing noemt het artikel niet. -/
@[artikel "162"]
def Toezichtsbesluit.beroepMogelijk (t : Toezichtsbesluit) (belanghebbende : Bool) (b : Awb.BeroepenBesluit) : Bool :=
  belanghebbende && match t with
    | .vernietiging => true
    | .schorsing => b.vatbaar

/-- Art. 163: doet het waterschapsbestuur na de vernietiging wat moet? Altijd opnieuw besluiten, met het vernietigingsbesluit als grens. -/
@[artikel "163"]
def art163_voldaan (opnieuwBesloten rekeningGehouden : Bool) : Bool := opnieuwBesloten && rekeningGehouden

/-- **Een waterschap moet na elke vernietiging een nieuw besluit nemen**, ook als er niets meer te regelen valt; bij een provincie of gemeente kan het koninklijk besluit bepalen dat dat niet hoeft. Een termijn staat er niet. -/
theorem art163_altijd (a b w : Bool) (g : Awb.Besluitgrondslag) : art163_voldaan a b = (a && b) ∧ Toezichtsbesluit.vernietiging.beroepMogelijk w { uitsluitingen := [.schorsingOfVernietiging], grondslag := g } = w ∧
    Toezichtsbesluit.schorsing.beroepMogelijk w { uitsluitingen := [.schorsingOfVernietiging], grondslag := ⟨"Bekendmakingswet", fun _ => false⟩ } = false := by
  refine ⟨rfl, by simp [Toezichtsbesluit.beroepMogelijk], ?_⟩
  cases w <;> decide +kernel

end Wetgeving.Waterschapswet
