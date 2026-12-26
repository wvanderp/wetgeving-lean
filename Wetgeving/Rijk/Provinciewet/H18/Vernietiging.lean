import Wetgeving.Rijk.Gemeentewet.H17.Vernietiging
import Wetgeving.Rijk.Provinciewet.H08.Indeplaatsstelling

/-!
# Provinciewet, hoofdstuk XVIII: schorsing en vernietiging (art. 261–274a)

Bron: BWBR0005645, toestand van 1 juli 2026.
<https://wetten.overheid.nl/BWBR0005645/2026-07-01>

Art. 262–265, 269 en 273 zijn vervallen. Alleen de commissaris kan een besluit voordragen; een tweede voordrager, zoals gedeputeerde staten bij een gemeente (art. 273a Gemeentewet), is er niet.
-/

namespace Wetgeving.Provinciewet

/-- Art. 261: kan de beslissing van het provinciebestuur worden vernietigd? Alleen bij koninklijk besluit, en volgens de Awb: een besluit, of een niet-schriftelijke beslissing die op rechtsgevolg is gericht. -/
@[artikel "261" 1, artikel "261" 2]
def art261_kanVernietigen (s : Gemeentewet.Beslissingssoort) (bijKoninklijkBesluit : Bool) (b : Awb.TeVernietigen) (g : Awb.Vernietigingsgrond) (dag : Dag) : Bool :=
  bijKoninklijkBesluit && b.kan g dag && match s with
    | .besluit => true
    | .nietSchriftelijk opRechtsgevolg => opRechtsgevolg
    | .feitelijk => false

/-- Art. 266 lid 1: de laatste dag waarop de commissaris een besluit bij de minister wie het aangaat voor vernietiging meldt: twee dagen nadat het hem bekend werd. -/
@[artikel "266" 1]
def art266_uiterlijk (kennis : Dag) : Option Dag := AlgemeneTermijnenwet.einddag kennis (.dagen 2)

/-- Art. 266 lid 1: aan wie de commissaris het meldt: de minister, het orgaan dat het besluit nam, en zo nodig wie het uitvoert. -/
@[artikel "266" 1]
def art266_meldtAan (uitvoerendOrgaanNodig : Bool) : List Gemeentewet.Kennisnemer := [.minister, .orgaanVanBesluit] ++ if uitvoerendOrgaanNodig then [.uitvoerendOrgaan] else []

/-- Art. 266 lid 2: de laatste dag van de vier weken na de dagtekening van de mededeling. -/
@[artikel "266" 2]
def art266_vierWeken (dagtekening : Dag) : Option Dag := AlgemeneTermijnenwet.einddag dagtekening (.weken 4)

/-- Art. 266 lid 2: hoe het na de mededeling met de uitvoering staat: zij staakt, tot de minister geen redenen ziet of de vier weken voorbij zijn; bij schorsing of vernietiging binnen die tijd bepaalt het koninklijk besluit het. -/
@[artikel "266" 2]
def art266_uitvoering (m : Gemeentewet.Vernietigingsmededeling) (dag : Dag) : Gemeentewet.Uitvoering :=
  if m.geschorstOfVernietigd.any fun d => decide (d ≤ m.einde) && decide (d ≤ dag) then .volgensKoninklijkBesluit
  else if decide (m.einde < dag) || m.geenRedenen.any (· ≤ dag) then .gaatDoor
  else .staakt

/-- **Ook de burger hoort het niet als zijn besluit stilligt.** De commissaris hoeft hem niets te melden, terwijl de uitvoering tot vier weken kan stoppen. -/
theorem art266_burger (u : Bool) : Gemeentewet.Kennisnemer.geadresseerde ∉ art266_meldtAan u ∧ (Gemeentewet.Kennisnemer.uitvoerendOrgaan ∈ art266_meldtAan u ↔ u = true) ∧ Gemeentewet.Kennisnemer.minister ∈ art266_meldtAan u ∧
    art266_uiterlijk (Datum.nr ⟨2026, 12, 21⟩) = some (Datum.nr ⟨2026, 12, 23⟩) := by cases u <;> exact ⟨by decide, by decide, by decide, by decide +kernel⟩

/-! ## Schorsing en voordracht (art. 267–272) -/

/-- Art. 267: de voordracht tot schorsing komt van de minister wie het aangaat, na overleg met die van BZK; bij haast kan dat achterwege blijven, met motivering. Is hij het zelf (`bzkZelf`), dan is overleg niet nodig. -/
@[artikel "267" 1, artikel "267" 2]
def art267_schorsingInOrde (v : Gemeentewet.Voordracht) (bzkZelf : Bool) : Bool := v.door.contains .wieHetAangaat && ((v.onverwijld && v.uitblijvenGemotiveerd) || v.overleg || bzkZelf)

/-- Art. 271 lid 1: de voordracht tot vernietiging komt van of mede van de minister van BZK. -/
@[artikel "271" 1]
def art271_vernietigingInOrde (v : Gemeentewet.Voordracht) : Bool := v.door.contains .onzeMinister

/-- Art. 271 lid 2: art. 17 lid 3 Wet op de Raad van State geldt niet bij de voordracht tot vernietiging. -/
@[artikel "271" 2]
def art271_lid2_geldtArt17Lid3 : Bool := false

vereist WetOpDeRaadVanState art "17" lid 3 voor art271_lid2_geldtArt17Lid3 omdat "door art. 271 lid 2 uitgezonderd"

/-- Art. 268 en 271a lid 1: op welke dagen een voorziening uit het koninklijk besluit kan gelden: tijdens de schorsing, en na de vernietiging tot het nieuwe besluit werkt. -/
@[artikel "268", artikel "271a" 1]
def voorzieningGeldt (s : Option Awb.Schorsing) (vernietigingWerkt nieuwBesluitWerkt : Option Dag) (dag : Dag) : Bool :=
  (vernietigingWerkt.any (· ≤ dag) && !nieuwBesluitWerkt.any (· ≤ dag)) || s.any (·.geldt dag)

/-- Art. 270: het provinciebestuur meldt in het provinciaal blad dat een bekendgemaakt besluit niet is vernietigd binnen de tijd van de schorsing. -/
@[artikel "270"]
def art270_kennisgevingNodig (bekendgemaakt : Bool) (schorsing : Awb.Schorsing) (vernietigd : Bool) (dag : Dag) : Bool := !vernietigd && bekendgemaakt && decide (schorsing.begin_ ≤ dag) && !schorsing.geldt dag

/-- Art. 270 en 272: in welk blad het nieuws staat: koninklijke besluiten over schorsing of vernietiging in de Staatscourant, de afloop zonder vernietiging in het provinciaal blad. -/
@[artikel "272", artikel "270"]
def publicatieblad (koninklijkBesluit : Option Gemeentewet.Staatscourantbesluit) : Gemeentewet.Publicatieblad := if koninklijkBesluit.isSome then .staatscourant else .provinciaalBlad

/-- **Na die kennisgeving is het besluit veilig**: als een schorsing is afgelopen, kan het volgens art. 10:40 Awb niet meer worden vernietigd. -/
theorem art270_daarnaVeilig (b : Awb.TeVernietigen) (s : Awb.Schorsing) (g : Awb.Vernietigingsgrond) (dag : Dag) (hs : b.schorsing = some s) (h : art270_kennisgevingNodig true s false dag = true) (x : Gemeentewet.Staatscourantbesluit) :
    art261_kanVernietigen .besluit true b g dag = false ∧ publicatieblad none = .provinciaalBlad ∧ publicatieblad (some x) = .staatscourant := by
  have hv : b.schorsingVoorbij dag = true := by
    simp only [art270_kennisgevingNodig, Bool.not_false, Bool.true_and] at h
    simpa [Awb.TeVernietigen.schorsingVoorbij, hs] using h
  exact ⟨by simp [art261_kanVernietigen, b.naSchorsingNooit g dag hv], rfl, rfl⟩

/-! ## Na de vernietiging (art. 271a en 274) -/

/-- Art. 271a lid 2: het koninklijk besluit kan alleen in de plaats treden als er geen beleidsvrijheid meer is. -/
@[artikel "271a" 2]
def gevolgGeldig (g : Gemeentewet.Vernietigingsgevolg) : Bool := !(g.inDePlaats && g.beleidsvrijheid)

/-- Art. 274 lid 1 met 271a lid 2 en 3: moet het provinciebestuur opnieuw besluiten? -/
@[artikel "274" 1, artikel "271a" 3]
def moetOpnieuwBesluiten (g : Gemeentewet.Vernietigingsgevolg) : Bool := !(g.inDePlaats || g.geenNieuwBesluit)

/-- Art. 271a lid 4 en 274 lid 2: kan de minister op deze dag volgens art. 121 ingrijpen? Als een aanwijzing niet is opgevolgd, of het nieuwe besluit niet binnen de gestelde termijn kwam. -/
@[artikel "271a" 4, artikel "274" 2]
def ingrijpenMogelijk (g : Gemeentewet.Vernietigingsgevolg) (dag : Dag) : Bool :=
  g.aanwijzing == some false || (moetOpnieuwBesluiten g && g.termijn.any fun t => decide (t < dag) && !g.nieuwBesluit.any (fun b => decide (b ≤ t) || decide (b ≤ dag)))

/-- Art. 271a lid 4 en 274 lid 2: art. 121–121f gelden overeenkomstig, met hun eigen termijn, spoed en kans om alsnog te voorzien. -/
@[artikel "271a" 4, artikel "274" 2]
def naVernietigingIngrijpen (g : Gemeentewet.Vernietigingsgevolg) (i : Gemeentewet.Indeplaatsstelling) (dag : Dag) : Bool := ingrijpenMogelijk g dag && art121_magUitvoeren i dag

/-- **Zonder termijn in het koninklijk besluit kan niemand de provincie tot een nieuw besluit dwingen.** Met een termijn wel, vanaf de dag erna. -/
theorem ingrijpen_termijn (d : Dag) : ingrijpenMogelijk {} d = false ∧ ingrijpenMogelijk { termijn := some 10 } 10 = false ∧ ingrijpenMogelijk { termijn := some 10 } 11 = true ∧ ingrijpenMogelijk { termijn := some 10, nieuwBesluit := some 9 } 11 = false ∧
    ingrijpenMogelijk { termijn := some 10, geenNieuwBesluit := true } 11 = false ∧ ingrijpenMogelijk { aanwijzing := some false } 1 = true ∧ gevolgGeldig { inDePlaats := true } = false ∧ gevolgGeldig { inDePlaats := true, beleidsvrijheid := false } = true ∧
    moetOpnieuwBesluiten { inDePlaats := true, beleidsvrijheid := false } = false := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Art. 271a lid 5: zijn besluiten op grond van een vernietigd voorschrift meevernietigd? Alleen als dat voorschrift van algemene strekking was en het koninklijk besluit het bepaalt. -/
@[artikel "271a" 5]
def art271a_lid5_meevernietigd (algemeneStrekking bepaaldInKoninklijkBesluit opGrondOfTerUitvoering : Bool) : Bool := bepaaldInKoninklijkBesluit && algemeneStrekking && opGrondOfTerUitvoering

/-! ## Beroep (art. 274a) -/

/-- Een toezichtsbesluit over de provincie (art. 274a). -/
@[artikel "274a"]
inductive Toezichtsbesluit where
  /-- Vernietiging bij koninklijk besluit (art. 261 lid 1). -/
  | vernietiging261
  /-- Vernietiging van een beslissing van een bestuurscommissie (art. 83 lid 2). -/
  | vernietiging83
  | schorsing
  deriving DecidableEq, Repr

/-- Art. 274a: kan een belanghebbende beroep instellen? Tegen een vernietiging, in afwijking van art. 8:4 lid 1 onder d Awb. Schorsing noemt het artikel niet. -/
@[artikel "274a"]
def Toezichtsbesluit.beroepMogelijk (t : Toezichtsbesluit) (belanghebbende : Bool) (b : Awb.BeroepenBesluit) : Bool :=
  match t with
  | .vernietiging261 | .vernietiging83 => belanghebbende
  | .schorsing => belanghebbende && b.vatbaar

/-- Een verordening van de provincie die ruim een jaar geschorst was. -/
theorem beroep_nietBijSchorsing (g : Awb.Besluitgrondslag) (w : Bool) : let b : Awb.BeroepenBesluit := { uitsluitingen := [.schorsingOfVernietiging], grondslag := g }
    Toezichtsbesluit.vernietiging261.beroepMogelijk w b = w ∧ Toezichtsbesluit.vernietiging83.beroepMogelijk w b = w ∧ Toezichtsbesluit.schorsing.beroepMogelijk w b = false := by
  simp [Toezichtsbesluit.beroepMogelijk, Awb.BeroepenBesluit.vatbaar, Awb.Beroepsuitsluiting.geenBeroep, Awb.Beroepsuitsluiting.wijktVoorBijlage]

end Wetgeving.Provinciewet
