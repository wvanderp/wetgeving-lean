import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.OntbindingEnVereffening
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.SplitsingGevolgen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Vereniging
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verkrijging
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.Begunstigden
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Borgtocht

/-!
# Samenhang: wat een splitsing (art. 2:334a–2:334t BW) elders in het Burgerlijk Wetboek betekent

Art. 3:80 lid 2 noemt splitsing een verkrijging onder algemene titel. Art. 2:34 lid 2 zegt wat er met een lidmaatschap gebeurt, art. 2:18 lid 6 wat er met het beklemde vermogen van een omgezette stichting gebeurt, en art. 4:56 lid 1 wat er gebeurt met een making aan een rechtspersoon die zich splitste. De volgorde
waarin een schuldeiser iedereen kan aanspreken (art. 2:334t lid 4) lijkt op die bij borgtocht (art. 7:855 lid 1). Dezelfde vragen voor een fusie staan in `FusieEnOvergang.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

private theorem splitsing_ontvangers (s : Splitsing) (h : s.soort ≠ none) : s.ontvangers ≠ [] ∧ ∀ b ∈ s.beschrijving, ∀ n, b.naar = some n → n = s.splitser.nummer ∨ n ∈ s.ontvangers := by
  simp only [Splitsing.soort] at h
  split at h
  · exact absurd rfl h
  · next hg =>
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false, List.all_eq_true] at hg
    constructor
    · intro hl
      have hv : s.verkrijgers = [] := by simpa [Splitsing.ontvangers] using hl
      simp [hv] at h
    · intro b hb n hn
      have := hg.2 b hb
      simpa [hn] using this

/-- **Ook een splitsing is verkrijging onder algemene titel: niets raakt zoek.** Elk goed en elke schuld uit de beschrijving is daarna van ten minste één rechtspersoon die nog bestaat, ook als de beschrijving niet zegt van wie (art. 2:334a, 2:334s en 3:80 lid 2). -/
theorem splitsing_algemeneTitel (s : Splitsing) (h : s.soort ≠ none) (b : Splitsingsbestanddeel) (hb : b ∈ s.beschrijving) :
    Verkrijgingswijze.splitsing.algemeneTitel = true ∧ s.rechthebbenden b ≠ [] ∧ ∀ n ∈ s.rechthebbenden b, n ∈ s.overgebleven := by
  obtain ⟨hl, hn⟩ := splitsing_ontvangers s h
  refine ⟨rfl, ?_, ?_⟩
  · simp only [Splitsing.rechthebbenden]; split
    · simp
    · split <;> simp [hl]
  · intro n hr
    simp only [Splitsing.rechthebbenden] at hr
    split at hr
    · next m hm =>
      obtain rfl : n = m := by simpa using hr
      rcases hn b hb n hm with rfl | h'
      · have : s.allesGaatOver = false := by
          simp only [Splitsing.allesGaatOver, List.all_eq_false]; exact ⟨b, hb, by simp [hm]⟩
        simp [Splitsing.overgebleven, Splitsing.houdtOp, this]
      · simp [Splitsing.overgebleven, h']
    · split at hr
      · simp [Splitsing.overgebleven, hr]
      · next ha => simp only [List.mem_singleton] at hr; subst hr; simp [Splitsing.overgebleven, Splitsing.houdtOp, ha]

/-- **Bij een splitsing verdwijnt hooguit één partij, bij een fusie verdwijnen ze allemaal op één na.** Een bestaande verkrijger blijft altijd bestaan, en bij een afsplitsing de splitsende rechtspersoon ook (art. 2:311 lid 1 en 2:334c). -/
theorem splitsing_fusie_voortbestaan (s : Splitsing) (f : Fusie) : (∀ p ∈ s.partijen, p.nummer ∉ s.overgebleven → p = s.splitser) ∧ (s.soort = some .afsplitsing → s.splitser.nummer ∈ s.overgebleven) ∧
    (∀ p ∈ f.partijen, p ∉ f.verdwijnend → p.nummer = f.verkrijger.nummer) := by
  refine ⟨fun p hp hn => ?_, fun h => ?_, fun p hp hn => ?_⟩
  · simp only [Splitsing.partijen, List.mem_cons, List.mem_filterMap] at hp
    rcases hp with rfl | ⟨v, hv, hw⟩
    · rfl
    · refine absurd ?_ hn
      simp only [Splitsing.overgebleven, Splitsing.ontvangers, List.mem_append, List.mem_map]
      refine Or.inl ⟨v, hv, ?_⟩
      cases hk : v.wie with
      | bestaand q => simp only [hk, Option.some.injEq] at hw; simp [Splitsingsverkrijger.nummer, hk, hw]
      | nieuw n r => simp [hk] at hw
  · simp [Splitsing.overgebleven, (art2_334a_334c_soort s).2 h]
  · simpa [Fusie.verdwijnend, hp] using hn

/-- **Is de bv lid van een vereniging en splitst zij zich, dan houdt zij dat lidmaatschap als zij blijft bestaan.** Houdt zij op, dan gaat het naar de verkrijger die de beschrijving aanwijst, tenzij de statuten van de vereniging anders bepalen (art. 2:34 lid 2). `lidmaatschap`: de regel daarover in de beschrijving, en `naar` wie
het krijgt. -/
theorem splitsing_lidmaatschap (s : Splitsing) (lidmaatschap : Splitsingsbestanddeel) (hb : lidmaatschap ∈ s.beschrijving) (naar : Nat) (hn : lidmaatschap.naar = some naar) (statuten : Option (Option Nat)) :
    art2_34_overgang (.fusieOfSplitsing s.houdtOp) naar statuten = statuten.getD (if s.houdtOp then some naar else none) ∧
    (s.soort = some .afsplitsing → art2_34_overgang (.fusieOfSplitsing s.houdtOp) naar none = none) ∧
    (s.soort = some .zuiver → art2_34_overgang (.fusieOfSplitsing s.houdtOp) naar none = some naar ∧ naar ∈ s.ontvangers ∧ s.rechthebbenden lidmaatschap = [naar]) := by
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · cases s.houdtOp <;> simp [art2_34_overgang]
  · simp [art2_34_overgang, (art2_334a_334c_soort s).2 h]
  · have hop := ((art2_334a_334c_soort s).1 h).1
    refine ⟨by simp [art2_34_overgang, hop], ?_, by simp [Splitsing.rechthebbenden, hn]⟩
    rcases (splitsing_ontvangers s (by simp [h])).2 _ hb _ hn with rfl | h'
    · simp only [Splitsing.houdtOp, Splitsing.allesGaatOver, Bool.and_eq_true, List.all_eq_true] at hop
      exact absurd (hop.1 _ hb) (by simp [hn])
    · exact h'

/-- **Een omgezette stichting kan haar geld niet vrij maken door zich te splitsen.** Wat een verkrijgende bv van haar krijgt, blijft voor het oude doel bestemd, en zonder toestemming van de rechter mag het niet anders worden besteed (art. 2:18 lid 6). Was de splitsende bv nooit een stichting, dan is er niets
beklemd. `o`: de eerdere omzetting van de splitsende rechtspersoon, waaraan hij de rechtsvorm heeft
waarmee hij zich nu splitst. Net als bij een fusie telt deze regel vermogen dat hij zelf al beklemd kreeg niet mee. -/
theorem splitsing_beklemdVermogen (s : Splitsing) (o : OmzettingRechtspersoon) (v : Splitsingsverkrijger) (hv : v ∈ s.verkrijgers) (ho : o.vormNa = s.splitser.vorm) (hs : s.splitser.vorm ≠ .stichting) (b : Bool) :
    let verkrijger : OmzettingRechtspersoon := { oud := .beslotenVennootschap, nieuw := .beslotenVennootschap }; let beklemd := verkrijger.vermogenBeklemd (s.ontvangers.contains v.nummer && o.vermogenBeklemd false)
    (o.oud = .stichting → beklemd = true ∧ (art2_18_lid6_besteding beklemd b true false).2 = false) ∧ (o.oud ≠ .stichting → beklemd = false ∧ (art2_18_lid6_besteding beklemd b true false).2 = true) := by
  have hc : v.nummer ∈ s.ontvangers := List.mem_map.2 ⟨v, hv, rfl⟩
  have hn : o.vormNa ≠ .stichting := ho ▸ hs
  constructor <;> intro h
  · simp [hc, OmzettingRechtspersoon.vermogenBeklemd, art2_18_lid6_besteding, h, hn]
  · simp [OmzettingRechtspersoon.vermogenBeklemd, art2_18_lid6_besteding, h]

private theorem le_som (ds : List Nat) (d : Nat) (h : d ∈ ds) : d ≤ ds.sum := by
  induction ds with
  | nil => cases h
  | cons x ds ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

/-- **Oma's nalatenschap wordt net zo verdeeld als een vergeten machine.** Laat zij geld na aan een asiel dat zich volledig heeft gesplitst, en zegt de beschrijving niet wie het krijgt, dan delen de verkrijgers het naar de waarde van wat zij kregen. Art. 4:56 lid 1 en 2:334s lid 2 geven dus voor elke splitsing dezelfde bedragen. -/
theorem splitsing_making (s : Splitsing) (naam : Nat → String) (b : Splitsingsbestanddeel) (hb : b.naar = none) (ha : s.allesGaatOver = true) (making : Nat) :
    ((Rechtsopvolging.splitsing none (s.ontvangers.map fun n => (naam n, (s.waardeVan n false).toNat))).verdeling making).map (·.2) = s.ontvangers.map (s.aandeelVan b · making) := by
  have h1 : (s.ontvangers.map fun n => (naam n, (s.waardeVan n false).toNat)).map (·.2) = s.ontvangers.map fun n => (s.waardeVan n false).toNat := by simp
  simp only [Rechtsopvolging.verdeling, h1]
  rw [List.map_snd_zip (by simp [evenredig])]
  simp only [evenredig, List.map_map]
  refine List.map_congr_left fun n hn => ?_
  have hl : (s.waardeVan n false).toNat ≤ (s.ontvangers.map fun m => (s.waardeVan m false).toNat).sum := le_som _ _ (List.mem_map.2 ⟨n, hn, rfl⟩)
  simp only [Function.comp_apply, Splitsing.aandeelVan, Splitsing.deelVan, hb, ha, Splitsing.geheel, ite_true, List.contains_iff_mem, hn]
  rcases Nat.eq_zero_or_pos (s.ontvangers.map fun m => (s.waardeVan m false).toNat).sum with h0 | h0
  · simp [h0, show (s.waardeVan n false).toNat = 0 by omega]
  · rw [Nat.max_eq_right h0]

/-- **Een borg kan al op de eerste dag worden aangesproken, een andere bv na een splitsing pas bij verzuim.** De lening van bv 2 moest op dag 100 worden betaald. Voor een borg is dat genoeg (zo is art. 7:855 lid 1 gelezen); bij bv 3 moet de bank eerst een aanmaning of termijn laten verlopen. Is dat gebeurd, dan zijn zij allebei aan te spreken.
De twee artikelen gebruiken dezelfde woorden ("is tekortgeschoten"); het verschil zit in de gekozen lezingen. -/
theorem splitsing_borg : let t : Tekortkoming := { opeisbaar := 100, oorzaak := { schuld := true }, gronden := [.termijn 110] }; let bij3 := splitsingZuiver.teVorderenVan (splitsingLening (some 2)) 3 20 50 [] t
    art7_855_lid1_vorderbaar t 99 = false ∧ art7_855_lid1_vorderbaar t 100 = true ∧ bij3 100 = 0 ∧ art7_855_lid1_vorderbaar t 111 = true ∧ bij3 111 = 50 := by decide

end Wetgeving.BurgerlijkWetboek
