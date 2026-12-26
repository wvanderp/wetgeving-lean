import Wetgeving.Rijk.InvoeringswetOmgevingswet.H04.Omgevingsplan
import Wetgeving.Rijk.WetAlgemeneBepalingenOmgevingsrecht.H02.Weigering

/-!
# Invoeringswet Omgevingswet, art. 4.3 en 4.80a0: aanvragen van voor 1 januari 2024

Bron: BWBR0043660, toestand van 1 juli 2026. Art. 4.80a0 staat sinds die dag in de wet (Stb. 2026, 94). Daarvoor stond dezelfde regel, vanaf 1 januari
2024, in art. 1.8 van de Vangnetregeling Omgevingswet. Voor de uitkomst maakt de datum dus niet uit.
-/

namespace Wetgeving.InvoeringswetOmgevingswet

open Wetgeving.Omgevingswet (Omgevingsplan art2_4_strijdMetOmgevingsplan)
open Wetgeving.WetRuimtelijkeOrdening (RuimtelijkBesluit strijdMetPlan)
open Wetgeving.WetAlgemeneBepalingenOmgevingsrecht (Planactiviteit planstrijd)

/-- Een aanvraag om een besluit en wat ervan werd. -/
structure Aanvraag where
  ingediend : Dag
  beroepOpen : Bool := true
  besluitVanKracht : Option Dag := none
  besluitOnherroepelijk : Option Dag := none
  /-- Het gaat om bouwen of een ander werk (art. 2.1 lid 1 onder a of b Wabo). -/
  activiteit : Option Planactiviteit := none
  deriving DecidableEq, Repr

/-- Art. 4.3: het oude recht blijft gelden tot het besluit onherroepelijk is of, als er geen beroep openstaat, tot het van kracht is. -/
@[artikel "4.3"]
def art4_3_oudRecht (a : Aanvraag) (nu : Dag) : Bool :=
  decide (a.ingediend < inwerkingtreding) &&
    !(if a.beroepOpen then a.besluitOnherroepelijk else a.besluitVanKracht).any fun d => decide (d ≤ nu)

/-- Art. 4.80a0 lid 1, aanhef: bij bouwen en andere werken blijft het oude recht gelden tot het besluit onherroepelijk is. Lid 2: art. 4.3 geldt dan
niet. -/
@[artikel "4.80a0" 1, artikel "4.80a0" 2]
def art4_80a0_oudRecht (a : Aanvraag) (nu : Dag) : Bool :=
  a.activiteit.isSome && decide (a.ingediend < inwerkingtreding) && !a.besluitOnherroepelijk.any fun d => decide (d ≤ nu)

/-- Staat er beroep open, dan geldt het oude recht volgens beide artikelen even lang. Lid 2 verandert dus alleen de toets, niet de duur. -/
theorem art4_80a0_evenLang (a : Aanvraag) (nu : Dag) (h : a.activiteit.isSome = true) (hb : a.beroepOpen = true) :
    art4_80a0_oudRecht a nu = art4_3_oudRecht a nu := by
  simp [art4_80a0_oudRecht, art4_3_oudRecht, h, hb]

/-- Wat de toets aan het plan betekent voor de vergunning. -/
inductive Plantoets where
  /-- Het plan is geen reden om te weigeren. -/
  | geenGrond
  /-- Weigeren, tenzij afwijken met art. 2.12 Wabo mogelijk is. -/
  | weigeren
  /-- Het bestuursorgaan kiest: het kan verlenen en weigeren. -/
  | keuze
  deriving DecidableEq, Repr

/-- De toets van de Wabo zonder art. 4.80a0. -/
def oudePlantoets (strijdOudPlan : Bool) : Plantoets := if strijdOudPlan then .weigeren else .geenGrond

/-- Art. 4.80a0 lid 1 onder a en b: spreken het oude plan en het omgevingsplan elkaar tegen, dan "kan" de vergunning "toch" worden geweigerd of
verleend. -/
@[artikel "4.80a0" 1]
def art4_80a0_lid1_toets (strijdOudPlan strijdOmgevingsplan : Bool) : Plantoets :=
  if strijdOudPlan == strijdOmgevingsplan then oudePlantoets strijdOudPlan else .keuze

/-- Art. 4.80a0 lid 1 onder c: het omgevingsplan telt mee bij het voorschrift over de exploitatiebijdrage (art. 6.17 Wro), bij bouwen volgens een
aangewezen bouwplan (art. 6.12 Wro). -/
@[artikel "4.80a0" 1]
def art4_80a0_lid1c_omgevingsplanBijBijdrage (a : Aanvraag) (aangewezenBouwplan : Bool) (nu : Dag) : Bool :=
  art4_80a0_oudRecht a nu && a.activiteit == some .bouwen && aangewezenBouwplan

/-- Het omgevingsplan telt voor de bijdrage alleen mee bij bouwen, en niet meer als het besluit onherroepelijk is. -/
theorem art4_80a0_lid1c_alleenBouwen (a : Aanvraag) (b : Bool) (nu : Dag) (h : art4_80a0_lid1c_omgevingsplanBijBijdrage a b nu = true) :
    a.activiteit = some .bouwen ∧ ∀ d, a.besluitOnherroepelijk = some d → nu < d := by
  simp only [art4_80a0_lid1c_omgevingsplanBijBijdrage, art4_80a0_oudRecht, Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨h.1.2, fun d hd => ?_⟩
  have := h.1.1.2
  simpa [hd] using this

variable {L A : Type}

/-- De toets voor een aanvraag om te bouwen, met de plannen zelf. -/
def plantoetsBouwen (besluiten : List (RuimtelijkBesluit L A)) (p : Omgevingsplan L A) (nu : Dag) (l : L) (a : A) : Plantoets :=
  art4_80a0_lid1_toets (planstrijd .bouwen besluiten [] false nu l a) (art2_4_strijdMetOmgevingsplan p l a)

/-- **Verlenen in strijd met het oude plan kan pas als het omgevingsplan is gewijzigd.** Zolang de oude plannen er volgens art. 4.6 deel van zijn, is
strijd met het oude plan ook strijd met het omgevingsplan. De toets blijft dan die van de Wabo. -/
theorem art4_80a0_onderB_pasNaWijziging (besluiten : List (RuimtelijkBesluit L A)) (nu : Dag) (p : Omgevingsplan L A)
    (hp : p.oudeBesluiten = art4_6_oudeBesluiten besluiten nu)
    (hb : ∀ b ∈ besluiten, art4_6_lid1_deelVanOmgevingsplan b.figuur = true) (l : L) (a : A)
    (h : strijdMetPlan besluiten nu l a = true) : plantoetsBouwen besluiten p nu l a = .weigeren := by
  have h2 := art4_6_strijd_oud_plan_is_strijd_omgevingsplan besluiten nu p hp hb l a h
  simp [plantoetsBouwen, planstrijd, h, h2, art4_80a0_lid1_toets, oudePlantoets]

/-- **Een aanvrager heeft geen recht meer op de vergunning als het omgevingsplan strenger is.** Volgens het oude plan mocht het; een nieuwe regel in het
omgevingsplan maakt er een keuze van. -/
theorem art4_80a0_onderA_strenger (p : Omgevingsplan L A) (nu : Dag) (l : L) (a : A) (h : art2_4_strijdMetOmgevingsplan p l a = true) :
    plantoetsBouwen [] p nu l a = .keuze ∧ oudePlantoets (planstrijd .bouwen ([] : List (RuimtelijkBesluit L A)) [] false nu l a) = .geenGrond := by
  simp [plantoetsBouwen, planstrijd, strijdMetPlan, h, art4_80a0_lid1_toets, oudePlantoets]

/-! ## Art. 4.14: een vergunning van rechtswege -/

/-- Art. 4.14: hoe lang de vergunning van rechtswege geldt. -/
@[artikel "4.14"]
inductive Geldigheidsduur where
  /-- Zoveel jaar vanaf 1 januari 2024. -/
  | jaren (n : Nat)
  /-- Onder b: geen termijn. -/
  | onbeperkt
  deriving DecidableEq, Repr

/-- Art. 4.14: de gewone termijn, "twee jaar", als een algemene maatregel van bestuur niets anders bepaalt. -/
@[artikel "4.14"]
def art4_14_gewoneTermijn : Geldigheidsduur := .jaren 2

/-- Geldt de termijn op deze dag nog? Bij twee jaar is 31 december 2025 de laatste dag. -/
@[artikel "4.14"]
def Geldigheidsduur.loopt (g : Geldigheidsduur) (nu : Dag) : Bool :=
  decide (inwerkingtreding ≤ nu) && match g with
    | .jaren n => decide (nu < Kalender.jarenLater inwerkingtreding n)
    | .onbeperkt => true

/-- Een activiteit die op 1 januari 2024 vergunningplichtig werd. -/
@[artikel "4.14"]
structure NieuwVergunningplichtig where
  /-- Voor 1 januari 2024 zonder vergunning, "onafgebroken rechtmatig" verricht. -/
  onafgebrokenRechtmatig : Bool
  /-- Er geldt sinds 1 januari 2024 een verbod van art. 5.1, 5.3 of 5.4 Omgevingswet. -/
  nieuwVerbod : Bool
  /-- Naar aard en omvang niet anders dan voor die dag. -/
  gelijkeAardEnOmvang : Bool
  deriving DecidableEq, Repr

/-- Art. 4.14: is er op deze dag een omgevingsvergunning van rechtswege? -/
@[artikel "4.14"]
def art4_14_vergunning (a : NieuwVergunningplichtig) (duur : Geldigheidsduur) (nu : Dag) : Bool :=
  a.onafgebrokenRechtmatig && a.nieuwVerbod && a.gelijkeAardEnOmvang && duur.loopt nu

/-- Na twee jaar is de gewone vergunning van rechtswege afgelopen, voor wie dan ook. -/
theorem art4_14_afgelopen (a : NieuwVergunningplichtig) :
    art4_14_vergunning a art4_14_gewoneTermijn (Datum.nr ⟨2026, 1, 1⟩) = false ∧
      art4_14_gewoneTermijn.loopt (Datum.nr ⟨2025, 12, 31⟩) = true := by
  have h : art4_14_gewoneTermijn.loopt (Datum.nr ⟨2026, 1, 1⟩) = false := by decide +kernel
  exact ⟨by simp [art4_14_vergunning, h], by decide +kernel⟩

end Wetgeving.InvoeringswetOmgevingswet
