import Wetgeving.Rijk.WetRuimtelijkeOrdening.H03.Planfiguren

/-!
# Wabo, art. 2.10 lid 1 onder c en 2.11 lid 1: weigeren wegens strijd met het plan

Bron: BWBR0024779, toestand van 19 april 2023, geldend tot en met 31 december 2023. Voor aanvragen van voor 1 januari 2024 geldt dit nog (art. 4.3 en
4.80a0 Invoeringswet Omgevingswet).
-/

namespace Wetgeving.WetAlgemeneBepalingenOmgevingsrecht

open Wetgeving.WetRuimtelijkeOrdening (RuimtelijkBesluit Voorbereidingsbesluit strijdMetPlan strijdMetVoorbereidingsbesluit)

/-- De twee activiteiten van art. 2.1 lid 1 waarvoor een plan de toets geeft. -/
@[artikel "2.1" 1]
inductive Planactiviteit where
  /-- Onder a: een bouwwerk bouwen. -/
  | bouwen
  /-- Onder b: een ander werk of werkzaamheden waarvoor het plan een vergunning eist. -/
  | werk
  deriving DecidableEq, Repr

variable {L A : Type}

/-- Art. 2.10 lid 1 onder c en 2.11 lid 1: is de activiteit in strijd met het plan? Een voorbereidingsbesluit noemt alleen art. 2.11. De regels van
provincie en Rijk (art. 4.1 lid 3 en 4.3 lid 3 Wro) zijn invoer. -/
@[artikel "2.10" 1, artikel "2.11" 1]
def planstrijd (p : Planactiviteit) (besluiten : List (RuimtelijkBesluit L A)) (vs : List (Voorbereidingsbesluit L A))
    (strijdProvincieOfRijk : Bool) (nu : Dag) (l : L) (a : A) : Bool :=
  strijdMetPlan besluiten nu l a || strijdProvincieOfRijk || (p == .werk && strijdMetVoorbereidingsbesluit vs nu l a)

/-- Een voorbereidingsbesluit houdt bouwen volgens deze grond niet tegen. (Zo'n aanvraag werd aangehouden; dat staat hier niet.) -/
theorem planstrijd_bouwen (vs : List (Voorbereidingsbesluit L A)) (nu : Dag) (l : L) (a : A) :
    planstrijd .bouwen [] vs false nu l a = false := by simp [planstrijd, WetRuimtelijkeOrdening.strijdMetPlan]

end Wetgeving.WetAlgemeneBepalingenOmgevingsrecht
