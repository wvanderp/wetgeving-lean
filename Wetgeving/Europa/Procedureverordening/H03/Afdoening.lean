import Basis.Verwijzing

/-!
# Procedureverordening, art. 38 en 42: niet-ontvankelijk en versneld

Bron: Verordening (EU) 2024/1348, geconsolideerde tekst van 27 februari 2026 (CELEX 02024R1348-20260227). Of een grond zich voordoet, is een
oordeel. Hier staat alleen welke gronden er zijn en wat zij betekenen.
-/

namespace Wetgeving.Procedureverordening

/-- De gronden van art. 38. -/
@[artikel "38" 1, artikel "38" 2]
inductive NietOntvankelijk where
  /-- Lid 1 onder a. -/
  | eersteLandVanAsiel
  /-- Lid 1 onder b. -/
  | veiligDerdeLand
  /-- Lid 1 onder c. -/
  | beschermingInAndereLidstaat
  /-- Lid 1 onder d: een internationaal strafgerecht zorgt voor herplaatsing. -/
  | herplaatsingDoorStrafgerecht
  /-- Lid 1 onder e: pas na zeven werkdagen na een terugkeerbesluit gevraagd. -/
  | laatNaTerugkeerbesluit
  /-- Lid 2: een volgend verzoek zonder nieuwe elementen. -/
  | volgendVerzoekZonderNieuws
  deriving DecidableEq, Repr

/-- Art. 38: lid 1 is een bevoegdheid ("kan"), lid 2 een plicht ("wijst … af"). -/
@[artikel "38" 1, artikel "38" 2]
def NietOntvankelijk.verplicht (g : NietOntvankelijk) : Bool := g == .volgendVerzoekZonderNieuws

/-- De gevallen a–j van art. 42 lid 1. -/
@[artikel "42" 1]
inductive Versnellingsgrond where
  /-- a: alleen zaken die er niet toe doen. -/
  | nietTerZake
  /-- b: tegenstrijdige of duidelijk onware verklaringen. -/
  | ongeloofwaardig
  /-- c: opzettelijke misleiding of een weggemaakt document. -/
  | misleiding
  /-- d: alleen om vertrek te vertragen. -/
  | vertraging
  /-- e: veilig land van herkomst. -/
  | veiligLandVanHerkomst
  /-- f: gevaar voor de nationale veiligheid of openbare orde. -/
  | gevaar
  /-- g: een volgend verzoek dat wel ontvankelijk is. -/
  | volgendVerzoek
  /-- h: onrechtmatig binnen en zonder goede reden te laat gemeld. -/
  | onrechtmatigBinnenEnLaat
  /-- i: rechtmatig binnen en zonder goede reden te laat gevraagd. -/
  | rechtmatigBinnenEnLaat
  /-- j: een land waarvan 20% of minder bescherming krijgt. -/
  | laagErkenningspercentage
  deriving DecidableEq, Repr

/-- Art. 42 lid 3: bij een niet-begeleide minderjarige mag het alleen in deze vijf gevallen. -/
@[artikel "42" 3]
def Versnellingsgrond.ookBijMinderjarige : Versnellingsgrond → Bool
  | .veiligLandVanHerkomst | .gevaar | .volgendVerzoek | .misleiding | .laagErkenningspercentage => true
  | _ => false

/-- Art. 42 lid 1 en 3: het verzoek wordt versneld behandeld. -/
@[artikel "42" 1, artikel "42" 3]
def art42_versneld (nietBegeleideMinderjarige : Bool) (gronden : List Versnellingsgrond) : Bool :=
  gronden.any fun g => !nietBegeleideMinderjarige || g.ookBijMinderjarige

/-- Een kind zonder begeleiding dat tegenstrijdig verklaart of zich te laat meldt, krijgt om die reden geen versnelde procedure. -/
theorem art42_minderjarigeGewoon :
    art42_versneld true [.nietTerZake, .ongeloofwaardig, .vertraging, .onrechtmatigBinnenEnLaat, .rechtmatigBinnenEnLaat] = false ∧
    art42_versneld false [.ongeloofwaardig] = true := by decide

/-- Wat bij een minderjarige versneld kan, kan bij een volwassene ook. -/
theorem art42_lid3_strenger (g : List Versnellingsgrond) (h : art42_versneld true g = true) : art42_versneld false g = true := by
  simp only [art42_versneld, List.any_eq_true] at h ⊢
  obtain ⟨x, hx, _⟩ := h
  exact ⟨x, hx, rfl⟩

end Wetgeving.Procedureverordening
