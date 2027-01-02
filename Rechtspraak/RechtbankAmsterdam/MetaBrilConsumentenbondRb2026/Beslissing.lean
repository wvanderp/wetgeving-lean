import Rechtspraak.RechtbankAmsterdam.MetaBrilOfflimitsRb2026.Beslissing
import Wetgeving.Europa.AVG.H03.Informatie

/-!
# Rb. Amsterdam 24 december 2026: de zaak van de Consumentenbond over de Meta-bril

Bron: [ECLI:NL:RBAMS:2026:12602](https://uitspraken.rechtspraak.nl/details?id=ECLI:NL:RBAMS:2026:12602). Dezelfde rechter deed dezelfde dag uitspraak in [de zaak van Offlimits en Firewall](../MetaBrilOfflimitsRb2026/README.md); het
oordeel over de AVG is bijna woordelijk gelijk en gebruikt hier hetzelfde kader.
-/

namespace Rechtspraak.MetaBrilConsumentenbondRb2026

open Wetgeving MetaBrilOfflimitsRb2026

/-- Rov. 4.36–4.39: ook hier heeft Meta geen verantwoording afgelegd. -/
@[overweging "4.36", overweging "4.37", overweging "4.38", overweging "4.39"]
def verantwoording : AVG.Beginselen := { transparant := some false }

/-- **De motivering draagt het verwerkingsverbod**, voor dezelfde twee verwerkingen als in de andere zaak. -/
theorem verwerkingsverbod_gedragen (p : Proces) : verwerkingsverbod true true verantwoording p = true ↔ p = .naUpload ∨ p = .aiAssistent := by cases p <;> decide

/-- Hoe Meta wie is gefilmd inlicht over beelden die zij van de drager krijgt. Rov. 4.39: zij maakt niet kenbaar wie zij is en waarvoor zij de beelden gebruikt. Rov. 4.53: iedereen persoonlijk inlichten is onmogelijk. -/
@[overweging "4.39", overweging "4.53"]
def inlichting (bijBetrokkene : Bool) : AVG.Inlichting := { bijBetrokkene, onmogelijkOfOnevenredig := true }

/-- **Onmogelijk, en toch in overtreding.** De rechter vindt dat Meta de informatieplicht schendt (rov. 4.39), en wijst een gebod om iedereen in te lichten af omdat dat niet kan (rov. 4.53). Dat spreekt elkaar niet tegen: wie beelden van een ander krijgt en niemand
kan bereiken, moet de informatie openbaar maken (art. 14 lid 5 onder b AVG). Had Meta dat gedaan, dan was aan de plicht voldaan. -/
theorem inlichten_onmogelijk (b : Bool) : (inlichting b).voldaan = false ∧ ({ inlichting false with openbaarGemaakt := true }).voldaan = true := by cases b <;> decide

/-- Rov. 4.48 en 4.49: vordering III, "passende maatregelen" tegen heimelijk filmen. -/
@[overweging "4.48", overweging "4.49", overweging "4.50"]
def maatregelgebod (bepaaldGenoeg belangNaastAndereVonnis onrechtmatig : Bool) : Bool :=
  bepaaldGenoeg && BurgerlijkWetboek.art3_296_lid1_veroordeling { verplicht := onrechtmatig, gevorderdDoorGerechtigde := true, voldoendeBelang := belangNaastAndereVonnis }

/-- **Gelijk krijgen en toch verliezen.** Dat het aanbieden onrechtmatig is, helpt de Consumentenbond niet: haar eis was te vaag, en het verkoopverbod in de andere zaak neemt haar belang weg. Elk van de twee is genoeg. -/
theorem maatregelgebod_afgewezen (x o : Bool) : maatregelgebod false x o = false ∧ maatregelgebod x false o = false ∧ maatregelgebod true true true = true := by
  cases x <;> cases o <;> decide

/-! ## Twee vonnissen naast elkaar -/

/-- Rov. 4.59 en 5.1: dit verbod gaat twee weken na het vonnis in. -/
@[overweging "4.59", overweging "5.1"]
def ingang : Dag := Datum.nr ⟨2026, 12, 24⟩ + weken 2

/-- Rov. 5.3. -/
@[overweging "4.59", overweging "5.3"]
def dwangsom (betekend : Option Dag) : WetboekVanBurgerlijkeRechtsvordering.Dwangsomveroordeling where
  vorm := .perTijdseenheid 100000 (some 10000000)
  betekend
  pasVanaf := some (Datum.nr ⟨2027, 1, 18⟩)

/-- **Hetzelfde verbod, twee ingangsdata.** Hier geldt het verbod vanaf 7 januari, in de andere zaak meteen. Aan de twee weken heeft Meta Ierland dus niets. De dwangsommen lopen wel gelijk, vanaf 18 januari, en tellen op: elke dag
€ 200.000, samen ten hoogste € 20.000.000, als beide vonnissen zijn betekend. -/
theorem tweeVonnissen (b : Dag) (k : Nat) : ingang = Datum.nr ⟨2027, 1, 7⟩ ∧
    (∀ d, (dwangsom (some b)).loopt d = (MetaBrilOfflimitsRb2026.dwangsom (some b)).loopt d) ∧
    (dwangsom (some b)).vorm.verbeurd k + (MetaBrilOfflimitsRb2026.dwangsom (some b)).vorm.verbeurd k = min (200000 * k) 20000000 := by
  refine ⟨by decide +kernel, fun _ => rfl, ?_⟩
  simp only [dwangsom, MetaBrilOfflimitsRb2026.dwangsom, WetboekVanBurgerlijkeRechtsvordering.Dwangsomvorm.verbeurd, Option.elim]
  omega

end Rechtspraak.MetaBrilConsumentenbondRb2026
