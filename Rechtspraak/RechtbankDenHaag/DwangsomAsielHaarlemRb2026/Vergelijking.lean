import Rechtspraak.RechtbankDenHaag.DwangsomAsielAmsterdamRb2026.Beslissing
import Rechtspraak.RechtbankDenHaag.DwangsomAsielHaarlemRb2026.Beslissing

/-!
# Waar Haarlem en Amsterdam uiteenlopen

Dezelfde rechtbank, dezelfde wet, dezelfde functie en een tegengestelde uitkomst. Lean beslist niet wie gelijk heeft: wat
"doeltreffend" vraagt, is een open norm. Wel is te bewijzen dat het verschil in één oordeel zit.
-/

namespace Rechtspraak.DwangsomAsielHaarlemRb2026

open Wetgeving

/-- Beide motiveringen dragen hun eigen beslissing. -/
theorem beide_gedragen :
    draagkracht vaststellingen.aanvullingen geenDwangsom = .draagt ∧
    draagkracht DwangsomAsielAmsterdamRb2026.vaststellingen.aanvullingen dwangsomNu = .draagt :=
  ⟨geenDwangsom_gedragen, DwangsomAsielAmsterdamRb2026.dwangsom_gedragen⟩

/-- De lezing is het enige punt waarop zij elkaar tegenspreken. Er zijn oordelen die bij Haarlem passen en die, met alleen de
lezing van Amsterdam erin, ook bij Amsterdam passen. De uitkomst slaat dan om. -/
theorem alleen_lezing_verschilt :
    ∃ o : Oordelen, vaststellingen.strookt o ∧
      DwangsomAsielAmsterdamRb2026.vaststellingen.strookt { o with lezing := .middelTotNaleving } ∧
      dwangsomNu o = false ∧ dwangsomNu { o with lezing := .middelTotNaleving } = true :=
  ⟨⟨true, .toegangEnTermijn, false, false, false, false⟩,
    by simp [Vaststellingen.strookt, vaststellingen, Vaststelling.strookt],
    by simp [Vaststellingen.strookt, DwangsomAsielAmsterdamRb2026.vaststellingen, Vaststelling.strookt],
    by decide, by decide⟩

/-- Met de lezing van Amsterdam is de motivering van Haarlem onvolledig: dan telt opeens of schadevergoeding volstaat, en dat
liet Haarlem open (r.o. 6.4). Komt ook het antwoord van Amsterdam daarop erbij, dan is de beslissing niet te dragen. -/
@[overweging "6.4"]
theorem haarlem_metLezingAmsterdam :
    draagkracht { vaststellingen with lezing := some .middelTotNaleving }.aanvullingen geenDwangsom = .onvolledig ∧
    draagkracht { vaststellingen with lezing := some .middelTotNaleving, anderMiddel := some false }.aanvullingen
      geenDwangsom = .draagtNiet := by decide

/-- Omgekeerd: met de lezing van Haarlem is de motivering van Amsterdam onvolledig, omdat Amsterdam de andere beginselen niet
bespreekt. Met de oordelen van Haarlem daarover erbij is de dwangsom niet te dragen. -/
theorem amsterdam_metLezingHaarlem :
    draagkracht { DwangsomAsielAmsterdamRb2026.vaststellingen with lezing := some .toegangEnTermijn }.aanvullingen
      dwangsomNu = .onvolledig ∧
    draagkracht { DwangsomAsielAmsterdamRb2026.vaststellingen with
      lezing := some .toegangEnTermijn, strijdDoeltreffendheid := some false, strijdGelijkwaardigheid := some false,
      strijdAndereBeginselen := some false }.aanvullingen dwangsomNu = .draagtNiet := by decide

end Rechtspraak.DwangsomAsielHaarlemRb2026
