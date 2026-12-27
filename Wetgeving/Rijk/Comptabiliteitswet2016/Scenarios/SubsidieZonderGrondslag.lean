import Wetgeving.Rijk.Comptabiliteitswet2016.H07.Onderzoek

/-!
# Scenario: een ministerie gaf subsidie zonder rechtsgrond

**Het verhaal.** Een verzonnen ministerie betaalde in 2026 veertig miljoen euro subsidie zonder dat daar een regeling voor was. Bij het onderzoek van het jaarverslag maakt de Algemene Rekenkamer bezwaar; de minister ontvangt dat op 15 april 2027. De minister antwoordt op 10 mei dat het geld al op is. Op 17 mei handhaaft de Rekenkamer haar
bezwaar. Op 19 mei is het Verantwoordingsdag. De slotwet wordt vlot aangenomen, en beide Kamers willen de zaak voor de zomer afronden. Een indemniteitswet is er dan nog niet.

**De vragen.** Mocht de Rekenkamer op 10 mei al beslissen, toen het antwoord binnen was? Wanneer moet het voorstel voor een indemniteitswet er zijn? Kan de minister vóór de zomer decharge krijgen? En als het geld wel volgens de regels, maar ondoelmatig was besteed?

**De artikelen.** Art. 2.37 (Verantwoordingsdag), 2.40 (decharge), 7.14 lid 3 (voorbehoud), 7.21 (bezwaar) en 7.22 (handhaving en indemniteit) Comptabiliteitswet 2016.
-/

namespace Wetgeving.Comptabiliteitswet2016.Scenarios.SubsidieZonderGrondslag

def dag (maand d : Nat) : Dag := Datum.nr ⟨2027, maand, d⟩

def bezwaar : Bezwaar := { ontvangen := dag 4 15, gehandhaafd := some (dag 5 17), rechtmatigheid := true }

/-- Hetzelfde geld volgens de regels, maar verspild. -/
def verspild : Bezwaar := { bezwaar with rechtmatigheid := false }

/-- De stand voor de zomer: verklaring en slotwet zijn er, beide Kamers zijn akkoord, een indemniteitswet ontbreekt. -/
def voorDeZomer (b : Bezwaar) : Decharge := b.decharge true true false true true

/-- **De Kamers willen decharge verlenen, maar kunnen het niet: eerst moet een wet het onrechtmatige geld goedkeuren.** De Rekenkamer moest wachten tot 16 mei, ook al had de minister eerder geantwoord. Het voorstel moet er op 17 juli zijn; daarna licht zij de Tweede Kamer in. Was het geld alleen verspild, dan stond dat in het rapport en
kreeg de minister gewoon decharge. -/
theorem uitkomst : bezwaar.magBeslissen (dag 5 10) = false ∧ bezwaar.magBeslissen (dag 5 15) = false ∧ bezwaar.magBeslissen (dag 5 16) = true ∧ Cyclusstuk.jaarverslagen.uiterlijk 2026 0 false = dag 5 19 ∧ bezwaar.indemniteitUiterlijk = some (dag 7 17) ∧ bezwaar.moetKamerWaarschuwen none (dag 7 18) = true ∧ (voorDeZomer bezwaar).verleend = false ∧
    (bezwaar.decharge true true true true true).verleend = true ∧ (voorDeZomer verspild).verleend = true ∧ verspild.inRapport = true ∧ voorbehouden true (some bezwaar) = ["vaststelling van de slotverschillen", "indemniteitswet"] ∧ voorbehouden true (some verspild) = ["vaststelling van de slotverschillen"] := by decide +kernel

end Wetgeving.Comptabiliteitswet2016.Scenarios.SubsidieZonderGrondslag
