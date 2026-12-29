import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Ontbinding

/-!
# Scenario: de keuken komt niet

Een klant koopt een keuken voor € 12.000 en betaalt de helft vooruit. De winkel noemt 1 september 2026 als streefdatum, maar levert niet, omdat de montageploeg te veel werk aannam. De klant belt op 10 september. Op 1 oktober komt haar brief
aan: leveren uiterlijk 15 oktober. Ook dat gebeurt niet. Op 2 november ontbindt zij per brief. Een andere winkel vraagt € 13.000 voor dezelfde keuken.

Wanneer is de winkel in verzuim, vanaf wanneer kan de klant ontbinden, en wat krijgt zij? De personen en bedragen zijn verzonnen. Het scenario loopt door art. 6:74–6:85, 6:265–6:277 en 3:311 BW.
-/

namespace Wetgeving.BurgerlijkWetboek.Scenarios.KeukenKomtNiet

def bezorgd (d : Datum) : Bezorging := ⟨some d.nr, d.nr, false, none⟩

/-- De winkel is aansprakelijk voor zijn montageploeg. De streefdatum is geen fatale termijn, en het telefoontje is geen schriftelijke aanmaning. -/
def keuken : Tekortkoming where
  opeisbaar := Datum.nr ⟨2026, 9, 1⟩
  oorzaak := { schuldHulppersoon := true }
  gronden := [.termijn (Datum.nr ⟨2026, 9, 1⟩) (andereStrekking := true),
    .ingebrekestelling (.aanmaning .mondeling (bezorgd ⟨2026, 9, 10⟩) (Datum.nr ⟨2026, 9, 24⟩) true),
    .ingebrekestelling (.aanmaning .schriftelijk (bezorgd ⟨2026, 10, 1⟩) (Datum.nr ⟨2026, 10, 15⟩) true)]

def koop : Ruil := { prijs := 1200000, betaald := 600000, delen := 1, geleverd := 0 }

def brief : Ontbindingswijze := .verklaring .schriftelijk (bezorgd ⟨2026, 11, 2⟩)

/-- Pas de brief van 1 oktober telt: het verzuim begint op 16 oktober. Tot die dag kan de klant niet ontbinden. Op 2 november is de koop ontbonden, na zeventien dagen verzuim. Zij krijgt haar aanbetaling van € 6.000 terug, en € 1.000 omdat de
nieuwe keuken duurder is. Zij heeft tot en met 2 november 2031 om het geld op te eisen. -/
theorem uitkomst :
    keuken.eersteVerzuimdag = some (Datum.nr ⟨2026, 10, 16⟩) ∧
    keuken.magOntbinden (Datum.nr ⟨2026, 10, 15⟩) true = false ∧ keuken.magOntbinden (Datum.nr ⟨2026, 11, 2⟩) true = true ∧
    brief.op = some (Datum.nr ⟨2026, 11, 2⟩) ∧ keuken.verzuimdagen (Datum.nr ⟨2026, 11, 2⟩) = 17 ∧
    koop.ongedaan 1 = (600000, 0) ∧ art6_277_vergoeding (keuken.schadeplichtig (Datum.nr ⟨2026, 11, 2⟩)) 1300000 1200000 0 = 100000 ∧
    brief.teruggaveUiterlijk = some (Datum.nr ⟨2031, 11, 2⟩) := by
  decide +kernel

end Wetgeving.BurgerlijkWetboek.Scenarios.KeukenKomtNiet
