import Rechtspraak.RechtbankDenHaag.DwangsomAsielHaarlemRb2026.Kader

/-!
# Rb. Den Haag, zittingsplaats Amsterdam, 3 december 2026: wel een dwangsom

Bron: [ECLI:NL:RBDHA:2026:35910](https://uitspraken.rechtspraak.nl/details?id=ECLI:NL:RBDHA:2026:35910), r.o. 9. Het kader is
dat van de latere uitspraak van Haarlem, zodat beide met dezelfde functie worden getoetst.
-/

namespace Rechtspraak.DwangsomAsielAmsterdamRb2026

open Wetgeving DwangsomAsielHaarlemRb2026

/-- Wat de rechtbank vaststelt. Aan de andere beginselen komt zij niet toe (r.o. 9.9). -/
@[overweging "9.1", overweging "9.3", overweging "9.4", overweging "9.9"]
def vaststellingen : Vaststellingen where
  gewaarborgd := some true                       -- 9.1 (niet in geschil) en 9.4
  lezing := some .middelTotNaleving              -- 9.3
  anderMiddel := some false                      -- 9.4: schadevergoeding is "onvolledig en ontoereikend"

/-- De motivering draagt de dwangsom: zij volgt, wat er ook op de open punten had gestaan. -/
@[overweging "9.8", overweging "15"]
theorem dwangsom_gedragen : draagkracht vaststellingen.aanvullingen dwangsomNu = .draagt := by decide

/-- Hetzelfde voor elk oordeel dat bij de vaststellingen past. -/
theorem dwangsom_volgt (o : Oordelen) (h : vaststellingen.strookt o) : dwangsomNu o = true :=
  draagkracht_draagt dwangsom_gedragen o (vaststellingen.volledig o h)

/-- Twee stappen zijn nodig: de lezing van "doeltreffend" en het oordeel dat er geen ander middel is. Anders dan in Haarlem is
ook nodig dat het Unierecht het recht op tijdig beslissen waarborgt. -/
theorem stappen_nodig :
    draagkracht { vaststellingen with lezing := none }.aanvullingen dwangsomNu = .onvolledig ∧
    draagkracht { vaststellingen with anderMiddel := none }.aanvullingen dwangsomNu = .onvolledig ∧
    draagkracht { vaststellingen with gewaarborgd := none }.aanvullingen dwangsomNu = .onvolledig := by decide

end Rechtspraak.DwangsomAsielAmsterdamRb2026
