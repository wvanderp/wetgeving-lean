import Wetgeving.Rijk.Auteurswet.H01.Gebruik
import Wetgeving.Rijk.Auteurswet.H01.Portret
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Strafmaat

/-!
# Auteurswet, art. 31 en 35: straf op inbreuk en op het tonen van een portret

Bron: BWBR0001886, toestand 1 januari 2026 (`BWBR0001886_2026-01-01_0.xml`). <https://wetten.overheid.nl/BWBR0001886/2026-01-01>
-/

namespace Wetgeving.Auteurswet

open WetboekVanStrafrecht (Strafbedreiging gevangenisOfBoete alleenBoete maand)

/-- Art. 31: opzettelijk inbreuk maken op andermans auteursrecht; een misdrijf. -/
@[artikel "31"]
def art31_straf (opzettelijk inbreukGemaakt : Bool) : Option Strafbedreiging :=
  if opzettelijk && inbreukGemaakt then some (gevangenisOfBoete (maand 6) .vierde) else none

/-- Art. 35: een portret in het openbaar tonen of openbaar maken "zonder daartoe gerechtigd te zijn"; een overtreding. -/
@[artikel "35" 1, artikel "35" 2]
def art35_straf (p : Portret) (openbaarGemaakt : Bool) : Option Strafbedreiging :=
  if openbaarGemaakt && !p.openbaarmakingGeoorloofd then some (alleenBoete .vierde) else none

/-- **Wie een presentatie tegen de zin van de spreker online zet, pleegt een misdrijf; wie alleen zijn gezicht toont, een overtreding.** De hoogste boete is gelijk, de
celstraf staat alleen op het eerste. Zolang er niets online staat, is er geen van beide. -/
theorem straf_werkOfPortret : art31_straf true (inbreuk .voordracht .openbaarMaken false) = some (gevangenisOfBoete (maand 6) .vierde) ∧
    art35_straf (.zonderOpdracht true) true = some (alleenBoete .vierde) ∧ art35_straf (.zonderOpdracht true) false = none ∧
    art35_straf (.zonderOpdracht false) true = none ∧ art31_straf true (inbreuk .voordracht .verveelvoudigen false (some {})) = none ∧
    art31_straf false true = none ∧
    (gevangenisOfBoete (maand 6) .vierde).geldboete = (alleenBoete .vierde).geldboete := by decide

end Wetgeving.Auteurswet
