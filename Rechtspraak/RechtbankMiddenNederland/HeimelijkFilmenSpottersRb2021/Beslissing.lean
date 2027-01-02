import Basis.Motivering
import Wetgeving.Rijk.WetboekVanStrafrecht.Samenhang.HeimelijkOpnemen

/-!
# Rb. Midden-Nederland 20 december 2021: filmen vanuit een auto

Bron: [ECLI:NL:RBMNE:2021:6127](https://uitspraken.rechtspraak.nl/details?id=ECLI:NL:RBMNE:2021:6127). Twee mannen volgen iemand dagenlang en filmen vanuit hun auto met een telefoon en een camera: op straat (feit 2, art. 441b Sr) en iemand in een
woning (feit 1, art. 139f Sr).
-/

namespace Rechtspraak.HeimelijkFilmenSpottersRb2021

open Wetgeving WetboekVanStrafrecht

/-- Het beeld zoals de rechtbank het beoordeelt. Rov. 4.3.2: er is geen extra handeling gedaan om de camera te verstoppen; dat vanuit een auto is gefilmd, is niet genoeg. Rov. 4.3.3.2: het filmen was wel heimelijk. -/
@[overweging "4.3.2", overweging "4.3.3.2"]
def beeld (plaats : Verblijfplaats) : Beeld := { plaats, camera := .inDeHand, kenbaar := false }

/-- **De motivering draagt de beslissing**, en daarvoor hoeft niemand te kiezen wanneer een ingebouwde camera "aangebracht" is: vrijspraak voor de straat, veroordeling voor de woning. -/
theorem beslissing_gedragen : draagkracht [Lezing441b.inVoorwerp, .eigenHandeling] (fun l => (beeld .publiek).strafbaar l == [] && (beeld .woning).strafbaar l == [art139f]) = .draagt := by decide

/-- **Een gat in de tas had de vrijspraak in een veroordeling veranderd.** Had hij de camera verstopt, dan was ook het filmen op straat strafbaar geweest. -/
theorem verstopt_strafbaar (l : Lezing441b) : ({ beeld .publiek with camera := .zelfVerstopt }).strafbaar l = [art441b] := by cases l <;> decide

end Rechtspraak.HeimelijkFilmenSpottersRb2021
