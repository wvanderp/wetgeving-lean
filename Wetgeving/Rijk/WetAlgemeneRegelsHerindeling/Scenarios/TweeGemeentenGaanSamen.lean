import Wetgeving.Rijk.WetAlgemeneRegelsHerindeling.H02.Bevoegdheid
import Wetgeving.Rijk.WetAlgemeneRegelsHerindeling.H05.Voorschriften
import Wetgeving.Rijk.WetAlgemeneRegelsHerindeling.H06.Rechtsopvolging
import Wetgeving.Rijk.WetAlgemeneRegelsHerindeling.H07.Zittingsduur

/-!
# Scenario: twee gemeenten gaan samen

Oosterwoud (22.000 inwoners) en Westerwoud (14.000) worden opgeheven en gaan samen op in de nieuwe gemeente Woudstad. De herindelingswet treedt op
1 juli 2027 in werking. Wanneer bestaat Woudstad, wie regelt de verkiezing, wanneer wordt er gestemd, hoe groot is de raad en hoe lang blijft hij? Mag een
hond in Westerwoud in 2029 nog los volgens de oude verordening, en in 2030?

De gemeenten zijn verzonnen. Het scenario volgt art. 1, 3, 28, 44, 52, 55, 56 en 56e van de Wet algemene regels herindeling, art. 8 Gemeentewet en art. C 4 Kieswet.
-/

namespace Wetgeving.WetAlgemeneRegelsHerindeling.Scenarios.TweeGemeentenGaanSamen

open Wetgeving.Kalender

def oosterwoud : Fusiegemeente := ⟨"Oosterwoud", 22000⟩
def westerwoud : Fusiegemeente := ⟨"Westerwoud", 14000⟩

/-- De datum van herindeling. -/
def h : Datum := datumVanHerindeling ⟨2027, 7, 1⟩

/-- Woudstad bestaat vanaf 1 januari 2028, en alleen een wet kan dat regelen. Oosterwoud bereidt de verkiezing voor: kandidaatstelling op 11 oktober,
stemming op 24 november 2027, 25 zetels. De raad komt op maandag 3 januari bijeen. De verkiezing van 2030 slaat Woudstad over; de raad blijft tot
29 maart 2034. De oude hondenregels gelden tot en met 31 december 2029, en de schulden van Westerwoud zijn vanaf het begin van Woudstad. -/
theorem uitkomst :
    h = ⟨2028, 1, 1⟩ ∧
    (Gebiedswijziging.instellingOfOpheffing.onderwerp false).bevoegd .gelijkluidendeRaadsbesluiten = false ∧
    art52_voorbereider [westerwoud, oosterwoud] = some oosterwoud ∧
    datumVan (art55_lid2_kandidaatstelling h.jaar) = ⟨2027, 10, 11⟩ ∧
    datumVan (art55_lid2_stemming (art55_lid2_kandidaatstelling h.jaar)) = ⟨2027, 11, 24⟩ ∧
    art55_lid1_raadsleden [oosterwoud.inwoners, westerwoud.inwoners] = 25 ∧
    datumVan (art56_lid3_eersteVergadering h.nr none) = ⟨2028, 1, 3⟩ ∧
    datumVan (Kieswet.art_C1_lid2_aftreden (aftreedjaar h.jaar)) = ⟨2034, 3, 29⟩ ∧
    nieuweGemeente_oudGeldt h ⟨2029, 12, 31⟩ true none = true ∧
    nieuweGemeente_oudGeldt h ⟨2030, 1, 1⟩ true none = false ∧
    art44_lid1_opvolger ["Woudstad"] none = some "Woudstad" := by
  decide +kernel

end Wetgeving.WetAlgemeneRegelsHerindeling.Scenarios.TweeGemeentenGaanSamen
