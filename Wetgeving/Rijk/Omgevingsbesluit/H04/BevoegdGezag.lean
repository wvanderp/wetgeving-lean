import Basis.Verwijzing
import Wetgeving.Rijk.Omgevingswet.H05.BevoegdGezag

/-!
# Omgevingsbesluit, afdeling 4.1: bevoegd gezag voor de omgevingsvergunning

Toestand `BWBR0041278_2024-01-01_0`. Uitwerking van art. 5.9–5.13 Omgevingswet. Voor de APV telt
vooral de omgevingsplanactiviteit (kappen, uitweg) en wat er gebeurt als die samen met een andere
activiteit wordt aangevraagd.
-/

namespace Wetgeving.Omgevingsbesluit

open Wetgeving.Omgevingswet

/-- Art. 4.2–4.4 en 4.6–4.13, telkens lid 1 (en 4.12 lid 4): het aangewezen gezag voor één
activiteit. `none`: het college (art. 5.8 Ow).

Vereenvoudigd: bij `milieubelastend` is het college het gezag; de gevallen van art. 4.6 lid 1
onder c, 4.10 lid 1 onder a en 4.11 lid 1 onder b (zware industrie, mijnbouw, defensie) spelen
voor de APV niet en zijn niet uitgewerkt. -/
@[artikel "4.1"]
def art4_1_aanwijzing : Aanwijzing
  | .omgevingsplan .provincie => some .gedeputeerdeStaten                    -- 4.6 lid 1 a
  | .omgevingsplan .rijk => some .ministerBinnenlandseZaken                  -- 4.8 lid 1
  | .omgevingsplan _ => none
  | .rijksmonument archeologisch =>
      if archeologisch then some .ministerOnderwijs else none                -- 4.13
  | .ontgronding rijk =>
      some (if rijk then .ministerInfrastructuurEnWaterstaat                 -- 4.11 lid 1 a
        else .gedeputeerdeStaten)                                            -- 4.6 lid 1 b
  | .stortingOpZee => some .ministerInfrastructuurEnWaterstaat               -- 4.4 lid 1
  | .natura2000 nationaal | .floraEnFauna nationaal =>
      some (if nationaal then .ministerNatuur else .gedeputeerdeStaten)      -- 4.12; 4.6 lid 1 e
  | .jachtgeweer => some .korpschef                                          -- art. 5.9a Ow
  | .valkenier => some .ministerNatuur                                       -- 4.12 lid 4
  | .bouw | .milieubelastend => none
  | .lozing rijk =>
      some (if rijk then .ministerInfrastructuurEnWaterstaat                 -- 4.4 lid 1 a
        else .dagelijksBestuurWaterschap)                                    -- 4.2 lid 1 a en b
  | .wateronttrekking rijk =>
      some (if rijk then .ministerInfrastructuurEnWaterstaat                 -- 4.4 lid 1 a
        else .gedeputeerdeStaten)                                            -- 4.3 lid 1 a
  | .mijnbouwlocatie => some .ministerEconomischeZaken                       -- 4.10 lid 1 b
  | .beperkingengebied .waterstaatswerk .rijk
  | .beperkingengebied .weg .rijk
  | .beperkingengebied .hoofdspoorweg _
  | .beperkingengebied .bijzondereSpoorweg _
  | .beperkingengebied .luchthaven .rijk =>
      some .ministerInfrastructuurEnWaterstaat                               -- 4.4 en 4.11 lid 1 c
  | .beperkingengebied .luchthaven _
  | .beperkingengebied .lokaleSpoorweg _ => some .gedeputeerdeStaten         -- 4.6 lid 1 d
  | .beperkingengebied .installatieInWaterstaatswerk _ =>
      some .ministerEconomischeZaken                                         -- 4.10 lid 1 c
  | .beperkingengebied _ _ => none
  | .waterschapsverordening => some .dagelijksBestuurWaterschap              -- 4.2 lid 1 c
  | .omgevingsverordening _ => some .gedeputeerdeStaten                      -- 4.3 lid 1 b, 4.6 lid 1 f

/-- Art. 4.6 lid 2 onder a en 4.8 lid 2 met de voorrang van art. 4.15: omgevingsplanactiviteiten
van nationaal of provinciaal belang trekken de hele aanvraag naar zich toe ("magneet"). De
overige magneetactiviteiten (ontgronding vanaf 100.000 m³, zware milieubelastende activiteiten,
mijnbouw) zijn niet uitgewerkt. -/
@[artikel "4.15"]
def art4_15_magneet (as : List Activiteit) : Option Gezag :=
  if as.contains (.omgevingsplan .rijk) then some .ministerBinnenlandseZaken
  else if as.contains (.omgevingsplan .provincie) then some .gedeputeerdeStaten
  else none

/-- Koppelpunt voor APV 1:1 "bevoegd gezag": het orgaan dat op de aanvraag beslist, voor zover
het Omgevingsbesluit hier is uitgewerkt. Een meervoudige aanvraag zonder enige gemeentelijke
activiteit (art. 5.12 lid 3 Ow) geeft `none`. -/
@[artikel "4.1"]
def art4_1_bevoegdGezag (aanvraag : List Activiteit) : Option Gezag :=
  art5_12_gezag art4_1_aanwijzing art4_15_magneet (fun _ => none) aanvraag

/-- Voor een gemeentelijke omgevingsplanactiviteit (kappen, uitweg) beslist het college. -/
theorem art4_1_omgevingsplan_college :
    art4_1_bevoegdGezag [.omgevingsplan .gemeente] = some .college := by decide

/-- Kappen voor een woning met een bouwactiviteit blijft bij het college; hoort het bij een
omgevingsplanactiviteit van provinciaal belang, dan beslissen gedeputeerde staten ook over de
kap. "Bevoegd gezag" in APV 4:11 is dus niet altijd het college. -/
theorem art4_1_kap_meervoudig :
    art4_1_bevoegdGezag [.omgevingsplan .gemeente, .bouw] = some .college ∧
    art4_1_bevoegdGezag [.omgevingsplan .gemeente, .omgevingsplan .provincie] =
      some .gedeputeerdeStaten := by decide

/-- Werk in het beperkingengebied van een rijksweg: de minister, niet het college. -/
example : art4_1_bevoegdGezag [.beperkingengebied .weg .rijk] =
    some .ministerInfrastructuurEnWaterstaat := by decide

end Wetgeving.Omgevingsbesluit
