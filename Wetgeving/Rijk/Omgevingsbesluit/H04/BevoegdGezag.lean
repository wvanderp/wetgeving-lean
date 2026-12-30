import Basis.Verwijzing
import Wetgeving.Rijk.Omgevingswet.H05.BevoegdGezag

/-!
# Omgevingsbesluit, afdeling 4.1: bevoegd gezag voor de omgevingsvergunning

Toestand `BWBR0041278_2026-12-02_0`. Uitwerking van art. 5.9–5.13 Omgevingswet. Voor de APV telt
vooral de omgevingsplanactiviteit (kappen, uitweg) en wat er gebeurt als die samen met een andere
activiteit wordt aangevraagd.
-/

namespace Wetgeving.Omgevingsbesluit

open Wetgeving.Omgevingswet

/-- Art. 4.2–4.4 en 4.6–4.13, telkens lid 1 (en 4.12 lid 4): het aangewezen gezag voor één
activiteit. `none`: het college (art. 5.8 Ow).

Vereenvoudigd: bij `milieubelastend` is het college het gezag; de gevallen van art. 4.6 lid 1
onder c, 4.10 lid 1 onder a en 4.11 lid 1 onder b (zware industrie, mijnbouw, defensie) spelen
voor de APV niet en zijn niet uitgewerkt. Ook niet: een militaire luchthaven (4.9), lokaal spoor in een
vervoerregio (4.7), meststoffen (4.11a) en de zee buiten het ingedeelde gebied (4.11 lid 1 onder d). -/
@[artikel "4.1"]
def art4_1_aanwijzing : Aanwijzing
  | .omgevingsplan .provincie => some .gedeputeerdeStaten                    -- 4.6 lid 1 a
  | .omgevingsplan .rijk => some .ministerVolkshuisvesting                   -- 4.8 lid 1
  | .omgevingsplan _ => none
  | .rijksmonument archeologisch =>
      if archeologisch then some .ministerOnderwijs else none                -- 4.13
  | .ontgronding rijk =>
      some (if rijk then .ministerInfrastructuurEnWaterstaat                 -- 4.11 lid 1 a
        else .gedeputeerdeStaten)                                            -- 4.6 lid 1 b
  | .stortingOpZee => some .ministerInfrastructuurEnWaterstaat               -- 4.4 lid 1
  | .natura2000 nationaal | .floraEnFauna nationaal =>
      some (if nationaal then .ministerLandbouwEnNatuur else .gedeputeerdeStaten) -- 4.12; 4.6 lid 1 e
  | .jachtgeweer => some .korpschef                                          -- art. 5.9a Ow
  | .valkenier => some .ministerLandbouwEnNatuur                             -- 4.12 lid 4
  | .bouw | .milieubelastend => none
  | .lozing rijk =>
      some (if rijk then .ministerInfrastructuurEnWaterstaat                 -- 4.4 lid 1 a
        else .dagelijksBestuurWaterschap)                                    -- 4.2 lid 1 a en b
  | .wateronttrekking rijk =>
      some (if rijk then .ministerInfrastructuurEnWaterstaat                 -- 4.4 lid 1 a
        else .gedeputeerdeStaten)                                            -- 4.3 lid 1 a
  | .mijnbouwlocatie => some .ministerKlimaat                                -- 4.10 lid 1 b
  | .beperkingengebied .waterstaatswerk .rijk
  | .beperkingengebied .weg .rijk
  | .beperkingengebied .hoofdspoorweg _
  | .beperkingengebied .bijzondereSpoorweg _
  | .beperkingengebied .luchthaven .rijk =>
      some .ministerInfrastructuurEnWaterstaat                               -- 4.4 en 4.11 lid 1 c
  | .beperkingengebied .luchthaven _
  | .beperkingengebied .lokaleSpoorweg _ => some .gedeputeerdeStaten         -- 4.6 lid 1 d
  | .beperkingengebied .installatieInWaterstaatswerk _ =>
      some .ministerKlimaat                                                  -- 4.10 lid 1 c
  | .beperkingengebied _ _ => none
  | .waterschapsverordening => some .dagelijksBestuurWaterschap              -- 4.2 lid 1 c
  | .omgevingsverordening _ => some .gedeputeerdeStaten                      -- 4.3 lid 1 b, 4.6 lid 1 f

/-- Een mijnbouwlocatie of een mijnbouwinstallatie in een waterstaatswerk trekt de hele aanvraag naar de Minister van Klimaat
en Groene Groei (art. 4.10 lid 2 onder b en c). -/
@[artikel "4.10" 2]
def art4_10_lid2_mijnbouw : Activiteit → Bool
  | .mijnbouwlocatie | .beperkingengebied .installatieInWaterstaatswerk _ => true
  | _ => false

/-- Art. 4.6 lid 2 onder a, 4.8 lid 2 en 4.10 lid 2 met de voorrang van art. 4.15: sommige activiteiten trekken de hele
aanvraag naar zich toe ("magneet"). Nationaal belang gaat voor mijnbouw (lid 4), en mijnbouw voor provinciaal belang (lid 2).

Lid 1 laat bij nationaal en provinciaal belang samen de Minister van Binnenlandse Zaken beslissen, terwijl art. 4.8 lid 2 sinds
2 december 2026 die van Volkshuisvesting aanwijst. Hier geldt de laatste, zoals in lid 4; zie `art4_15_lid1_oudeMinister`.

Niet uitgewerkt: ontgronding vanaf 100.000 m³ en zware milieubelastende activiteiten. -/
@[artikel "4.15", artikel "4.8" 2, artikel "4.6" 2]
def art4_15_magneet (as : List Activiteit) : Option Gezag :=
  if as.contains (.omgevingsplan .rijk) then some .ministerVolkshuisvesting
  else if as.any art4_10_lid2_mijnbouw then some .ministerKlimaat
  else if as.contains (.omgevingsplan .provincie) then some .gedeputeerdeStaten
  else none

/-- Art. 4.2 lid 2 en 4.3 lid 2 met de voorrang van art. 4.5 lid 1, voor een aanvraag met alleen wateractiviteiten: een
wateronttrekking gaat naar gedeputeerde staten, en anders een lozing op regionaal water naar het waterschap.

Niet uitgewerkt: art. 4.4 lid 2, waarmee de minister voorgaat bij afvalwater van een ippc-installatie of Seveso-inrichting en
bij werk aan een waterstaatswerk door hemzelf. -/
@[artikel "4.5" 1, artikel "4.2" 2, artikel "4.3" 2]
def art4_5_magneet (as : List Activiteit) : Option Gezag :=
  if as.contains (.wateronttrekking false) then some .gedeputeerdeStaten
  else if as.contains (.lozing false) || as.contains .waterschapsverordening then some .dagelijksBestuurWaterschap
  else none

/-- De magneet voor de hele aanvraag: paragraaf 4.1.2 voor wateractiviteiten, paragraaf 4.1.3 voor de andere (art. 4.1 lid 1). -/
@[artikel "4.1" 1]
def art4_1_magneet (as : List Activiteit) : Option Gezag :=
  if as.all art1_1_wateractiviteit then art4_5_magneet as else art4_15_magneet as

/-- Wijst de eerste regel van elk artikel voor alle activiteiten hetzelfde orgaan aan, dan beslist dat ("alleen betrekking heeft
op een of meer van de volgende activiteiten"). -/
@[artikel "4.6" 1, artikel "4.8" 1, artikel "4.10" 1, artikel "4.11" 1, artikel "4.12" 1]
def eensgezind : List Activiteit → Option Gezag
  | [] => none
  | a :: as => if as.all (art4_1_aanwijzing · == art4_1_aanwijzing a) then art4_1_aanwijzing a else none

/-- Art. 4.14: een aanvraag zonder magneet waarbij het college niet betrokken is. Eén minister naast de provincie: die minister
(lid 3–7). Verschillende ministers, of de Minister van Onderwijs naast de provincie: die van Volkshuisvesting (lid 8).

Een jachtgeweer- of valkeniersactiviteit telt bij een meervoudige aanvraag niet mee (art. 5.12 lid 1 Ow noemt art. 5.9a en
5.11 lid 1 onder i niet), en voor wateractiviteiten geldt dit artikel niet; dan volgt hier geen antwoord. -/
@[artikel "4.14"]
def art4_14_gezag (as : List Activiteit) : Option Gezag :=
  if as.any (fun a => art1_1_wateractiviteit a || a == .jachtgeweer || a == .valkenier || art4_1_aanwijzing a == none) then none
  else match ((as.filterMap art4_1_aanwijzing).filter (· != .gedeputeerdeStaten)).eraseDups with
    | [] => some .gedeputeerdeStaten
    | [.ministerOnderwijs] => some .ministerVolkshuisvesting
    | [m] => some m
    | _ => some .ministerVolkshuisvesting

/-- Koppelpunt voor APV 1:1 "bevoegd gezag": het orgaan dat op de aanvraag beslist, voor zover
het Omgevingsbesluit hier is uitgewerkt. Zonder gemeentelijke activiteit (art. 5.12 lid 3 Ow) gaat de magneet voor, dan het
orgaan dat voor alles is aangewezen, dan art. 4.14. `none`: geen aanvraag, of een combinatie die hier niet is uitgewerkt. -/
@[artikel "4.1"]
def art4_1_bevoegdGezag (aanvraag : List Activiteit) : Option Gezag :=
  art5_12_gezag art4_1_aanwijzing art4_1_magneet
    (fun as => art4_1_magneet as <|> eensgezind as <|> art4_14_gezag as) aanvraag

/-- **Een activiteit van nationaal belang trekt elke aanvraag naar zich toe**, wat er verder ook in staat. -/
theorem art4_8_lid2_nationaalBelang (a b : Activiteit) (as : List Activiteit)
    (h : .omgevingsplan .rijk ∈ a :: b :: as) :
    art4_1_bevoegdGezag (a :: b :: as) = some .ministerVolkshuisvesting := by
  have hw : (a :: b :: as).all art1_1_wateractiviteit = false := by
    rw [List.all_eq_false]; exact ⟨_, h, by decide⟩
  have hc : (a :: b :: as).contains (.omgevingsplan .rijk) = true := by simpa using h
  have hm : art4_1_magneet (a :: b :: as) = some .ministerVolkshuisvesting := by
    unfold art4_1_magneet art4_15_magneet; rw [hw, hc]; rfl
  simp only [art4_1_bevoegdGezag, art5_12_gezag, hm]
  split <;> rfl

/-- **Lid 1 noemt nog de oude minister.** Geen enkele activiteit wijst de Minister van Binnenlandse Zaken aan, maar volgens de
letter van art. 4.15 lid 1 beslist hij zodra er ook een provinciaal belang bij komt. Zonder dat belang, of met een andere minister
erbij (lid 4), is het die van Volkshuisvesting. -/
theorem art4_15_lid1_oudeMinister : (∀ a, art4_1_aanwijzing a ≠ some .ministerBinnenlandseZaken) ∧
    art4_1_bevoegdGezag [.omgevingsplan .rijk, .bouw] = some .ministerVolkshuisvesting ∧
    art4_1_bevoegdGezag [.omgevingsplan .rijk, .omgevingsplan .provincie] = some .ministerVolkshuisvesting ∧
    art4_1_bevoegdGezag [.omgevingsplan .rijk, .mijnbouwlocatie] = some .ministerVolkshuisvesting := by
  refine ⟨fun a => ?_, by decide, by decide, by decide⟩
  unfold art4_1_aanwijzing
  repeat' split
  all_goals simp

/-- **Mijnbouw gaat voor de provincie en voor het college** (art. 4.10 lid 2 en 4.15 lid 2). -/
theorem art4_15_lid2_mijnbouw :
    art4_1_bevoegdGezag [.mijnbouwlocatie, .omgevingsplan .provincie] = some .ministerKlimaat ∧
    art4_1_bevoegdGezag [.omgevingsplan .gemeente, .beperkingengebied .installatieInWaterstaatswerk .rijk] = some .ministerKlimaat ∧
    art4_1_bevoegdGezag [.omgevingsplan .gemeente, .ontgronding true] = some .college := by decide

/-- **Wie bij een archeologisch monument ook een natuurvergunning van de provincie nodig heeft, krijgt een minister die over geen
van beide gaat** (art. 4.14 lid 8). Bij een rijksweg met dezelfde natuurvergunning beslist gewoon de minister van de weg (lid 5), en
bij twee ministers weer die van Volkshuisvesting. Met een valkenier of een lozing erbij geeft art. 4.14 geen antwoord. -/
theorem art4_14_archeologie :
    art4_1_bevoegdGezag [.rijksmonument true] = some .ministerOnderwijs ∧
    art4_1_bevoegdGezag [.rijksmonument true, .natura2000 false] = some .ministerVolkshuisvesting ∧
    art4_1_bevoegdGezag [.beperkingengebied .weg .rijk, .natura2000 false] = some .ministerInfrastructuurEnWaterstaat ∧
    art4_1_bevoegdGezag [.natura2000 true, .floraEnFauna false] = some .ministerLandbouwEnNatuur ∧
    art4_1_bevoegdGezag [.beperkingengebied .weg .rijk, .natura2000 true] = some .ministerVolkshuisvesting ∧
    art4_1_bevoegdGezag [.rijksmonument true, .rijksmonument true] = some .ministerOnderwijs ∧
    art4_1_bevoegdGezag [.natura2000 false, .omgevingsverordening false] = some .gedeputeerdeStaten ∧
    art4_1_bevoegdGezag [.valkenier, .natura2000 false] = none ∧
    art4_1_bevoegdGezag [.lozing true, .natura2000 false] = none := by decide

/-- **Water volgt zijn eigen voorrang** (art. 4.5): de provincie gaat voor het waterschap, en het waterschap voor het college en,
buiten de gevallen van art. 4.4 lid 2, ook voor de minister. Voor rijkswater samen met een wateractiviteit uit de
omgevingsverordening wijzen art. 4.2 tot en met 4.5 niemand aan. -/
theorem art4_5_water :
    art4_1_bevoegdGezag [.lozing false, .wateronttrekking false] = some .gedeputeerdeStaten ∧
    art4_1_bevoegdGezag [.lozing false, .lozing true] = some .dagelijksBestuurWaterschap ∧
    art4_1_bevoegdGezag [.waterschapsverordening, .beperkingengebied .waterstaatswerk .gemeente] = some .dagelijksBestuurWaterschap ∧
    art4_1_bevoegdGezag [.lozing true, .stortingOpZee] = some .ministerInfrastructuurEnWaterstaat ∧
    art4_1_bevoegdGezag [.lozing true, .stortingOpZee, .omgevingsverordening true] = none := by decide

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
