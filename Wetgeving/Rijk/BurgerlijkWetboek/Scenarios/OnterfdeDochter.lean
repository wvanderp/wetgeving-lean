import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.VerdelingNalatenschap
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.Vereffening

/-!
# Scenario: de onterfde dochter

Hans overlijdt op 12 januari 2026. Hij laat zijn vrouw Ria, zoon Bram en dochter Anna achter. In zijn testament onterft hij Anna en vermaakt hij € 20.000 aan een vriend. De goederen zijn € 260.000 waard, hij had € 14.000 schuld en de uitvaart
kost € 6.000. In 2024 schonk hij een andere vriend € 60.000. Bram heeft geen kinderen, Anna ook niet. Anna vraagt op 1 maart 2026 haar legitieme portie.

Hoeveel kan Anna vragen, van wie, en wanneer krijgt zij het? Wat gebeurt er met het legaat? De personen en bedragen zijn verzonnen. Het scenario loopt door art. 4:1, 4:7, 4:13, 4:64–4:67, 4:79–4:85 en 4:125 BW.
-/

namespace Wetgeving.BurgerlijkWetboek.Scenarios.OnterfdeDochter

def overleden : Dag := Datum.nr ⟨2026, 1, 12⟩

/-- De € 60.000 aan de vriend, binnen vijf jaar voor het overlijden. -/
def schenking : Gift := { vorm := .gewoon 60000, prestatie := Datum.nr ⟨2024, 5, 1⟩ }

def boedel : Boedel := { goederen := 260000, schulden := [(.vanErflater, 14000), (.lijkbezorging, 6000), (.legaat, 20000)] }

/-- Ria, Bram en Anna tellen allen mee, ook al is Anna onterfd. -/
def portie : Nat := art4_64_portie (boedel.legitimaireMassa [schenking] overleden) (art4_64_aantal true 2 0)

/-- Zolang Ria leeft en niet failliet is. -/
def vordering : Legitiemeopeisbaarheid := { begin' := overleden, verdeeldNaar13 := true }

/-- Anna is geen erfgenaam, maar kan € 50.000 vragen: een zesde van € 300.000, waarin de schenking meetelt. Zij moet bij Ria zijn, want met Bram als erfgenaam geldt de wettelijke verdeling. De nalatenschap is groot genoeg, dus de begiftigde vriend hoeft
niets terug te geven. Zij was op tijd, maar krijgt het geld pas als Ria overlijdt. Het legaat van € 20.000 blijft heel en is vanaf 13 juli 2026 opeisbaar. -/
theorem uitkomst :
    art4_1_gronden true true (some .onterving) = [] ∧ art4_13_vanToepassing true .gehuwd 1 false = true ∧ portie = 50000 ∧
    boedel.legitiemeUitNalatenschap [portie] = [50000] ∧ legitiemeSchuldenaren true true (art4_89_tekort portie 50000 0) schenking.waarde = [.echtgenoot] ∧
    decide (Datum.nr ⟨2026, 3, 1⟩ ≤ art4_85_verklarenTot overleden none) = true ∧ vordering.opeisbaar (Datum.nr ⟨2040, 1, 1⟩) = false ∧
    { vordering with langstlevende := { overleden := some (Datum.nr ⟨2041, 6, 1⟩) } }.opeisbaar (Datum.nr ⟨2041, 6, 1⟩) = true ∧
    { boedel with schulden := (.legitieme, portie) :: boedel.schulden }.voorLegaten = 190000 ∧ art4_125_opeisbaar overleden none = Datum.nr ⟨2026, 7, 13⟩ := by
  decide +kernel

end Wetgeving.BurgerlijkWetboek.Scenarios.OnterfdeDochter
