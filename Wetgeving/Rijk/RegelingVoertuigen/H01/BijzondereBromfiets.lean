import Wetgeving.Rijk.Wegenverkeerswet1994.H01.Begrippen

/-!
# Regeling voertuigen: bijzondere bromfiets en fiets met trapondersteuning (art. 1.1 en 5.9.8)

Bron: BWBR0025798, toestand 1 juli 2026. <https://wetten.overheid.nl/BWBR0025798/2026-07-01>

Beide begrippen komen uit art. 1 lid 1 onder e en ea van de Wegenverkeerswet 1994. Art. 5.9.8 is nieuw sinds 1 juli 2025.
-/

namespace Wetgeving.RegelingVoertuigen

open Wegenverkeerswet1994 (Voertuig art1_lid1_c_motorrijtuig art1_lid1_ea_fietsMetTrapondersteuning art1_lid1_e_d
  art1_lid1_e_bromfiets)

/-- Art. 1.1: "bijzondere bromfiets: bromfiets als bedoeld in artikel 1, eerste lid, onderdeel e, onder d, van de wet". Een
elektrische step is een voorbeeld. -/
@[artikel "1.1"]
def art1_1_bijzondereBromfiets (gehandicapt : Bool) (v : Voertuig) : Bool := art1_lid1_e_d gehandicapt v

/-- Elke bijzondere bromfiets is een bromfiets in de zin van de wet, en dus ook van de APV. Een fiets met trapondersteuning is het
nooit. -/
theorem art1_1_bijzondereBromfiets_isBromfiets (g : Bool) (v : Voertuig) (h : art1_1_bijzondereBromfiets g v = true) :
    art1_lid1_e_bromfiets g v = true ∧ art1_lid1_ea_fietsMetTrapondersteuning v = false := by
  have h' : art1_lid1_e_d g v = true := h
  refine ⟨by simp [art1_lid1_e_bromfiets, h'], ?_⟩
  cases he : art1_lid1_ea_fietsMetTrapondersteuning v
  · rfl
  · simp [art1_lid1_e_d, art1_lid1_c_motorrijtuig, he] at h'

/-- Art. 5.9.8: een fiets met trapondersteuning mag geen "voorziening met het kennelijke doel" hebben om de controle van het vermogen of
de trapondersteuning te bemoeilijken of te beïnvloeden, zoals een verborgen knop. -/
@[artikel "5.9.8"]
def art5_9_8_voldoet (v : Voertuig) (verhullendeVoorziening : Bool) : Bool :=
  !(art1_lid1_ea_fietsMetTrapondersteuning v && verhullendeVoorziening)

/-- **Een opgevoerde e-bike is een bromfiets.** Stopt de motor niet bij 25 km/h, dan is de fiets geen fiets met trapondersteuning meer.
Met een motor tot 4 kW en een snelheid tot 45 km/h is hij een bromfiets. Art. 5.9.8 geldt dan niet, maar de regels voor bromfietsen
wel. Het nieuwe verbod vult het gat ervoor: een fiets die de controle doorstaat omdat de knop nog uit staat. -/
theorem art5_9_8_opgevoerd (v : Voertuig) (p : Nat) (hm : v.motor = some (.elektro p)) (hp : p ≤ 4000) (hw : v.wielen = 2)
    (hs : v.constructiesnelheid ≤ 45) (hr : v.langsSpoorstaven = false) (ha : v.hulpmotorSchakeltAf = false) (k : Bool) :
    art1_lid1_c_motorrijtuig v = true ∧ art1_lid1_e_bromfiets false v = true ∧ art5_9_8_voldoet v k = true := by
  have he : art1_lid1_ea_fietsMetTrapondersteuning v = false := by simp [art1_lid1_ea_fietsMetTrapondersteuning, ha]
  have hc : art1_lid1_c_motorrijtuig v = true := by simp [art1_lid1_c_motorrijtuig, he, hm, hr]
  refine ⟨hc, ?_, by simp [art5_9_8_voldoet, he]⟩
  cases hd : art1_lid1_e_d false v
  · simp [art1_lid1_e_bromfiets, Wegenverkeerswet1994.art1_lid1_e_a, hc, hw, hs, hm, hd,
      Wegenverkeerswet1994.Motor.bromfietsTweewieler, hp]
  · simp [art1_lid1_e_bromfiets, hd]

/-- Een gewone e-bike met zo'n knop voldoet niet, een gewone fiets zonder motor altijd. -/
theorem art5_9_8_knop :
    art5_9_8_voldoet Wegenverkeerswet1994.voorbeeldEbike true = false ∧
      art5_9_8_voldoet Wegenverkeerswet1994.voorbeeldEbike false = true ∧ art5_9_8_voldoet { fiets := true, wielen := 2 } true = true := by
  decide

end Wetgeving.RegelingVoertuigen
