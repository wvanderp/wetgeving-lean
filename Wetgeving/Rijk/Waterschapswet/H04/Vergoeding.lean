import Wetgeving.Rijk.Gemeentewet.H06.Vergoedingen
import Wetgeving.Rijk.Waterschapswet.H04.Vereisten

/-!
# Waterschapswet, art. 32a: vergoedingen voor leden van het algemeen bestuur

Bron: BWBR0005108, toestand van 1 januari 2026.
<https://wetten.overheid.nl/BWBR0005108/2026-01-01>
-/

namespace Wetgeving.Waterschapswet

/-- Art. 32a lid 1: heeft het lid recht op een vergoeding voor het werk en een tegemoetkoming in de kosten? Niet als hij ook in het dagelijks bestuur zit: dan krijgt hij bezoldiging (art. 44). -/
@[artikel "32a" 1]
def art32a_recht (ookDagelijksBestuur : Bool) : List Gemeentewet.Vergoeding := if ookDagelijksBestuur then [] else [.werkEnKosten]

/-- Art. 32a lid 1, 2 en 4: de regeling is een verordening van het algemeen bestuur die de algemene maatregel van bestuur volgt; ook voor bijzondere kosten en voorzieningen. -/
@[artikel "32a" 1, artikel "32a" 2, artikel "32a" 4]
def art32a_verordeningGeldig (bijVerordeningAlgemeenBestuur volgensAmvb : Bool) : Bool := bijVerordeningAlgemeenBestuur && volgensAmvb

/-- Art. 32a lid 3: mag een lid dit ten laste van het waterschap krijgen? Andere vergoedingen dan de wettelijke niet; andere voordelen als de wet of een verordening ze toekent, en de verordening pas na goedkeuring door gedeputeerde staten. -/
@[artikel "32a" 3]
def art32a_lid3_toegestaan : Gemeentewet.Art99_Voordeel → Bool
  | .vergoeding krachtensWet => krachtensWet
  | .anderVoordeel krachtensWet bijVerordening goedgekeurd => krachtensWet || (bijVerordening && Awb.art10_25_kanInWerkingTreden true goedgekeurd)

/-- **Extra geld kan een waterschapsbestuurder ook met goedkeuring niet krijgen; een tablet wel.** De regels zijn gelijk aan art. 99 Gemeentewet, met dezelfde toezichthouder. -/
theorem art32a_alsGemeentewet (v : Gemeentewet.Art99_Voordeel) (d a b g : Bool) : art32a_lid3_toegestaan v = v.toegestaan ∧ art32a_lid3_toegestaan (.vergoeding false) = false ∧ art32a_lid3_toegestaan (.anderVoordeel false b g) = (b && g) ∧
    art32a_lid3_toegestaan (.anderVoordeel true b g) = true ∧ (art32a_recht d = [] ↔ d = true) ∧ art32a_verordeningGeldig a b = (a && b) := by
  refine ⟨?_, rfl, by cases b <;> cases g <;> rfl, by cases b <;> cases g <;> rfl, by cases d <;> decide, rfl⟩
  cases v with
  | vergoeding k => cases k <;> rfl
  | anderVoordeel k b g => cases k <;> cases b <;> cases g <;> rfl

end Wetgeving.Waterschapswet
