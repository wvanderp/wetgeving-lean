import Wetgeving.Rijk.Provinciewet.Samenhang.GemeentewetOrganen
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Commissies
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Vergadering

/-!
# Provincies in een gemeenschappelijke regeling

Doet er een provincie mee (hoofdstuk II, IV, VI en VII), dan komen de regels over vergaderen, geheimhouden en vergoeden uit de Provinciewet. De regels zelf staan in `H01`; hier staat wat dat voor een provincie betekent.
-/

namespace Wetgeving.WetGemeenschappelijkeRegelingen

/-- De organen van art. 6 Provinciewet onder hun gedeelde naam. -/
@[artikel "40" 1]
def Orgaan.vanProvincie (o : Provinciewet.Orgaan) : Orgaan := .vanGemeente o.alsGemeente

/-- Provinciale staten, gedeputeerde staten en de commissaris kunnen elk een regeling treffen, en geen twee vallen samen. -/
theorem Orgaan.vanProvincie_volledig (o : Orgaan) : (Provinciewet.art6_organen.filter (vanProvincie · == o)).length = 1 ∧ vanProvincie .staten = .vertegenwoordiging := by cases o <;> decide

/-- **Een samenwerkingsverband van provincies houdt zijn deuren minder snel dicht dan provinciale staten zelf.** Voor het algemeen bestuur geldt altijd een vijfde (art. 22 lid 4), voor provinciale staten een tiende. -/
theorem besloten_strengerDanStaten : besloten 10 1 false true = false ∧ Provinciewet.art23_besloten (Provinciewet.art23_lid2_deurenDicht 10 1 false) true = true ∧
    besloten 10 2 false true = true ∧ art22_lid1_noemt "23" ⟨2027, 1, 1⟩ = false := by decide +kernel

/-- Ook een algemeen bestuur met een provincie kan vanaf 1 januari 2027 digitaal vergaderen, onder de eisen van art. 19a Provinciewet, en eerder niet. -/
theorem elektronisch_provincie (v : Provinciewet.DigitaleVergadering) : magElektronisch v.alsRaad ⟨2027, 1, 1⟩ = v.toegestaan ⟨2027, 1, 1⟩ ∧ magElektronisch v.alsRaad ⟨2026, 12, 31⟩ = v.toegestaan ⟨2026, 12, 31⟩ := by
  have h := Provinciewet.art19a_alsGemeentewet v
  refine ⟨?_, ?_⟩
  · rw [(elektronisch_alsRaad _).1, (Provinciewet.art19a_vanaf2027 v).2, h.2.1]
  · rw [(elektronisch_alsRaad _).2, (Provinciewet.art19a_vanaf2027 v).1]

/-- **Een statenlid krijgt in de gemeenschappelijke adviescommissie wel een vergoeding per vergadering, in een commissie van de eigen provincie niet** (art. 94 lid 1 Provinciewet). De regeling daarvan gaat naar de minister. -/
theorem adviescommissie_statenlid : vergoedingAdviescommissieRaden true = [.vergaderingEnReis] ∧ Provinciewet.recht false (.commissielid true) = [] ∧ Provinciewet.vergoedingsverordeningNaar "94" = some .onzeMinister := by decide

/-- Wie in een commissie voor het algemeen bestuur spreekt, is ook volgens art. 22 Provinciewet beschermd: de twee wetten geven dezelfde bescherming. -/
theorem commissie_onschendbaar_provincie (h : Hoofdstuk) (hp : h.metProvincie = true) (n : Bool) (a : Gemeentewet.Aanspraak) : Commissie.adviesAlgemeenBestuur.onschendbaar h n a = Provinciewet.onschendbaar n .raad a := by
  cases h <;> first | exact absurd hp (by decide) | (cases n <;> cases a <;> rfl)

end Wetgeving.WetGemeenschappelijkeRegelingen
