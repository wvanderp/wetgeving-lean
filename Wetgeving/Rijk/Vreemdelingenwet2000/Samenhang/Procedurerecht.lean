import Wetgeving.Europa.Procedurerichtlijn.H03.Behandeling
import Wetgeving.Europa.Procedureverordening.H06.Toepassing
import Wetgeving.Rijk.Vreemdelingenwet2000.H03.Beslistermijn

/-!
# De beslistermijn van de wet naast het Europese procedurerecht

Tot 12 juni 2026 zette art. 42 en 43 (oud) art. 31 van de Procedurerichtlijn om. Daarna geldt art. 35 van de Procedureverordening rechtstreeks.
-/

namespace Wetgeving.Vreemdelingenwet2000

/-- **De wet en de verordening trekken dezelfde grens**: het oude art. 42 geldt precies zolang de richtlijn geldt. Er is dus geen aanvraag die tussen
wal en schip valt. -/
theorem overgang_zelfdeGrens (ingediend : Dag) :
    stb2026_127_artIX_lid6_oudeBeslistermijn ingediend = true ↔
      Procedureverordening.art79_lid3_procedurerecht ingediend = .richtlijn2013_32 := by
  have h : pactdatum = Procedureverordening.art79_lid2_vanaf := rfl
  by_cases hi : ingediend < Procedureverordening.art79_lid2_vanaf.nr <;>
    simp [stb2026_127_artIX_lid6_oudeBeslistermijn, stb2026_127_artIX_lid6_oudRecht, Procedureverordening.art79_lid3_procedurerecht, h, hi]

/-- Art. 42 lid 1, 4 en 5 (oud) gaf precies de termijn van art. 31 lid 3 van de richtlijn. -/
theorem art42_volgtRichtlijn (d : Datum) (hd : d.geldig = true) (v : Beslisverlenging) :
    (art42_lid1_uitersteBeslisdatum d v).nr =
      Procedurerichtlijn.art31_lid3_uiterlijk d.nr { gewoon := v.lid4, uitzonderlijk := v.lid5 } := by
  simp [art42_lid1_uitersteBeslisdatum, Procedurerichtlijn.art31_lid3_uiterlijk, Kalender.maandenLater, Kalender.datumVan_nr d hd]

/-- Wat art. 42 (oud) aan verlenging toestond, stond de richtlijn ook toe. Vóór 28 maart 2025 was de wet strenger voor de minister: drie extra
maanden konden toen niet zonder de eerste verlenging. -/
theorem art42_verlengingBinnenRichtlijn (v : Beslisverlenging) (m : Bool) (h : v.toegestaan m = true) :
    ({ gewoon := v.lid4, uitzonderlijk := v.lid5 } : Procedurerichtlijn.Verlenging).toegestaan = true ∧
    ({ lid5 := 3 } : Beslisverlenging).toegestaan false = false ∧ ({ lid5 := 3 } : Beslisverlenging).toegestaan true = true := by
  refine ⟨?_, rfl, rfl⟩
  simp only [Beslisverlenging.toegestaan, Bool.and_eq_true] at h
  simp only [Procedurerichtlijn.Verlenging.toegestaan, Bool.and_eq_true]
  exact h.1

/-- Art. 43 (oud) noemde de grens van 21 maanden van art. 31 lid 5 van de richtlijn. -/
theorem art43_oud_grens (d : Datum) (hd : d.geldig = true) :
    (art43_lid1_uiterste d).nr = Procedurerichtlijn.art31_lid5_uiterlijk d.nr := by
  simp [art43_lid1_uiterste, Procedurerichtlijn.art31_lid5_uiterlijk, Kalender.maandenLater, Kalender.datumVan_nr d hd]

end Wetgeving.Vreemdelingenwet2000
