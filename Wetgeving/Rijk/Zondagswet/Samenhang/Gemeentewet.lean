import Wetgeving.Rijk.Gemeentewet.H09.Raad
import Wetgeving.Rijk.Zondagswet.H01.Slotbepalingen

/-!
# Zondagswet en Gemeentewet: wie bevoegd is (art. 2–5a en 7)
-/

namespace Wetgeving.Zondagswet

/-- De maatregelen, voorschriften en ontheffingen van art. 2 lid 2, 3 leden 2 en 3, 4 lid 3 en 5 lid 3 zijn van de burgemeester, die ook
de openbare orde handhaaft (art. 172 lid 1 Gemeentewet). Zonder die toekenning zou het college bevoegd zijn (art. 147 lid 3
Gemeentewet). -/
theorem burgemeester_nietCollege (o : Gemeentewet.Orgaan)
    (h : o ∈ [art2_lid2_bevoegd, art3_lid2_bevoegd, art3_lid3_ontheffingsorgaan, art4_lid3_ontheffingsorgaan,
      art5_lid3_bevoegd]) :
    o = Gemeentewet.art172_lid1_belast ∧ Gemeentewet.art147_overigeBevoegdheid .medebewind (some o) = .burgemeester ∧
      Gemeentewet.art147_overigeBevoegdheid .medebewind none ≠ o := by
  revert h
  cases o <;> decide

/-- De verordeningen van art. 4 lid 2 en 7 lid 4 stelt de raad vast, zoals art. 147 lid 1 Gemeentewet als regel geeft. -/
theorem raad_steltVerordeningVast :
    art4_lid2_regelgever = Gemeentewet.art147_lid1_vaststeller none ∧
      art7_lid4_regelgever = Gemeentewet.art147_lid1_vaststeller none := by decide

/-- De uitzonderingen voor onschuldige vermakelijkheden (art. 4 lid 4) en voor tradities (art. 5a) kan geen orgaan van de gemeente
maken: dat doen de Kroon en Gedeputeerde Staten. -/
theorem uitzonderingen_nietDoorGemeente (o : Gemeentewet.Orgaan) :
    art4_lid4_regelgever ≠ .gemeente o ∧ art5a_aanwijzingsorgaan ≠ .gemeente o ∧
      art4_lid4_regelgever ≠ art5a_aanwijzingsorgaan := by
  cases o <;> decide

/-- Art. 7 lid 1 is hogere regelgeving in de zin van art. 121 en 149 Gemeentewet: hoe nodig de raad het ook vindt, hij kan sport op
zondag niet verbieden. Een openbare vermakelijkheid valt buiten art. 7 lid 1. -/
theorem art7_lid1_begrenstRaad :
    Gemeentewet.art149_raadMagVerordenen true (!art7_lid1_toegestaan true false) = false ∧
      Gemeentewet.art149_raadMagVerordenen true (!art7_lid1_toegestaan true true) = true := by decide

end Wetgeving.Zondagswet
