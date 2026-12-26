import Wetgeving.Gemeente.Nissewaard.FietsenstallingStationNissewaard.H01.Stalling
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H5.Parkeren
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H6.Strafbepaling

/-!
# Samenhang: het stallingverbod bij het station naast APV 5:12 en 6:1
-/

namespace Wetgeving.FietsenstallingStationNissewaard

open APVNissewaard2020

/-- **Bevinding: art. 3 verbiedt meer dan de APV toestaat.** Staat een fiets onbeheerd in een rek dat ervoor bestemd is (`onbeheerdBuitenStalling`
is onwaar), dan verbiedt het besluit dat naar de letter, maar is APV 5:12 lid 1 niet overtreden. Buiten zo'n rek zeggen beide hetzelfde. -/
theorem art3_ruimerDanApv (s : H5.Art5_12_Situatie) (hf : s.fietsOfBromfiets = true) (hl : s.locatie = art3_gebied)
    (hd : s.dag = peildatum.nr) :
    art3_letterlijkVerboden s.locatie true = true ∧
      H5.art5_12_lid1_overtreding [H5.art5_12_lid1_besluit] s = s.onbeheerdBuitenStalling := by
  have ha : H5.aangewezenOp [H5.art5_12_lid1_besluit] art3_gebied peildatum.nr = true := by decide +kernel
  simp [art3_letterlijkVerboden, H5.art5_12_lid1_overtreding, hf, hl, hd, ha]

/-- Een fout gestalde fiets kost hooguit € 550, de eerste categorie, in het verbodsgebied en in de stalling. -/
theorem straf (l : H5.DagenLezing) (s : H5.Art5_12_Situatie) :
    (H5.art5_12_lid1_overtreding [H5.art5_12_lid1_besluit] s = true →
      H6.art6_1_regime (.art5_12_lid1 [H5.art5_12_lid1_besluit] s) = .apv H6.art6_1_lid2_maximum) ∧
    (H5.art5_12_lid2_overtreding l [H5.art5_12_lid2_besluit] s = true →
      H6.art6_1_regime (.art5_12_lid2 l [H5.art5_12_lid2_besluit] s) = .apv H6.art6_1_lid2_maximum) ∧
      H6.art6_1_lid2_maximum.alsSr.maximumGeldboete .overtreding = 550 :=
  ⟨fun h => by simp only [H6.art6_1_regime, h, ite_true]; decide +kernel,
    fun h => by simp only [H6.art6_1_regime, h, ite_true]; decide +kernel, by decide +kernel⟩

end Wetgeving.FietsenstallingStationNissewaard
