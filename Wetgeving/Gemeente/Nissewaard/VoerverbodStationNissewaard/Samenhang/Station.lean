import Wetgeving.Gemeente.Nissewaard.VoerverbodStationNissewaard.H01.Voerverbod
import Wetgeving.Gemeente.Nissewaard.CameratoezichtNissewaard.H01.Aanwijzing
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H6.Strafbepaling

/-!
# Samenhang: het voerverbod naast het cameratoezicht en de strafbepaling
-/

namespace Wetgeving.VoerverbodStationNissewaard

open APVNissewaard2020

/-- **Waar voeren verboden is, hangen ook camera's.** Het gebied ligt tussen dezelfde vier straten als het cameragebied "Metro- en Busstation
Spijkenisse Centrum" in versie 3 van dat besluit. Op de peildatum gelden beide. -/
theorem zelfdeGebied_alsCameras :
    (CameratoezichtNissewaard.station_grenzen false).all art2_grenzen.contains = true ∧
    art2_grenzen.all (CameratoezichtNissewaard.station_grenzen false).contains = true ∧
    CameratoezichtNissewaard.art1_aangewezen .stationSpijkenisseCentrum peildatum = true ∧
    art3_looptijd.geldtOp peildatum = true := by decide

/-- Voeren op het station kost hooguit € 550, de eerste categorie. -/
theorem voeren_straf (s : H2.Art2_60_Situatie) (h : H2.art2_60_overtreding H2.art2_60_besluiten s = true) :
    H6.art6_1_regime (.art2_60_lid1 H2.art2_60_besluiten s) = .apv H6.art6_1_lid2_maximum ∧
      H6.art6_1_lid2_maximum.alsSr.maximumGeldboete .overtreding = 550 :=
  ⟨by simp only [H6.art6_1_regime, h, ite_true]; decide +kernel, by decide +kernel⟩

end Wetgeving.VoerverbodStationNissewaard
