import Wetgeving.Rijk.AlgemeneWetInzakeRijksbelastingen.H05.BezwaarEnBeroep
import Wetgeving.Rijk.AlgemeneWetInzakeRijksbelastingen.H09.Strafbeschikking
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H07.Bezwaar
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek2.Strafbeschikkingsprocedure

namespace Wetgeving.AlgemeneWetInzakeRijksbelastingen

/-- Zonder uitzonderingsgrond moet het bestuursorgaan in bezwaar gelegenheid geven om te worden
gehoord (art. 7:2 Awb). Art. 25 lid 1 AWR vereist een verzoek van de belanghebbende. -/
theorem art25_lid1_horen_opVerzoek :
    Awb.art7_2_horen {} = true ∧ art25_lid1_horen false = false ∧
    art25_lid1_horen true = true := by decide

/-- Art. 76 lid 3 AWR controleert of de verdachte is gehoord. Voor een strafbeschikking met alleen
een geldboete ligt de grens gelijk aan die voor de verplichte raadsman in art. 257c lid 2 Sv. -/
theorem art76_lid3_zelfdeGrens (s : FiscaleStrafbeschikking) :
    art76_lid3_nageleefd { s with verdachteVoorafGehoord := false } =
      !WetboekVanStrafvordering.art257c_raadsmanVereist s.basis.geldboete := by
  by_cases h : s.basis.geldboete ≤ 2000
  · simp [art76_lid3_nageleefd, WetboekVanStrafvordering.art257c_raadsmanVereist, h, Nat.not_lt.mpr h]
  · simp [art76_lid3_nageleefd, WetboekVanStrafvordering.art257c_raadsmanVereist, h, Nat.lt_of_not_ge h]

end Wetgeving.AlgemeneWetInzakeRijksbelastingen
