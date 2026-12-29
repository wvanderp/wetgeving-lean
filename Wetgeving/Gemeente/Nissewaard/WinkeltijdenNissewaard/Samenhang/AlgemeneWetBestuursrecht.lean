import Wetgeving.Gemeente.Nissewaard.WinkeltijdenNissewaard.H01.Slotbepalingen
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H05.Toezicht

/-!
# Verordening Winkeltijden Nissewaard 2021 en Algemene wet bestuursrecht: toezicht (art. 6)
-/

namespace Wetgeving.WinkeltijdenNissewaard

/-- Art. 6 wijst zelf niemand aan. Wie het college niet heeft aangewezen, is geen toezichthouder in de zin van art. 5:11 Awb en heeft
de bevoegdheden van die wet dus niet; wie wel is aangewezen, heeft ze alleen voor deze verordening. -/
theorem art6_alleenNaAanwijzing {Persoon V : Type} (aangewezen : Persoon → Bool) (p : Persoon) (vanVerordening : V → Bool)
    (v : V) :
    Awb.art5_11_toezichthouder (some (.krachtensWettelijkVoorschrift (art6_toezichthouder aangewezen p))) vanVerordening v =
        true ↔
      vanVerordening v = true ∧ aangewezen p = true := by
  simp [Awb.art5_11_toezichthouder, art6_toezichthouder]

/-- Het orgaan dat de ontheffing verleent, wijst ook de toezichthouders aan: het college. -/
theorem art6_zelfdeOrgaanAlsArt3 :
    art6_aanwijzendOrgaan = art3_lid1_bevoegd ∧ art6_aanwijzendOrgaan = Winkeltijdenwet.art3_lid2_ontheffingsorgaan := by
  decide

end Wetgeving.WinkeltijdenNissewaard
