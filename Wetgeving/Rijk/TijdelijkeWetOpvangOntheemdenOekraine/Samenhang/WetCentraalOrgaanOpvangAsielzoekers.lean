import Wetgeving.Rijk.TijdelijkeWetOpvangOntheemdenOekraine.H01.RegelsEnGegevens

/-!
# Gemeente of COA: wie vangt een ontheemde op?

Art. 8 van de Tijdelijke wet haalde ontheemden uit de taak van het COA. In het laatste jaar van de wet sluiten de twee niet meer op elkaar aan.
-/

namespace Wetgeving.TijdelijkeWetOpvangOntheemdenOekraine

open UitvoeringsbesluitTijdelijkeBescherming (Lidstaatkeuze)

/-- Beide wetten omschrijven "ontheemde" gelijk. -/
theorem ontheemde_zelfdeBegrip (k : Lidstaatkeuze) (v : Vreemdeling) (d : Dag) :
    WetCentraalOrgaanOpvangAsielzoekers.art1_ontheemde k v.verblijf v.herkomst d = art1_ontheemde k v d := rfl

/-- Art. 3 Wet COA toegepast op deze vreemdeling, als asielzoeker. -/
def coaVangtOp (k : Lidstaatkeuze) (v : Vreemdeling) (verval : Option Dag) (d : Dag) : Bool :=
  WetCentraalOrgaanOpvangAsielzoekers.art3_belast true false
    (WetCentraalOrgaanOpvangAsielzoekers.art1_ontheemde k v.verblijf v.herkomst d) verval d

/-- **Zolang iemand ontheemde is, vangt de gemeente hem op en het COA niet.** -/
theorem ontheemde_alleenGemeente (k : Lidstaatkeuze) (v : Vreemdeling) (verval : Option Dag) (d : Dag) (h : art1_ontheemde k v d = true)
    (hi : art10_lid1_inwerking.nr ≤ d) (hv : WetCentraalOrgaanOpvangAsielzoekers.art21a_nogVanKracht verval d = true) :
    art2_lid1_collegeVangtOp k v verval d = true ∧ coaVangtOp k v verval d = false := by
  constructor
  · have : verval.all (fun x => decide (d < x)) = true := hv
    simp [art2_lid1_collegeVangtOp, vanToepassing, h, hi, this, art2_draagtZorg]
  · simp only [coaVangtOp, ontheemde_zelfdeBegrip, h]
    exact WetCentraalOrgaanOpvangAsielzoekers.art3_lid4_uitgesloten true false verval d hv

/-- **Bevinding: in het laatste jaar van de wet hebben gemeente en COA allebei de taak.** Is de bescherming geëindigd, dan is niemand meer ontheemde in de
zin van art. 1 Wet COA en sluit art. 3 lid 4 niemand meer uit. Voor wie op de laatste dag nog bescherming genoot en asielzoeker is, blijft tegelijk het
college verantwoordelijk (art. 10 lid 2). -/
theorem nawerking_dubbeleTaak (k : Lidstaatkeuze) (v : Vreemdeling) (verval : Option Dag) (d : Dag)
    (hd : UitvoeringsbesluitTijdelijkeBescherming.laatsteDag.nr < d)
    (h : art1_ontheemde k v UitvoeringsbesluitTijdelijkeBescherming.laatsteDag.nr = true)
    (hv : WetCentraalOrgaanOpvangAsielzoekers.art21a_nogVanKracht verval d = true) :
    art2_lid1_collegeVangtOp k v verval d = true ∧ coaVangtOp k v verval d = true := by
  have hw : verval.all (fun x => decide (d < x)) = true := hv
  have hi : art10_lid1_inwerking.nr ≤ d :=
    Nat.le_trans (by decide : art10_lid1_inwerking.nr ≤ UitvoeringsbesluitTijdelijkeBescherming.laatsteDag.nr) (Nat.le_of_lt hd)
  have h2 : UitvoeringsbesluitTijdelijkeBescherming.geldtOp d = false := by simp [UitvoeringsbesluitTijdelijkeBescherming.geldtOp, hd]
  constructor
  · simp [art2_lid1_collegeVangtOp, vanToepassing, art10_lid2_nawerking, h, hi, hw, hd, art2_draagtZorg]
  · simp [coaVangtOp, WetCentraalOrgaanOpvangAsielzoekers.art3_belast, WetCentraalOrgaanOpvangAsielzoekers.art1_ontheemde,
      UitvoeringsbesluitTijdelijkeBescherming.valtOnder, h2]

/-- Na het verval is het weer alleen het COA. -/
theorem naVerval_alleenCoa (k : Lidstaatkeuze) (v : Vreemdeling) (x d : Dag) (h : x ≤ d) :
    art2_lid1_collegeVangtOp k v (some x) d = false ∧ coaVangtOp k v (some x) d = true := by
  constructor
  · have : decide (d < x) = false := by simpa using h
    simp [art2_lid1_collegeVangtOp, vanToepassing, this]
  · simp only [coaVangtOp]
    rw [WetCentraalOrgaanOpvangAsielzoekers.art21a_gewoneTaakTerug true false _ x d h]; rfl

end Wetgeving.TijdelijkeWetOpvangOntheemdenOekraine
