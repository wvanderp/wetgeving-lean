import Wetgeving.Rijk.AlgemeneWetOpHetBinnentreden.H01.Binnentreden
import Wetgeving.Rijk.TijdelijkeWetOpvangOntheemdenOekraine.H01.Opvangtaak

/-!
# Een verlaten opvangwoning betreden: art. 2 lid 3 en de Algemene wet op het binnentreden

Art. 2 lid 3 geeft aangewezen ambtenaren de bevoegdheid om een woning zonder toestemming van de bewoner te betreden. Hoe dat moet, staat in de Algemene
wet op het binnentreden. Art. 2 lid 3 wijkt daar niet van af.
-/

namespace Wetgeving.TijdelijkeWetOpvangOntheemdenOekraine

open AlgemeneWetOpHetBinnentreden

/-- Het betreden van een woning op grond van art. 2 lid 3. De bevoegdheid komt uit deze wet, een ambtenaar hoort niet tot de ambten van art. 2 lid 1
Awbi, en de bewoner is er niet: hij heeft de woning kennelijk verlaten. -/
def betreden (o : Ontruiming) (woning : Nat) (dag : Dag) (minuut : Nat) (m : Option Machtiging) (gevaar dringend : Bool) : Binnentreding :=
  { woning, dag, minuut, doel := .overig, bevoegdheid := art2_lid3_bevoegd o, uitgezonderdAmbt := false, machtiging := m,
    terstondWegensGevaar := gevaar, bewonerAfwezig := o.kennelijkVerlaten, dringendNoodzakelijk := dringend }

/-- **De bevoegdheid van art. 2 lid 3 is niet genoeg: er is ook een machtiging nodig**, behalve bij acuut gevaar. -/
theorem art2_lid3_machtigingNodig (o : Ontruiming) (w : Nat) (d : Dag) (t : Nat) (s : Bool) :
    rechtmatigZonderToestemming (betreden o w d t none false s) = false :=
  art2_zonderMachtigingOnrechtmatig _ rfl rfl rfl

/-- De burgemeester kan die machtiging geven, het college dat de ambtenaar aanwijst niet. -/
theorem art2_lid3_burgemeesterMachtigt (o : Ontruiming) (w : Nat) (d : Dag) (t : Nat) (m : Option Machtiging) (g s : Bool) :
    art3_bevoegd (betreden o w d t m g s).doel true .burgemeester = true ∧
    art3_bevoegd (betreden o w d t m g s).doel true .bestuursorgaanBestuursdwang = false := ⟨rfl, rfl⟩

/-- **Bevinding: de bevoegdheid bestaat alleen als de bewoner weg is, en juist dan mag alleen bij dringende noodzaak worden binnengetreden.** Art. 7 lid 2
Awbi stelt die eis bij afwezigheid van de bewoner. Een kamer vrijmaken voor de volgende is dus niet vanzelf genoeg, zolang zij nog een woning is. -/
theorem art2_lid3_altijdDringend (o : Ontruiming) (w : Nat) (d : Dag) (t : Nat) (m : Option Machtiging) (g s : Bool)
    (h : rechtmatigZonderToestemming (betreden o w d t m g s) = true) :
    s = true ∧ (g = true ∨ m.any (·.bijAfwezigheid) = true) := by
  simp only [rechtmatigZonderToestemming, betreden, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hb, -⟩, -⟩, h7⟩ := h
  have hk : o.kennelijkVerlaten = true := by simp only [art2_lid3_bevoegd, Bool.and_eq_true] at hb; exact hb.2
  simp only [art7_tijdEnAfwezigheid, hk, Bool.and_eq_true] at h7
  cases s <;> cases g <;> simp_all

/-- Zo mag het wel: overdag, met een machtiging van de burgemeester die het binnentreden bij afwezigheid noemt, en een dringende reden. -/
theorem art2_lid3_zoMagHet :
    rechtmatigZonderToestemming (betreden ⟨true, true, true⟩ 7 101 600
      (some { gever := .burgemeester, gegevenOp := 100, woningen := [7], bijAfwezigheid := true }) false true) = true := by decide

end Wetgeving.TijdelijkeWetOpvangOntheemdenOekraine
