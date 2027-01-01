import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.HuurBedrijfsruimte

/-!
# Samenhang: de huur na het overlijden van de huurder (art. 7:229, 7:268, 7:268a en 7:302)

Art. 7:229 lid 2 geeft de erfgenamen een half jaar om op te zeggen. Voor woonruimte heeft art. 7:268 een eigen regel: wie medehuurder was of bij de huurder woonde, zet de huur voort, en anders eindigt zij na twee maanden vanzelf. Bij bedrijfsruimte geldt een langere opzegtermijn (art. 7:302). Hier staat hoe de twee op elkaar aansluiten.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Wie er na het overlijden van de huurder in de woning bleef (art. 7:268 lid 1 en 2). -/
@[artikel "7:268" 1, artikel "7:268" 2]
structure Huurvoortzetting where
  /-- Lid 1: er is een medehuurder. -/
  medehuurder : Bool := false
  /-- Lid 2: er woonde iemand anders. -/
  achterblijver : Option Huurachterblijver := none
  deriving DecidableEq, Repr

/-- Art. 7:268 lid 1, 2 en 6: zet iemand de huur voort? Dan eindigt zij niet volgens lid 6, ook niet als een huisgenoot later alsnog weg moet. -/
@[artikel "7:268" 1, artikel "7:268" 2, artikel "7:268" 6]
def Huurvoortzetting.iemand (v : Huurvoortzetting) : Bool := v.medehuurder || v.achterblijver.any (·.huisgenoot)

/-- Art. 7:229 lid 2, 7:268 lid 6, 7:268a en 7:302: kan deze nabestaande de huur laten eindigen? Geldt art. 7:268, dan alleen als niemand de huur voortzet, en alleen tegen het eind van de eerste maand na het overlijden. Anders volgens art. 7:229 lid 2, en bij bedrijfsruimte met zes maanden en bij exploot of aangetekende brief (art. 7:302).
Lid 6 noemt geen opzegtermijn. Leeskeuze: tot en met die laatste dag kan het nog. Andere lezing: de maand van art. 7:229 lid 2 geldt ook hier. -/
@[artikel "7:229" 2, artikel "7:268" 6, artikel "7:268a" 1, artikel "7:302"]
def Huurdersnalatenschap.kanBeeindigen (n : Huurdersnalatenschap) (wie : Huurnabestaande) (h : Woonhuur) (eigenaarVanBoot redelijkeBezwaren : Bool) (v : Huurvoortzetting) (z : Huuropzegging) (exploitOfAangetekend : Bool := true) : Bool :=
  if art7_268_vanToepassing h eigenaarVanBoot then !v.iemand && n.magEerderEindigen wie && decide (n.overleden ≤ z.op) && decide (z.op ≤ z.tegen) && z.tegen == art7_268_einde n.overleden true
  else if h.object.bedrijfsruimte then art7_302_opzeggen n wie { object := h.object, redelijkeBezwarenVerwacht := redelijkeBezwaren } z exploitOfAangetekend
  else n.magOpzeggen wie { object := h.object, redelijkeBezwarenVerwacht := redelijkeBezwaren } z (naarAardKort := h.naarAardKort) (eigenaarVanBoot := eigenaarVanBoot)

/-- **Waar art. 7:268 geldt, kunnen de erfgenamen nooit opzeggen op grond van art. 7:229 lid 2**, en beide regels trekken de grens op dezelfde plek. -/
theorem art7_229_of_268 (n : Huurdersnalatenschap) (wie : Huurnabestaande) (h : Woonhuur) (boot : Bool) (i : Ingebruikgeving) (z : Huuropzegging) (termijn : Nat) :
    h.object.overlijdenVolgens268 h.naarAardKort boot = art7_268_vanToepassing h boot ∧ (i.object = h.object → art7_268_vanToepassing h boot = true → n.magOpzeggen wie i z termijn h.naarAardKort boot = false) := by
  have e : h.object.overlijdenVolgens268 h.naarAardKort boot = art7_268_vanToepassing h boot := rfl
  refine ⟨e, fun hi ha => ?_⟩
  simp [Huurdersnalatenschap.magOpzeggen, hi, e, ha]

/-- **Overlijdt een alleenwonende huurder op 1 maart 2026, dan kunnen de kinderen de huur van de woning alleen tegen 30 april laten eindigen**; doen zij niets, dan eindigt zij op 31 mei. Woonde er een medehuurder of een inwonend kind, dan gaat de huur door en valt er voor de erfgenamen niets op te zeggen. Een half jaar hebben zij alleen waar art. 7:268 niet geldt, zoals bij de ligplaats van vaders boot. -/
theorem art7_268_lid6_erfgenamen : let o := Datum.nr ⟨2026, 3, 1⟩; let n : Huurdersnalatenschap := { overleden := o, erfgenamen := 2, ervendeKinderen := 2 }; let huis : Woonhuur := { object := voorbeeldHuis, ingegaan := Datum.nr ⟨2020, 1, 1⟩ }; let april := Datum.nr ⟨2026, 4, 30⟩
    let kan (v : Huurvoortzetting) (op tegen : Dag) := n.kanBeeindigen .erfgenamen huis false false v ⟨op, tegen, []⟩; let aug := Datum.nr ⟨2026, 8, 1⟩; let sept := Datum.nr ⟨2026, 9, 1⟩
    kan {} o april = true ∧ kan {} april april = true ∧ kan {} (o - 1) april = false ∧ kan {} (april + 1) april = false ∧ kan {} o (Datum.nr ⟨2026, 4, 1⟩) = false ∧ kan {} aug sept = false ∧ art7_268_einde o false = Datum.nr ⟨2026, 5, 31⟩ ∧
    kan { medehuurder := true } o april = false ∧ kan { achterblijver := some { overleden := o } } o april = false ∧ kan { achterblijver := some { overleden := o, gemeenschappelijkeHuishouding := false } } o april = true ∧
    n.kanBeeindigen .partner huis false false {} ⟨o, april, []⟩ = false ∧ n.kanBeeindigen .erfgenamen { huis with object := .ligplaats } true false {} ⟨aug, sept, []⟩ = true ∧ n.kanBeeindigen .erfgenamen { huis with object := .ligplaats } false false {} ⟨aug, sept, []⟩ = false ∧
    n.kanBeeindigen .erfgenamen { huis with naarAardKort := true } false true {} ⟨aug, sept, []⟩ = true ∧ n.kanBeeindigen .erfgenamen { huis with naarAardKort := true } false false {} ⟨aug, sept, []⟩ = false := by decide +kernel

/-- **De kinderen van een winkelier zeggen de huur op met zes maanden, die van een kantoorhuurder met een** (art. 7:302 en 7:229 lid 2). Op 1 juni tegen 1 juli kan dus alleen bij het kantoor; bij de winkel wordt het 1 december, met een aangetekende brief. -/
theorem art7_302_nabestaanden : let n : Huurdersnalatenschap := { overleden := Datum.nr ⟨2026, 3, 1⟩, erfgenamen := 2, ervendeKinderen := 2 }; let h (v : Verhuurobject) : Woonhuur := { object := v, ingegaan := Datum.nr ⟨2020, 1, 1⟩ }; let winkel := h (.zaak voorbeeldWoning .kleinhandel true)
    let z (tegen : Datum) : Huuropzegging := ⟨Datum.nr ⟨2026, 6, 1⟩, tegen.nr, []⟩
    n.kanBeeindigen .erfgenamen winkel false true {} (z ⟨2026, 7, 1⟩) = false ∧ n.kanBeeindigen .erfgenamen winkel false true {} (z ⟨2026, 12, 1⟩) = true ∧ n.kanBeeindigen .erfgenamen winkel false true {} (z ⟨2026, 12, 1⟩) false = false ∧
    n.kanBeeindigen .erfgenamen winkel false false {} (z ⟨2026, 12, 1⟩) = false ∧ n.kanBeeindigen .erfgenamen (h voorbeeldKantoor) false true {} (z ⟨2026, 7, 1⟩) false = true := by decide +kernel

end Wetgeving.BurgerlijkWetboek
