import Wetgeving.Rijk.Grondwet.H07.Decentraal
import Wetgeving.Rijk.WetAlgemeneRegelsHerindeling.H02.Bevoegdheid
import Wetgeving.Rijk.WetAlgemeneRegelsHerindeling.H07.Zittingsduur

/-!
# De Wet algemene regels herindeling en de Grondwet (art. 123 en 129)

Art. 123 lid 1 Grondwet laat gemeenten en provincies alleen bij wet opheffen en instellen; lid 2 laat de wetgever het wijzigen van grenzen regelen.
Art. 129 lid 4 stelt de zittingsduur van de raad op vier jaar, tenzij de wet een uitzondering maakt.
-/

namespace Wetgeving.WetAlgemeneRegelsHerindeling

/-- De vorm van een herindelingsregeling in de termen van de Grondwet. -/
def Vorm.grondslag : Vorm → Grondwet.Grondslag
  | .wet => .wet
  | _ => .krachtensWet

/-- **Art. 3 lid 1 staat precies toe wat art. 123 lid 1 Grondwet toestaat.** Een gemeente opheffen kan alleen de formele wetgever. -/
theorem grondwet123_lid1 (v : Vorm) : art3_lid1_bevoegd v = (Grondwet.instelling .gemeente).toegestaan v.grondslag := by
  cases v <;> decide

/-- **De Wet arhi is strenger dan de Grondwet.** Een grens verleggen mag de wetgever aan anderen overlaten, en bij een grenscorrectie gebeurt dat. Wint of
verliest een gemeente een tiende van haar inwoners, dan houdt de wetgever het aan zich, ook als er geen gemeente verdwijnt. -/
theorem grondwet123_lid2 (l : List Inwonersverloop) (p : Bool) (h : (Gebiedswijziging.grens l).wijzigtIndeling = true) :
    Grondwet.art123_lid2_grenzen.nageleefd (some Vorm.gelijkluidendeRaadsbesluiten.grondslag) = true ∧
      art3_lid2_bevoegd .gelijkluidendeRaadsbesluiten = true ∧
      ((Gebiedswijziging.grens l).onderwerp p).bevoegd .gelijkluidendeRaadsbesluiten = false := by
  refine ⟨by decide, by decide, ?_⟩
  simp only [Gebiedswijziging.onderwerp, h, ite_true]
  rfl

/-- Elke vorm die art. 3 en 13 toelaten, past binnen de opdracht van art. 123 lid 2 Grondwet. -/
theorem grondwet123_elkeVorm (o : Onderwerp) (v : Vorm) (_h : o.bevoegd v = true) :
    Grondwet.art123_lid2_grenzen.nageleefd (some v.grondslag) = true := by cases v <;> decide

/-- **Een raad kan meer dan zes jaar zitten zonder verkiezing, en dat mag van de Grondwet.** Na een herindeling in het tweede jaar na de gewone
verkiezingen (2028, 2032) slaat de gemeente een verkiezing over. De Grondwet staat dat toe omdat een wet het bepaalt; bij een lagere regeling zou het
bij vier jaar blijven, de duur van de Kieswet. -/
theorem grondwet129_langeZitting (j : Nat) (hj : 2 ≤ j) (h : j % 4 = 0) :
    aftreedjaar j - j = 6 ∧ Kieswet.zittingsduur .gemeenteraad = 4 ∧
      Grondwet.art129_lid4_zittingsduur (some (.wet, aftreedjaar j - j)) = aftreedjaar j - j ∧
      Grondwet.art129_lid4_zittingsduur (some (.krachtensWet, aftreedjaar j - j)) = Kieswet.zittingsduur .gemeenteraad := by
  have e : aftreedjaar j - j = 6 := by rw [aftreedjaar_uitkomst j hj, h]; exact Nat.add_sub_cancel_left ..
  rw [e]
  decide

end Wetgeving.WetAlgemeneRegelsHerindeling
