import Wetgeving.Rijk.WetOpDeKansspelbelasting.H04.Tarief

/-!
# Wet op de kansspelbelasting, art. 5a, 6, 8 en 8a: hoe de belasting wordt betaald

Bron: zie `H01/Belastingplicht`.
-/

namespace Wetgeving.WetOpDeKansspelbelasting

inductive Heffingswijze where
  /-- Art. 5a: de aanbieder doet aangifte over een tijdvak. -/
  | aangifteAanbieder
  /-- Art. 6: wie de prijs verschuldigd is, houdt de belasting in en draagt haar af. -/
  | inhouding
  /-- Art. 8 en 8a: de winnaar doet zelf aangifte. -/
  | aangifteWinnaar
  deriving DecidableEq, Repr

/-- De wijze van heffing per onderdeel van art. 1. -/
@[artikel "5a" 1, artikel "6" 1, artikel "8" 1, artikel "8a" 1]
def heffingswijze : Onderdeel → Heffingswijze
  | .a | .b | .c | .d | .e | .f => .aangifteAanbieder
  | .g => .inhouding
  | .h | .i => .aangifteWinnaar

/-- Art. 6 lid 4: is de belasting hoger dan het geld in de prijs, dan mag de organisator het tekort op de winnaar verhalen. -/
@[artikel "6" 4]
def art6_lid4_teVerhalen (geld natura inleg : Nat) : Nat := belasting .g ⟨geld + natura, inleg⟩ - geld

/-- **Alleen bij een Nederlandse loterij hoeft de winnaar zelf niets te doen.** Bij een buitenlandse of illegale online prijs doet hij zelf aangifte. -/
theorem winnaar_doetZelfAangifte (k : Kansspel) (w : Bool) (o : Onderdeel) (h : art1_winnaar k w o = true) :
    heffingswijze o = .aangifteWinnaar ↔ o ≠ .g := by
  cases o <;> simp_all [art1_winnaar, heffingswijze]

/-- Wie een auto van € 30.000 wint, moet € 11.340 bijbetalen, tenzij de organisator de belasting voor zijn rekening neemt. -/
theorem art6_lid4_auto : art6_lid4_teVerhalen 0 3000000 1500 = 1134000 := by decide

end Wetgeving.WetOpDeKansspelbelasting
