import Basis.Verwijzing
import Basis.Tijd

/-!
# Regeling opvang ontheemden Oekraïne: de financiële toelage (art. 6 lid 1 b, 10, 11a en 12)

Bron: BWBR0046503, toestand 2026-08-01. Bedragen in eurocent per maand.
-/

namespace Wetgeving.RegelingOpvangOntheemdenOekraine

/-- Een huishouden in de opvang. Een alleenstaande minderjarige telt bij het voedsel als volwassene (art. 10 lid 2 onder a). -/
structure Huishouden where
  volwassenen : Nat
  minderjarigen : Nat := 0
  deriving DecidableEq, Repr

def Huishouden.grootte (h : Huishouden) : Nat := h.volwassenen + h.minderjarigen

/-- Art. 10 lid 2: het bedrag voor voedsel per volwassene, naar de grootte van het huishouden. -/
@[artikel "10" 2]
def art10_lid2_volwassene (grootte : Nat) : Nat := if grootte ≤ 2 then 26097 else if grootte = 3 then 22183 else 19572

/-- Art. 10 lid 2: het bedrag voor voedsel per minderjarige. -/
@[artikel "10" 2]
def art10_lid2_minderjarige (grootte : Nat) : Nat := if grootte ≤ 2 then 21641 else if grootte = 3 then 18394 else 16233

/-- Art. 10 lid 2: het voedselbedrag voor het hele huishouden, waar de ontheemden zelf hun eten verzorgen. -/
@[artikel "10" 2]
def art10_lid2_voedsel (h : Huishouden) : Nat :=
  h.volwassenen * art10_lid2_volwassene h.grootte + h.minderjarigen * art10_lid2_minderjarige h.grootte

/-- Art. 10 lid 3: € 65,77 per persoon voor kleding en andere persoonlijke uitgaven. -/
@[artikel "10" 3]
def art10_lid3_kleding : Nat := 6577

/-- Art. 6 lid 1 onder b en 10 lid 1: de toelage in een gemeentelijke opvang waar de ontheemden zelf koken. -/
@[artikel "6" 1, artikel "10" 1]
def art10_toelage (h : Huishouden) : Nat := art10_lid2_voedsel h + h.grootte * art10_lid3_kleding

/-- Art. 12 lid 5: de wooncomponent, € 77,16 per persoon. -/
@[artikel "12" 5]
def art12_lid5_wooncomponent : Nat := 7716

/-- Art. 12 lid 2 tot en met 5: de toelage bij particuliere opvang. Lid 3 en 4 noemen dezelfde bedragen als art. 10 lid 2 en 3. -/
@[artikel "12" 2, artikel "12" 3, artikel "12" 4]
def art12_toelage (h : Huishouden) : Nat := art10_toelage h + h.grootte * art12_lid5_wooncomponent

/-- Art. 11a lid 3: voor werkzaamheden in de opvang ten hoogste € 14 per week. -/
@[artikel "11a" 3]
def art11a_lid3_maximumPerWeek : Nat := 1400

/-- **De bedragen voor de gewone gevallen**: iemand alleen € 326,74, een ouder met kind € 608,92, een paar met twee kinderen € 979,18. -/
theorem art10_bedragen :
    art10_toelage ⟨1, 0⟩ = 32674 ∧ art10_toelage ⟨1, 1⟩ = 60892 ∧ art10_toelage ⟨2, 0⟩ = 65348 ∧ art10_toelage ⟨2, 1⟩ = 82491 ∧
    art10_toelage ⟨2, 2⟩ = 97918 ∧ art12_toelage ⟨1, 0⟩ = 40390 ∧ art12_toelage ⟨2, 2⟩ = 128782 := by decide

/-- **Een kind of volwassene erbij levert altijd meer op**, ook al daalt het bedrag per persoon bij drie en bij vier gezinsleden. -/
theorem art10_groterGezinMeer (v m : Nat) :
    art10_toelage ⟨v, m⟩ < art10_toelage ⟨v + 1, m⟩ ∧ art10_toelage ⟨v, m⟩ < art10_toelage ⟨v, m + 1⟩ := by
  simp only [art10_toelage, art10_lid2_voedsel, Huishouden.grootte, art10_lid3_kleding]
  simp only [art10_lid2_volwassene, art10_lid2_minderjarige]
  have h : v + m ≤ 1 ∨ v + m = 2 ∨ v + m = 3 ∨ 4 ≤ v + m := by omega
  constructor <;> rcases h with h | h | h | h <;> simp (disch := omega) only [ite_eq_left, ite_eq_right] <;> omega

/-- Per persoon daalt het bedrag wel, voor volwassenen en voor kinderen, en een kind krijgt steeds minder dan een volwassene. -/
theorem art10_lid2_daalt (n : Nat) :
    art10_lid2_volwassene (n + 1) ≤ art10_lid2_volwassene n ∧ art10_lid2_minderjarige (n + 1) ≤ art10_lid2_minderjarige n ∧
    art10_lid2_minderjarige n < art10_lid2_volwassene n := by
  simp only [art10_lid2_volwassene, art10_lid2_minderjarige]
  refine ⟨?_, ?_, ?_⟩ <;> (repeat' split) <;> omega

/-- **Particuliere opvang levert per persoon precies € 77,16 meer op** dan een gemeentelijke opvang waar men zelf kookt. -/
theorem art12_verschil (h : Huishouden) : art12_toelage h = art10_toelage h + h.grootte * 7716 := rfl

/-- Een heel jaar klussen levert hooguit € 728 op, minder dan twee en een halve maand toelage voor iemand alleen. -/
theorem art11a_heelJaar : 52 * art11a_lid3_maximumPerWeek = 72800 ∧ 2 * (52 * art11a_lid3_maximumPerWeek) < 5 * art10_toelage ⟨1, 0⟩ := by decide

/-- Iedereen krijgt meer dan alleen het kledingbedrag: de toelage is minstens € 65,77 per persoon. -/
theorem art10_minstensKleding (h : Huishouden) : h.grootte * 6577 ≤ art10_toelage h := Nat.le_add_left _ _

end Wetgeving.RegelingOpvangOntheemdenOekraine
