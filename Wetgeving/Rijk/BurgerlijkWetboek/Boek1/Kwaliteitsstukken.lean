import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Beschermingsmaatregelen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Jaarrekening

/-!
# Burgerlijk Wetboek: de accountant van een beroepsmatige curator, bewindvoerder of mentor

Art. 1:383 lid 8, 1:435 lid 8 en 1:452 lid 8 vragen stukken van "een accountant als bedoeld in artikel 393, eerste lid, van boek 2". Boek 1: toestand 5 juli 2025; Boek 2: toestand 1 juli
2026.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Wie een stuk opstelt. -/
@[artikel "1:383" 8, artikel "1:435" 8, artikel "1:452" 8]
inductive Stukopsteller where
  /-- De curator, bewindvoerder of mentor zelf. -/
  | zelf
  /-- Een accountant, of iemand die zich zo noemt. -/
  | controleur (c : Controleur)
  /-- Een "door de kantonrechter benoemde deskundige" (art. 1:452 lid 8 onder b). -/
  | benoemdeDeskundige
  deriving DecidableEq, Repr

/-- Art. 1:383 lid 8, 1:435 lid 8 en 1:452 lid 8: van wie dit stuk mag komen. De eigen verklaring (a) schrijft hij zelf; het verslag (b) en de verklaring (c) komen van een
accountant. Alleen bij een mentor kan het verslag ook van een benoemde deskundige zijn. -/
@[artikel "1:383" 8, artikel "1:435" 8, artikel "1:452" 8]
def Beschermingsmaatregel.stukMagVan (m : Beschermingsmaatregel) (s : Kwaliteitsstuk) (door : Stukopsteller) : Bool := match s, door with
  | .eigenVerklaring, .zelf => true
  | .verslag, .benoemdeDeskundige => m == .mentorschap
  | .verslag, .controleur c | .accountantsverklaring, .controleur c => c.bevoegd
  | _, _ => false

/-- **Een klein bewindvoerderskantoor heeft toch een accountant nodig.** Voor zijn jaarrekening hoeft dat niet (art. 2:396 lid 7), maar voor een benoeming zet lid 8 onder c
die vrijstelling opzij. Dat geldt voor elke maatregel. -/
theorem kleinKantoor_accountant (f : Ondernemingsfeiten) (m : Beschermingsmaatregel) (d : Dag) : art2_393_controleplicht f .beslotenVennootschap .klein = false ∧
    m.stukNodig { rechtspersoonMetVolledigeRechtsbevoegdheid := some true, aantalPersonen := 20 } .accountantsverklaring d = true ∧
    m.stukMagVan .accountantsverklaring (.controleur .ander) = false ∧ m.stukMagVan .accountantsverklaring (.controleur .registeraccountant) = true ∧ m.stukMagVan .accountantsverklaring .zelf = false := by
  refine ⟨by simp [art2_393_controleplicht], by cases m <;> rfl, by cases m <;> rfl, by cases m <;> rfl, by cases m <;> rfl⟩

/-- **Een mentor kan zijn werkwijze door een deskundige laten beoordelen, een curator of bewindvoerder heeft een accountant nodig.** Voor de jaarcijfers heeft ook de mentor een accountant nodig. -/
theorem stukMagVan_deskundige (m : Beschermingsmaatregel) : [Beschermingsmaatregel.curatele, .bewind, .mentorschap].map (·.stukMagVan .verslag .benoemdeDeskundige) = [false, false, true] ∧ m.stukMagVan .accountantsverklaring .benoemdeDeskundige = false ∧
    m.stukMagVan .eigenVerklaring .zelf = true ∧ m.stukMagVan .verslag .zelf = false := by cases m <;> decide

end Wetgeving.BurgerlijkWetboek
