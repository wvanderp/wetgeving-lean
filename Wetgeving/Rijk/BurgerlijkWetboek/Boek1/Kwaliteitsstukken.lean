import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Beschermingsmaatregelen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Jaarrekening

/-!
# Burgerlijk Wetboek: de accountant van een beroepsmatige curator of bewindvoerder

Art. 1:383 lid 8 en 1:435 lid 8 vragen stukken van "een accountant als bedoeld in artikel 393, eerste lid, van boek 2". Boek 1: toestand 5 juli 2025; Boek 2: toestand 1 juli
2026.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 1:383 lid 8 en 1:435 lid 8: van wie dit stuk mag komen. De eigen verklaring (a) schrijft de curator of bewindvoerder zelf; het verslag (b) en de verklaring (c) komen van een
accountant. Bij een mentor kan het verslag ook van een deskundige zijn (art. 1:452 lid 8); die valt hierbuiten. -/
@[artikel "1:383" 8, artikel "1:435" 8]
def Kwaliteitsstuk.magVan (s : Kwaliteitsstuk) (door : Controleur) : Bool := s == .eigenVerklaring || door.bevoegd

/-- **Een klein bewindvoerderskantoor heeft toch een accountant nodig.** Voor zijn jaarrekening hoeft dat niet (art. 2:396 lid 7), maar voor een benoeming zet art. 1:383 lid 8 onder c
die vrijstelling opzij. -/
theorem kleinKantoor_accountant (f : Ondernemingsfeiten) : art2_393_controleplicht f .beslotenVennootschap .klein = false ∧
    Beschermingsmaatregel.curatele.stukNodig .accountantsverklaring false = true ∧ Beschermingsmaatregel.bewind.stukNodig .accountantsverklaring false = true ∧
    Kwaliteitsstuk.accountantsverklaring.magVan .ander = false ∧ Kwaliteitsstuk.accountantsverklaring.magVan .registeraccountant = true := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  simp [art2_393_controleplicht]

end Wetgeving.BurgerlijkWetboek
