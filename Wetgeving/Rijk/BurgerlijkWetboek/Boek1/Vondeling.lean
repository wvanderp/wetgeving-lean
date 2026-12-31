import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.GeboorteEnOverlijden
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Naam

/-!
# Burgerlijk Wetboek Boek 1, art. 1:19c: de akte van een kind van wie de ouders onbekend zijn

Bron: BWBR0002656, toestand 5 juli 2025 (`BWBR0002656_2025-07-05_0.xml`).
<https://wetten.overheid.nl/BWBR0002656/2025-07-05>

Art. 1:19c hoort bij `Boek1/GeboorteEnOverlijden.lean`, maar rekent met de voorlopige naam van art. 1:5 lid 10 (`Boek1/Naam.lean`).
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 1:19c: zijn "krachtens artikel 5, tiende lid" een voorlopige voornaam en geslachtsnaam in de akte opgenomen, dan zendt de ambtenaar onverwijld een volledig afschrift aan de minister van Justitie. -/
@[artikel "1:19c", artikel "1:5" 10]
def Naambepaling.afschriftAanMinister : Naambepaling → Bool
  | .oudersOnbekend .. => true
  | _ => false

/-- **Van een vondeling krijgen twee instanties bericht**: het openbaar ministerie geeft aanwijzingen over de moeder en de plaats (art. 1:19b), en de minister krijgt de akte omdat de naam nog moet worden vastgesteld
(art. 1:19c). Wie zijn naam volgens art. 1:5 lid 1–9 krijgt, komt niet bij de minister. -/
theorem art1_19c_vondeling (v g : String) (n : Geslachtsnaam) (s : Naamsituatie) :
    let b := Naambepaling.oudersOnbekend v n none
    b.afschriftAanMinister = true ∧ b.geslachtsnaam = some n ∧
      ({ plaats := .onbekend g, naamMoederBekend := false } : Geboortekennis).bevelpunten = [.plaats, .naamMoeder] ∧
      (Naambepaling.volgensArt1_5 s).afschriftAanMinister = false := ⟨rfl, rfl, rfl, rfl⟩

end Wetgeving.BurgerlijkWetboek
