import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Overeenkomsten
import Wetgeving.Rijk.Grondwet.H01.SocialeGrondrechten

/-!
# De Grondwet en het Burgerlijk Wetboek: wie arbeid verricht

Art. 19 lid 2 draagt de wetgever op regels te stellen over "de rechtspositie van hen die arbeid verrichten". Titel 10 van Boek 7 doet dat voor de arbeidsovereenkomst (art. 7:610).
-/

namespace Wetgeving.Grondwet

open BurgerlijkWetboek (Tegenprestatie art7_610_arbeidsovereenkomst art7_400_opdracht)

/-- **De Grondwet spreekt over iedereen die werkt, het arbeidsrecht van Boek 7 alleen over wie in dienst is.** Een wet over arbeid is verplicht; het Burgerlijk Wetboek is er een.
Maar dezelfde klus door een zelfstandige is een opdracht en geen arbeidsovereenkomst. -/
theorem art19_lid2_zelfstandige (t : Tegenprestatie) : art19_lid2_arbeid.nageleefd none = false ∧ art19_lid2_arbeid.nageleefd (some .wet) = true ∧
    art7_610_arbeidsovereenkomst ⟨.werk .dienst true .bepaald, .geld⟩ = true ∧ art7_610_arbeidsovereenkomst ⟨.werk .dienst false .bepaald, t⟩ = false ∧
    art7_400_opdracht ⟨.werk .dienst false .bepaald, t⟩ = true := by cases t <;> decide

end Wetgeving.Grondwet
