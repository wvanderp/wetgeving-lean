import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Beschermingsbewind
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Mentorschap
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.AansprakelijkheidVoorPersonen

/-!
# Samenhang: schulden en fouten van een bewindvoerder of mentor (art. 1:442, 1:455 en 6:172)

Boek 1 regelt wie instaat voor de rechtshandelingen van een bewindvoerder of mentor en laat art. 6:172 daarnaast gelden voor zijn fouten.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- **De twee regels vullen elkaar aan.** Een contract dat de mentor in zijn hoedanigheid sluit, bindt de betrokkene zonder dat er iets fout ging; een fout bij de uitoefening van zijn bevoegdheden komt voor de betrokkene ook als er geen contract is. Wat hij
daarbuiten doet, treft de betrokkene op geen van beide gronden. -/
theorem mentor_schuldEnFout (fout : Bool) : art1_455_aansprakelijk true true = true ∧ art6_172_vertegenwoordigdeAansprakelijk false true = false ∧ (art1_455_aansprakelijk false true = false ∧ art6_172_vertegenwoordigdeAansprakelijk fout false = false) ∧
    art6_172_vertegenwoordigdeAansprakelijk true true = true := by cases fout <;> decide

/-- **Overschrijdt de bewindvoerder zijn bevoegdheid tegenover iemand die dat niet kon weten, dan is de rechthebbende gebonden (art. 1:442 lid 1), maar niet zonder meer aansprakelijk voor een fout.** -/
theorem bewindvoerder_overschrijding (fout : Bool) : art1_442_bindt false false = true ∧ art6_172_vertegenwoordigdeAansprakelijk fout false = false := by cases fout <;> decide

end Wetgeving.BurgerlijkWetboek
