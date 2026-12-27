import Basis.VerkeerdeVerwijzing
import Wetgeving.Europa.VerordeningEIDAS.H03.Vertrouwensdiensten

/-!
# De Telecommunicatiewet en de eIDAS-verordening: verwijzingen die niet meer kloppen
-/

namespace Wetgeving.Telecommunicatiewet

/-- De artikelen die naar het toezicht of de meldplicht van de verordening verwijzen, met het artikel van de verordening. -/
@[artikel "1.1", artikel "11.5c", artikel "15.1" 2, artikel "18.15a"]
def verwijzingenEIDAS : List (String × String) := [("1.1", "46 ter"), ("11.5c", "19"), ("15.1", "19"), ("18.15a", "19")]

/-- **Drie van de vier verwijzen naar een geschrapt artikel.** Alleen art. 1.1 is aangepast. -/
@[verkeerdeVerwijzing in "11.5c", staat VerordeningEIDAS "19" lid 2, bedoeld VerordeningEIDAS "19 bis" lid 1 onder "b",
  verkeerdeVerwijzing in "15.1" lid 2, staat VerordeningEIDAS "19" lid 2, bedoeld VerordeningEIDAS "19 bis" lid 1 onder "b",
  verkeerdeVerwijzing in "18.15a", staat VerordeningEIDAS "19" lid 2, bedoeld VerordeningEIDAS "19 bis" lid 1 onder "b"]
theorem verwijzingenEIDAS_geschrapt :
    (verwijzingenEIDAS.filter fun v => VerordeningEIDAS.geschrapteArtikelen.contains v.2).map (·.1) = ["11.5c", "15.1", "18.15a"] := by
  decide

end Wetgeving.Telecommunicatiewet
