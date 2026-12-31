import Wetgeving.Europa.AVG.H02.Bewaren
import Wetgeving.Rijk.TijdelijkeWetOpvangOntheemdenOekraine.H01.RegelsEnGegevens

/-!
# Gegevens over gezondheid: art. 6 en de AVG

Art. 9 AVG verbiedt het verwerken van gegevens over gezondheid, behalve in de gevallen van lid 2. Art. 6 van deze wet geeft gemeente en minister zo'n geval
en voegt een vaste termijn toe.
-/

namespace Wetgeving.TijdelijkeWetOpvangOntheemdenOekraine

/-- Een gegeven over gezondheid dat dit orgaan voor dit onderdeel verwerkt. De uitzondering op het verbod komt uit art. 6 lid 1 of 2. -/
def gezondheidsgegeven (o : Orgaan) (voor : Zorgonderdeel) (noodzakelijk : Bool) : AVG.Gegeven :=
  { persoonsgegeven := true, bijzonder := true, grondslag := true,
    uitzonderingBijzonder := art6_magGezondheidVerwerken o voor noodzakelijk, nogNoodzakelijk := noodzakelijk }

/-- **De AVG staat een gezondheidsgegeven alleen toe bij het orgaan dat die taak heeft**, en alleen zolang het nodig is. -/
theorem art6_avgVolgtTaak (o : Orgaan) (z : Zorgonderdeel) (n : Bool) :
    AVG.magBewaren (gezondheidsgegeven o z n) = (n && art2_draagtZorg z == o) := by
  cases o <;> cases z <;> cases n <;> decide

/-- **Deze wet is strenger dan de AVG**: na vier jaar moet het gegeven weg, ook als het nog nodig is en de AVG het zou toelaten. -/
theorem art6_lid3_strengerDanAvg (eerste d : Dag) (h : art6_lid3_uiterlijk eerste < d) :
    AVG.magBewaren (gezondheidsgegeven .college .materieleOpvang true) = true ∧ art6_lid3_magBewaren eerste d true = false := by
  refine ⟨by decide, ?_⟩
  simpa [art6_lid3_magBewaren] using h

end Wetgeving.TijdelijkeWetOpvangOntheemdenOekraine
