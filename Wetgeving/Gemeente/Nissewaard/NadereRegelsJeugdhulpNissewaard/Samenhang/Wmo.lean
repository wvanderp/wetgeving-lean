import Wetgeving.Gemeente.Nissewaard.NadereRegelsJeugdhulpNissewaard.H01.Tarieven
import Wetgeving.Gemeente.Nissewaard.NadereRegelsWmoNissewaard.H01.Tarieven

/-!
# De tarieven voor jeugdhulp naast die voor maatschappelijke ondersteuning

Wie achttien wordt, gaat van de Jeugdwet naar de Wmo. Dezelfde soort hulp valt dan onder een ander tarief.
-/

namespace Wetgeving.NadereRegelsJeugdhulpNissewaard

/-- **Vervoer kost voor en na de achttiende verjaardag evenveel**: naar de dagbesteding, en per kilometer in een groep of alleen. -/
theorem vervoer_gelijkAanWmo :
    (art2_tarief .vervoerLaag).1 = NadereRegelsWmoNissewaard.art2_tarief .vervoerLaag ∧
      (art2_tarief .vervoerHoog).1 = NadereRegelsWmoNissewaard.art2_tarief .vervoerHoog ∧
      art1_vergoeding .groepstaxi 1 = NadereRegelsWmoNissewaard.art3_bijzonder .routegebonden ∧
      art1_vergoeding .individueleTaxi 1 = NadereRegelsWmoNissewaard.art3_bijzonder .individueel := by decide

/-- **Begeleiding en logeren worden op die dag goedkoper voor de gemeente.** Basisbegeleiding gaat van € 94,20 naar € 79,29 per uur, een etmaal
logeren van € 219,85 naar € 186,50 (basis) of van € 324,74 naar € 248,67 (intensief). -/
theorem achttien_lagerTarief :
    (uurtarief .begeleidingBasis).any (NadereRegelsWmoNissewaard.art2_tarief .begeleidingBasis < ·) = true ∧
      uurtarief .begeleidingBasis = some 9420 ∧
      NadereRegelsWmoNissewaard.art2_tarief .verblijfBasis < (art2_tarief .verblijfBasis).1 ∧
      NadereRegelsWmoNissewaard.art2_tarief .verblijfIntensief < (art2_tarief .verblijfIntensief).1 := by decide

end Wetgeving.NadereRegelsJeugdhulpNissewaard
