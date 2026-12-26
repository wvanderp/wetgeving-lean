import Wetgeving.Rijk.Gemeentewet.H15.AndereBelastingen
import Wetgeving.Rijk.Omgevingswet.H02.Waterschap

/-!
# Rioolrecht en de Omgevingswet

Art. 229 lid 2 Gemeentewet verwijst voor de aansluiting op de riolering naar de systemen van art. 2.16 Omgevingswet.
-/

namespace Wetgeving.Gemeentewet

/-- **Voor het aanleggen van een aansluiting mag de gemeente leges vragen, voor het gebruik van het riool niet**: dat betaalt de rioolheffing. Dat geldt ook voor een ander passend systeem van art. 2.16 lid 3 Omgevingswet, als het hetzelfde milieuniveau haalt. -/
theorem rioolaansluiting_omgevingswet (r : Recht) (z : Bool) : r.kanHeffen true Omgevingswet.Afvoer.openbaarVuilwaterriool.toegestaan true = true ∧ r.kanHeffen true (Omgevingswet.Afvoer.anderSysteem z).toegestaan true = z ∧ r.kanHeffen true false true = false := by
  cases r <;> cases z <;> decide

end Wetgeving.Gemeentewet
