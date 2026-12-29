import Wetgeving.Gemeente.Nissewaard.ParkeerverordeningNissewaard.H05.Tarieven
import Wetgeving.Gemeente.Nissewaard.NaheffingskostenNissewaard2027.H01.Kosten

/-!
# De parkeerverordening naast het besluit over de kosten van een naheffingsaanslag en de Gemeentewet
-/

namespace Wetgeving.ParkeerverordeningNissewaard

/-- **De verordening noemt precies het bedrag uit de raming** (art. 5.9 lid 4 en art. 4 van het kostenbesluit), en dat is minder dan het
landelijke maximum. -/
theorem naheffingskosten_gelijk :
    art5_9_lid4_kosten = NaheffingskostenNissewaard2027.art4_kosten ∧
      art5_9_lid4_kosten < NaheffingskostenNissewaard2027.art3_maximum := by decide

/-- De boete die geen boete is: vijf minuten te lang in de Kern kost € 58,00 en buiten de Kern € 57,00. Een tweede aanslag op dezelfde dag kost
alleen het uurtarief, een dag later komen de kosten er weer bij. -/
theorem naheffing_voorbeelden :
    let m := NaheffingskostenNissewaard2027.art3_maximum
    (art5_9_reeks .kern m [(100, 5)]).totaal = 5800 ∧ (art5_9_reeks .buitenKern m [(100, 5)]).totaal = 5700 ∧
      (art5_9_reeks .kern m [(100, 5), (100, 5)]).totaal = 6160 ∧ (art5_9_reeks .kern m [(100, 5), (101, 5)]).totaal = 11600 := by decide

end Wetgeving.ParkeerverordeningNissewaard
