import Basis.Verwijzing
import Basis.Tijd

/-!
# Algemene wet inzake rijksbelastingen, hoofdstuk V: bezwaar en beroep

Bron: BWBR0002320, toestand 2024-01-01_0, geldend op 9 februari 2024. Art. 22j onder a, 25 lid 1 en 26c.
<https://wetten.overheid.nl/BWBR0002320/2024-02-09>
-/

namespace Wetgeving.AlgemeneWetInzakeRijksbelastingen

/-- De dag waarna een termijn gaat lopen: de dagtekening, tenzij die vóór de bekendmaking ligt. In dat geval geldt de
gewone regel van art. 6:8 Awb: de dag van de bekendmaking. -/
def beginpunt (dagtekening bekendgemaakt : Dag) : Dag :=
  if dagtekening < bekendgemaakt then bekendgemaakt else dagtekening

/-- Art. 22j onder a: de bezwaartermijn begint op de dag na de dagtekening van het aanslagbiljet of van het afschrift
van de beschikking. -/
@[artikel "22j"]
def art22j_beginpunt (dagtekening bekendgemaakt : Dag) : Dag := beginpunt dagtekening bekendgemaakt

/-- Art. 26c: de beroepstermijn begint op de dag na de dagtekening van de uitspraak op bezwaar. -/
@[artikel "26c"]
def art26c_beginpunt (dagtekening bekendgemaakt : Dag) : Dag := beginpunt dagtekening bekendgemaakt

/-- Art. 25 lid 1: "In afwijking van artikel 7:2 van de Algemene wet bestuursrecht wordt de belanghebbende gehoord op
zijn verzoek." -/
@[artikel "25" 1]
def art25_lid1_horen (opVerzoek : Bool) : Bool := opVerzoek

end Wetgeving.AlgemeneWetInzakeRijksbelastingen
