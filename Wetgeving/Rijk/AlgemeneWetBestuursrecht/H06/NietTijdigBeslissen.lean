import Basis.Verwijzing
import Basis.Tijd

/-!
# Awb, art. 6:12 en 6:20: beroep tegen het niet tijdig nemen van een besluit

Bron: BWBR0005537, toestand 2024-01-01_0, geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0005537/2024-02-09>
-/

namespace Wetgeving.Awb

/-- Art. 6:12 lid 2 en 3: vanaf wanneer het beroepschrift kan worden ingediend. Het bestuursorgaan is in gebreke en er
zijn twee weken verstreken na de dag van de schriftelijke ingebrekestelling, of die kon niet worden gevergd. -/
@[artikel "6:12" 2, artikel "6:12" 3]
def art6_12_kanIndienen (uitersteBeslisdag : Dag) (ingebrekestelling : Option Dag)
    (ingebrekestellingNietTeVergen : Bool) (ingediend : Dag) : Bool :=
  decide (uitersteBeslisdag < ingediend) &&
    (ingebrekestellingNietTeVergen || ingebrekestelling.any fun d => decide (d + weken 2 < ingediend))

/-- Art. 6:12 lid 1 en 4: er geldt geen termijn, maar onredelijk laat mag niet. -/
@[artikel "6:12" 1, artikel "6:12" 4]
def art6_12_ontvankelijk (kanIndienen onredelijkLaat : Bool) : Bool := kanIndienen && !onredelijkLaat

/-- Art. 6:20 lid 1: het bestuursorgaan moet het besluit nog steeds nemen, tenzij de belanghebbende daar door de
beslissing op het beroep geen belang meer bij heeft. -/
@[artikel "6:20" 1]
def art6_20_lid1_moetNogBeslissen (besluitGenomen geenBelangMeer : Bool) : Bool := !besluitGenomen && !geenBelangMeer

/-- Art. 6:20 lid 2: het alsnog genomen besluit gaat onverwijld naar het orgaan waar het beroep loopt. -/
@[artikel "6:20" 2]
def art6_20_lid2_voldaan (alsnogBesloten onverwijldGestuurd : Bool) : Bool := !alsnogBesloten || onverwijldGestuurd

/-- Art. 6:20 lid 3: het beroep "heeft mede betrekking op het alsnog genomen besluit, tenzij dit geheel aan het beroep
tegemoet komt". -/
@[artikel "6:20" 3]
def art6_20_lid3_medeBetrekking (alsnogBesloten geheelTegemoet : Bool) : Bool :=
  alsnogBesloten && !geheelTegemoet

/-- Art. 6:20 lid 4: de beslissing over het alsnog genomen besluit kan worden verwezen naar het orgaan waar bezwaar of
beroep daartegen loopt, of kan of kon worden ingesteld. Zo krijgt de belanghebbende toch een bezwaarfase. -/
@[artikel "6:20" 4]
def art6_20_lid4_kanVerwijzen (medeBetrekking bezwaarOfBeroepElders : Bool) : Bool :=
  medeBetrekking && bezwaarOfBeroepElders

/-- Art. 6:20 lid 5: het beroep tegen het niet tijdig beslissen kan alsnog gegrond worden verklaard als de indiener
daarbij belang heeft. -/
@[artikel "6:20" 5]
def art6_20_lid5_kanGegrond (nietTijdig belang : Bool) : Bool := nietTijdig && belang

end Wetgeving.Awb
