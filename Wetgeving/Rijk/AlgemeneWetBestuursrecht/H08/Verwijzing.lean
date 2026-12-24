import Basis.Verwijzing

/-!
# Awb, afdeling 8.1.3: verwijzing, voeging en splitsing

Bron: BWBR0005537, toestand 2024-01-01_0, geldend op 9 februari 2024. Art. 8:13 en 8:14; art. 8:13a is vervallen.
<https://wetten.overheid.nl/BWBR0005537/2024-02-09>
-/

namespace Wetgeving.Awb

/-- Art. 8:13 lid 1: de rechtbank kan een zaak verwijzen naar de rechtbank waar een andere zaak loopt, als zij
behandeling door één rechtbank gewenst vindt. Lid 4: ook een gerechtshof dat in eerste aanleg oordeelt, kan dat. -/
@[artikel "8:13" 1, artikel "8:13" 4]
def art8_13_lid1_kanVerwijzen (andereZaakDaarAanhangig gewenst : Bool) : Bool := andereZaakDaarAanhangig && gewenst

/-- Art. 8:13 lid 2: een verzoek tot verwijzing kan tot de aanvang van het onderzoek ter zitting. -/
@[artikel "8:13" 2]
def art8_13_lid2_verzoekMogelijk (onderzoekTerZittingAangevangen : Bool) : Bool := !onderzoekTerZittingAangevangen

/-- Art. 8:13 lid 3: het gerecht waarnaar is verwezen, krijgt de stukken als het met de verwijzing instemt. -/
@[artikel "8:13" 3]
def art8_13_lid3_stukkenTerBeschikking (verwezen instemming : Bool) : Bool := verwezen && instemming

/-- Art. 8:14 lid 1: zaken over hetzelfde of een verwant onderwerp kunnen worden gevoegd. Splitsen kan alleen wat
gevoegd is. -/
@[artikel "8:14" 1]
def art8_14_lid1_kanVoegen (zelfdeOfVerwantOnderwerp : Bool) : Bool := zelfdeOfVerwantOnderwerp

/-- Art. 8:14 lid 2: een verzoek om te voegen of splitsen kan tot de sluiting van het onderzoek ter zitting, dus langer
dan een verzoek tot verwijzing. -/
@[artikel "8:14" 2]
def art8_14_lid2_verzoekMogelijk (onderzoekTerZittingGesloten : Bool) : Bool := !onderzoekTerZittingGesloten

end Wetgeving.Awb
