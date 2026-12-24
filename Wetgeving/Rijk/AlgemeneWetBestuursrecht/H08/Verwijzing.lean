import Basis.Verwijzing

/-!
# Awb, art. 8:13 lid 2 en 3: verwijzing naar een ander gerecht

Bron: BWBR0005537, toestand 2024-01-01_0, geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0005537/2024-02-09>

Lid 1 (de rechtbank waar een andere zaak loopt) en lid 4 (het gerechtshof) staan er niet in.
-/

namespace Wetgeving.Awb

/-- Art. 8:13 lid 2: een verzoek tot verwijzing kan tot de aanvang van het onderzoek ter zitting. -/
@[artikel "8:13" 2]
def art8_13_lid2_verzoekMogelijk (onderzoekTerZittingAangevangen : Bool) : Bool := !onderzoekTerZittingAangevangen

/-- Art. 8:13 lid 3: het gerecht waarnaar is verwezen, krijgt de stukken als het met de verwijzing instemt. -/
@[artikel "8:13" 3]
def art8_13_lid3_stukkenTerBeschikking (verwezen instemming : Bool) : Bool := verwezen && instemming

end Wetgeving.Awb
