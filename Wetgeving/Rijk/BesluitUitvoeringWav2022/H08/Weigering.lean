import Basis.Verwijzing
/-!
# Besluit uitvoering Wav 2022, art. 8.1: seksuele handelingen

Bron: BWBR0046078, toestand 1 januari 2024, geldend op 9 februari 2024.
-/

namespace Wetgeving.BesluitUitvoeringWav2022

/-- Art. 8.1: een tewerkstellingsvergunning of gecombineerde vergunning wordt geweigerd voor
werkzaamheden die geheel of ten dele bestaan in seksuele handelingen met of voor derden. -/
@[artikel "8.1"]
def art8_1_geweigerd (seksueleHandelingenMetOfVoorDerden : Bool) : Bool :=
  seksueleHandelingenMetOfVoorDerden

end Wetgeving.BesluitUitvoeringWav2022
