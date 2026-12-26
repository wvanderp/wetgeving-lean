import Basis.Verwijzing
/-!
# Besluit uitvoering Wav 2022, art. 8.1: seksuele handelingen

Bron: BWBR0046078, toestand 1 augustus 2026. <https://wetten.overheid.nl/BWBR0046078/2026-08-01>
-/

namespace Wetgeving.BesluitUitvoeringWav2022

/-- Art. 8.1: een tewerkstellingsvergunning of gecombineerde vergunning wordt geweigerd voor
werkzaamheden die geheel of ten dele bestaan in seksuele handelingen met of voor derden. -/
@[artikel "8.1"]
def art8_1_geweigerd (seksueleHandelingenMetOfVoorDerden : Bool) : Bool :=
  seksueleHandelingenMetOfVoorDerden

end Wetgeving.BesluitUitvoeringWav2022
