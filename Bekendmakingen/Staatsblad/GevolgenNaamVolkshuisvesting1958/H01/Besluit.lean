import Basis.Ministerie
import Basis.Verwijzing

/-!
# Wet regeling gevolgen wijziging naam departement van Volkshuisvesting en Bouwnijverheid

Bron: Stb. 1958, 60. <https://wetten.overheid.nl/BWBR0002270/1956-10-13>
-/

namespace Bekendmakingen.GevolgenNaamVolkshuisvesting1958

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "wordt van 13 oktober 1956 af onder die benaming verstaan Onze Minister van Volkshuisvesting en Bouwnijverheid". -/
@[artikel "1"]
def enig_naam : List Verandering :=
  [.naamswijziging .wederopbouwVolkshuisvesting .volkshuisvestingBouwnijverheid]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "GevolgenNaamVolkshuisvesting1958"
  vindplaats := "Stb. 1958, 60"
  url := "https://wetten.overheid.nl/BWBR0002270/1956-10-13"
  grondslag := .wet
  ondertekend := ⟨1958, 1, 23⟩
  bekendgemaakt := ⟨1958, 2, 11⟩
  ingang := .op ⟨1956, 10, 13⟩
  veranderingen := enig_naam

end Bekendmakingen.GevolgenNaamVolkshuisvesting1958
