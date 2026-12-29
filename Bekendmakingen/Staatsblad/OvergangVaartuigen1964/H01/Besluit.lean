import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit wijziging taak Volkshuisvesting en Bouwnijverheid en Verkeer en Waterstaat

Bron: Stb. 1964, 246. <https://wetten.overheid.nl/BWBR0002446/1964-07-01>
-/

namespace Bekendmakingen.OvergangVaartuigen1964

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "De zorg voor de zaken van de Afdeling Vaartuigen van het departement van Volkshuisvesting en Bouwnijverheid". -/
@[artikel "Enig"]
def enig_overgang : List Verandering :=
  [.taken [.vaartuigen] [.volkshuisvestingBouwnijverheid] (.bij .verkeerWaterstaat)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "OvergangVaartuigen1964"
  vindplaats := "Stb. 1964, 246"
  url := "https://wetten.overheid.nl/BWBR0002446/1964-07-01"
  grondslag := .grondwet 86
  ondertekend := ⟨1964, 6, 25⟩
  bekendgemaakt := ⟨1964, 7, 21⟩
  ingang := .op ⟨1964, 7, 1⟩
  veranderingen := enig_overgang

end Bekendmakingen.OvergangVaartuigen1964
