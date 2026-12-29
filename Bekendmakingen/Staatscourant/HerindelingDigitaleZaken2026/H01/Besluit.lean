import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit departementale herindelingen digitale zaken en circulaire economie

Bron: Stcrt. 2026, 8180. <https://zoek.officielebekendmakingen.nl/stcrt-2026-8180.html>
-/

namespace Bekendmakingen.HerindelingDigitaleZaken2026

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "op het terrein van digitale zaken". -/
@[artikel "1"]
def art1_digitaleZaken : List Verandering :=
  [.taken [.digitaleZaken] [.binnenlandseZakenKoninkrijksrelaties] (.bij .economischeZakenKlimaat)]

/-- Art. 4: "Onze Minister van Klimaat en Groene Groei wordt belast met de behartiging van de aangelegenheden op het terrein van het beleid ten aanzien van circulaire economie". -/
@[artikel "4"]
def art4_circulaireEconomie : List Verandering :=
  [.taken [.circulaireEconomie] [.infrastructuurWaterstaat] (.los .klimaatGroeneGroei)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "HerindelingDigitaleZaken2026"
  vindplaats := "Stcrt. 2026, 8180"
  url := "https://zoek.officielebekendmakingen.nl/stcrt-2026-8180.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2026, 2, 23⟩
  bekendgemaakt := ⟨2026, 2, 24⟩
  ingang := .terugTot ⟨2026, 2, 23⟩ 2
  veranderingen := art1_digitaleZaken ++ art4_circulaireEconomie

end Bekendmakingen.HerindelingDigitaleZaken2026
