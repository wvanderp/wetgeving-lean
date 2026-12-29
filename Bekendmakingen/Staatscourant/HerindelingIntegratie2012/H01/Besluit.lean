import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit departementale herindeling integratie en inburgering

Bron: Stcrt. 2012, 23044. <https://zoek.officielebekendmakingen.nl/stcrt-2012-23044.html>
-/

namespace Bekendmakingen.HerindelingIntegratie2012

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "op het terrein van integratie en inburgering, voor zover deze voor 5 november 2012 was opgedragen aan Onze Minister van Binnenlandse Zaken en Koninkrijksrelaties". -/
@[artikel "1"]
def art1_overgang : List Verandering :=
  [.taken [.integratie, .inburgering] [.binnenlandseZakenKoninkrijksrelaties] (.bij .socialeZakenWerkgelegenheid)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "HerindelingIntegratie2012"
  vindplaats := "Stcrt. 2012, 23044"
  url := "https://zoek.officielebekendmakingen.nl/stcrt-2012-23044.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2012, 11, 5⟩
  bekendgemaakt := ⟨2012, 11, 8⟩
  ingang := .terugTot ⟨2012, 11, 5⟩ 1
  veranderingen := art1_overgang

end Bekendmakingen.HerindelingIntegratie2012
