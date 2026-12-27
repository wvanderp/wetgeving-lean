import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit departementale herindeling publiekrechtelijke bedrijfsorganisatie

Bron: Stcrt. 2013, 5669. <https://zoek.officielebekendmakingen.nl/stcrt-2013-5669.html>
-/

namespace Wetgeving.HerindelingBedrijfsorganisatie2013

open Ministeries

/-- Art. 1: "op het terrein van de publiekrechtelijke bedrijfsorganisatie". -/
@[artikel "1"]
def art1_overgang : List Verandering :=
  [.taken [.bedrijfsorganisatie] [.socialeZakenWerkgelegenheid] (.bij .economischeZaken)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "HerindelingBedrijfsorganisatie2013"
  vindplaats := "Stcrt. 2013, 5669"
  url := "https://zoek.officielebekendmakingen.nl/stcrt-2013-5669.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2013, 2, 23⟩
  bekendgemaakt := ⟨2013, 3, 6⟩
  ingang := .op ⟨2013, 3, 7⟩
  veranderingen := art1_overgang

end Wetgeving.HerindelingBedrijfsorganisatie2013
