import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit taak Minister voor Publiekrechtelijke Bedrijfsorganisatie

Bron: Stb. 1952, 480. <https://zoek.officielebekendmakingen.nl/stb-1952-480.pdf>
-/

namespace Bekendmakingen.OmschrijvingBedrijfsorganisatie1952

open Wetgeving Wetgeving.Ministeries

/-- Het besluit: "Tot de taak van de Minister voor Publiekrechtelijke Bedrijfsorganisatie behoort de zorg voor" de bedrijfslichamen, de productiviteit en "de bezitsvorming". -/
@[artikel "enig"]
def enig_taken : List Verandering :=
  [.taken [.bedrijfsorganisatie, .productiviteit, .bezitsvorming] [] (.los .publiekrechtelijkeBedrijfsorganisatie)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "OmschrijvingBedrijfsorganisatie1952"
  vindplaats := "Stb. 1952, 480"
  url := "https://zoek.officielebekendmakingen.nl/stb-1952-480.pdf"
  grondslag := .grondwet 79
  ondertekend := ⟨1952, 9, 25⟩
  bekendgemaakt := ⟨1952, 9, 29⟩
  ingang := .nietBepaald
  veranderingen := enig_taken

end Bekendmakingen.OmschrijvingBedrijfsorganisatie1952
