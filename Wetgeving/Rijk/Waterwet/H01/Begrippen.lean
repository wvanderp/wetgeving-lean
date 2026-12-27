import Basis.VerkeerdeVerwijzing
import Basis.Verwijzing

/-!
# Waterwet, hoofdstuk 1: begrippen, en wat er van de wet over is

Bron: BWBR0025458, toestand van 1 januari 2026.
<https://wetten.overheid.nl/BWBR0025458/2026-01-01>

Op 1 januari 2024 ging het grootste deel van deze wet op in de Omgevingswet. Over bleven de deltacommissaris, het deltaprogramma, de verontreinigingsheffing en het deltafonds.
-/

namespace Wetgeving.Waterwet

/-- De artikelen die nog gelden, volgens de officiële tekst. -/
def geldendeArtikelen : List String :=
  ["1.1", "3.6a", "3.6b", "3.6c", "3.6d", "3.6e", "4.9", "4.10", "7.1", "7.2", "7.3", "7.5", "7.6", "7.8", "7.10", "7.11", "7.12", "7.13", "7.22a", "7.22b", "7.22c", "7.22d", "7.23", "7.24", "7.25", "7.26", "10.3", "10.4", "10.5", "10.6"]

/-- Art. 1.1: de begrippen die de wet nog omschrijft. -/
@[artikel "1.1"]
def art1_1_begrippen : List String := ["deltafonds", "deltaprogramma", "Onze Minister", "Onze Ministers", "oppervlaktewaterlichaam", "zuiveringtechnisch werk"]

/-- Woorden die de geldende artikelen gebruiken, met een artikel waarin zij staan, en die tot 2024 in art. 1.1 waren omschreven. -/
@[artikel "7.6", artikel "7.8", artikel "7.22d", artikel "7.23"]
def vroegerOmschreven : List (String × String) := [("beheerder", "7.6"), ("openbaar vuilwaterriool", "7.8"), ("watersysteem", "7.22d"), ("waterstaatswerk", "7.22d"), ("primaire waterkering", "7.23")]

/-- **De wet zegt niet meer wie "de beheerder" is**, terwijl vrijstellingen, tarief en subsidie ervan afhangen. Alleen bij "primaire waterkering" verwijst de tekst zelf naar de Omgevingswet. -/
theorem begrippen_ontbreken : vroegerOmschreven.all (fun b => !art1_1_begrippen.contains b.1 && geldendeArtikelen.contains b.2) = true := by decide

/-- De vervallen bepalingen waarnaar een geldend artikel of een bijlage nog verwijst: (waar het staat, waarnaar het verwijst). -/
@[artikel "7.23" 1, artikel "7.24" 1, artikel "10.3"]
def oudeVerwijzingen : List (String × String) := [("7.23", "2.2"), ("7.23", "2.3"), ("7.23", "2.12"), ("7.24", "2.2"), ("7.24", "2.3"), ("7.24", "2.12"), ("10.3", "6.3"), ("bijlage I", "1.3"), ("bijlage IA", "1.3"), ("bijlage II", "2.2"), ("bijlage III", "2.2")]

/-- **Elf verwijzingen gaan naar artikelen die niet meer bestaan.** Bij art. 7.23 en 7.24 is dat bedoeld ("zoals die luidden op 31 december 2016"), bij art. 10.3 en de bijlagen niet. -/
@[verkeerdeVerwijzing in "bijlage I", staat "1.3", bedoeld onbekend,
  verkeerdeVerwijzing in "bijlage IA", staat "1.3", bedoeld onbekend,
  verkeerdeVerwijzing in "bijlage II", staat "2.2", bedoeld onbekend,
  verkeerdeVerwijzing in "bijlage III", staat "2.2", bedoeld "7.23" en "7.24"]
theorem oudeVerwijzingen_vervallen : oudeVerwijzingen.all (fun v => !geldendeArtikelen.contains v.2) = true ∧ oudeVerwijzingen.length = 11 := by decide

end Wetgeving.Waterwet
