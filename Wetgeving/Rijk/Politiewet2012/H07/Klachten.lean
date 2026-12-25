import Basis.Verwijzing

/-!
# Politiewet 2012, hoofdstuk 7: wie een klacht behandelt (art. 70)

Bron: BWBR0031788, toestand 12 juni 2026 (`BWBR0031788_2026-06-12_0.xml`), geldend op 25 december 2026.
<https://wetten.overheid.nl/BWBR0031788/2026-12-25>

Art. 67a–69 en 71 (klachtencommissies, nadere regels, indiening) en art. 70 lid 5 (Politieacademie) zijn niet uitgewerkt.
-/

namespace Wetgeving.Politiewet2012

/-- Over wie een klacht gaat (art. 70 lid 1–4, 6 en 7). -/
@[artikel "70"]
inductive Klachtonderwerp where
  | ambtenaarOndersteunendeDienst
  | ambtenaarEenheid
  | politiechef
  | rijksrecherche
  /-- De korpschef. Lid 6 noemt ook de andere leden van de leiding en de directeur van de Politieacademie en zijn plaatsvervanger. -/
  | korpschef
  /-- Een militair van de marechaussee of een ander onderdeel van de krijgsmacht, bij zijn taak uit deze wet. -/
  | militair
  deriving DecidableEq, Repr

/-- Wie voor de behandeling zorgt. -/
@[artikel "70"]
inductive Klachtbehandelaar where
  | korpschef | politiechef | collegeVanProcureursGeneraal | ministerJenV | ministerDefensie
  deriving DecidableEq, Repr

@[artikel "70" 1, artikel "70" 2, artikel "70" 3, artikel "70" 4, artikel "70" 6, artikel "70" 7]
def art70_behandelaar : Klachtonderwerp → Klachtbehandelaar
  | .ambtenaarOndersteunendeDienst | .politiechef => .korpschef
  | .ambtenaarEenheid => .politiechef
  | .rijksrecherche => .collegeVanProcureursGeneraal
  | .korpschef => .ministerJenV
  | .militair => .ministerDefensie

/-- Niemand behandelt een klacht over zichzelf. -/
theorem art70_nietZichzelf : art70_behandelaar .politiechef ≠ .politiechef ∧ art70_behandelaar .korpschef ≠ .korpschef := by decide

end Wetgeving.Politiewet2012
