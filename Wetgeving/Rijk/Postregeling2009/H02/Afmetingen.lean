import Wetgeving.Rijk.Postwet2009.H01.Stukken

/-!
# Postregeling 2009, art. 2: afmetingen van poststukken binnen Nederland

Bron: BWBR0025578, toestand 1 juli 2026. <https://wetten.overheid.nl/BWBR0025578/2026-07-01>

Alle maten in millimeter. Een stuk in rolvorm is niet uitgewerkt.
-/

namespace Wetgeving.Postregeling2009

open Postwet2009 (Stuk)

/-- Art. 2 lid 1: de grootste afmeting is ten hoogste honderd centimeter. -/
@[artikel "2" 1]
def art2_lid1_grootste : Nat := 1000
/-- Art. 2 lid 1: de overige afmetingen zijn ten hoogste vijftig centimeter. -/
@[artikel "2" 1]
def art2_lid1_overige : Nat := 500
/-- Art. 2 lid 1: "waarbij een afwijking van twee millimeter is toegestaan". -/
@[artikel "2" 1]
def art2_lid1_afwijking : Nat := 2
/-- Art. 2 lid 2: ten minste 14 centimeter lang en 9 centimeter breed. -/
@[artikel "2" 2]
def art2_lid2_minimum : Nat × Nat := (140, 90)

/-- Van elke twee maten blijft er minstens één binnen `grens`: dan komt hoogstens één maat erboven. -/
def hoogstensEenBoven (grens : Nat) (s : Stuk) : Bool :=
  (decide (s.lengte ≤ grens) || decide (s.breedte ≤ grens)) && (decide (s.lengte ≤ grens) || decide (s.dikte ≤ grens)) &&
    (decide (s.breedte ≤ grens) || decide (s.dikte ≤ grens))

/-- Art. 2 lid 1: niet te groot. Hoogstens één maat mag boven de vijftig centimeter komen. -/
@[artikel "2" 1]
def art2_lid1_nietTeGroot (s : Stuk) : Bool :=
  let grootste := art2_lid1_grootste + art2_lid1_afwijking
  decide (s.lengte ≤ grootste) && decide (s.breedte ≤ grootste) && decide (s.dikte ≤ grootste) &&
    hoogstensEenBoven (art2_lid1_overige + art2_lid1_afwijking) s

/-- Art. 2 lid 2 en 3: niet te klein, of voorzien van een adreslabel van minimaal 7 bij 10 centimeter. -/
@[artikel "2" 2, artikel "2" 3]
def art2_lid2_lid3_nietTeKlein (s : Stuk) (adreslabel : Bool) : Bool :=
  (decide (art2_lid2_minimum.1 ≤ s.lengte) && decide (art2_lid2_minimum.2 ≤ s.breedte)) || adreslabel

/-- Art. 2 lid 1–3: de maten passen bij de universele postdienst binnen Nederland. -/
@[artikel "2"]
def art2_maten (s : Stuk) (adreslabel : Bool := false) : Bool :=
  art2_lid1_nietTeGroot s && art2_lid2_lid3_nietTeKlein s adreslabel

/-- **De grenzen, met de twee millimeter speling.** Eén maat mag tot 100,2 cm en de andere twee tot 50,2 cm. De speling geldt niet voor de
minimummaat; een te klein stuk mag alleen met een adreslabel. -/
theorem art2_grenzen :
    let doos (l b d : Nat) : Stuk := { inhoud := .zaken true, gram := 500, lengte := l, breedte := b, dikte := d }
    art2_maten (doos 1002 502 502) = true ∧ art2_maten (doos 1003 502 502) = false ∧ art2_maten (doos 1002 503 502) = false ∧
    art2_maten (doos 139 90 1) = false ∧ art2_maten (doos 140 89 1) = false ∧ art2_maten (doos 139 89 1) true = true := by decide

end Wetgeving.Postregeling2009
