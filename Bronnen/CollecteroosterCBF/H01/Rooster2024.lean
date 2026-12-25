import Basis.Looptijd

/-!
# Landelijk collecterooster CBF 2024

Bron: de roosterpagina van het Centraal Bureau Fondsenwerving zoals die op 10 januari 2024 was
gearchiveerd (web.archive.org, `20240110173724`, cbf.nl/collecterooster). De weken lopen van
zondag tot en met zaterdag. Het rooster is gelijk aan het rooster dat de gemeente Purmerend voor
2024 overnam (Gemeenteblad 2023, 559990), op de schrijfwijze van namen na. Dat besluit noemt ook
de week van 31 december 2023, die op de CBF-pagina toen al voorbij was.
-/

namespace Bronnen.CollecteroosterCBF

open Wetgeving

/-- Een toegewezen collecteweek: de eerste dag (zondag) en de instelling. -/
structure Week where
  eersteDag : Datum
  instelling : String
  deriving DecidableEq, Repr

/-- De toegewezen weken van 2024. In alle andere weken is er geen landelijke collecte. -/
def rooster2024 : List Week :=
  [⟨⟨2024, 1, 28⟩, "Hersenstichting"⟩,
   ⟨⟨2024, 2, 4⟩, "Hartekind"⟩,
   ⟨⟨2024, 3, 3⟩, "Jantje Beton"⟩,
   ⟨⟨2024, 3, 10⟩, "Amnesty International"⟩,
   ⟨⟨2024, 3, 17⟩, "ReumaNederland"⟩,
   ⟨⟨2024, 3, 24⟩, "ZOA"⟩,
   ⟨⟨2024, 3, 31⟩, "Fonds Gehandicaptensport"⟩,
   ⟨⟨2024, 4, 7⟩, "Hartstichting"⟩,
   ⟨⟨2024, 4, 14⟩, "Nationaal Fonds Kinderhulp"⟩,
   ⟨⟨2024, 5, 12⟩, "Longfonds"⟩,
   ⟨⟨2024, 5, 26⟩, "Nationaal MS Fonds"⟩,
   ⟨⟨2024, 6, 2⟩, "EpilepsieNL"⟩,
   ⟨⟨2024, 6, 16⟩, "Maag Lever Darm Stichting"⟩,
   ⟨⟨2024, 9, 1⟩, "KWF Kankerbestrijding"⟩,
   ⟨⟨2024, 9, 8⟩, "Prinses Beatrix Spierfonds"⟩,
   ⟨⟨2024, 9, 15⟩, "Nierstichting"⟩,
   ⟨⟨2024, 9, 22⟩, "HandicapNL"⟩,
   ⟨⟨2024, 9, 29⟩, "Dierenbescherming"⟩,
   ⟨⟨2024, 10, 6⟩, "Nederlandse Brandwonden Stichting"⟩,
   ⟨⟨2024, 10, 13⟩, "Diabetes Fonds"⟩,
   ⟨⟨2024, 11, 3⟩, "Alzheimer Nederland"⟩,
   ⟨⟨2024, 11, 10⟩, "Het Gehandicapte Kind"⟩,
   ⟨⟨2024, 11, 17⟩, "Kerk in Actie"⟩,
   ⟨⟨2024, 11, 24⟩, "Leger des Heils Fondsenwerving"⟩]

/-- De periode die het rooster van 2024 beslaat: week 1 begint op zondag 31 december 2023, de
laatste week eindigt op zaterdag 28 december 2024. -/
def bereik2024 : Looptijd := ⟨⟨2023, 12, 31⟩, some ⟨2024, 12, 28⟩⟩

/-- De dag valt in deze week. -/
def Week.bevat (w : Week) (d : Datum) : Bool :=
  decide (w.eersteDag.nr ≤ d.nr) && decide (d.nr < w.eersteDag.nr + 7)

/-- Koppelpunt voor APV 5:13 lid 3 onder b: collecteert de instelling in de week die het CBF aan
haar heeft toegewezen? -/
def toegewezen (instelling : String) (d : Datum) : Bool :=
  rooster2024.any fun w => w.instelling == instelling && w.bevat d

/-- Koppelpunt voor APV 5:13 lid 3 onder c: valt de dag in een collectevrije periode? Buiten het
rooster van 2024 geeft dit bestand geen antwoord (`none`). -/
def collectevrij (d : Datum) : Option Bool :=
  if bereik2024.geldtOp d then some (!rooster2024.any (·.bevat d)) else none

/-- Elke week begint op zondag en de weken staan op volgorde zonder overlap. -/
theorem rooster2024_weken :
    (∀ w ∈ rooster2024, Kalender.weekdag w.eersteDag.nr = .zondag) ∧
    (rooster2024.zip rooster2024.tail).all
      (fun p => decide (p.1.eersteDag.nr + 7 ≤ p.2.eersteDag.nr)) = true := by decide

/-- Op een collectevrije dag heeft geen enkele instelling een toegewezen week: de uitzonderingen
van APV 5:13 lid 3 onder b en onder c gelden nooit op dezelfde dag. -/
theorem collectevrij_nietToegewezen (d : Datum) (i : String) (h : collectevrij d = some true) :
    toegewezen i d = false := by
  unfold collectevrij at h
  split at h
  · simp only [Option.some.injEq, Bool.not_eq_true', List.any_eq_false] at h
    simp only [toegewezen, List.any_eq_false, Bool.and_eq_true, not_and]
    exact fun w hw _ => h w hw
  · exact absurd h (by simp)

/-- Over de peildatum zegt dit rooster niets meer; daarvoor is het rooster van dat jaar nodig. -/
theorem collectevrij_peildatum : collectevrij peildatum = none := by decide

/-- Op 9 februari 2024 loopt de week van Hartekind; twee dagen later begint een vrije periode. -/
example : toegewezen "Hartekind" ⟨2024, 2, 9⟩ = true ∧ collectevrij ⟨2024, 2, 9⟩ = some false ∧
    collectevrij ⟨2024, 2, 11⟩ = some true := by decide

end Bronnen.CollecteroosterCBF
