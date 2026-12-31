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

end Bronnen.CollecteroosterCBF
