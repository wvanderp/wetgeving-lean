import Bronnen.CollecteroosterCBF.H01.Rooster2024

/-!
# Landelijk collecterooster CBF 2026

Bron: https://cbf.nl/collecterooster?jaar=2026, gelezen op 31 december 2026. Alleen de weken met een landelijke collecte.
-/

namespace Bronnen.CollecteroosterCBF

open Wetgeving

/-- De toegewezen weken van 2026. -/
def rooster2026 : List Week :=
  [⟨⟨2026, 1, 25⟩, "Hersenstichting"⟩,
   ⟨⟨2026, 3, 1⟩, "Jantje Beton"⟩,
   ⟨⟨2026, 3, 8⟩, "Amnesty International"⟩,
   ⟨⟨2026, 3, 15⟩, "ReumaNederland"⟩,
   ⟨⟨2026, 3, 22⟩, "ZOA"⟩,
   ⟨⟨2026, 3, 29⟩, "Fonds Gehandicaptensport"⟩,
   ⟨⟨2026, 4, 5⟩, "Hartstichting"⟩,
   ⟨⟨2026, 4, 12⟩, "Nationaal Fonds Kinderhulp"⟩,
   ⟨⟨2026, 5, 17⟩, "Longfonds"⟩,
   ⟨⟨2026, 5, 24⟩, "Nationaal MS Fonds"⟩,
   ⟨⟨2026, 5, 31⟩, "EpilepsieNL"⟩,
   ⟨⟨2026, 6, 14⟩, "MDL Fonds"⟩,
   ⟨⟨2026, 8, 30⟩, "KWF Kankerbestrijding"⟩,
   ⟨⟨2026, 9, 6⟩, "Prinses Beatrix Spierfonds"⟩,
   ⟨⟨2026, 9, 13⟩, "Nierstichting"⟩,
   ⟨⟨2026, 9, 20⟩, "HandicapNL"⟩,
   ⟨⟨2026, 9, 27⟩, "Dierenbescherming"⟩,
   ⟨⟨2026, 10, 4⟩, "Nederlandse Brandwonden Stichting"⟩,
   ⟨⟨2026, 10, 25⟩, "Diabetes Fonds"⟩,
   ⟨⟨2026, 11, 1⟩, "Alzheimer Nederland"⟩,
   ⟨⟨2026, 11, 8⟩, "Het Gehandicapte Kind"⟩,
   ⟨⟨2026, 11, 15⟩, "Kerk in Actie"⟩,
   ⟨⟨2026, 11, 22⟩, "Leger des Heils Fondsenwerving"⟩]

/-- De periode die het rooster van 2026 beslaat: 4 januari tot en met 26 december 2026. -/
def bereik2026 : Looptijd := ⟨⟨2026, 1, 4⟩, some ⟨2026, 12, 26⟩⟩

end Bronnen.CollecteroosterCBF
