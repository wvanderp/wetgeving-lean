import Bronnen.CollecteroosterCBF.H01.Rooster2024

/-!
# Landelijk collecterooster CBF 2025

Bron: https://cbf.nl/collecterooster?jaar=2025, gelezen op 31 december 2026. Alleen de weken met een landelijke collecte.
-/

namespace Bronnen.CollecteroosterCBF

open Wetgeving

/-- De toegewezen weken van 2025. -/
def rooster2025 : List Week :=
  [⟨⟨2025, 1, 26⟩, "Hersenstichting"⟩,
   ⟨⟨2025, 3, 2⟩, "Jantje Beton"⟩,
   ⟨⟨2025, 3, 9⟩, "Amnesty International"⟩,
   ⟨⟨2025, 3, 16⟩, "ReumaNederland"⟩,
   ⟨⟨2025, 3, 23⟩, "ZOA"⟩,
   ⟨⟨2025, 3, 30⟩, "Fonds Gehandicaptensport"⟩,
   ⟨⟨2025, 4, 6⟩, "Hartstichting"⟩,
   ⟨⟨2025, 4, 13⟩, "Nationaal Fonds Kinderhulp"⟩,
   ⟨⟨2025, 5, 11⟩, "Longfonds"⟩,
   ⟨⟨2025, 5, 18⟩, "Nationaal MS Fonds"⟩,
   ⟨⟨2025, 6, 1⟩, "EpilepsieNL"⟩,
   ⟨⟨2025, 6, 15⟩, "MDL Fonds"⟩,
   ⟨⟨2025, 8, 31⟩, "KWF Kankerbestrijding"⟩,
   ⟨⟨2025, 9, 7⟩, "Prinses Beatrix Spierfonds"⟩,
   ⟨⟨2025, 9, 14⟩, "Nierstichting"⟩,
   ⟨⟨2025, 9, 21⟩, "HandicapNL"⟩,
   ⟨⟨2025, 9, 28⟩, "Dierenbescherming"⟩,
   ⟨⟨2025, 10, 5⟩, "Nederlandse Brandwonden Stichting"⟩,
   ⟨⟨2025, 10, 26⟩, "Diabetes Fonds"⟩,
   ⟨⟨2025, 11, 2⟩, "Alzheimer Nederland"⟩,
   ⟨⟨2025, 11, 9⟩, "Het Gehandicapte Kind"⟩,
   ⟨⟨2025, 11, 16⟩, "Kerk in Actie"⟩,
   ⟨⟨2025, 11, 23⟩, "Leger des Heils Fondsenwerving"⟩]

/-- De periode die het rooster van 2025 beslaat: 5 januari tot en met 27 december 2025. -/
def bereik2025 : Looptijd := ⟨⟨2025, 1, 5⟩, some ⟨2025, 12, 27⟩⟩

end Bronnen.CollecteroosterCBF
