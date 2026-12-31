import Bronnen.CollecteroosterCBF.H01.Rooster2024

/-!
# Landelijk collecterooster CBF 2027

Bron: https://cbf.nl/collecterooster?jaar=2027, gelezen op 31 december 2026. Alleen de weken met een landelijke collecte.

De week van het Diabetes Fonds begint volgens het CBF op maandag 1 november en loopt tot en met zondag 7 november; dan begint ook
die van Alzheimer Nederland. Hier staat wat het CBF schrijft; zie `diabetesFonds2027_overlap` in `Toewijzing.lean`.
-/

namespace Bronnen.CollecteroosterCBF

open Wetgeving

/-- De toegewezen weken van 2027. -/
def rooster2027 : List Week :=
  [⟨⟨2027, 1, 24⟩, "Hersenstichting"⟩,
   ⟨⟨2027, 2, 28⟩, "Jantje Beton"⟩,
   ⟨⟨2027, 3, 7⟩, "Amnesty International"⟩,
   ⟨⟨2027, 3, 14⟩, "ReumaNederland"⟩,
   ⟨⟨2027, 3, 21⟩, "ZOA"⟩,
   ⟨⟨2027, 4, 4⟩, "Fonds Gehandicaptensport"⟩,
   ⟨⟨2027, 4, 11⟩, "Hartstichting"⟩,
   ⟨⟨2027, 4, 18⟩, "Nationaal Fonds Kinderhulp"⟩,
   ⟨⟨2027, 5, 23⟩, "Longfonds"⟩,
   ⟨⟨2027, 5, 30⟩, "Nationaal MS Fonds"⟩,
   ⟨⟨2027, 6, 6⟩, "EpilepsieNL"⟩,
   ⟨⟨2027, 6, 20⟩, "MDL Fonds"⟩,
   ⟨⟨2027, 9, 5⟩, "KWF Kankerbestrijding"⟩,
   ⟨⟨2027, 9, 12⟩, "Prinses Beatrix Spierfonds"⟩,
   ⟨⟨2027, 9, 19⟩, "Nierstichting"⟩,
   ⟨⟨2027, 9, 26⟩, "HandicapNL"⟩,
   ⟨⟨2027, 10, 3⟩, "Dierenbescherming"⟩,
   ⟨⟨2027, 10, 10⟩, "Nederlandse Brandwonden Stichting"⟩,
   ⟨⟨2027, 11, 1⟩, "Diabetes Fonds"⟩,
   ⟨⟨2027, 11, 7⟩, "Alzheimer Nederland"⟩,
   ⟨⟨2027, 11, 14⟩, "Het Gehandicapte Kind"⟩,
   ⟨⟨2027, 11, 21⟩, "Kerk in Actie"⟩,
   ⟨⟨2027, 11, 28⟩, "Leger des Heils Fondsenwerving"⟩]

/-- De periode die het rooster van 2027 beslaat: 3 januari 2027 tot en met 1 januari 2028. -/
def bereik2027 : Looptijd := ⟨⟨2027, 1, 3⟩, some ⟨2028, 1, 1⟩⟩

end Bronnen.CollecteroosterCBF
