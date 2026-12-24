import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Uitdrukkingen

/-!
# Wetboek van Strafvordering, art. 125o en 125p: gegevens ontoegankelijk maken

Bron: BWBR0001903, toestand 2024-01-01_0, geldend op 9 februari 2024.

Deze module gebruikt alleen lichte onderdelen van het wetboek, omdat art. 54a van het Wetboek van Strafrecht op art. 125p rust.
-/

namespace Wetgeving.WetboekVanStrafvordering

/-- Waarom gegevens ontoegankelijk worden gemaakt (art. 125o lid 1 en 125p lid 1). -/
@[artikel "125o" 1]
inductive Ontoegankelijkdoel where
  | beeindigenStrafbaarFeit | voorkomenNieuweFeiten
  deriving DecidableEq, Repr

/-- Art. 125o lid 1: gegevens waarmee of waarover het feit is gepleegd, gevonden bij een doorzoeking. Wie doorzoekt, beslist: de officier
of de rechter-commissaris. -/
@[artikel "125o" 1]
def art125o_mogelijk (feitMetGegevensGepleegd : Bool) (noodzakelijkVoor : Option Ontoegankelijkdoel) : Bool :=
  feitMetGegevensGepleegd && noodzakelijkVoor.isSome

/-- Art. 125o lid 2: ook verwijderen valt eronder, als de gegevens voor de strafvordering bewaard blijven. -/
@[artikel "125o" 2]
def art125o_verwijderen (behoudenVoorStrafvordering : Bool) : Bool := behoudenVoorStrafvordering

/-- Art. 125o lid 3: zodra de strafvordering zich niet meer verzet, komen de gegevens weer ter beschikking van de beheerder. -/
@[artikel "125o" 3]
def art125o_terug (belangVerzetZich : Bool) : Bool := !belangVerzetZich

/-- Een bevel van de officier aan een aanbieder van een communicatiedienst (art. 125p). -/
@[artikel "125p"]
structure Ontoegankelijkheidsbevel where
  feit : Feit
  /-- Lid 1: een aanbieder als bedoeld in art. 138g. -/
  aanbieder : Bool
  /-- Lid 1: de maatregelen kunnen redelijkerwijs van hem worden gevergd. -/
  redelijkerwijsTeVergen : Bool
  noodzakelijkVoor : Option Ontoegankelijkdoel
  /-- Lid 2: schriftelijk, met het feit, de noodzaak en de gegevens. -/
  schriftelijkEnVolledig : Bool
  /-- Lid 4: voorafgaande schriftelijke machtiging van de rechter-commissaris. -/
  machtigingRC : Bool
  /-- Lid 4: de aanbieder kon zich, met een raadsman, laten horen. -/
  aanbiederGehoord : Bool
  deriving DecidableEq, Repr

/-- Art. 125p: is het bevel geldig? -/
@[artikel "125p" 1, artikel "125p" 2, artikel "125p" 3, artikel "125p" 4]
def Ontoegankelijkheidsbevel.geldig (b : Ontoegankelijkheidsbevel) : Bool :=
  b.feit.voorlopigeHechtenis && b.aanbieder && b.redelijkerwijsTeVergen && b.noodzakelijkVoor.isSome &&
    b.schriftelijkEnVolledig && b.machtigingRC && b.aanbiederGehoord

/-- **Bij een licht misdrijf kan geen aanbieder worden bevolen iets weg te halen.** Waar geen voorlopige hechtenis op staat, blijft alleen
het vrijwillige verzoek over. -/
theorem art125p_lichtMisdrijf (b : Ontoegankelijkheidsbevel) (h : b.feit.voorlopigeHechtenis = false) : b.geldig = false := by
  simp [Ontoegankelijkheidsbevel.geldig, h]

end Wetgeving.WetboekVanStrafvordering
