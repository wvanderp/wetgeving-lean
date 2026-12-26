import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.Samenloop.Omgevingswet
import Wetgeving.Waterschap.HollandseDelta.WaterschapsverordeningHollandseDelta.H02.Waterstaatswerken
import Wetgeving.Waterschap.HollandseDelta.WaterschapsverordeningHollandseDelta.H05.Wegen
import Wetgeving.Provincie.ZuidHolland.ZuidHollandseOmgevingsverordening.H03.Vaarwegen
import Wetgeving.Provincie.ZuidHolland.ZuidHollandseOmgevingsverordening.H03.Wegen

/-!
# Beperkingengebiedactiviteiten bij een weg of waterstaatswerk

APV 2:10 lid 6, 2:11 lid 3, 2:12 lid 3, 2:46 lid 2 en 2:64 lid 4 gelden niet voor
"beperkingengebiedactiviteiten met betrekking tot een weg of waterstaatswerk waarvoor regels zijn
gesteld bij of krachtens de Omgevingswet, de Zuid-Hollandse Omgevingsverordening of
waterschapsverordening". Dit bestand laat die drie regelingen zelf beslissen, uit de feiten.
De regelingen gebruiken elk hun eigen gebieden en activiteiten; daarom heeft elke beheerder een
eigen veld.
-/

namespace Wetgeving.APVNissewaard2020

open Wetgeving

/-- De feiten over een activiteit, per soort werk waarbij zij plaatsvindt. `none`: de activiteit
vindt niet bij zo'n werk plaats. -/
structure Beperkingengebiedactiviteit where
  rijksweg : Option BesluitActiviteitenLeefomgeving.Art8_1_Feiten := none
  rijkswater : Option BesluitActiviteitenLeefomgeving.Art6_1_Feiten := none
  provincialeWeg : Option ZuidHollandseOmgevingsverordening.Art3_170_Feiten := none
  provincialeVaarweg : Option ZuidHollandseOmgevingsverordening.Art3_157_Feiten := none
  waterschapsweg : Option WaterschapsverordeningHollandseDelta.Art5_49_Feiten := none
  waterschapswater : Option WaterschapsverordeningHollandseDelta.Art1_3_Feiten := none
  deriving DecidableEq, Repr

namespace Beperkingengebiedactiviteit

/-- Rijksregels krachtens de Omgevingswet (Besluit activiteiten leefomgeving, H6 en H8). -/
def rijksregels (a : Beperkingengebiedactiviteit) : Bool :=
  Samenloop.beperkingengebied_rijksregels a.rijksweg a.rijkswater

/-- Regels in de Zuid-Hollandse Omgevingsverordening (afdelingen 3.7 en 3.8). -/
def provincialeRegels (a : Beperkingengebiedactiviteit) : Bool :=
  a.provincialeWeg.any ZuidHollandseOmgevingsverordening.art3_170_regelsGesteld ||
    a.provincialeVaarweg.any ZuidHollandseOmgevingsverordening.art3_157_regelsGesteld

/-- Regels in de Waterschapsverordening Hollandse Delta (hoofdstukken 2 en 5). -/
def waterschapsregels (a : Beperkingengebiedactiviteit) : Bool :=
  a.waterschapsweg.any WaterschapsverordeningHollandseDelta.art1_8_art5_49_regelsGesteld ||
    a.waterschapswater.any WaterschapsverordeningHollandseDelta.art1_8_art2_127_regelsGesteld

/-- Een van de drie regelingen stelt regels voor de activiteit. -/
def regelsGesteld (a : Beperkingengebiedactiviteit) : Bool :=
  a.rijksregels || a.provincialeRegels || a.waterschapsregels

/-- Een activiteit die nergens bij zo'n weg of water plaatsvindt, bijvoorbeeld op een gewone
gemeentelijke straat, is niet uitgezonderd. -/
theorem geen_werk : regelsGesteld {} = false := by decide

/-- Werk in de berm van een provinciale weg. -/
def voorbeeldProvincialeBerm : Beperkingengebiedactiviteit :=
  { provincialeWeg :=
      some { ligging := ⟨true, none, { hoortNaarAardBijWeg := true }⟩, activiteit := .werk } }

/-- In de berm van een provinciale weg stelt de omgevingsverordening regels; bij een weg die niet
provinciaal is, niet. -/
example : voorbeeldProvincialeBerm.regelsGesteld = true ∧
    regelsGesteld
      { provincialeWeg :=
          some { ligging := ⟨false, none, { hoortNaarAardBijWeg := true }⟩, activiteit := .werk } } =
      false := by
  decide

end Beperkingengebiedactiviteit

end Wetgeving.APVNissewaard2020
