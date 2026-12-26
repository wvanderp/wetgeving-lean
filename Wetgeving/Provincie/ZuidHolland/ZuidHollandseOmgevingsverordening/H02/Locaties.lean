import Basis.Verwijzing
import Wetgeving.Rijk.Omgevingswet.H01.Begrippen

/-!
# Zuid-Hollandse Omgevingsverordening, hoofdstuk 2: locaties

Bron: CVDR730926 versie 5 (geldend vanaf 1 september 2026). De grenzen van stiltegebieden, grondwaterbeschermingsgebieden, wegen en
vaarwegen staan in geografische informatieobjecten (bijlage II). Of een plaats daarbinnen ligt, is
daarom een feit. Welke vaarwegen provinciaal zijn staat wel in tekst: bijlage VII, onder A.
-/

namespace Wetgeving.ZuidHollandseOmgevingsverordening

/-- Art. 2.2 lid 2: de onderdelen van een grondwaterbeschermingsgebied. -/
@[artikel "2.2" 2]
inductive Grondwatergebied where
  | waterwingebied | grondwaterbeschermingszone | boringsvrijeZone | strategischeVoorraad
  deriving DecidableEq, Repr

/-- Bijlage VII, onder A: het vaarwegnummer. A-1 tot en met A-11 staan in lijst A.1, de overige
in lijst A.2. Voor Nissewaard zijn van belang (beide beheerd door waterschap Hollandse Delta):
B-7, Voedingskanaal met de Voornse Sluis en de toegangsgeul vanuit de Oude Maas, en
B-8, Brielse Maas/Brielse Meer. -/
inductive Vaarwegnummer where
  | a (nr : Nat) | b (nr : Nat)
  deriving DecidableEq, Repr

/-- Art. 2.4 lid 1 en 6.3 met bijlage VII, onder A.1: provinciale vaarweg, in beheer bij
gedeputeerde staten. -/
@[artikel "2.4"]
def art2_4_provincialeVaarweg : Vaarwegnummer → Bool
  | .a n => decide (1 ≤ n) && decide (n ≤ 11)
  | .b _ => false

/-- Art. 2.8 en 2.9: feiten over de ligging bij een weg. -/
@[artikel "2.8"]
structure Wegligging where
  /-- De weg is een provinciale weg. Wijkt de kaart af van de wegenlegger, dan gaat de legger
  voor (art. 2.8 lid 2). -/
  provincialeWeg : Bool
  /-- Art. 2.9 lid 1: de ligging volgens de kaart, als het gebied daar begrensd is. -/
  volgensKaart : Option Bool
  /-- Art. 2.9 lid 2: de weg zelf of wat daar naar zijn aard toe behoort. -/
  onderdeel : Omgevingswet.Wegonderdeel := {}
  deriving DecidableEq, Repr

/-- Art. 2.9: binnen het beperkingengebied van een provinciale weg. Lid 2 geldt alleen als de
kaart geen begrenzing geeft. -/
@[artikel "2.9"]
def art2_9_beperkingengebied (l : Wegligging) : Bool :=
  l.provincialeWeg && l.volgensKaart.getD (Omgevingswet.art1_1_weg l.onderdeel)

/-- Een berm zonder kaartbegrenzing hoort bij het beperkingengebied; ligt hij volgens de kaart
erbuiten, dan niet. -/
example :
    art2_9_beperkingengebied ⟨true, none, { hoortNaarAardBijWeg := true }⟩ = true ∧
    art2_9_beperkingengebied ⟨true, some false, { hoortNaarAardBijWeg := true }⟩ = false := by
  decide

end Wetgeving.ZuidHollandseOmgevingsverordening
