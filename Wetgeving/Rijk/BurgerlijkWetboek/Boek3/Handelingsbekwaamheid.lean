import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Curatele
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Minderjarigen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Rechtshandelingen

/-!
# Burgerlijk Wetboek Boek 3, art. 3:32: wie bekwaam is

Bron: BWBR0005291, toestand 25 juni 2023 (`BWBR0005291_2023-06-25_0.xml`), geldend op de
peildatum 9 februari 2024. <https://wetten.overheid.nl/BWBR0005291/2024-02-09>

"Voor zover de wet niet anders bepaalt" verwijst naar Boek 1: minderjarigen (art. 1:234) en mensen onder curatele (art. 1:381). Een geestelijke stoornis maakt niet onbekwaam; daarvoor is art. 3:34.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- De staat van wie handelt. Bewind en mentorschap beperken wat iemand over bepaalde goederen of zorg kan beslissen, maar maken hem niet onbekwaam in de zin van art. 3:32. -/
@[artikel "3:32" 1]
inductive Handelende where
  | meerderjarig
  /-- Met de gegevens van art. 1:234 en 1:235. -/
  | minderjarig (toestemming : Vertegenwoordigerstoestemming) (gebruikelijk : Bool) (handlichting : List Handelingssoort)
  /-- Met de gegevens van art. 1:381. -/
  | onderCuratele (grond : Art1_378_Grond) (handeling : Curandushandeling) (toestemming : Curatortoestemming)
  deriving DecidableEq, Repr

/-- Art. 3:32 lid 1: iedere natuurlijke persoon is bekwaam, voor zover Boek 1 niet anders bepaalt. -/
@[artikel "3:32" 1]
def Handelende.bekwaam (h : Handelende) (soort : Handelingssoort) : Bool := match h with
  | .meerderjarig => true
  | .minderjarig t g hl => art1_234_bekwaam soort t g hl
  | .onderCuratele g c t => c.bekwaam g t

/-- Art. 3:32 lid 2: het gebrek dat de onbekwaamheid geeft, om in `Rechtshandeling.gebreken` te zetten. -/
@[artikel "3:32" 1, artikel "3:32" 2]
def Handelende.gebreken (h : Handelende) (soort : Handelingssoort) : List Gebrek := if h.bekwaam soort then [] else [.onbekwaamheid]

/-- **Een kind koopt geldig een ijsje, en zonder toestemming geen scooter.** De scooterkoop is niet nietig maar vernietigbaar: de ouders kunnen haar ook laten bestaan. -/
theorem art3_32_scooter :
    Rechtshandeling.geldigheid { zijdigheid := .meerzijdig, gebreken := (Handelende.minderjarig .geen true []).gebreken .overig } = .geldig ∧
      Rechtshandeling.geldigheid { zijdigheid := .meerzijdig, gebreken := (Handelende.minderjarig .geen false []).gebreken .overig } = .vernietigbaar := by decide

end Wetgeving.BurgerlijkWetboek
