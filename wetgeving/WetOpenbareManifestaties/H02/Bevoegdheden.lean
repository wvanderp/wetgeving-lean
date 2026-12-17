/-! Wom paragraaf II, bevoegdheden voor manifestaties op openbare plaatsen. -/

namespace Wetgeving.WetOpenbareManifestaties

/-- De belangen in Wom art. 2. Elk veld geeft aan of het belang de maatregel in de
concrete situatie vordert. -/
structure Art2_Belangen where
  gezondheid : Bool := false
  verkeer : Bool := false
  wanordelijkheden : Bool := false
  deriving DecidableEq, Repr

/-- Wom art. 2: de belangen die een beperking uit paragraaf II kunnen dragen. -/
def art2_belangVordertMaatregel (b : Art2_Belangen) : Bool :=
  b.gezondheid || b.verkeer || b.wanordelijkheden

/-- Wom art. 5 leden 1 en 3, met art. 2: voorwaarden voor voorschriften of beperkingen. -/
def art5_grondVoorVoorschriftOfBeperking (openbarePlaats naarAanleidingVanKennisgeving
    betreftInhoud : Bool) (b : Art2_Belangen) : Bool :=
  openbarePlaats && naarAanleidingVanKennisgeving && !betreftInhoud &&
    art2_belangVordertMaatregel b

/-- Wom art. 5 leden 2 en 3: de opgesomde verbodsgronden en de grens van lid 3.
Een grond voor een verbod laat de noodzakelijkheidstoets in het concrete geval open. -/
def art5_grondVoorVerbod (openbarePlaats vereisteKennisgevingNietTijdig
    vereisteGegevensNietTijdig betreftInhoud : Bool) (b : Art2_Belangen) : Bool :=
  openbarePlaats && !betreftInhoud &&
    (vereisteKennisgevingNietTijdig || vereisteGegevensNietTijdig || art2_belangVordertMaatregel b)

/-- Wom art. 5 lid 4: de beschikking wordt zo spoedig mogelijk bekendgemaakt aan de melder.
Wat in het geval zo spoedig mogelijk is, blijft een beoordeling. -/
def art5_lid4_nageleefd (aanMelder zoSpoedigMogelijk : Bool) : Bool :=
  aanMelder && zoSpoedigMogelijk

/-- Wom art. 6 met art. 2: voorwaarden voor een aanwijzing van de burgemeester tijdens
een manifestatie. Organisatoren en deelnemers moeten de aanwijzing in acht nemen. -/
def art6_grondVoorAanwijzing (openbarePlaats tijdensManifestatie : Bool)
    (b : Art2_Belangen) : Bool :=
  openbarePlaats && tijdensManifestatie && art2_belangVordertMaatregel b

/-- Wom art. 7: gronden om organisatoren en deelnemers op te dragen de manifestatie
terstond te beëindigen en uiteen te gaan. -/
def art7_grondVoorBeëindiging (openbarePlaats vereisteKennisgevingOntbreekt verbodGegeven
    strijdMetVoorschriftBeperkingOfAanwijzing : Bool) (b : Art2_Belangen) : Bool :=
  openbarePlaats && (vereisteKennisgevingOntbreekt || verbodGegeven ||
    strijdMetVoorschriftBeperkingOfAanwijzing || art2_belangVordertMaatregel b)

/-- Een inhoudelijk verbod voldoet niet aan lid 3, ook bij een te late kennisgeving. -/
example : art5_grondVoorVerbod true true false true {} = false := by decide

/-- Een te late kennisgeving levert een grond op onder art. 5. Voor art. 7 onder a
volgen uit te laat melden op zichzelf geen ontbrekende kennisgeving of gegeven verbod. -/
example : art5_grondVoorVerbod true true false false {} = true ∧
    art7_grondVoorBeëindiging true false false false {} = false := by decide

end Wetgeving.WetOpenbareManifestaties
