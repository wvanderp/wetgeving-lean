import Basis.Verwijzing
import Wetgeving.Rijk.WetOpenbareManifestaties.H01.Begrippen

/-! Wom paragraaf II, bevoegdheden voor manifestaties op openbare plaatsen. -/

namespace Wetgeving.WetOpenbareManifestaties

/-- De belangen in Wom art. 2. Elk veld geeft aan of het belang de maatregel in de
concrete situatie vordert. -/
@[artikel "2"]
structure Art2_Belangen where
  gezondheid : Bool := false
  verkeer : Bool := false
  wanordelijkheden : Bool := false
  deriving DecidableEq, Repr

/-- Wom art. 2: de belangen die een beperking uit paragraaf II kunnen dragen. -/
@[artikel "2"]
def art2_belangVordertMaatregel (b : Art2_Belangen) : Bool :=
  b.gezondheid || b.verkeer || b.wanordelijkheden

/-- Gw art. 6 lid 2 en art. 9 lid 2: het doel uit de Grondwet dat een Wom-belang draagt. De
drie belangen van Wom art. 2 zijn letterlijk de drie doelen uit de Grondwet. -/
@[artikel "2"]
def art2_grondwetDoel (b : Art2_Belangen) : Option Grondwet.Beperkingsdoel :=
  if b.gezondheid then some .gezondheid
  else if b.verkeer then some .verkeer
  else if b.wanordelijkheden then some .wanordelijkheden
  else none

/-- Wom art. 2 dekt precies de doelen van de Grondwet: een belang vordert een maatregel dan en
slechts dan als er een grondwettelijk doel is. -/
theorem art2_grondwetDoel_isSome (b : Art2_Belangen) :
    (art2_grondwetDoel b).isSome = art2_belangVordertMaatregel b := by
  cases hg : b.gezondheid <;> cases hv : b.verkeer <;> cases hw : b.wanordelijkheden <;>
    simp [art2_grondwetDoel, art2_belangVordertMaatregel, hg, hv, hw]

/-- De regel die de burgemeester krachtens de Wom stelt, als beperking in de zin van de
Grondwet. -/
@[artikel "2"]
def art2_alsGrondwetRegel (b : Art2_Belangen) : Grondwet.Regel :=
  ⟨.krachtensWet, art2_grondwetDoel b⟩

/-- Wom art. 2 en 1 lid 2: een maatregel die op een Wom-belang berust en een openbare plaats
betreft, past binnen art. 6 lid 2 én art. 9 lid 2 Grondwet. -/
theorem art2_conform_grondwet (o : Bool) (p : Grondwet.Art6_Plaats) (b : Art2_Belangen)
    (hp : art1_openbarePlaats o p) (hb : art2_belangVordertMaatregel b = true) :
    Grondwet.art6_lid2_regelToegestaan (art2_alsGrondwetRegel b) p = true ∧
      Grondwet.art9_lid2_regelToegestaan (art2_alsGrondwetRegel b) = true := by
  have hd : (art2_grondwetDoel b).isSome = true := by rw [art2_grondwetDoel_isSome]; exact hb
  have hbuiten := art1_openbarePlaats_buiten o p hp
  simp [Grondwet.art6_lid2_regelToegestaan, Grondwet.art9_lid2_regelToegestaan,
    art2_alsGrondwetRegel, Grondwet.bijOfKrachtensDeWet, hd, hbuiten]

/-- Wom art. 5 leden 1 en 3, met art. 2: voorwaarden voor voorschriften of beperkingen. -/
@[artikel "5"]
def art5_grondVoorVoorschriftOfBeperking (openbarePlaats naarAanleidingVanKennisgeving
    betreftInhoud : Bool) (b : Art2_Belangen) : Bool :=
  openbarePlaats && naarAanleidingVanKennisgeving && !betreftInhoud &&
    art2_belangVordertMaatregel b

/-- Wom art. 5 leden 2 en 3: de opgesomde verbodsgronden en de grens van lid 3.
Een grond voor een verbod laat de noodzakelijkheidstoets in het concrete geval open. -/
@[artikel "5"]
def art5_grondVoorVerbod (openbarePlaats vereisteKennisgevingNietTijdig
    vereisteGegevensNietTijdig betreftInhoud : Bool) (b : Art2_Belangen) : Bool :=
  openbarePlaats && !betreftInhoud &&
    (vereisteKennisgevingNietTijdig || vereisteGegevensNietTijdig || art2_belangVordertMaatregel b)

/-- Wom art. 5 lid 4: de beschikking wordt zo spoedig mogelijk bekendgemaakt aan de melder.
Wat in het geval zo spoedig mogelijk is, blijft een beoordeling. -/
@[artikel "5" 4]
def art5_lid4_nageleefd (aanMelder zoSpoedigMogelijk : Bool) : Bool :=
  aanMelder && zoSpoedigMogelijk

/-- Wom art. 6 met art. 2: voorwaarden voor een aanwijzing van de burgemeester tijdens
een manifestatie. Organisatoren en deelnemers moeten de aanwijzing in acht nemen. -/
@[artikel "6"]
def art6_grondVoorAanwijzing (openbarePlaats tijdensManifestatie : Bool)
    (b : Art2_Belangen) : Bool :=
  openbarePlaats && tijdensManifestatie && art2_belangVordertMaatregel b

/-- Wom art. 7: gronden om organisatoren en deelnemers op te dragen de manifestatie
terstond te beëindigen en uiteen te gaan. -/
@[artikel "7"]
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
