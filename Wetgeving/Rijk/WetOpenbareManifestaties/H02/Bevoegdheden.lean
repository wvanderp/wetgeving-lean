import Basis.Verwijzing
import Wetgeving.Rijk.WetOpenbareManifestaties.H01.Begrippen
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H03.Bekendmaking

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

/-- Wom art. 5 leden 1, 2 en 3: de opgesomde verbodsgronden en de grens van lid 3. Ook een verbod geeft de burgemeester
"naar aanleiding van een kennisgeving" (lid 1). Is er helemaal geen kennisgeving, dan is er geen verbod te geven en
blijft art. 7 over; een te late kennisgeving is wel een kennisgeving.
Een grond voor een verbod laat de noodzakelijkheidstoets in het concrete geval open. -/
@[artikel "5"]
def art5_grondVoorVerbod (openbarePlaats naarAanleidingVanKennisgeving vereisteKennisgevingNietTijdig
    vereisteGegevensNietTijdig betreftInhoud : Bool) (b : Art2_Belangen) : Bool :=
  openbarePlaats && naarAanleidingVanKennisgeving && !betreftInhoud &&
    (vereisteKennisgevingNietTijdig || vereisteGegevensNietTijdig || art2_belangVordertMaatregel b)

/-- Wom art. 5 lid 4: de beschikking wordt zo spoedig mogelijk bekendgemaakt aan de melder. Hoe dat moet, zegt
art. 3:41 Awb: de melder is de belanghebbende tot wie zij is gericht. Wat in het geval zo spoedig mogelijk is, blijft een
beoordeling. -/
@[artikel "5" 4]
def art5_lid4_nageleefd (aanMelder : Option Awb.Bekendmaking) (zoSpoedigMogelijk : Bool) : Bool :=
  aanMelder.any (Awb.art3_41_42_voorgeschrevenWijze .gemeente .belanghebbenden) && zoSpoedigMogelijk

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
example : art5_grondVoorVerbod true true true false true {} = false := by decide

/-- Een te late kennisgeving levert een grond op onder art. 5. Voor art. 7 onder a
volgen uit te laat melden op zichzelf geen ontbrekende kennisgeving of gegeven verbod. -/
example : art5_grondVoorVerbod true true true false false {} = true ∧
    art7_grondVoorBeëindiging true false false false {} = false := by decide

/-- Wom art. 5 lid 1 tegenover art. 7 onder a: zonder kennisgeving kan de burgemeester vooraf niets verbieden, ook niet als
elk belang van art. 2 dat vordert. Is de kennisgeving vereist, dan kan hij de manifestatie wel laten beëindigen. -/
theorem art5_art7_zonderKennisgeving (nietTijdig gegevens inhoud verbod strijd : Bool) (b : Art2_Belangen) :
    art5_grondVoorVerbod true false nietTijdig gegevens inhoud b = false ∧
      art5_grondVoorVoorschriftOfBeperking true false inhoud b = false ∧
      art7_grondVoorBeëindiging true true verbod strijd b = true := by
  simp [art5_grondVoorVerbod, art5_grondVoorVoorschriftOfBeperking, art7_grondVoorBeëindiging]

/-- Wom art. 5 lid 3: om de inhoud kan de burgemeester vooraf niets doen, hoe laat de kennisgeving ook is en welk belang ook
speelt. -/
theorem art5_lid3_nooitOmInhoud (o k nietTijdig gegevens : Bool) (b : Art2_Belangen) :
    art5_grondVoorVerbod o k nietTijdig gegevens true b = false ∧
      art5_grondVoorVoorschriftOfBeperking o k true b = false := by
  simp [art5_grondVoorVerbod, art5_grondVoorVoorschriftOfBeperking]

/-- Wom art. 5 leden 1 en 2: een kennisgeving die op tijd en volledig is, laat voor een verbod dezelfde gronden over als voor een
voorschrift: alleen een belang van art. 2. Komt zij te laat, dan is dat een grond voor een verbod, maar niet voor een
voorschrift. -/
theorem art5_verbodOfVoorschrift (o k i : Bool) (b : Art2_Belangen) :
    art5_grondVoorVerbod o k false false i b = art5_grondVoorVoorschriftOfBeperking o k i b ∧
      art5_grondVoorVerbod true true true false false {} = true ∧
      art5_grondVoorVerbod true true false true false {} = true ∧
      art5_grondVoorVoorschriftOfBeperking true true false {} = false := by
  simp [art5_grondVoorVerbod, art5_grondVoorVoorschriftOfBeperking, art2_belangVordertMaatregel]

/-- **Bevinding.** Een verbod alleen omdat de kennisgeving te laat was, heeft een grond in art. 5 lid 2 onder a, maar dient geen doel
van art. 9 lid 2 Grondwet. De burgemeester moet dus ook een belang van art. 2 noemen; dat artikel begrenst elke bevoegdheid
in de paragraaf. -/
theorem art5_alleenTeLaat_geenGrondwettelijkDoel :
    art5_grondVoorVerbod true true true false false {} = true ∧
      Grondwet.art9_lid2_regelToegestaan (art2_alsGrondwetRegel {}) = false := by decide

/-- Een voorschrift of beperking van art. 5 en een aanwijzing van art. 6 dienen altijd een doel van art. 9 lid 2 Grondwet. -/
theorem art5_art6_binnenGrondwet (o k i : Bool) (b : Art2_Belangen)
    (h : art5_grondVoorVoorschriftOfBeperking o k i b = true ∨ art6_grondVoorAanwijzing o k b = true) :
    Grondwet.art9_lid2_regelToegestaan (art2_alsGrondwetRegel b) = true := by
  have hb : art2_belangVordertMaatregel b = true := by
    rcases h with h | h
    · simp only [art5_grondVoorVoorschriftOfBeperking, Bool.and_eq_true] at h; exact h.2
    · simp only [art6_grondVoorAanwijzing, Bool.and_eq_true] at h; exact h.2
  have hd : (art2_grondwetDoel b).isSome = true := by rw [art2_grondwetDoel_isSome]; exact hb
  simp [Grondwet.art9_lid2_regelToegestaan, art2_alsGrondwetRegel, Grondwet.bijOfKrachtensDeWet, hd]

/-- Wom art. 5 lid 4 met art. 3:41 Awb: de burgemeester mag een verbod niet alleen in het Gemeenteblad of op de website zetten. Het
moet naar de melder, en tot die tijd werkt het niet. -/
theorem art5_lid4_nietAlleenPlaatsen (p : Bekendmakingswet.Plaatsing) (spoedig : Bool) (tijdstip : Option Dag) (d : Dag) :
    art5_lid4_nageleefd (some (.plaatsing p)) spoedig = false ∧
      Awb.art3_40_werktOp .gemeente .belanghebbenden (some (.plaatsing p)) tijdstip d = false ∧
      art5_lid4_nageleefd (some (.uitreiking d)) true = true := by
  simp [art5_lid4_nageleefd, Awb.art3_41_42_voorgeschrevenWijze, Awb.art3_40_werktOp, Awb.art3_40_inwerkingtreding]

end Wetgeving.WetOpenbareManifestaties
