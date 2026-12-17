import ApvNissewaard.H2.Lokaal

namespace Apv.H2

/-- APV 2:41 leden 1–3: bereik van beide sluitingsgronden en dringende noodzakelijke aanwezigheid. -/
def art2_41_verboden (betreden beslotenObject publiekLokaalOfErf
    sluitingGemeentewet174a sluitingOpiumwet13b dringendNoodzakelijk : Prop) : Prop :=
  overtreding (betreden ∧
    ((beslotenObject ∧ sluitingGemeentewet174a) ∨
      ((beslotenObject ∨ publiekLokaalOfErf) ∧ sluitingOpiumwet13b))) dringendNoodzakelijk

/-- APV 2:42 leden 1–3: kladden, aanplakken en de uitzondering voor lid 2. -/
def art2_42_verboden (openbarePlaatsOfZichtbaarDeel krassenOfKladden aanbrengenOfDoenAanbrengen
    schriftelijkeToestemming wettelijkVoorschrift : Prop) : Prop :=
  openbarePlaatsOfZichtbaarDeel ∧
    (krassenOfKladden ∨ overtreding aanbrengenOfDoenAanbrengen
      (schriftelijkeToestemming ∨ wettelijkVoorschrift))

/-- APV 2:42 lid 4: op eerste vordering moet de houder toestemming direct tonen. -/
def art2_42_lid4_nageleefd (houder eersteVorderingOpsporingsambtenaar directTerInzage : Prop) : Prop :=
  houder ∧ eersteVorderingOpsporingsambtenaar → directTerInzage

/-- APV 2:42 leden 5–7: aanplakborden, reclameverbod en beperking van nadere regels. -/
def art2_42_lid6_verboden (doorCollegeAangewezenAanplakbord handelsreclame : Prop) : Prop :=
  doorCollegeAangewezenAanplakbord ∧ handelsreclame

/-- APV 2:42 lid 7: nadere regels mogen de inhoud niet betreffen. -/
def art2_42_lid7_regelToegestaan (betreftAanbrengenMeningsuitingOfBekendmaking betreftInhoud : Prop) :
    Prop :=
  betreftAanbrengenMeningsuitingOfBekendmaking ∧ ¬ betreftInhoud

/-- APV 2:43: letterlijke toepassing van de uitzondering “niet gebruikt of niet bestemd”. -/
def art2_43_verboden (openbarePlaatsOfWater vervoerOfBezitting relevanteMaterialen
    verbodenGebruikt verbodenBestemd : Prop) : Prop :=
  overtreding (openbarePlaatsOfWater ∧ vervoerOfBezitting ∧ relevanteMaterialen)
    (¬ verbodenGebruikt ∨ ¬ verbodenBestemd)

/-- APV 2:44: de wettelijke categorie en bestemming zijn feiten van de zaak. -/
def art2_44_verboden (openbarePlaats vervoerOfBezitting inbrekerswerktuig
    verbodenGebruikt verbodenBestemd : Prop) : Prop :=
  overtreding (openbarePlaats ∧ vervoerOfBezitting ∧ inbrekerswerktuig)
    (¬ verbodenGebruikt ∨ ¬ verbodenBestemd)

/-- APV 2:44a: het dragen van een geprepareerd voorwerp nabij een geopende winkel. -/
def art2_44a_verboden (openbarePlaats nabijWinkel tijdensOpening draagtGeprepareerd
    redelijkerwijsAndereBestemming : Prop) : Prop :=
  overtreding (openbarePlaats ∧ nabijWinkel ∧ tijdensOpening ∧ draagtGeprepareerd)
    redelijkerwijsAndereBestemming

/-- APV 2:45: verblijf buiten wegen of paden in gemeentelijk onderhouden groen. -/
def art2_45_verboden (gemeentelijkGroen buitenWegOfPad ontheffing werkInOpdracht : Prop) : Prop :=
  overtreding (gemeentelijkGroen ∧ buitenWegOfPad) (ontheffing ∨ werkInOpdracht)

/-- APV 2:46: berm, glooiing of zijkant van een weg, met beide uitzonderingen. -/
def art2_46_verboden (rijdtVoertuigZonderRubberbanden bermGlooiingOfZijkant
    redelijkerwijsVereist gereguleerdeBeperkingengebiedactiviteit : Prop) : Prop :=
  overtreding (rijdtVoertuigZonderRubberbanden ∧ bermGlooiingOfZijkant)
    (redelijkerwijsVereist ∨ gereguleerdeBeperkingengebiedactiviteit)

/-- APV 2:47: klimmen of verblijven op genoemde objecten, of onnodige hinder. -/
def art2_47_verboden (openbarePlaats klimmenOfVerblijvenOpGenoemdObject
    onnodigeHinder sr424 sr426bis sr431 wvw5 : Prop) : Prop :=
  overtreding (openbarePlaats ∧ (klimmenOfVerblijvenOpGenoemdObject ∨ onnodigeHinder))
    (sr424 ∨ sr426bis ∨ sr431 ∨ wvw5)

/-- APV 2:48: leeftijd, aanwijzing en uitzonderingen uit de Drank- en Horecawet. -/
def art2_48_verboden (leeftijd : Nat) (openbarePlaats aangewezenGebied alcoholGebruiken
    geopendeVerpakkingMetAlcohol horecaTerras anderePlaatsMetOntheffing35 : Prop) : Prop :=
  overtreding (18 ≤ leeftijd ∧ openbarePlaats ∧ aangewezenGebied ∧
    (alcoholGebruiken ∨ geopendeVerpakkingMetAlcohol)) (horecaTerras ∨ anderePlaatsMetOntheffing35)

/-- APV 2:48a: recreatief gebruik of voorbereiding, met een locatie- en tijdgebonden aanwijzing. -/
def art2_48a_verboden (openbarePlaats recreatiefGebruikOfVoorbereiding
    hinderOfOrdeverstoring aanwijzingGeldtOpDitTijdstip : Prop) : Prop :=
  openbarePlaats ∧ recreatiefGebruikOfVoorbereiding ∧
    (hinderOfOrdeverstoring ∨ aanwijzingGeldtOpDitTijdstip)

/-- APV 2:49 leden 1 en 2: redelijk doel, de plaats en het bewoners- of gebruikersschap. -/
def art2_49_verboden (redelijkDoel ophoudenPortiekOfPoort zittenOfLiggenRaamkozijnOfDrempel
    gemeenschappelijkeRuimteVanGenoemdGebouw bewonerOfGebruiker : Prop) : Prop :=
  ¬ redelijkDoel ∧ (ophoudenPortiekOfPoort ∨ zittenOfLiggenRaamkozijnOfDrempel ∨
    (gemeenschappelijkeRuimteVanGenoemdGebouw ∧ ¬ bewonerOfGebruiker))

/-- APV 2:50: hinderlijk ophouden zonder redelijk doel, verontreinigen of oneigenlijk gebruik. -/
def art2_50_verboden (publiekToegankelijkeRuimte ophouden hinder redelijkDoel
    verontreinigen oneigenlijkGebruik : Prop) : Prop :=
  publiekToegankelijkeRuimte ∧
    ((ophouden ∧ hinder ∧ ¬ redelijkDoel) ∨ verontreinigen ∨ oneigenlijkGebruik)

/-- APV 2:50a: voorwaarden en afbakening van het gemeentelijke verbod. -/
def art2_50a_verboden (openbarePlaatsOfPubliekGebouw voorwerpInArtikellid bezit
    hinderOfOrdeverstoring uitzonderingLid2 wwmVoorziet : Prop) : Prop :=
  overtreding (openbarePlaatsOfPubliekGebouw ∧ voorwerpInArtikellid ∧ bezit ∧ hinderOfOrdeverstoring)
    (uitzonderingLid2 ∨ wwmVoorziet)

/-- APV 2:51: stallen tegen genoemd bouwdeel of in ingang, tegen de wil of met versperring. -/
def art2_51_verboden (openbarePlaats fietsOfBromfiets plaatsenOfLatenStaan bijGenoemdOnderdeel
    tegenUitdrukkelijkeWil ingangVersperd : Prop) : Prop :=
  openbarePlaats ∧ fietsOfBromfiets ∧ plaatsenOfLatenStaan ∧ bijGenoemdOnderdeel ∧
    (tegenUitdrukkelijkeWil ∨ ingangVersperd)

/-- APV 2:52: verbod tijdens aangewezen uren en plaatsen, mits kenbaar aan bezoekers. -/
def art2_52_verboden (fietsOfBromfiets aanwezigOpPubliektrekkendTerrein
    terreinPlaatsEnUurAangewezen kenbaar : Prop) : Prop :=
  fietsOfBromfiets ∧ aanwezigOpPubliektrekkendTerrein ∧ terreinPlaatsEnUurAangewezen ∧ kenbaar

/-- APV 2:53: ophouden met kennelijk doel, of feitelijk optisch bespieden in een genoemde ruimte. -/
def art2_53_verboden (ophoudenNabijPersoonOfGenoemdeRuimte kennelijkDoel
    optischBespiedenPersoonInGenoemdeRuimte : Prop) : Prop :=
  (ophoudenNabijPersoonOfGenoemdeRuimte ∧ kennelijkDoel) ∨ optischBespiedenPersoonInGenoemdeRuimte

end Apv.H2
