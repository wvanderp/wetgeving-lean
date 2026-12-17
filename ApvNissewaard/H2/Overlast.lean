import ApvNissewaard.H2.Lokaal
import wetgeving.WetboekVanStrafrecht.Boek3.Overtredingen

namespace Apv.H2

/-- APV 2:41 leden 1–3: bereik van beide sluitingsgronden en dringende noodzakelijke aanwezigheid. -/
def art2_41_verboden (betreden beslotenObject publiekLokaalOfErf
    sluitingGemeentewet174a sluitingOpiumwet13b dringendNoodzakelijk : Prop) : Prop :=
  overtreding (betreden ∧
    ((beslotenObject ∧ sluitingGemeentewet174a) ∨
      ((beslotenObject ∨ publiekLokaalOfErf) ∧ sluitingOpiumwet13b))) dringendNoodzakelijk

/-- APV 2:41 lid 1 met een concreet sluitingsbesluit van art. 174a Gemeentewet. Elk object van
art. 174a (woning, niet voor publiek toegankelijk lokaal, erf daarbij) is besloten, dus het
verbod geldt zodra het besluit op die dag een sluiting inhoudt. -/
def art2_41_lid1_verboden (betreden : Prop) (b : Wetgeving.Gemeentewet.Art174a_Besluit)
    (nu : Dag) (dringendNoodzakelijk : Prop) : Prop :=
  art2_41_verboden betreden True False (b.geslotenOp nu = true) False dringendNoodzakelijk

/-- Na afloop van de sluitingsduur (art. 174a lid 3) is betreden niet meer verboden. -/
theorem art2_41_lid1_naAfloop (betreden d : Prop) (b : Wetgeving.Gemeentewet.Art174a_Besluit)
    (nu : Dag) (h : b.tot ≤ nu) : ¬ art2_41_lid1_verboden betreden b nu d := by
  simp [art2_41_lid1_verboden, art2_41_verboden, overtreding,
    Wetgeving.Gemeentewet.Art174a_Besluit.geslotenOp]
  intro _ _ _ hlt
  exact absurd h (Nat.not_le.mpr hlt)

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

/-- APV 2:42 lid 7 met art. 7 Grondwet: een nadere regel die lid 7 toelaat, is inhoudsneutraal.
Als voorafgaande eis verbiedt art. 7 (leden 2 en 3) haar dus niet voor andere middelen dan de
drukpers, en voor drukwerk is zij een toegestane verspreidingsregel zolang zij het aanbrengen
niet geheel onmogelijk maakt (art. 7 lid 1 en de rechtspraak over het verspreidingsrecht). -/
theorem art2_42_lid7_grondwet7 (m : Prop) (betreftInhoud : Bool)
    (h : art2_42_lid7_regelToegestaan m (betreftInhoud = true))
    (u : Wetgeving.Grondwet.Art7_Uiting) (hu : u.middel ≠ .drukpers) :
    Wetgeving.Grondwet.art7_voorafgaandeEisVerboden u ⟨betreftInhoud⟩ = false ∧
      ∀ onmogelijk, Wetgeving.Grondwet.art7_lid1_verspreidingsregelToegestaan
        betreftInhoud onmogelijk = !onmogelijk := by
  have hb : betreftInhoud = false := by simpa using h.2
  subst hb
  exact ⟨Wetgeving.Grondwet.art7_lid3_inhoudsneutraal u hu,
    fun _ => by simp [Wetgeving.Grondwet.art7_lid1_verspreidingsregelToegestaan]⟩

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

/-- APV 2:47 lid 2: art. 424, 426bis of 431 Sr voorziet in de situatie. -/
def art2_47_lid2_srVoorziet (f424 : Wetgeving.WetboekVanStrafrecht.Art424_Feiten)
    (f426bis : Wetgeving.WetboekVanStrafrecht.Art426bis_Feiten)
    (f431 : Wetgeving.WetboekVanStrafrecht.Art431_Feiten) : Bool :=
  Wetgeving.WetboekVanStrafrecht.art424_lid1_vervuld f424 ||
    Wetgeving.WetboekVanStrafrecht.art426bis_vervuld f426bis ||
    Wetgeving.WetboekVanStrafrecht.art431_vervuld f431

/-- APV 2:47: klimmen of verblijven op genoemde objecten, of onnodige hinder; niet als
art. 424, 426bis of 431 Sr of art. 5 WVW 1994 erin voorziet (lid 2). -/
def art2_47_verboden (openbarePlaats klimmenOfVerblijvenOpGenoemdObject onnodigeHinder : Prop)
    (f424 : Wetgeving.WetboekVanStrafrecht.Art424_Feiten)
    (f426bis : Wetgeving.WetboekVanStrafrecht.Art426bis_Feiten)
    (f431 : Wetgeving.WetboekVanStrafrecht.Art431_Feiten) (wvw5 : Prop) : Prop :=
  overtreding (openbarePlaats ∧ (klimmenOfVerblijvenOpGenoemdObject ∨ onnodigeHinder))
    (art2_47_lid2_srVoorziet f424 f426bis f431 ∨ wvw5)

/-- Nachtelijk rumoer dat de nachtrust kan verstoren is burengerucht (art. 431 Sr); APV 2:47
lid 1 onder b wijkt dan. -/
theorem art2_47_wijkt_voor_431 (o k h : Prop) (f424 f426bis) (w : Prop) :
    ¬ art2_47_verboden o k h f424 f426bis ⟨true, true⟩ w := by
  simp [art2_47_verboden, art2_47_lid2_srVoorziet, overtreding,
    Wetgeving.WetboekVanStrafrecht.art431_vervuld]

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
