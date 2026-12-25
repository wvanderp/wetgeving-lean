import Wetgeving.Rijk.AlgemeneWetOpHetBinnentreden.H01.Binnentreden
import Wetgeving.Rijk.Grondwet.H01.Grondrechten
import Wetgeving.Rijk.Grondwet.H01.Persoon
import Wetgeving.Rijk.WetInlichtingenEnVeiligheidsdiensten2017.H03.Binnentreden
import Wetgeving.Rijk.WetInlichtingenEnVeiligheidsdiensten2017.H03.Toestemming

/-!
# De Wiv 2017 en de grondrechten (art. 10, 12 en 13 Grondwet)

De Grondwet laat de diensten meer toe dan de politie: in het belang van de nationale veiligheid is voor een inbreuk op het
communicatiegeheim geen rechter nodig, mits "bij de wet" is aangewezen wie beslist. Dit bestand toetst elke bevoegdheid van
de Wiv daaraan. Of de wet ook aan art. 8 EVRM voldoet, is niet onderzocht.
-/

namespace Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017

/-! ## Communicatiegeheim (art. 13) -/

/-- De bevoegdheden waarmee een dienst brieven of telecommunicatie leest of er gegevens over krijgt. -/
def communicatiebevoegdheden : List Bevoegdheid :=
  [.brievenOpenen, .tap, .tapMilitairVerkeer, .bulkinterceptie, .bulkVerkennen, .bulkSelectieonderzoek, .bulkSelecteren,
    .bulkDataAnalyse, .opgeslagenGegevens,
    .verkeersgegevens]

/-- Waarop berust de aanwijzing van wie toestemming geeft? De minister en het hoofd noemt de wet zelf; een ambtenaar wordt
pas door een besluit van het hoofd aangewezen. -/
def Verlener.aanwijzing : Verlener → Grondwet.Grondslag
  | .rechtbankDenHaag | .minister | .hoofd => .wet
  | .aangewezenAmbtenaar => .krachtensWet

/-- Een toegestane inzet, gezien als inbreuk op het communicatiegeheim (art. 13 lid 2 Grondwet). De wet bepaalt het geval. -/
def alsInbreuk (v : Verlener) : Grondwet.Communicatie_Inbreuk where
  gevalBepaaldBij := .wet
  machtigingRechter := v == .rechtbankDenHaag
  inBelangNationaleVeiligheid := true
  aangewezene := v.aanwijzing

/-- **Elke toestemming om communicatie te onderscheppen of te lezen past binnen art. 13 lid 2 Grondwet**, wie van de
bevoegden haar ook geeft. -/
theorem communicatiegeheim (b : Bevoegdheid) (hb : b ∈ communicatiebevoegdheden) (v : Verlener) (hv : v ∈ b.verleners) :
    Grondwet.art13_lid2_toegestaan (alsInbreuk v) = true := by
  revert hb hv; cases b <;> cases v <;> decide

/-- **Verder doormandateren mag niet.** Zou de wet het hoofd toelaten een ambtenaar aan te wijzen, zoals bij observeren, dan
was die ambtenaar niet "bij de wet" aangewezen. Voor de naam bij een nummer (art. 56) kan dat nu wel; of die gegevens onder
het communicatiegeheim vallen, zegt de Wiv niet. -/
theorem communicatiegeheim_geenAmbtenaar :
    Grondwet.art13_lid2_toegestaan (alsInbreuk .aangewezenAmbtenaar) = false ∧
      Bevoegdheid.gebruikersgegevens.verleners.contains .aangewezenAmbtenaar = true ∧
      Bevoegdheid.gebruikersgegevens ∉ communicatiebevoegdheden := by decide

/-- Voor brieven is de Wiv strenger dan de Grondwet vraagt: die zou met de minister tevreden zijn, de wet eist de rechtbank. -/
theorem brieven_strengerDanGrondwet : Grondwet.art13_lid2_toegestaan (alsInbreuk .minister) = true ∧
    Bevoegdheid.brievenOpenen.verleners = [.rechtbankDenHaag] := by decide

/-! ## Huisrecht (art. 12) en de Algemene wet op het binnentreden -/

/-- Wat de stand van art. 59 betekent voor het verslag van art. 12 lid 3 Grondwet: wachten en uitstel zijn uitstel volgens de
wet, een vervallen plicht is achterwege laten in een geval van de wet. -/
def Verslagstand.alsVerslag : Verslagstand → Grondwet.Art12_Verslag
  | .wachten | .uitstel => .uitgesteld .nationaleVeiligheid true
  | .geenPlicht => .achterwegeGelaten true
  | .uitbrengen => .zoSpoedigMogelijkVerstrekt

/-- Een betreding van een woning door een dienst, gezien als binnentreden. Legitimatie en doel vooraf vervallen: art. 58 lid
3 verklaart art. 1 lid 1–3 van de Algemene wet op het binnentreden niet van toepassing. -/
def Betreding.alsBinnentreden (b : Betreding) (z : BeeindigdeInzet) (dag : Dag) : Grondwet.Art12_Binnentreden where
  woning := b.woning
  gevalBijOfKrachtensWet := b.toegestaan
  aangewezenBijOfKrachtensWet := b.aangewezen
  legitimatieVooraf := false
  doelMedegedeeld := false
  wettelijkeUitzonderingLid2 := true
  verslag := (z.stand dag).alsVerslag

/-- **Heimelijk een woning in is grondwettig, zolang art. 58 en 59 worden gevolgd**, ook als de bewoner het nooit te horen
krijgt. Elke uitkomst van art. 59 past in art. 12 lid 3, omdat de wet het geval zelf regelt. -/
theorem huisrecht (b : Betreding) (z : BeeindigdeInzet) (dag : Dag) (h : b.toegestaan = true) :
    Grondwet.art12_geoorloofd (b.alsBinnentreden z dag) = true := by
  have ha : b.aangewezen = true := by simp only [Betreding.toegestaan, Bool.and_eq_true] at h; exact h.1.2
  simp only [Grondwet.art12_geoorloofd, Grondwet.art12_lid1_grondslag, Grondwet.art12_lid2_vormNageleefd,
    Grondwet.art12_lid3_verslagNageleefd, Betreding.alsBinnentreden, h, ha]
  cases z.stand dag <;> simp [Verslagstand.alsVerslag]

/-- Zonder machtiging valt niet alleen de Wiv weg, maar ook de grondslag die art. 12 lid 1 Grondwet eist. -/
theorem huisrecht_zonderMachtiging (b : Betreding) (z : BeeindigdeInzet) (dag : Dag) (hw : b.woning = true) (hm
    : b.machtiging = none) :
    Grondwet.art12_geoorloofd (b.alsBinnentreden z dag) = false := by
  have := art58_woningMachtiging b hw (.inl hm)
  simp [Grondwet.art12_geoorloofd, Grondwet.art12_zonderToestemming, Grondwet.art12_lid1_grondslag, Betreding.alsBinnentreden,
    this, hw]

/-- Art. 58 lid 3: moet de binnentreder zich legitimeren en zijn doel zeggen? Voor de politie wel, voor een dienst niet. -/
@[artikel "58" 3]
def legitimatieVereist (doorDienst : Bool) : Bool := !doorDienst

/-- Bij de Algemene wet op het binnentreden is binnenkomen zonder legitimatie onrechtmatig; voor een dienst is het dat niet. -/
theorem binnentredingswet_legitimatie (t : AlgemeneWetOpHetBinnentreden.Binnentreding) (h1 : t.gelegitimeerdEnDoelGemeld = false)
    (h2 : t.legitimatieNietTeVergen = false) :
    AlgemeneWetOpHetBinnentreden.rechtmatigZonderToestemming t = false ∧ legitimatieVereist false = true ∧
      legitimatieVereist true = false := by
  simp [AlgemeneWetOpHetBinnentreden.rechtmatigZonderToestemming, AlgemeneWetOpHetBinnentreden.art1_legitimatie, h1, h2,
    legitimatieVereist]

/-! ## Inzage (art. 10 lid 3) -/

/-- Welke aanspraken van art. 10 lid 3 Grondwet hoofdstuk 5 geeft. Een (oud-)medewerker kan om verbetering vragen (art. 78
lid 4), een ander alleen een verklaring laten bijvoegen (art. 77). Kennisneming van het gebruik van de gegevens kent het
hoofdstuk niet. -/
@[artikel "76" 1, artikel "77" 1, artikel "78" 4]
def aanspraken (medewerker : Bool) : List Grondwet.Gegevensaanspraak :=
  .kennisnemingGegevens :: (if medewerker then [.verbetering] else [])

/-- **Hoofdstuk 5 geeft niet alles waarover art. 10 lid 3 Grondwet regels vraagt.** Een recht op verbetering ontbreekt voor
gewone burgers, een recht om te weten wat met de gegevens is gedaan voor iedereen. Verbeteren gebeurt alleen ambtshalve (art.
20 lid 2). -/
theorem grondwet_art10_lid3 (m : Bool) :
    Grondwet.art10_lid3_volledig .wet (aanspraken m) = false ∧ (aanspraken m).contains .kennisnemingGebruik = false ∧
      ((aanspraken m).contains .verbetering = m) := by
  cases m <;> decide

end Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017
