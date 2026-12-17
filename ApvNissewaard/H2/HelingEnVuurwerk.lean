import ApvNissewaard.H2.Lokaal

namespace Apv.H2

open Apv

/-- APV 2:66: handelaar volgens de AMvB krachtens art. 437 lid 1 Sr. -/
def art2_66_handelaar {α : Type} (aangewezenBijAmvb : α → Prop) : α → Prop := aangewezenBijAmvb

/-- APV 2:67 lid 1: registratie per gebruikt of ongeregeld goed dat wordt overgedragen. -/
structure Art2_67_Aantekening where
  volgnummer : Nat
  datum : Dag
  omschrijving : String
  soortMerkNummerVoorZoverVanToepassing : Prop
  prijsOfVoorwaarden : String
  naamVerkrijger : String
  adresVerkrijger : String

/-- APV 2:67 leden 1 en 2: plicht tot onverwijlde digitale registratie behoudens vrijstelling. -/
def art2_67_nageleefd (handelaar overdrachtGebruiktOfOngeregeld vrijstelling
    onverwijldInDigitaalRegister : Prop) (aantekening : Option Art2_67_Aantekening) : Prop :=
  handelaar ∧ overdrachtGebruiktOfOngeregeld ∧ ¬ vrijstelling →
    onverwijldInDigitaalRegister ∧ ∃ a, aantekening = some a ∧ a.soortMerkNummerVoorZoverVanToepassing

/-- APV 2:67 lid 3: positieve fictieve beschikking is van toepassing op de vrijstelling. -/
def art2_67_lid3_lexSilentioPositivo : Bool := true

/-- APV 2:68 onder a: de vier situaties waarvoor kennisgeving is vereist. -/
inductive Art2_68_Melding where
  | beroepMetWoonEnVestigingsadres | adreswijziging | eindeBeroep | mogelijkMisdrijfOfVerlies

/-- APV 2:68 onder a: schriftelijk via het digitale loket binnen vijf dagen. -/
def art2_68_a_tijdig (_ : Art2_68_Melding) (aanleiding melding : Dag)
    (schriftelijkViaLoketAanBurgemeester : Prop) : Prop :=
  schriftelijkViaLoketAanBurgemeester ∧ aanleiding ≤ melding ∧ melding ≤ aanleiding + 5

/-- APV 2:68 onder b–d: inzage, zichtbaar kenteken bij iedere hoofdingang en bewaring. -/
def art2_68_nageleefd (handelaarOfVertegenwoordiger eersteAanvraag inzage
    kentekenBijElkeHoofdingang eersteVijfDagenNaOpkoop inBewaringInVerkregenStaat : Prop) : Prop :=
  handelaarOfVertegenwoordiger →
    (eersteAanvraag → inzage) ∧ kentekenBijElkeHoofdingang ∧
      (eersteVijfDagenNaOpkoop → inBewaringInVerkregenStaat)

/-- APV 2:71: alleen aangewezen vuurwerk uit categorie F1, F2 of F3. -/
inductive Art2_71_Categorie where
  | f1 | f2 | f3 | anders

/-- APV 2:71: art. 2.1.1 Vuurwerkbesluit bepaalt de aanwijzing. -/
def art2_71_consumentenvuurwerk (categorie : Art2_71_Categorie) (aangewezenParticulier : Prop) : Prop :=
  (categorie = .f1 ∨ categorie = .f2 ∨ categorie = .f3) ∧ aangewezenParticulier

/-- APV 2:72 lid 1: bedrijfsmatige verstrekking of voorraad zonder collegevergunning. -/
def art2_72_verboden (consumentenvuurwerk bedrijfOfNevenbedrijf verstrektOfInVoorraad
    vergunningCollege : Prop) : Prop :=
  overtreding (consumentenvuurwerk ∧ bedrijfOfNevenbedrijf ∧ verstrektOfInVoorraad) vergunningCollege

/-- APV 2:72 lid 2: geen positieve fictieve beschikking. -/
def art2_72_lid2_lexSilentioPositivo : Bool := false

/-- APV 2:73 leden 1–3: aanwijzing of gevaar, schade of overlast op een openbare plaats. -/
def art2_73_verboden (gebruikConsumentenvuurwerk aangewezenPlaats openbarePlaats
    mogelijkGevaarSchadeOfOverlast sr429_1 : Prop) : Prop :=
  overtreding (gebruikConsumentenvuurwerk ∧
    (aangewezenPlaats ∨ (openbarePlaats ∧ mogelijkGevaarSchadeOfOverlast))) sr429_1

/-- APV 2:73a leden 1–3 en 5: regeling van verbod, ontheffing en voorrang.
De kwalificatie van de handeling en de wettelijke veiligheidsvoorwaarden zijn invoerfeiten. -/
def art2_73a_verboden (handelingLid1 toepasselijkeOntheffingBinnenJaarwisseling
    voldoetAanVoorschriftenLid3 wmVoorziet wwmVoorziet srVoorziet : Prop) : Prop :=
  overtreding handelingLid1 ((toepasselijkeOntheffingBinnenJaarwisseling ∧ voldoetAanVoorschriftenLid3) ∨
    wmVoorziet ∨ wwmVoorziet ∨ srVoorziet)

/-- APV 2:73a lid 2: het tijdstip valt binnen het door de APV begrensde jaarwisselingsvenster. -/
def art2_73a_lid2_kanOntheffen (tijd beginDag31December : Tijdstip) : Prop :=
  beginDag31December + hm 10 0 ≤ tijd ∧ tijd ≤ beginDag31December + 1440 + hm 2 0

/-- APV 2:73a lid 3: locatie en tijdstip in de ontheffing, en cumulatieve voorschriften. -/
def art2_73a_lid3_nageleefd (locatieEnTijdVastgelegd nalevingZorgplicht : Prop)
    (afstandenGebruikteOfGebruiksklareBussen : List Cm) (vrijSchootsveld : Cm)
    (openbaarPadOfWegInSchootsveld : Prop) : Prop :=
  locatieEnTijdVastgelegd ∧ nalevingZorgplicht ∧
    (afstandenGebruikteOfGebruiksklareBussen.filter (· ≤ meter 100)).length ≤ 2 ∧
    meter 75 ≤ vrijSchootsveld ∧ ¬ openbaarPadOfWegInSchootsveld

/-- APV 2:73a lid 4: geen positieve fictieve beschikking. -/
def art2_73a_lid4_lexSilentioPositivo : Bool := false

/-- APV 2:73b: vervoer of bezit met vermoed gebruik in strijd met 2:73a en de uitzonderingen. -/
def art2_73b_verboden (openbarePlaats vervoerOfBezitting stofOfVoorwerpLid1
    redelijkVermoedenStrijdArt2_73a rechtstreeksNaAflevering aannemelijkBeroepOfBedrijf
    wmVoorziet wwmVoorziet wvgsVoorziet srVoorziet : Prop) : Prop :=
  overtreding (openbarePlaats ∧ vervoerOfBezitting ∧ stofOfVoorwerpLid1 ∧
    redelijkVermoedenStrijdArt2_73a)
    (rechtstreeksNaAflevering ∨ aannemelijkBeroepOfBedrijf ∨ wmVoorziet ∨ wwmVoorziet ∨
      wvgsVoorziet ∨ srVoorziet)

end Apv.H2
