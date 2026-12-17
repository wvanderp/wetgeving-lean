import ApvNissewaard.H2.Lokaal
import wetgeving.WetboekVanStrafrecht.Boek3.Overtredingen

namespace Apv.H2

open Apv

/-- APV 2:66: handelaar volgens de AMvB krachtens art. 437 lid 1 Sr. De AMvB zelf (het
Uitvoeringsbesluit ex artikel 437) is een parameter. -/
def art2_66_handelaar {α : Type} (amvb : Wetgeving.WetboekVanStrafrecht.Art437_Aanwijzing α) :
    α → Prop :=
  Wetgeving.WetboekVanStrafrecht.art437_lid1_handelaar amvb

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

/-- APV 2:67–2:68 staan niet in APV 6:1; zij zijn een verordening ter bestrijding van heling.
Een handelaar die 2:67 niet naleeft, is strafbaar op grond van art. 437ter lid 1 Sr (hechtenis
van ten hoogste drie maanden of geldboete van de derde categorie). -/
theorem art2_67_strafbaar_via_437ter {α : Type}
    (amvb : Wetgeving.WetboekVanStrafrecht.Art437_Aanwijzing α) (p : α)
    (overdracht vrijstelling register : Prop) (a : Option Art2_67_Aantekening)
    (hp : art2_66_handelaar amvb p)
    (hn : ¬ art2_67_nageleefd (art2_66_handelaar amvb p) overdracht vrijstelling register a) :
    Wetgeving.WetboekVanStrafrecht.art437ter_lid1_strafbaar amvb p
      (¬ art2_67_nageleefd (art2_66_handelaar amvb p) overdracht vrijstelling register a) :=
  ⟨hp, hn⟩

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
    mogelijkGevaarSchadeOfOverlast : Prop) (sr429 : Wetgeving.WetboekVanStrafrecht.Art429_Onder1) :
    Prop :=
  overtreding (gebruikConsumentenvuurwerk ∧
    (aangewezenPlaats ∨ (openbarePlaats ∧ mogelijkGevaarSchadeOfOverlast)))
    (Wetgeving.WetboekVanStrafrecht.art429_onder1_vervuld sr429)

/-- Vuurwerk ontsteken zo dicht bij gebouwen of goederen dat brandgevaar kan ontstaan valt
onder art. 429 onder 1° Sr (hechtenis van ten hoogste veertien dagen of geldboete van de
tweede categorie); de verboden van 2:73 gelden dan niet (lid 3). -/
theorem art2_73_wijkt_voor_429 (g a o m : Prop) :
    ¬ art2_73_verboden g a o m ⟨some .vuurwerkOntsteken, true⟩ := by
  simp [art2_73_verboden, overtreding, Wetgeving.WetboekVanStrafrecht.art429_onder1_vervuld]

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
