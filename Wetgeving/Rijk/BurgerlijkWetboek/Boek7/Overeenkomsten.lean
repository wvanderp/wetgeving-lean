import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Zaken
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Overeenkomst

/-!
# Burgerlijk Wetboek Boek 7: koop, geldlening, schenking, opdracht en arbeid

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

De omschrijvingen van art. 7:1, 7:5, 7:129, 7:175, 7:186, 7:400, 7:610 en 7:690. Huur, pacht en bruikleen staan in `Boek7/HuurEnPacht.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Het soort werk dat iemand belooft (art. 7:400 lid 1). -/
@[artikel "7:400" 1]
inductive Werksoort where
  /-- Bijvoorbeeld advies, bemiddeling of een behandeling. -/
  | dienst
  /-- "het tot stand brengen van een werk van stoffelijke aard": aanneming van werk. -/
  | stoffelijkWerk
  /-- "het bewaren van zaken" -/
  | bewaren
  /-- "het uitgeven van werken" -/
  | uitgeven
  /-- "het vervoeren of doen vervoeren van personen of zaken" -/
  | vervoer
  deriving DecidableEq, Repr

/-- Waartoe de ene partij zich verbindt. -/
@[artikel "7:1", artikel "7:129" 1, artikel "7:400" 1, artikel "7:610" 1]
inductive Prestatie where
  /-- Een zaak geven. -/
  | zaakGeven
  /-- Een som geld verstrekken. `terugTeBetalen`: de ander moet een overeenkomstige som terugbetalen. -/
  | geldVerstrekken (terugTeBetalen : Bool)
  /-- Werk verrichten. `inDienst`: in dienst van de ander; `zekereTijd`: gedurende zekere tijd. -/
  | werk (soort : Werksoort) (inDienst zekereTijd : Bool)
  deriving DecidableEq, Repr

/-- Wat daartegenover staat. -/
@[artikel "7:1", artikel "7:175" 1, artikel "7:610" 1]
inductive Tegenprestatie where
  /-- Om niet. -/
  | geen
  /-- Een prijs in geld. -/
  | geld
  /-- Iets anders, zoals een andere zaak bij ruil. -/
  | anders
  deriving DecidableEq, Repr

/-- Een overeenkomst, naar haar inhoud. -/
@[artikel "7:1", artikel "7:129" 1, artikel "7:175" 1, artikel "7:400" 1, artikel "7:610" 1]
structure Contract where
  prestatie : Prestatie
  tegenprestatie : Tegenprestatie
  deriving DecidableEq, Repr

/-- Art. 7:1: koop: "de een [verbindt] zich … een zaak te geven en de ander om daarvoor een prijs in geld te betalen". -/
@[artikel "7:1"]
def art7_1_koop (c : Contract) : Bool := c.prestatie == .zaakGeven && c.tegenprestatie == .geld

/-- Een bepaling waarvan "niet ten nadele van" één partij kan worden afgeweken, beschermt die partij: het beding is vernietigbaar (art. 3:40 lid 2). `toegestaan`: de wet laat deze afwijking toe. -/
@[artikel "3:40" 2]
def halfdwingend (tenNadele toegestaan : Bool) : Geldigheid := if tenNadele && !toegestaan then ({ beschermtEenPartij := true } : Wetsstrijd).gevolg .meerzijdig else .geldig

/-- Art. 7:129 lid 1: geldlening: een som geld verstrekken en "een overeenkomstige som geld terug … betalen". Rente mag, maar hoeft niet. -/
@[artikel "7:129" 1]
def art7_129_geldlening (c : Contract) : Bool := c.prestatie == .geldVerstrekken true

/-- Art. 7:129 lid 2: mag de lener met een enkele verklaring geld opvragen, zoals bij rood staan, dan komt de lening pas daardoor tot stand. -/
@[artikel "7:129" 2]
def art7_129_lid2_totStand (c : Contract) (opvraagbaar opgevraagd : Bool) : Bool := art7_129_geldlening c && (!opvraagbaar || opgevraagd)

/-- Art. 7:400 lid 1: opdracht: werk doen "anders dan op grond van een arbeidsovereenkomst" dat iets anders is dan een stoffelijk werk, bewaren, uitgeven of vervoeren.
Loon hoeft niet. -/
@[artikel "7:400" 1]
def art7_400_opdracht (c : Contract) : Bool := match c.prestatie with
  | .werk .dienst inDienst zekereTijd => !(inDienst && zekereTijd && c.tegenprestatie != .geen)
  | _ => false

/-- **Werk in dienst zonder loon, of zonder zekere tijd, is opdracht en geen arbeidsovereenkomst.** Dat is de ruimte tussen 7:400 en 7:610. -/
theorem art7_400_in_dienst_zonder_loon : art7_400_opdracht ⟨.werk .dienst true true, .geen⟩ = true ∧ art7_400_opdracht ⟨.werk .dienst true false, .geld⟩ = true ∧
    art7_400_opdracht ⟨.werk .dienst true true, .geld⟩ = false := by decide

/-- Art. 7:610 lid 1: de arbeidsovereenkomst: "in dienst van de andere partij … tegen loon gedurende zekere tijd arbeid … verrichten". Loon kan ook in natura (art. 7:617). -/
@[artikel "7:610" 1]
def art7_610_arbeidsovereenkomst (c : Contract) : Bool := match c.prestatie with
  | .werk _ inDienst zekereTijd => inDienst && zekereTijd && c.tegenprestatie != .geen
  | _ => false

/-- **Een overeenkomst is hooguit één van deze vier.** -/
theorem contract_eenSoort (c : Contract) : [art7_1_koop c, art7_129_geldlening c, art7_400_opdracht c, art7_610_arbeidsovereenkomst c].count true ≤ 1 := by
  obtain ⟨p, t⟩ := c
  rcases p with _ | b | ⟨s, d, z⟩
  · cases t <;> decide
  · cases b <;> cases t <;> decide
  · cases s <;> cases d <;> cases z <;> cases t <;> decide

/-- **Het verschil tussen een zzp'er en een werknemer is het woord "in dienst".** Een vrijwilliger zonder loon heeft geen arbeidsovereenkomst, ook niet als hij onder
gezag werkt. -/
theorem art7_610_zzp (t : Tegenprestatie) : art7_400_opdracht ⟨.werk .dienst false true, t⟩ = true ∧ art7_610_arbeidsovereenkomst ⟨.werk .dienst false true, t⟩ = false ∧
    art7_610_arbeidsovereenkomst ⟨.werk .dienst true true, .geld⟩ = true ∧ art7_610_arbeidsovereenkomst ⟨.werk .dienst true true, .geen⟩ = false := by
  cases t <;> decide

/-- **Een verbouwing, een verhuizing en ruil** vallen buiten opdracht en koop. -/
theorem art7_400_uitzonderingen (d z : Bool) (t : Tegenprestatie) : art7_400_opdracht ⟨.werk .stoffelijkWerk d z, t⟩ = false ∧ art7_400_opdracht ⟨.werk .vervoer d z, t⟩ = false ∧
    art7_400_opdracht ⟨.werk .bewaren d z, t⟩ = false ∧ art7_400_opdracht ⟨.werk .uitgeven d z, t⟩ = false ∧ art7_1_koop ⟨.zaakGeven, .anders⟩ = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Rood staan is nog geen lening zolang je niets opneemt.** -/
theorem art7_129_roodstaan (t : Tegenprestatie) : art7_129_lid2_totStand ⟨.geldVerstrekken true, t⟩ true false = false ∧
    art7_129_lid2_totStand ⟨.geldVerstrekken true, t⟩ true true = true ∧ art7_129_lid2_totStand ⟨.geldVerstrekken false, t⟩ false false = false := by cases t <;> decide

/-! ## Uitzendovereenkomst (art. 7:690) -/

/-- Hoe een werkgever zijn werknemer bij een derde laat werken. -/
@[artikel "7:690"]
structure Terbeschikkingstelling where
  /-- Dat doet hij "in het kader van de uitoefening van het beroep of bedrijf" van hemzelf. -/
  inKaderBedrijf : Bool
  /-- De derde gaf de werkgever een opdracht. -/
  opdrachtVanDerde : Bool
  /-- Het werk gebeurt "onder toezicht en leiding van de derde". -/
  leidingDerde : Bool
  deriving DecidableEq, Repr

/-- Art. 7:690: de uitzendovereenkomst is een arbeidsovereenkomst met ter beschikking stellen aan een derde. -/
@[artikel "7:690"]
def art7_690_uitzendovereenkomst (c : Contract) (t : Terbeschikkingstelling) : Bool :=
  art7_610_arbeidsovereenkomst c && t.inKaderBedrijf && t.opdrachtVanDerde && t.leidingDerde

/-- **Een uitzendkracht is gewoon werknemer, van het uitzendbureau.** Wie bij een klant werkt maar zijn eigen baas als leidinggevende houdt, is geen uitzendkracht. -/
theorem art7_690_werknemer (c : Contract) (t : Terbeschikkingstelling) (h : art7_690_uitzendovereenkomst c t = true) : art7_610_arbeidsovereenkomst c = true ∧
    t.leidingDerde = true := by simp_all [art7_690_uitzendovereenkomst]

/-! ## Consumentenkoop (art. 7:5) -/

/-- De feiten over een koop, voor zover art. 7:5 lid 1–3 ernaar vraagt. -/
@[artikel "7:5" 1, artikel "7:5" 2, artikel "7:5" 3]
structure Koopfeiten where
  contract : Contract
  zaak : Object
  verkoper : Partij
  koper : Partij
  /-- Lid 2: een gevolmachtigde die in beroep of bedrijf handelt, verkoopt namens de verkoper. -/
  viaBedrijf : Bool := false
  /-- Lid 2: de koper weet dat de verkoper zelf particulier is. -/
  koperWeetParticulier : Bool := false
  /-- Lid 3: water uit de leiding. -/
  leidingwater : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:5 lid 1 onder a, lid 2 en lid 3: een consumentenkoop. -/
@[artikel "7:5" 1, artikel "7:5" 2, artikel "7:5" 3]
def Koopfeiten.consumentenkoop (k : Koopfeiten) : Bool :=
  art7_1_koop k.contract && art3_3_lid2_roerend k.zaak && k.koper.consument && !k.leidingwater &&
    (k.verkoper.inBeroepOfBedrijf || (k.viaBedrijf && !k.koperWeetParticulier))

/-- **Een tweedehands fiets van de buurman is geen consumentenkoop, dezelfde fiets via een winkel wel**, tenzij de winkel zei dat zij hem voor de buurman verkocht. -/
theorem art7_5_fiets : let k : Koopfeiten := { contract := ⟨.zaakGeven, .geld⟩, zaak := {}, verkoper := ⟨true, false⟩, koper := ⟨true, false⟩ }
    k.consumentenkoop = false ∧ { k with viaBedrijf := true }.consumentenkoop = true ∧
    { k with viaBedrijf := true, koperWeetParticulier := true }.consumentenkoop = false := by decide

/-- **Een huis kopen is nooit consumentenkoop**, ook niet van een projectontwikkelaar. -/
theorem art7_5_huis (k : Koopfeiten) (h : k.zaak = voorbeeldWoning) : k.consumentenkoop = false := by
  have : art3_3_lid2_roerend voorbeeldWoning = false := by decide
  simp [Koopfeiten.consumentenkoop, h, this]

/-- Leidingwater kopen is nooit een consumentenkoop, water in flessen wel. -/
theorem art7_5_leidingwater (k : Koopfeiten) (h : k.leidingwater = true) : k.consumentenkoop = false := by simp [Koopfeiten.consumentenkoop, h]

/-! ## Schenking en gift (art. 7:175 en 7:186) -/

/-- Een handeling waardoor een ander er beter van wordt. -/
@[artikel "7:175" 1, artikel "7:186" 2]
structure Bevoordeling where
  /-- Zij is een overeenkomst (en niet bijvoorbeeld een kwijtschelding in een testament of een begunstiging). -/
  overeenkomst : Bool
  tegenprestatie : Tegenprestatie
  /-- Zij strekt ertoe de ander te verrijken ten koste van het eigen vermogen. -/
  verrijktUitEigenVermogen : Bool
  /-- De ander heeft de prestatie ontvangen of kan er aanspraak op maken. -/
  ontvangenOfOpeisbaar : Bool
  deriving DecidableEq, Repr

/-- Art. 7:175 lid 1: schenking is "de overeenkomst om niet, die ertoe strekt dat de ene partij … ten koste van eigen vermogen de andere partij … verrijkt". -/
@[artikel "7:175" 1]
def art7_175_schenking (b : Bevoordeling) : Bool := b.overeenkomst && b.tegenprestatie == .geen && b.verrijktUitEigenVermogen

/-- Art. 7:175 lid 2: een aanbod aan een bepaalde persoon "geldt als aangenomen" als hij het kent en niet onverwijld afwijst. -/
@[artikel "7:175" 2]
def art7_175_lid2_aangenomen (aanBepaaldePersoon kennisgenomen onverwijldAfgewezen uitdrukkelijkAangenomen : Bool) : Bool :=
  uitdrukkelijkAangenomen || (aanBepaaldePersoon && kennisgenomen && !onverwijldAfgewezen)

/-- Art. 7:186 lid 2: een gift is elke handeling die een ander ten koste van eigen vermogen verrijkt, zodra die de prestatie heeft of kan opeisen. -/
@[artikel "7:186" 2]
def art7_186_gift (b : Bevoordeling) : Bool := b.verrijktUitEigenVermogen && b.ontvangenOfOpeisbaar

/-- **Elke uitgevoerde schenking is een gift, maar niet elke gift een schenking.** Je huis voor een vriendenprijs verkopen, is een gift zonder schenking. -/
theorem schenking_isGift (b : Bevoordeling) (h : art7_175_schenking b = true) (ho : b.ontvangenOfOpeisbaar = true) : art7_186_gift b = true ∧
    art7_186_gift ⟨true, .geld, true, true⟩ = true ∧ art7_175_schenking ⟨true, .geld, true, true⟩ = false := by
  simp only [art7_175_schenking, Bool.and_eq_true] at h
  exact ⟨by simp [art7_186_gift, h.2, ho], by decide, by decide⟩

/-- **Wie zwijgt, neemt een cadeau aan.** Wie het meteen afwijst, niet. -/
theorem art7_175_zwijgen : art7_175_lid2_aangenomen true true false false = true ∧ art7_175_lid2_aangenomen true true true false = false ∧
    art7_175_lid2_aangenomen true false false false = false := by decide

end Wetgeving.BurgerlijkWetboek
