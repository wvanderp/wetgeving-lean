import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Minderjarigheid
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Verwantschap

/-!
# Burgerlijk Wetboek Boek 1, titel 13: minderjarigen en de raad voor de kinderbescherming (art. 1:234–1:244)

Bron: BWBR0002656, toestand 1 januari 2024 (`BWBR0002656_2024-01-01_0.xml`), geldend op
9 februari 2024. <https://wetten.overheid.nl/BWBR0002656/2024-02-09>

Art. 1:233 staat in `Minderjarigheid.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Handelingsbekwaamheid en handlichting (art. 1:234–1:237) -/

/-- Een handeling waarvan de bekwaamheid ter discussie staat. -/
@[artikel "1:234" 1, artikel "1:235" 3]
inductive Handelingssoort where
  /-- Inkomsten ontvangen en erover beschikken. -/
  | inkomsten
  | verhuurOfVerpachting
  | deelnameVennootschap
  | beroepOfBedrijf
  | registergoedEffectOfHypothecaireVordering
  | overig
  deriving DecidableEq, Repr

/-- Art. 1:235 lid 3: waarvoor handlichting kan worden gegeven. -/
@[artikel "1:235" 3]
def Handelingssoort.handlichtingMogelijk : Handelingssoort → Bool
  | .inkomsten | .verhuurOfVerpachting | .deelnameVennootschap | .beroepOfBedrijf => true
  | .registergoedEffectOfHypothecaireVordering | .overig => false

/-- De toestemming van de wettelijke vertegenwoordiger. -/
@[artikel "1:234" 1, artikel "1:234" 2, artikel "1:234" 3]
inductive Vertegenwoordigerstoestemming where
  | geen
  /-- Voor deze handeling of voor een bepaald doel waar zij onder valt. -/
  | bepaald
  /-- "Doe maar wat je wilt": lid 2 staat dat niet toe. -/
  | algemeen
  deriving DecidableEq, Repr

/-- Art. 1:234 en 1:235: is een minderjarige bekwaam voor deze handeling? `gebruikelijk` is lid 3: in het verkeer doen minderjarigen van zijn leeftijd dit zelf. `wetAnders` is een afwijkende regel elders. -/
@[artikel "1:234" 1, artikel "1:234" 2, artikel "1:234" 3, artikel "1:235" 3, artikel "1:235" 4]
def art1_234_bekwaam (soort : Handelingssoort) (toestemming : Vertegenwoordigerstoestemming) (gebruikelijk : Bool) (handlichting : List Handelingssoort := []) (wetAnders : Bool := false) : Bool :=
  !wetAnders && (toestemming == .bepaald || gebruikelijk || (soort.handlichtingMogelijk && handlichting.contains soort))

/-- **Een algemene toestemming is hetzelfde als geen toestemming.** -/
theorem art1_234_algemeen (s : Handelingssoort) (g : Bool) (h : List Handelingssoort) (w : Bool) : art1_234_bekwaam s .algemeen g h w = art1_234_bekwaam s .geen g h w := rfl

/-- **Handlichting maakt nooit bekwaam om een huis te kopen of effecten te verkopen**, ook als de rechter dat in zijn beschikking zou zetten. Met toestemming van de ouders kan het wel. -/
theorem art1_235_registergoed (h : List Handelingssoort) :
    art1_234_bekwaam .registergoedEffectOfHypothecaireVordering .geen false h = false ∧
      art1_234_bekwaam .registergoedEffectOfHypothecaireVordering .bepaald false h = true := by simp [art1_234_bekwaam, Handelingssoort.handlichtingMogelijk]

/-- Een verzoek om handlichting. -/
@[artikel "1:235" 1, artikel "1:235" 2]
structure Handlichtingsverzoek where
  geboren : Datum
  verzoek : Datum
  /-- Art. 1:235 lid 2: ouders met gezag verzetten zich. -/
  oudersMetGezagTegen : Bool := false
  /-- Bij onenigheid tussen de ouders beslist de rechter naar art. 1:253a lid 1; hij heeft het verzet opzijgezet. -/
  geschilBeslistVoorKind : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:235 lid 1 en 2: vanaf zestien jaar, op verzoek van de minderjarige zelf, niet tegen de wil van de ouders met gezag. Een voogd heeft geen veto: lid 2 noemt alleen ouders. -/
@[artikel "1:235" 1, artikel "1:235" 2]
def Handlichtingsverzoek.magVerlenen (h : Handlichtingsverzoek) : Bool :=
  h.geboren.leeftijdBereikt h.verzoek 16 && art1_233_minderjarig h.geboren h.verzoek && (!h.oudersMetGezagTegen || h.geschilBeslistVoorKind)

/-- **Handlichting kan van de zestiende tot de achttiende verjaardag.** Een dag te vroeg kan niet, op de achttiende verjaardag is zij niet meer
nodig, en het verzet van ouders met gezag houdt haar tegen. -/
theorem art1_235_leeftijd :
    let verzoek (d : Datum) : Handlichtingsverzoek := { geboren := ⟨2010, 12, 25⟩, verzoek := d }
    (verzoek ⟨2026, 12, 24⟩).magVerlenen = false ∧ (verzoek ⟨2026, 12, 25⟩).magVerlenen = true ∧
    (verzoek ⟨2028, 12, 24⟩).magVerlenen = true ∧ (verzoek ⟨2028, 12, 25⟩).magVerlenen = false ∧
    { verzoek ⟨2026, 12, 25⟩ with oudersMetGezagTegen := true }.magVerlenen = false := by decide

/-- Art. 1:235 lid 4: over de handlichting zelf en over handelingen die eronder vallen kan hij zelf procederen; art. 1:12 lid 1 geldt daarvoor niet, dus telt zijn eigen woonplaats. -/
@[artikel "1:235" 4]
def art1_235_lid4_zelfProcederen (overHandlichtingZelf : Bool) (soort : Handelingssoort) (handlichting : List Handelingssoort) : Bool :=
  overHandlichtingZelf || (soort.handlichtingMogelijk && handlichting.contains soort)

/-- Art. 1:236: intrekking bij misbruik of gegronde vrees daarvoor, op verzoek van een ouder met gezag of van de voogd. -/
@[artikel "1:236" 1, artikel "1:236" 2]
def art1_236_magIntrekken (misbruik gegrondeVrees verzoekOuderMetGezagOfVoogd : Bool) : Bool := (misbruik || gegrondeVrees) && verzoekOuderMetGezagOfVoogd

/-- Art. 1:237: verlening en intrekking komen in de Staatscourant. Voor die tijd werken zij niet tegen een derde die er niet van wist. -/
@[artikel "1:237" 1, artikel "1:237" 2]
def art1_237_werktTegenDerde (bekendgemaakt derdeWist : Bool) : Bool := bekendgemaakt || derdeWist

/-! ## De raad voor de kinderbescherming (art. 1:238–1:243) -/

/-- Art. 1:238: één raad, die zijn taken namens de minister uitvoert. De taken staan elders in de wet; lid 3 geeft er drie van zichzelf en lid 5 laat zetel, werkwijze en organisatie aan een AMvB. -/
@[artikel "1:238" 1, artikel "1:238" 2, artikel "1:238" 3, artikel "1:238" 4, artikel "1:238" 5]
inductive Raadstaak where
  | ontwikkelingVolgen
  | samenwerkingBevorderen
  | adviseren
  /-- Lid 2: opgedragen door een andere bepaling. -/
  | wettelijkOpgedragen
  deriving DecidableEq, Repr

/-- Waar een minderjarige is of hoort. -/
@[artikel "1:239" 1, artikel "1:239" 2, artikel "1:239" 3, artikel "1:239" 4]
structure Kindverblijf where
  /-- Arrondissementen van zijn (laatste) woonplaats en werkelijk verblijf in Nederland. -/
  arrondissementen : List String
  nederlander : Bool
  deriving DecidableEq, Repr

/-- Art. 1:239 lid 1 en 5: de raad kan optreden voor ieder kind met woonplaats of verblijf hier, en voor een Nederlands kind waar ook ter wereld. Klachten regelt een AMvB. -/
@[artikel "1:239" 1, artikel "1:239" 5]
def Kindverblijf.raadBevoegd (k : Kindverblijf) : Bool := !k.arrondissementen.isEmpty || k.nederlander

/-- Art. 1:239 lid 2–4: de werkeenheid die optreedt. Zijn er meer bevoegd, dan sluit de eerste die optreedt de andere uit. Voor Nederlandse kinderen in het buitenland: Amsterdam. -/
@[artikel "1:239" 2, artikel "1:239" 3, artikel "1:239" 4]
def Kindverblijf.werkeenheden (k : Kindverblijf) (treedtAlOp : Option String := none) : List String :=
  match treedtAlOp with
  | some a => if k.arrondissementen.contains a then [a] else k.arrondissementen
  | none => if k.arrondissementen.isEmpty && k.nederlander then ["Amsterdam"] else k.arrondissementen

/-- **De raad is bevoegd precies als er een werkeenheid voor is.** -/
theorem art1_239_sluit (k : Kindverblijf) : k.raadBevoegd = !k.werkeenheden.isEmpty := by
  obtain ⟨a, n⟩ := k
  cases a <;> cases n <;> rfl

/-- Art. 1:240: wie een geheimhoudingsplicht heeft, mag de raad zonder toestemming inlichten als dat noodzakelijk is. Het is een bevoegdheid, geen plicht. -/
@[artikel "1:240"]
def art1_240_magInlichten (noodzakelijkVoorRaad : Bool) : Bool := noodzakelijkVoorRaad

/-- Een kind dat bij anderen woont. -/
@[artikel "1:241" 3]
structure Pleegsituatie where
  geboren : Datum
  opgenomen : Datum
  /-- De verwantschap of aanverwantschap met de verzorger; `none`: geen. -/
  verwantschap : Option Verwantschap := none
  verzorgerIsOuderOfVoogd : Bool := false
  /-- Onder a: krachtens een andere wet houden anderen toezicht op de verzorging. -/
  anderToezicht : Bool := false
  /-- Onder b: een inrichting die krachtens een andere wet onder toezicht staat. -/
  inrichtingOnderToezicht : Bool := false
  voogdijRechtspersoon : Bool := false
  toestemmingRaad : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:241 lid 3: het begrip pleegkind. Familie tot en met de derde graad valt erbuiten. -/
@[artikel "1:241" 3]
def Pleegsituatie.pleegkind (p : Pleegsituatie) : Bool :=
  !p.verzorgerIsOuderOfVoogd && !p.verwantschap.any (·.totEnMet 3) && !p.anderToezicht && !p.inrichtingOnderToezicht

/-- Art. 1:241 lid 3: de kinderrechter kan ingrijpen als een kind onder de zes maanden zonder schriftelijke toestemming vooraf van de raad als pleegkind is opgenomen. -/
@[artikel "1:241" 3]
def Pleegsituatie.voorlopigeVoogdijMogelijk (p : Pleegsituatie) (op : Datum) : Bool :=
  p.pleegkind && decide (op.nr < (p.geboren.plusMaanden 6).nr) && !p.voogdijRechtspersoon && !p.toestemmingRaad

/-- **Een oudtante mag een baby zonder toestemming niet opnemen, een tante wel.** Een oudtante is verwant in de vierde graad, een tante in de derde. -/
theorem art1_241_familie :
    let p (v : Verwantschap) : Pleegsituatie := { geboren := ⟨2024, 1, 1⟩, opgenomen := ⟨2024, 1, 5⟩, verwantschap := some v }
    (p ⟨2, 1⟩).voorlopigeVoogdijMogelijk ⟨2024, 2, 9⟩ = false ∧ (p ⟨3, 1⟩).voorlopigeVoogdijMogelijk ⟨2024, 2, 9⟩ = true := by decide +kernel

/-- **Vanaf zes maanden is er voor opname geen toestemming meer nodig**: de maatregel kijkt naar de leeftijd nu, dus wie het lang genoeg stilhoudt, ontloopt haar. De raad kan dan nog onderzoeken (lid 7). -/
theorem art1_241_uitgezeten :
    ({ geboren := ⟨2023, 8, 9⟩, opgenomen := ⟨2023, 8, 10⟩ } : Pleegsituatie).voorlopigeVoogdijMogelijk ⟨2024, 2, 8⟩ = true ∧
      ({ geboren := ⟨2023, 8, 9⟩, opgenomen := ⟨2023, 8, 10⟩ } : Pleegsituatie).voorlopigeVoogdijMogelijk ⟨2024, 2, 9⟩ = false := by decide +kernel

/-- Art. 1:241 lid 1: ontbreekt het gezag of wordt het niet uitgeoefend, dan verzoekt de raad de rechter erin te voorzien; dat is een plicht. -/
@[artikel "1:241" 1]
def art1_241_raadMoetVerzoeken (ondergezag gezagUitgeoefend : Bool) : Bool := !(ondergezag && gezagUitgeoefend)

/-- Lid 2 en 6: wie de voorlopige voogdij krijgt als dat dringend en onverwijld nodig is: een gecertificeerde instelling, of voor een asielzoekend kind (of een aangewezen groep) een aanvaarde
rechtspersoon (art. 1:302 lid 2). -/
@[artikel "1:241" 2, artikel "1:241" 6]
inductive VoorlopigeVoogd where
  | gecertificeerdeInstelling
  | aanvaardeRechtspersoon
  deriving DecidableEq, Repr

@[artikel "1:241" 2, artikel "1:241" 6]
def art1_241_voorlopigeVoogd (dringend asielaanvraagOfAangewezen : Bool) : Option VoorlopigeVoogd :=
  if !dringend then none else if asielaanvraagOfAangewezen then some .aanvaardeRechtspersoon else some .gecertificeerdeInstelling

/-- Lid 4 (en art. 1:268 lid 5): de maatregel vervalt drie maanden na de beschikking, tenzij voor die tijd om een definitieve voorziening is verzocht. -/
@[artikel "1:241" 4, artikel "1:268" 5]
def art1_241_lid4_geldt (beschikking op : Dag) (verzoekOp : Option Dag) : Bool :=
  decide (beschikking ≤ op) &&
    (decide (op ≤ Kalender.maandenLater beschikking 3) || verzoekOp.any fun v => decide (v ≤ Kalender.maandenLater beschikking 3))

/-- Lid 5: wie de maatregel intrekt of wijzigt. -/
@[artikel "1:241" 5]
inductive Intrekkingsrechter where
  | kinderrechterDieHaarGaf
  | rechterVanHetVerzoek
  deriving DecidableEq, Repr

@[artikel "1:241" 5]
def art1_241_lid5_rechter (verzoekIngediend : Bool) : Intrekkingsrechter := if verzoekIngediend then .rechterVanHetVerzoek else .kinderrechterDieHaarGaf

/-- Lid 7: onderzoek naar een kind dat duurzaam bij anderen dan ouder of voogd woont, bij een redelijk vermoeden dat het er in strijd met de wet is opgenomen. -/
@[artikel "1:241" 7]
def art1_241_lid7_onderzoek (duurzaamBijAnderen redelijkVermoedenStrijd : Bool) : Bool := duurzaamBijAnderen && redelijkVermoedenStrijd

/-- Art. 1:242 en 1:242a: de raad volgt alle gevallen waarin een maatregel denkbaar is. Wordt een ouder verdacht van of is hij veroordeeld voor het doden van de andere ouder, dan móet hij onderzoeken of contact wenselijk is en de
kinderrechter om een regeling of een ontzegging vragen. -/
@[artikel "1:242", artikel "1:242a"]
inductive Omgangsverzoek where
  | regeling
  /-- De duur van de verzochte ontzegging moet in het verzoek staan. -/
  | ontzegging (dagen : Option Nat)
  deriving DecidableEq, Repr

@[artikel "1:242a"]
def Omgangsverzoek.volledig : Omgangsverzoek → Bool
  | .regeling => true
  | .ontzegging d => d.isSome

/-- Art. 1:241a en 1:243 lid 1: wie de raad (en de voorlopige voogd) kosteloos inlichtingen moet geven. -/
@[artikel "1:241a", artikel "1:243" 1]
inductive Informatieplichtige where
  | collegeOfStandAmbtenaar
  | aangewezenBijAMvB
  | ander
  deriving DecidableEq, Repr

/-- Art. 1:243 lid 1: colleges en ambtenaren van de burgerlijke stand altijd; aangewezen instanties als de raad handelt op grond van titel 9, 10, 13, 14, 15 of 17. -/
@[artikel "1:241a", artikel "1:243" 1]
def Informatieplichtige.moet (i : Informatieplichtige) (titel : Nat) : Bool := match i with
  | .collegeOfStandAmbtenaar => true
  | .aangewezenBijAMvB => [9, 10, 13, 14, 15, 17].contains titel
  | .ander => false

/-- Art. 1:243 lid 2–4: verzoeken van de raad zijn kosteloos; hij procedeert zonder advocaat in de titels 9, 10, 12, 13, 14, 15 en 17, behalve bij een vordering. Deurwaarders en advocaten worden gewoon betaald. -/
@[artikel "1:243" 2, artikel "1:243" 3, artikel "1:243" 4]
def art1_243_zonderAdvocaat (titel : Nat) (vordering : Bool) : Bool := [9, 10, 12, 13, 14, 15, 17].contains titel && !vordering

/-- **Bij adoptie (titel 12) procedeert de raad zonder advocaat, maar hoeven aangewezen instanties hem niets te vertellen**: de rij van lid 4 noemt die titel, die van lid 1 niet. Bij afstamming (titel 11) geldt geen van beide. -/
theorem art1_243_adoptie : art1_243_zonderAdvocaat 12 false = true ∧ Informatieplichtige.aangewezenBijAMvB.moet 12 = false ∧
    art1_243_zonderAdvocaat 11 false = false := by decide

/-! ## Het gezagsregister (art. 1:244) -/

/-- Art. 1:244: openbare registers bij de rechtbanken, met de feiten die een AMvB aanwijst; hier de aantekeningen die Boek 1 zelf noemt. -/
@[artikel "1:244"]
inductive Gezagsaantekening where
  /-- Art. 1:251b lid 2. -/
  | moederAlleen
  /-- Art. 1:252 lid 1. -/
  | gezamenlijkGezag
  /-- Art. 1:292 lid 1. -/
  | aanwijzingVoogd
  deriving DecidableEq, Repr

vereist Jeugdwet art "1.1" voor art1_241_voorlopigeVoogd omdat "art. 1:241 lid 2: de gecertificeerde instelling"
vereist Vreemdelingenwet2000 art "28" voor art1_241_voorlopigeVoogd omdat "art. 1:241 lid 6: de aanvraag van een asielvergunning voor bepaalde tijd"

end Wetgeving.BurgerlijkWetboek
