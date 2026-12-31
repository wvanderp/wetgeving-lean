import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Groep
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verjaring
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Overeenkomsten

/-!
# Burgerlijk Wetboek Boek 7, titel 16: franchise (art. 7:911–7:922)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

**Geen regel.** Art. 7:918 maakt een maatregel van bestuur mogelijk over de informatie van 7:913 en 7:916. Het stelt zelf geen eis.

**Lezingen.**
1. *Vier weken (7:914 lid 1).* "ten minste vier weken voor het sluiten": er zitten 28 dagen tussen de laatste verstrekking en het sluiten. De termijn wordt teruggerekend, dus de Algemene termijnenwet
   verschuift haar niet (art. 1 lid 2 van die wet).
2. *Eenmaal per jaar (7:916 lid 3).* In elk kalenderjaar. Andere lezing: nooit meer dan twaalf maanden ertussen.
3. *Een jaar na het einde (7:920 lid 2 onder d).* De dag een jaar na het einde telt nog mee, met de schrikkeldag (`termijnEinde`).
4. *Kosten boven het niveau (7:921 lid 1).* De slotzin noemt bij het niveau de kosten van onderdeel c niet, lid 2 wel. Wij laten het niveau ook voor die kosten gelden; zie `BEVINDINGEN.md`. Andere lezing: voor
   die kosten is altijd instemming nodig.
5. *Afwijken (7:922).* Een afwijking ten nadele van een in Nederland gevestigde franchisenemer is vernietigbaar (3:40 lid 2, zoals bij de andere titels), en een beding in strijd met 7:920 nietig. Ontbreekt wat
   7:920 lid 1 eist, dan is er geen beding dat nietig kan zijn; het gevolg staat niet in de titel.
6. *Franchisenemer buiten Nederland.* 7:922 geldt dan niet. Volgens Nederlands recht blijft een beding dat niet aan 7:920 lid 2 voldoet ongeldig ("slechts geldig als"), en is de rest regelend recht.

**Invoer.** Open normen zoals "goed franchisegever", "redelijkerwijs van belang" en "onmisbaar".
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Wat franchise is (art. 7:911 en 7:912) -/

/-- Knowhow (art. 7:911 lid 2 onder a, 2°). -/
@[artikel "7:911" 2]
structure Knowhow where
  /-- Praktische informatie die niet door een intellectueel eigendomsrecht is beschermd. -/
  nietBeschermd : Bool := true
  /-- Voortvloeiend uit de ervaring van de franchisegever. -/
  uitErvaring : Bool := true
  /-- "en uit de door hem uitgevoerde onderzoeken" -/
  uitOnderzoek : Bool := true
  geheim : Bool := true
  wezenlijk : Bool := true
  geidentificeerd : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:911 lid 2 onder a, 2°: is dit knowhow? -/
@[artikel "7:911" 2]
def Knowhow.voldoet (k : Knowhow) : Bool := k.nietBeschermd && k.uitErvaring && k.uitOnderzoek && k.geheim && k.wezenlijk && k.geidentificeerd

/-- Een operationele, commerciële en organisatorische formule voor de productie of verkoop van goederen of het verrichten van diensten. -/
@[artikel "7:911" 2]
structure Formule where
  /-- Bepalend voor een uniforme identiteit en uitstraling van de ondernemingen waar zij wordt toegepast. -/
  uniform : Bool := true
  /-- a, 1°: "een handelsmerk, model of handelsnaam, huisstijl of tekening". Eén daarvan is genoeg. -/
  merkNaamOfStijl : Bool := true
  /-- a, 2°. -/
  knowhow : Option Knowhow := some {}
  deriving DecidableEq, Repr

/-- Art. 7:911 lid 2 onder a: een franchiseformule. -/
@[artikel "7:911" 2]
def Formule.isFranchiseformule (f : Formule) : Bool := f.uniform && f.merkNaamOfStijl && f.knowhow.any (·.voldoet)

/-- Art. 7:911 lid 2 onder b: een afgeleide formule bij een franchiseformule: uniform, met een of meer onderscheidende kenmerken gelijk die het publiek kan herkennen, en door een franchisegever (zelf of via derden) gebruikt voor geheel
of grotendeels dezelfde goederen of diensten. Merk en knowhow zijn niet nodig. -/
@[artikel "7:911" 2]
def art7_911_afgeleideFormule (f : Formule) (kenmerkenGelijk : Nat) (doorFranchisegever zelfdeGoederenOfDiensten : Bool) : Bool :=
  f.uniform && decide (1 ≤ kenmerkenGelijk) && doorFranchisegever && zelfdeGoederenOfDiensten

/-- De feiten over een overeenkomst om een formule te exploiteren. -/
@[artikel "7:911" 1, artikel "7:911" 2]
structure Franchisecontract where
  formule : Formule := {}
  /-- De gever is rechthebbende op of gebruiksgerechtigde van de formule. -/
  gerechtigd : Bool := true
  /-- De gever verleent het recht in de uitoefening van zijn beroep of bedrijf. -/
  geverInBedrijf : Bool := true
  /-- De nemer exploiteert in de uitoefening van zijn beroep of bedrijf. -/
  nemerInBedrijf : Bool := true
  /-- "voor eigen rekening en risico" -/
  eigenRisico : Bool := true
  vergoeding : Bool := true
  rechtVerleend : Bool := true
  /-- De nemer moet de formule ook exploiteren. -/
  verplichting : Bool := true
  /-- Op de door de franchisegever aangewezen wijze. -/
  aangewezenWijze : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:911 lid 1 met de begrippen van lid 2: een franchiseovereenkomst. -/
@[artikel "7:911" 1, artikel "7:911" 2]
def Franchisecontract.isFranchise (c : Franchisecontract) : Bool :=
  c.formule.isFranchiseformule && c.gerechtigd && c.geverInBedrijf && c.nemerInBedrijf && c.eigenRisico && c.vergoeding && c.rechtVerleend && c.verplichting && c.aangewezenWijze

/-- **Een merklicentie zonder knowhow is geen franchise, en een filiaalhouder in dienst is geen franchisenemer.** Elk onderdeel van de omschrijving is nodig. -/
theorem art7_911_lid1_onderdelen :
    ({} : Franchisecontract).isFranchise = true ∧
    (∀ c ∈ [({ formule := { knowhow := none } } : Franchisecontract), { formule := { merkNaamOfStijl := false } }, { formule := { uniform := false } }, { gerechtigd := false }, { geverInBedrijf := false }, { nemerInBedrijf := false },
      { eigenRisico := false }, { vergoeding := false }, { rechtVerleend := false }, { verplichting := false }, { aangewezenWijze := false }], c.isFranchise = false) ∧
    (∀ k ∈ [({ nietBeschermd := false } : Knowhow), { uitErvaring := false }, { uitOnderzoek := false }, { geheim := false }, { wezenlijk := false }, { geidentificeerd := false }], k.voldoet = false) := by decide

/-- **Een webwinkel met dezelfde huisstijl en dezelfde producten is een afgeleide formule, ook zonder eigen knowhow.** Verkoopt hij iets heel anders of is er niets herkenbaar gelijk, dan niet. -/
theorem art7_911_lid2_b_afgeleid :
    let web : Formule := { merkNaamOfStijl := false, knowhow := none }
    web.isFranchiseformule = false ∧ art7_911_afgeleideFormule web 1 true true = true ∧ art7_911_afgeleideFormule web 0 true true = false ∧ art7_911_afgeleideFormule web 1 false true = false ∧
    art7_911_afgeleideFormule web 1 true false = false ∧ art7_911_afgeleideFormule { web with uniform := false } 1 true true = false := by decide

/-- Art. 7:912: partijen gedragen zich jegens elkaar als een goed franchisegever en een goed franchisenemer. Wat "goed" is, is invoer. -/
@[artikel "7:912"]
def art7_912_voldoet (goedFranchisegever goedFranchisenemer : Bool) : Bool := goedFranchisegever && goedFranchisenemer

/-- **De plicht om goed met elkaar om te gaan rust op allebei.** -/
theorem art7_912_wederzijds (b : Bool) : art7_912_voldoet b false = false ∧ art7_912_voldoet false b = false ∧ art7_912_voldoet true true = true := by cases b <;> decide

/-! ## Informatie vooraf (art. 7:913) -/

/-- Art. 7:913 lid 3 en 7:914 lid 3 onder b: is maatschappij `b` een dochter van `a` (art. 2:24a), of aan hem verbonden in een groep (art. 2:24b)? `groep`: het nummer van de groep waarin een maatschappij zit. -/
@[artikel "7:913" 3, artikel "7:914" 3, artikel "2:24a" 1, artikel "2:24b"]
def verbondenMaatschappij (c : Concern) (groep : Nat → Option Nat) (a b : Nat) : Bool := (c.dochters a).contains b || art2_24b_groepsmaatschappijen (groep a) (groep b)

/-- Bij wie een gegeven beschikbaar is. -/
@[artikel "7:913" 3]
inductive Vindplaats where
  | franchisegever
  | maatschappij (nr : Nat)
  | nergens
  deriving DecidableEq, Repr

/-- Art. 7:913 lid 3: is het gegeven beschikbaar bij de franchisegever (maatschappij `gever`), een dochter of een groepsmaatschappij? -/
@[artikel "7:913" 3]
def Vindplaats.beschikbaar (c : Concern) (groep : Nat → Option Nat) (gever : Nat) : Vindplaats → Bool
  | .franchisegever => true
  | .maatschappij nr => verbondenMaatschappij c groep gever nr
  | .nergens => false

/-- Wat de franchisegever vooraf moet verstrekken (art. 7:913 lid 2, 3 en 4). -/
@[artikel "7:913" 2, artikel "7:913" 3, artikel "7:913" 4]
inductive Franchisestuk where
  /-- Lid 2 onder a: het ontwerp. -/
  | ontwerp
  /-- Lid 2 onder a: "inclusief bijlagen". -/
  | bijlagen
  /-- Lid 2 onder b: de voorschriften over vergoedingen, opslagen en andere bijdragen. -/
  | bijdragen
  /-- Lid 2 onder b: de voorschriften over verlangde investeringen. -/
  | investeringen
  /-- Lid 2 onder c, 1°: hoe en hoe vaak overleg plaatsvindt. -/
  | overleg
  /-- Lid 2 onder c, 1°: de contactgegevens van het vertegenwoordigende orgaan van de franchisenemers. -/
  | contactgegevensOrgaan
  /-- Lid 2 onder c, 2°: hoe en hoeveel de franchisegever kan concurreren, al dan niet via een afgeleide formule. -/
  | concurrentie
  /-- Lid 2 onder c, 3°: welke omzetgerelateerde gegevens de franchisenemer kan inzien, hoe vaak en hoe. -/
  | omzetgegevens
  /-- Lid 3 onder a: de financiële positie van de franchisegever. -/
  | financielePositie
  /-- Lid 3 onder b: financiële gegevens van de beoogde locatie. -/
  | locatie
  /-- Lid 3 onder b: bij gebreke daarvan gegevens van een of meer vergelijkbaar geachte ondernemingen. -/
  | vergelijkbareOnderneming
  /-- Lid 3 onder b: de gronden waarop hij die vergelijkbaar acht. -/
  | grondenVergelijkbaar
  /-- Lid 4. -/
  | overig
  deriving DecidableEq, Repr

/-- De omstandigheden die bepalen welke stukken nodig zijn. -/
@[artikel "7:913" 2, artikel "7:913" 3, artikel "7:913" 4]
structure Franchisevoorbereiding where
  /-- Bij het ontwerp horen bijlagen. -/
  heeftBijlagen : Bool := true
  /-- Er is een vertegenwoordigend orgaan. -/
  heeftOrgaan : Bool := true
  concern : Concern := ⟨[], []⟩
  groep : Nat → Option Nat := fun _ => none
  /-- Het nummer van de franchisegever in het concern. -/
  gever : Nat := 1
  positie : Vindplaats := .franchisegever
  locatie : Vindplaats := .franchisegever
  vergelijkbaar : Vindplaats := .franchisegever
  /-- Lid 3: het gegeven is "redelijkerwijs van belang … voor het sluiten". -/
  positieVanBelang : Bool := true
  locatieVanBelang : Bool := true
  /-- Lid 4: er is overige informatie waarvan de franchisegever weet of redelijkerwijs kan vermoeden dat zij van belang is. -/
  overigVanBelang : Bool := false

/-- Art. 7:913 lid 2 tot en met 4: moet de franchisegever dit stuk verstrekken? -/
@[artikel "7:913" 2, artikel "7:913" 3, artikel "7:913" 4]
def Franchisevoorbereiding.nodig (v : Franchisevoorbereiding) : Franchisestuk → Bool
  | .ontwerp | .bijdragen | .investeringen | .overleg | .concurrentie | .omzetgegevens => true
  | .bijlagen => v.heeftBijlagen
  | .contactgegevensOrgaan => v.heeftOrgaan
  | .financielePositie => v.positieVanBelang && v.positie.beschikbaar v.concern v.groep v.gever
  | .locatie => v.locatieVanBelang && v.locatie.beschikbaar v.concern v.groep v.gever
  | .vergelijkbareOnderneming | .grondenVergelijkbaar =>
    v.locatieVanBelang && !v.locatie.beschikbaar v.concern v.groep v.gever && v.vergelijkbaar.beschikbaar v.concern v.groep v.gever
  | .overig => v.overigVanBelang

/-- Alle stukken. -/
def Franchisestuk.alle : List Franchisestuk :=
  [.ontwerp, .bijlagen, .bijdragen, .investeringen, .overleg, .contactgegevensOrgaan, .concurrentie, .omzetgegevens, .financielePositie, .locatie, .vergelijkbareOnderneming, .grondenVergelijkbaar, .overig]

/-- Art. 7:913 lid 1: moet de beoogd franchisenemer deze informatie over zijn financiële positie tijdig geven? Voor zover zij redelijkerwijs van belang is voor het sluiten. -/
@[artikel "7:913" 1]
def art7_913_lid1_nemer (overFinancielePositie redelijkerwijsVanBelang : Bool) : Bool := overFinancielePositie && redelijkerwijsVanBelang

/-- **Cijfers over de locatie gaan voor cijfers van een vergelijkbare winkel, en alleen bij die laatste moet de gever uitleggen waarom zij vergelijkbaar is.** Ook cijfers die bij een kleindochter of in de groep liggen, moet hij geven. Wat
nergens in het concern is, hoeft niet. -/
theorem art7_913_lid3_cijfers :
    let v : Franchisevoorbereiding := { concern := voorbeeldConcern }
    v.nodig .locatie = true ∧ v.nodig .vergelijkbareOnderneming = false ∧ v.nodig .grondenVergelijkbaar = false ∧
    ({ v with locatie := .nergens } : Franchisevoorbereiding).nodig .locatie = false ∧ ({ v with locatie := .nergens } : Franchisevoorbereiding).nodig .vergelijkbareOnderneming = true ∧
    ({ v with locatie := .nergens } : Franchisevoorbereiding).nodig .grondenVergelijkbaar = true ∧
    ({ v with locatie := .nergens, vergelijkbaar := .nergens } : Franchisevoorbereiding).nodig .vergelijkbareOnderneming = false ∧
    ({ v with positie := .maatschappij 3 } : Franchisevoorbereiding).nodig .financielePositie = true ∧ ({ v with positie := .maatschappij 7 } : Franchisevoorbereiding).nodig .financielePositie = false ∧
    ({ v with positie := .maatschappij 7, groep := fun n => if n = 1 ∨ n = 7 then some 0 else none } : Franchisevoorbereiding).nodig .financielePositie = true ∧
    ({ v with positieVanBelang := false } : Franchisevoorbereiding).nodig .financielePositie = false ∧ ({ v with locatieVanBelang := false } : Franchisevoorbereiding).nodig .locatie = false ∧
    ({ v with locatie := .nergens, locatieVanBelang := false } : Franchisevoorbereiding).nodig .vergelijkbareOnderneming = false ∧
    art7_913_lid1_nemer true true = true ∧ art7_913_lid1_nemer true false = false ∧ art7_913_lid1_nemer false true = false := by decide

/-- **Zes stukken zijn altijd nodig**: het ontwerp, de bijdragen, de investeringen, het overleg, de concurrentie en de omzetgegevens. Bijlagen en de gegevens van een orgaan alleen als die er zijn, en overige informatie alleen als zij van belang is. -/
theorem art7_913_lid2_altijd :
    let kaal : Franchisevoorbereiding := { heeftBijlagen := false, heeftOrgaan := false, positie := .nergens, locatie := .nergens, vergelijkbaar := .nergens }
    Franchisestuk.alle.filter kaal.nodig = [.ontwerp, .bijdragen, .investeringen, .overleg, .concurrentie, .omzetgegevens] ∧
    Franchisestuk.alle.filter ({ overigVanBelang := true } : Franchisevoorbereiding).nodig =
      [.ontwerp, .bijlagen, .bijdragen, .investeringen, .overleg, .contactgegevensOrgaan, .concurrentie, .omzetgegevens, .financielePositie, .locatie, .overig] := by decide

/-! ## De vier weken (art. 7:914 en 7:915) -/

/-- Een nieuwe franchiseovereenkomst, vergeleken met een eerdere (art. 7:914 lid 3). -/
@[artikel "7:914" 3]
structure Vervolgfranchise where
  /-- Er was al een franchiseovereenkomst met dezelfde franchisegever over dezelfde franchiseformule. -/
  zelfdeGeverEnFormule : Bool := true
  /-- De nummers van de eerdere en de nieuwe franchisenemer in het concern. -/
  eerdereNemer : Nat
  nieuweNemer : Nat
  concern : Concern := ⟨[], []⟩
  groep : Nat → Option Nat := fun _ => none

/-- Art. 7:914 lid 3: vervallen de vier weken? Bij een volgende overeenkomst met dezelfde franchisenemer (a), of met zijn dochter- of groepsmaatschappij (b). -/
@[artikel "7:914" 3]
def Vervolgfranchise.uitgezonderd (v : Vervolgfranchise) : Bool :=
  v.zelfdeGeverEnFormule && (v.eerdereNemer == v.nieuweNemer || verbondenMaatschappij v.concern v.groep v.eerdereNemer v.nieuweNemer)

/-- Art. 7:914 lid 1: zijn alle nodige stukken ten minste vier weken voor het sluiten verstrekt (lezing 1)? `verstrekt`: de dag waarop elk stuk is gegeven. -/
@[artikel "7:914" 1, artikel "7:914" 3]
def art7_914_lid1_opTijd (v : Franchisevoorbereiding) (verstrekt : Franchisestuk → Option Dag) (gesloten : Dag) (eerder : Option Vervolgfranchise := none) : Bool :=
  eerder.any (·.uitgezonderd) || Franchisestuk.alle.all fun s => !v.nodig s || (verstrekt s).any fun d => decide (d + 7 * 4 ≤ gesloten)

/-- Wat de franchisegever in de vier weken kan doen (art. 7:914 lid 2). -/
@[artikel "7:914" 2]
inductive Wachttijdhandeling where
  | ontwerpWijzigen (tenVoordeelVanNemer : Bool)
  | franchiseSluiten
  /-- Een overeenkomst die onlosmakelijk met de franchise is verbonden, zoals de huur van de winkel. -/
  | verbondenOvereenkomst
  /-- Een overeenkomst tot geheimhouding door de beoogd franchisenemer. `overVerstrekteInformatie`: van de vertrouwelijke informatie die met het oog op het sluiten is verstrekt. -/
  | geheimhouding (overVerstrekteInformatie : Bool)
  /-- Aanzetten tot betalingen of investeringen. `samenhang`: zij hangen samen met de nog te sluiten franchiseovereenkomst. -/
  | aanzettenTotBetalen (samenhang : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:914 lid 2: mag de franchisegever dit in de vier weken doen? -/
@[artikel "7:914" 2]
def Wachttijdhandeling.magInWachttijd : Wachttijdhandeling → Bool
  | .ontwerpWijzigen v => v
  | .franchiseSluiten | .verbondenOvereenkomst => false
  | .geheimhouding o => o
  | .aanzettenTotBetalen s => !s

/-- Art. 7:914 lid 2 en 3: mag dit op dag `op`, als de informatie op dag `verstrekt` compleet was? -/
@[artikel "7:914" 2, artikel "7:914" 3]
def Wachttijdhandeling.mag (h : Wachttijdhandeling) (verstrekt op : Dag) (eerder : Option Vervolgfranchise := none) : Bool :=
  eerder.any (·.uitgezonderd) || !(decide (verstrekt ≤ op) && decide (op < verstrekt + 7 * 4)) || h.magInWachttijd

/-- **Wie op 1 juni alle stukken krijgt, kan vanaf 29 juni tekenen.** Komt één nodig stuk later, dan schuift het op. Bij een verlenging met dezelfde franchisenemer, of met zijn dochter, geldt de termijn niet; bij een andere formule wel. -/
theorem art7_914_vierWeken :
    let d := Datum.nr ⟨2026, 6, 1⟩
    let v : Franchisevoorbereiding := {}
    let alles : Franchisestuk → Option Dag := fun _ => some d
    art7_914_lid1_opTijd v alles (Datum.nr ⟨2026, 6, 29⟩) = true ∧ art7_914_lid1_opTijd v alles (Datum.nr ⟨2026, 6, 28⟩) = false ∧
    art7_914_lid1_opTijd v (fun s => if s = .concurrentie then some (d + 1) else some d) (Datum.nr ⟨2026, 6, 29⟩) = false ∧
    art7_914_lid1_opTijd v (fun s => if s = .bijlagen then none else some d) (Datum.nr ⟨2027, 6, 29⟩) = false ∧
    art7_914_lid1_opTijd v (fun _ => none) d (some { eerdereNemer := 1, nieuweNemer := 1 }) = true ∧
    art7_914_lid1_opTijd v (fun _ => none) d (some { eerdereNemer := 1, nieuweNemer := 1, zelfdeGeverEnFormule := false }) = false ∧
    art7_914_lid1_opTijd v (fun _ => none) d (some { eerdereNemer := 1, nieuweNemer := 3, concern := voorbeeldConcern }) = true ∧
    art7_914_lid1_opTijd v (fun _ => none) d (some { eerdereNemer := 1, nieuweNemer := 4, concern := voorbeeldConcern }) = false ∧
    art7_914_lid1_opTijd v (fun _ => none) d (some { eerdereNemer := 1, nieuweNemer := 4, groep := fun _ => some 0 }) = true := by decide +kernel

/-- **In de vier weken mag de franchisegever alleen verbeteren en om geheimhouding vragen.** Ook de huur van de winkel tekenen of om een aanbetaling vragen mag dan niet. Na de termijn en bij een vervolgovereenkomst wel. -/
theorem art7_914_lid2_wachttijd :
    [Wachttijdhandeling.ontwerpWijzigen true, .ontwerpWijzigen false, .franchiseSluiten, .verbondenOvereenkomst, .geheimhouding true, .geheimhouding false, .aanzettenTotBetalen true, .aanzettenTotBetalen false].map
      (·.mag 100 127) = [true, false, false, false, true, false, false, true] ∧
    Wachttijdhandeling.franchiseSluiten.mag 100 128 = true ∧ Wachttijdhandeling.franchiseSluiten.mag 100 100 = false ∧
    Wachttijdhandeling.franchiseSluiten.mag 100 110 (some { eerdereNemer := 1, nieuweNemer := 1 }) = true := by decide

/-- Art. 7:915: neemt de beoogd franchisenemer de nodige maatregelen tegen onjuiste veronderstellingen? Alleen wat binnen de grenzen van redelijkheid en billijkheid ligt, wordt van hem verwacht. -/
@[artikel "7:915"]
def art7_915_voldoet (maatregelNodig binnenRedelijkheid getroffen : Bool) : Bool := !(maatregelNodig && binnenRedelijkheid) || getroffen

/-- **Een franchisenemer moet zelf ook onderzoek doen, maar niet meer dan redelijk is.** -/
theorem art7_915_eigenOnderzoek : art7_915_voldoet true true false = false ∧ art7_915_voldoet true true true = true ∧ art7_915_voldoet true false false = true ∧ art7_915_voldoet false true false = true := by decide

/-! ## Tijdens de overeenkomst (art. 7:916, 7:917 en 7:919) -/

/-- Wat de franchisegever tijdens de overeenkomst moet melden (art. 7:916 lid 1). -/
@[artikel "7:916" 1]
inductive Franchisemelding where
  /-- a: een voorgenomen wijziging van de overeenkomst. -/
  | wijzigingOvereenkomst
  /-- b: investeringen die hij van de franchisenemer verlangt. -/
  | verlangdeInvestering
  /-- c: een besluit om zelf of via derden een afgeleide formule te gebruiken. `duiding`: met de inhoud en strekking van die formule. -/
  | afgeleideFormule (duiding : Bool)
  /-- d: overige informatie. `vanBelang`: hij weet of kan redelijkerwijs vermoeden dat zij voor de uitvoering door de franchisenemer van belang is. -/
  | overig (vanBelang : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:916 lid 1: heeft de franchisegever aan zijn plicht voldaan? De melding moet tijdig zijn, en bij een afgeleide formule met een duiding. -/
@[artikel "7:916" 1]
def Franchisemelding.voldaan (tijdigGemeld : Bool) : Franchisemelding → Bool
  | .wijzigingOvereenkomst | .verlangdeInvestering => tijdigGemeld
  | .afgeleideFormule duiding => tijdigGemeld && duiding
  | .overig vanBelang => !vanBelang || tijdigGemeld

/-- Art. 7:916 lid 2: informeert de franchisegever over elk voorafgaand boekjaar in hoeverre de verplichte opslagen en bijdragen de kosten of investeringen dekken? `boekjaren`: die waarin zulke bijdragen zijn gedaan; `gemeldOver`: waarover hij
in het jaar erna informeerde. -/
@[artikel "7:916" 2]
def art7_916_lid2_jaarlijks (boekjaren gemeldOver : List Nat) : Bool := boekjaren.all gemeldOver.contains

/-- Art. 7:916 lid 3: is er in elk van deze kalenderjaren ten minste eenmaal overleg geweest (lezing 2)? -/
@[artikel "7:916" 3]
def art7_916_lid3_overleg (jaren : List Nat) (overleg : List Datum) : Bool := jaren.all fun j => overleg.any (·.jaar == j)

/-- **Een nieuwe webwinkel naast de keten moet tijdig worden gemeld, met uitleg.** Over de bijdragen legt de gever elk jaar rekenschap af, en elk jaar is er overleg. -/
theorem art7_916_melden :
    (Franchisemelding.afgeleideFormule true).voldaan true = true ∧ (Franchisemelding.afgeleideFormule false).voldaan true = false ∧ (Franchisemelding.afgeleideFormule true).voldaan false = false ∧
    Franchisemelding.wijzigingOvereenkomst.voldaan false = false ∧ Franchisemelding.verlangdeInvestering.voldaan false = false ∧ Franchisemelding.wijzigingOvereenkomst.voldaan true = true ∧
    (Franchisemelding.overig true).voldaan false = false ∧ (Franchisemelding.overig false).voldaan false = true ∧
    art7_916_lid2_jaarlijks [2024, 2025] [2025] = false ∧ art7_916_lid2_jaarlijks [2024, 2025] [2025, 2024] = true ∧
    art7_916_lid3_overleg [2025, 2026] [⟨2025, 1, 5⟩, ⟨2025, 12, 5⟩] = false ∧ art7_916_lid3_overleg [2025, 2026] [⟨2025, 1, 5⟩, ⟨2026, 12, 5⟩] = true := by decide

/-- Wie de informatie van art. 7:913 of 7:916 verstrekt, en waarvoor. -/
@[artikel "7:917" 1, artikel "7:917" 2]
inductive Informatiefase where
  /-- De beoogd franchisenemer over zijn eigen positie (art. 7:913 lid 1). -/
  | doorNemer
  /-- De franchisegever vóór het sluiten (art. 7:913 lid 2 tot en met 4). -/
  | vooraf
  /-- De franchisegever tijdens de overeenkomst (art. 7:916). -/
  | tijdens
  deriving DecidableEq, Repr

/-- Hoe de informatie is verstrekt. -/
@[artikel "7:917" 1, artikel "7:917" 2]
structure Informatievorm where
  /-- Lid 1: ongewijzigd toegankelijk voor toekomstige raadpleging. -/
  ongewijzigdToegankelijk : Bool := true
  /-- Lid 1: gedurende een periode die op het doel is afgestemd. -/
  langGenoeg : Bool := true
  /-- Lid 2, vooraf: een beoogd franchisenemer kan er redelijkerwijs een weloverwogen besluit over het sluiten mee nemen. -/
  besluitMogelijk : Bool := true
  /-- Lid 2, tijdens: een franchisenemer kan bepalen of en hoeveel hij zijn bedrijfsvoering moet aanpassen of maatregelen moet treffen. -/
  aanpassingTeBepalen : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:917: is de informatie goed verstrekt? Lid 1 geldt voor beide partijen, lid 2 alleen voor de franchisegever. -/
@[artikel "7:917" 1, artikel "7:917" 2]
def Informatievorm.voldoet (i : Informatievorm) (f : Informatiefase) : Bool :=
  i.ongewijzigdToegankelijk && i.langGenoeg && match f with
    | .doorNemer => true
    | .vooraf => i.besluitMogelijk
    | .tijdens => i.aanpassingTeBepalen

/-- **Een webpagina die telkens verandert, is niet genoeg, voor geen van beiden.** De franchisegever moet daarnaast zo schrijven dat de ander er iets mee kan besluiten. -/
theorem art7_917_vorm (f : Informatiefase) :
    ({} : Informatievorm).voldoet f = true ∧ ({ ongewijzigdToegankelijk := false } : Informatievorm).voldoet f = false ∧ ({ langGenoeg := false } : Informatievorm).voldoet f = false ∧
    ({ besluitMogelijk := false } : Informatievorm).voldoet f = (f != .vooraf) ∧ ({ aanpassingTeBepalen := false } : Informatievorm).voldoet f = (f != .tijdens) := by cases f <;> decide

/-- Art. 7:919 lid 1: moet de franchisegever deze bijstand of commerciële of technische ondersteuning geven? Als zij redelijkerwijs verwacht mag worden, gelet op de aard en de strekking van de formule, met het oog op de exploitatie. -/
@[artikel "7:919" 1]
def art7_919_lid1_bijstand (redelijkerwijsTeVerwachten voorExploitatie : Bool) : Bool := redelijkerwijsTeVerwachten && voorExploitatie

/-- Art. 7:919 lid 2: moeten partijen over een bepaalde vorm van bijstand overleggen? Als de franchisenemer haar nodig acht en dat kenbaar maakt. Of hij er ook recht op heeft, zegt lid 1. -/
@[artikel "7:919" 2]
def art7_919_lid2_overleg (nemerAchtNodig kenbaarGemaakt : Bool) : Bool := nemerAchtNodig && kenbaarGemaakt

/-- **Om hulp vragen geeft recht op overleg, niet meteen op de hulp.** Wat bij de formule hoort, moet de franchisegever ook zonder vraag geven. -/
theorem art7_919_vragen : art7_919_lid2_overleg true true = true ∧ art7_919_lid1_bijstand false true = false ∧ art7_919_lid2_overleg true false = false ∧ art7_919_lid2_overleg false true = false ∧
    art7_919_lid1_bijstand true true = true ∧ art7_919_lid1_bijstand true false = false := by decide

/-! ## Goodwill en het concurrentiebeding (art. 7:920) -/

/-- Wat de overeenkomst over goodwill bepaalt (art. 7:920 lid 1). -/
@[artikel "7:920" 1]
structure Goodwillregeling where
  /-- a, 1°: hoe wordt vastgesteld of er goodwill is. -/
  ofAanwezig : Bool := true
  /-- a, 2°: hoe groot zij is. -/
  omvang : Bool := true
  /-- a, 3°: in welke mate zij aan de franchisegever is toe te rekenen. -/
  aandeelGever : Bool := true
  /-- b: hoe de goodwill van de franchisenemer bij beëindiging wordt vergoed als de franchisegever de onderneming overneemt om haar zelf voort te zetten. -/
  vergoedingBijZelfVoortzetten : Bool := true
  /-- b: hetzelfde als hij haar overdraagt aan een derde met wie hij een franchiseovereenkomst sluit. -/
  vergoedingBijOverdracht : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:920 lid 1: bepaalt de overeenkomst alles wat zij "in ieder geval" moet bepalen? -/
@[artikel "7:920" 1]
def Goodwillregeling.voldoet (g : Goodwillregeling) : Bool := g.ofAanwezig && g.omvang && g.aandeelGever && g.vergoedingBijZelfVoortzetten && g.vergoedingBijOverdracht

/-- Art. 7:920 lid 1 onder b: de vergoeding ziet alleen op de goodwill die redelijkerwijs aan de franchisenemer is toe te rekenen, en alleen als de franchisegever de onderneming bij beëindiging overneemt voor een van de twee doelen. In centen. -/
@[artikel "7:920" 1]
def art7_920_lid1_b_grondslag (beeindigd zelfVoortzetten overdragenAanFranchisenemer : Bool) (goodwill aandeelGever : Nat) : Nat :=
  if beeindigd && (zelfVoortzetten || overdragenAanFranchisenemer) then goodwill - aandeelGever else 0

/-- **De overeenkomst moet alle vijf de punten over goodwill regelen.** Vergoed wordt alleen het eigen deel van de franchisenemer, en alleen als de franchisegever de zaak overneemt. -/
theorem art7_920_lid1_goodwill :
    ({} : Goodwillregeling).voldoet = true ∧
    (∀ g ∈ [({ ofAanwezig := false } : Goodwillregeling), { omvang := false }, { aandeelGever := false }, { vergoedingBijZelfVoortzetten := false }, { vergoedingBijOverdracht := false }], g.voldoet = false) ∧
    art7_920_lid1_b_grondslag true true false 10000 3000 = 7000 ∧ art7_920_lid1_b_grondslag true false true 10000 3000 = 7000 ∧ art7_920_lid1_b_grondslag true false false 10000 3000 = 0 ∧
    art7_920_lid1_b_grondslag false true true 10000 3000 = 0 := by decide

/-- Een beding dat de franchisenemer beperkt in wat hij na het einde mag doen (art. 7:920 lid 2). -/
@[artikel "7:920" 2]
structure Franchiseconcurrentiebeding where
  /-- a. -/
  opSchrift : Bool := true
  /-- b: het gaat enkel over goederen of diensten die concurreren met die van de franchise. -/
  enkelConcurrerend : Bool := true
  /-- c: het is onmisbaar om de overgedragen knowhow te beschermen. -/
  onmisbaarVoorKnowhow : Bool := true
  /-- d: het einde van de franchiseovereenkomst, en de laatste dag waarop het beding geldt. -/
  eindeFranchise : Dag
  geldtTotEnMet : Dag
  /-- e: de plaatsen waarvoor het geldt, en die waar de franchisenemer de formule volgens deze overeenkomst exploiteerde. -/
  gebied : List String
  exploitatiegebied : List String
  deriving DecidableEq, Repr

/-- Art. 7:920 lid 2: voldoet het beding aan alle vijf de eisen (lezing 3)? -/
@[artikel "7:920" 2]
def Franchiseconcurrentiebeding.voldoet (b : Franchiseconcurrentiebeding) : Bool :=
  b.opSchrift && b.enkelConcurrerend && b.onmisbaarVoorKnowhow && decide (b.geldtTotEnMet ≤ termijnEinde b.eindeFranchise 1) && b.gebied.all b.exploitatiegebied.contains

/-- Welk recht en welke franchisenemer (art. 7:922). -/
@[artikel "7:922"]
structure Franchiseverhouding where
  nemerInNederland : Bool := true
  /-- Nederlands recht beheerst de overeenkomst. -/
  nederlandsRecht : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:920 lid 2 en 7:922: de geldigheid van een concurrentiebeding. Bij een franchisenemer in Nederland maakt het toepasselijke recht niet uit (lezing 6). -/
@[artikel "7:920" 2, artikel "7:922"]
def Franchiseconcurrentiebeding.geldigheid (b : Franchiseconcurrentiebeding) (f : Franchiseverhouding) : Geldigheid :=
  if (f.nemerInNederland || f.nederlandsRecht) && !b.voldoet then ({} : Wetsstrijd).gevolg .meerzijdig else .geldig

/-- Art. 7:922: het gevolg van een ander beding: ten nadele van een franchisenemer in Nederland afwijken van deze titel kan niet, en een beding in strijd met art. 7:920 is nietig (lezing 5). -/
@[artikel "7:922", artikel "3:40" 2]
def Franchiseverhouding.beding (f : Franchiseverhouding) (tenNadele strijdMet920 : Bool) : Geldigheid :=
  if f.nemerInNederland then (if strijdMet920 then .nietig else halfdwingend tenNadele false) else .geldig

/-- **Een concurrentiebeding mag één jaar duren, in het eigen gebied, op schrift, en alleen als de knowhow niet anders te beschermen is.** Ontbreekt één eis, dan is het nietig, ook als partijen Belgisch recht kozen. -/
theorem art7_920_lid2_vijfEisen :
    let b : Franchiseconcurrentiebeding := { eindeFranchise := Datum.nr ⟨2026, 12, 31⟩, geldtTotEnMet := Datum.nr ⟨2027, 12, 31⟩, gebied := ["Delft"], exploitatiegebied := ["Delft", "Leiden"] }
    let belgisch : Franchiseverhouding := { nederlandsRecht := false }
    b.voldoet = true ∧ b.geldigheid belgisch = .geldig ∧
    (∀ c ∈ [{ b with opSchrift := false }, { b with enkelConcurrerend := false }, { b with onmisbaarVoorKnowhow := false }, { b with geldtTotEnMet := Datum.nr ⟨2028, 1, 1⟩ }, { b with gebied := ["Delft", "Gouda"] }],
      c.geldigheid {} = .nietig ∧ c.geldigheid belgisch = .nietig ∧ c.geldigheid { nemerInNederland := false } = .nietig ∧ c.geldigheid { nemerInNederland := false, nederlandsRecht := false } = .geldig) ∧
    { b with eindeFranchise := Datum.nr ⟨2027, 2, 28⟩, geldtTotEnMet := Datum.nr ⟨2028, 2, 29⟩ }.voldoet = true ∧
    { b with eindeFranchise := Datum.nr ⟨2027, 2, 28⟩, geldtTotEnMet := Datum.nr ⟨2028, 3, 1⟩ }.voldoet = false := by decide +kernel

/-- **Van de titel mag alleen in het voordeel van een Nederlandse franchisenemer worden afgeweken, welk recht er ook geldt.** Een franchisenemer in het buitenland heeft die bescherming niet. -/
theorem art7_922_dwingend (r : Bool) :
    (Franchiseverhouding.mk true r).beding true false = .vernietigbaar ∧ (Franchiseverhouding.mk true r).beding false false = .geldig ∧ (Franchiseverhouding.mk true r).beding false true = .nietig ∧
    (Franchiseverhouding.mk false r).beding true false = .geldig := by cases r <;> decide

/-! ## Instemming met een wijziging (art. 7:921) -/

/-- Wat het voornemen de franchisenemer kost (art. 7:921 lid 1 onder a tot en met d). -/
@[artikel "7:921" 1]
inductive Franchiselast where
  | investering
  /-- b: een vergoeding, opslag of andere bijdrage invoeren of ten nadele van de franchisenemer wijzigen. -/
  | bijdrage
  /-- c: andersoortige kosten. -/
  | kosten
  /-- d: omzetderving die de franchisegever redelijkerwijs kan voorzien. -/
  | omzetderving
  deriving DecidableEq, Repr

/-- Waarmee de franchisegever zijn voornemen uitvoert. -/
@[artikel "7:921" 1]
inductive Franchisevoornemen where
  /-- De formule wijzigen met een bepaling die al in de overeenkomst staat. -/
  | formuleWijzigen
  /-- Zelf of via derden een afgeleide formule doen exploiteren, zonder de overeenkomst te wijzigen. -/
  | afgeleideFormule
  /-- De overeenkomst zelf wijzigen; daarvoor is de ander al nodig. -/
  | overeenkomstWijzigen
  deriving DecidableEq, Repr

/-- Art. 7:921 lid 1 en 2: is voorafgaande instemming nodig? Als een last boven het niveau uit de overeenkomst komt, of als dat niveau niet is bepaald (`niveau l = none`). Bedragen in centen. -/
@[artikel "7:921" 1, artikel "7:921" 2]
def art7_921_instemmingNodig (v : Franchisevoornemen) (lasten : List (Franchiselast × Nat)) (niveau : Franchiselast → Option Nat) : Bool :=
  v != .overeenkomstWijzigen && lasten.any fun (l, bedrag) => decide (0 < bedrag) && (niveau l).all fun n => decide (n < bedrag)

/-- Een franchisenemer met wie een overeenkomst over deze formule loopt. -/
@[artikel "7:921" 1]
structure Ketenlid where
  inNederland : Bool := true
  /-- Hij wordt op een van de wijzen van a tot en met d door het voornemen geraakt. -/
  geraakt : Bool := true
  /-- Hij stemde vooraf in met de uitvoering. -/
  stemdeVoorafIn : Bool
  deriving DecidableEq, Repr

/-- Art. 7:921 lid 1, 1° en 2°: is de instemming er? Een meerderheid van alle franchisenemers in Nederland, "of" elk van hen die wordt geraakt. -/
@[artikel "7:921" 1]
def art7_921_ingestemd (keten : List Ketenlid) : Bool :=
  let nl := keten.filter (·.inNederland)
  decide (nl.length < 2 * nl.countP (·.stemdeVoorafIn)) || (nl.filter (·.geraakt)).all (·.stemdeVoorafIn)

/-- Art. 7:921: mag de franchisegever het voornemen uitvoeren? -/
@[artikel "7:921" 1, artikel "7:921" 2]
def art7_921_magUitvoeren (v : Franchisevoornemen) (lasten : List (Franchiselast × Nat)) (niveau : Franchiselast → Option Nat) (keten : List Ketenlid) : Bool :=
  !art7_921_instemmingNodig v lasten niveau || art7_921_ingestemd keten

/-- **Zonder afgesproken drempel is voor elke last instemming nodig, hoe klein ook.** Is er een drempel, dan pas erboven, en één last erboven is genoeg. Kost het voornemen niets, dan hoeft het niet. -/
theorem art7_921_drempel (v : Franchisevoornemen) (h : v ≠ .overeenkomstWijzigen) (l : Franchiselast) :
    art7_921_instemmingNodig v [(l, 1)] (fun _ => none) = true ∧ art7_921_instemmingNodig v [(l, 1000)] (fun _ => some 1000) = false ∧ art7_921_instemmingNodig v [(l, 1001)] (fun _ => some 1000) = true ∧
    art7_921_instemmingNodig v [(.investering, 10), (l, 1001)] (fun _ => some 1000) = true ∧ art7_921_instemmingNodig v [] (fun _ => none) = false ∧ art7_921_instemmingNodig v [(l, 0)] (fun _ => none) = false ∧
    art7_921_instemmingNodig .overeenkomstWijzigen [(l, 1)] (fun _ => none) = false := by
  cases v <;> cases l <;> first | exact absurd rfl h | decide

/-- **De helft is geen meerderheid.** Is er geen meerderheid, dan mag het ook als iedereen die er last van heeft instemt. Franchisenemers in het buitenland tellen niet mee. -/
theorem art7_921_tweeWegen :
    let ja : Ketenlid := { stemdeVoorafIn := true }
    let nee : Ketenlid := { stemdeVoorafIn := false }
    art7_921_ingestemd [ja, nee] = false ∧ art7_921_ingestemd [ja, ja, nee] = true ∧ art7_921_ingestemd [ja, { nee with geraakt := false }, { nee with geraakt := false }] = true ∧
    art7_921_ingestemd [ja, nee, { ja with inNederland := false }] = false ∧ art7_921_ingestemd [ja, { nee with inNederland := false }] = true ∧
    art7_921_magUitvoeren .afgeleideFormule [(.omzetderving, 5000)] (fun _ => none) [ja, nee] = false ∧ art7_921_magUitvoeren .afgeleideFormule [(.omzetderving, 5000)] (fun _ => some 9000) [ja, nee] = true ∧
    art7_921_magUitvoeren .formuleWijzigen [(.investering, 5000)] (fun _ => none) [ja, ja, nee] = true := by decide

end Wetgeving.BurgerlijkWetboek
