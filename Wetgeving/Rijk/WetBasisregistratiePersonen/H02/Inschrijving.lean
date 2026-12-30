import Basis.Verwijzing
import Wetgeving.Rijk.WetBasisregistratiePersonen.H01.Algemeen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.BeedigdeVerklaring
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Naamgebruik
import Wetgeving.Rijk.Vreemdelingenwet2000.H03.Verblijf

/-!
# Wet BRP, hoofdstuk 2, afdeling 1, § 1–3: inschrijving en opneming van gegevens over
ingezetenen (art. 2.1–2.26)

Bron: BWBR0033715, toestand 1 oktober 2026 (zie `H01/Algemeen.lean`).

Keuzes:
* De rangorde van bronnen in art. 2.8 en 2.8a is een lijst van rangen: het gegeven wordt
  ontleend aan een beschikbaar geschrift met de laagste rang. Gelijke rang (art. 2.8 lid 2
  onder b of c) laat de keuze vrij.
* Datums zijn dagnummers (`Wetgeving.Dag`).
-/

namespace Wetgeving.WetBasisregistratiePersonen

/-! ## § 1. Art. 2.1: toepassingsbereik -/

/-- Art. 2.1 lid 1: afdeling 1 geldt voor wie als ingezetene is of wordt ingeschreven, en voor
ingeschrevenen die bij overlijden ingezetene waren. -/
@[artikel "2.1" 1]
def art2_1_lid1_vanToepassing (alsIngezeteneIngeschreven ingezeteneBijOverlijden : Bool) : Bool :=
  alsIngezeteneIngeschreven || ingezeteneBijOverlijden

/-- Art. 2.1 lid 2 en 3: over een ingeschrevene die geen ingezetene meer is, worden geen nieuwe
algemene gegevens opgenomen, behalve over feiten uit de tijd van het ingezetenschap of in bij
AMvB bepaalde gevallen. -/
@[artikel "2.1"]
def art2_1_nieuwGegevenOpnemen (nogIngezetene feitUitIngezetenTijd amvb : Bool) : Bool :=
  nogIngezetene || feitUitIngezetenTijd || amvb

/-- **Een scheiding van vóór het vertrek komt er nog bij, een huwelijk van daarna niet**, tenzij een algemene maatregel van bestuur anders bepaalt. -/
theorem art2_1_naVertrek : art2_1_nieuwGegevenOpnemen false true false = true ∧ art2_1_nieuwGegevenOpnemen false false false = false ∧
    art2_1_nieuwGegevenOpnemen false false true = true ∧ art2_1_nieuwGegevenOpnemen true false false = true := by decide

/-! ## § 2. Art. 2.2–2.6: de inschrijving -/

/-- Art. 2.2: de grondslagen van inschrijving. -/
@[artikel "2.2"]
inductive Art2_2_Grondslag where
  /-- Art. 2.3. -/
  | geboorteakte
  /-- Art. 2.4 lid 1. -/
  | aangifte
  /-- Art. 2.4 lid 2. -/
  | ambtshalve
  deriving DecidableEq, Repr

/-- Feiten bij art. 2.3. -/
@[artikel "2.3"]
structure Art2_3_Feiten where
  /-- De akte is opgemaakt door een ambtenaar van de burgerlijke stand in Nederland. -/
  akteInNederland : Bool
  /-- Op de akte staat een geboorteplaats in Nederland. -/
  geboorteplaatsInNederland : Bool
  kindAlIngeschreven : Bool := false
  /-- De moeder uit wie het kind is geboren is op de geboortedatum als ingezetene ingeschreven. -/
  moederIngezetene : Bool
  deriving DecidableEq, Repr

/-- Art. 2.3: inschrijving op grond van de geboorteakte, door het college van de gemeente waar
de moeder is ingeschreven. -/
@[artikel "2.3"]
def art2_3_inschrijvingOpGeboorteakte (f : Art2_3_Feiten) : Bool :=
  f.akteInNederland && f.geboorteplaatsInNederland && !f.kindAlIngeschreven && f.moederIngezetene

/-- Bevinding: art. 2.3 kijkt alleen naar de moeder uit wie het kind is geboren. Is alleen de
andere ouder ingezetene, of is het kind in Nederland geboren bij een moeder die geen
ingezetene is, dan volgt geen inschrijving op de geboorteakte; dan is aangifte (art. 2.4) nodig. -/
theorem art2_3_alleenDeMoeder :
    art2_3_inschrijvingOpGeboorteakte
      { akteInNederland := true, geboorteplaatsInNederland := true, moederIngezetene := false }
      = false := rfl

/-- **Een baby van een ingezeten moeder staat er vanzelf in, maar niet als zij in het buitenland beviel** of als er alleen een buitenlandse akte is. -/
theorem art2_3_bevallingInBuitenland :
    let f : Art2_3_Feiten := { akteInNederland := true, geboorteplaatsInNederland := true, moederIngezetene := true }
    art2_3_inschrijvingOpGeboorteakte f = true ∧ art2_3_inschrijvingOpGeboorteakte { f with geboorteplaatsInNederland := false } = false ∧
    art2_3_inschrijvingOpGeboorteakte { f with akteInNederland := false } = false ∧
    art2_3_inschrijvingOpGeboorteakte { f with kindAlIngeschreven := true } = false := by decide

/-- Feiten bij art. 2.4 en 2.19 (eerste inschrijving van een ingezetene). -/
@[artikel "2.4"]
structure Art2_4_Feiten where
  rechtmatigVerblijf : Bool
  alIngeschreven : Bool := false
  /-- Verwachte dagen in Nederland in het komende half jaar. -/
  verwachteDagenInNederland : Nat
  /-- Betrokkene heeft zijn adres in de gemeente. -/
  adresInGemeente : Bool
  /-- Art. 2.4 lid 3: de identiteit is deugdelijk vastgesteld. -/
  identiteitVastgesteld : Bool
  /-- Art. 2.6: betrokkene valt onder een bij AMvB uitgesloten categorie. -/
  uitgeslotenCategorie : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2.4 lid 1 (en art. 2.38 lid 1): de verblijfsdrempel: naar redelijke verwachting
gedurende een half jaar ten minste twee derde van de tijd in Nederland. -/
@[artikel "2.4" 1]
def art2_4_verblijfsdrempel (p : Perioden) (dagen : Nat) : Bool :=
  tenMinsteTweeDerde dagen p.halfJaar

/-- Art. 2.4 lid 1, 3 en art. 2.6: het college schrijft in. -/
@[artikel "2.4"]
def art2_4_inschrijven (p : Perioden) (f : Art2_4_Feiten) : Bool :=
  f.rechtmatigVerblijf && !f.alIngeschreven && art2_4_verblijfsdrempel p f.verwachteDagenInNederland &&
    f.adresInGemeente && f.identiteitVastgesteld && !f.uitgeslotenCategorie

/-- Art. 2.4 lid 2: ontbreekt de aangifte, dan schrijft het college ambtshalve in; na afloop van
de aangiftetermijn kan het college alsnog op aangifte inschrijven. -/
@[artikel "2.4" 2]
def art2_4_lid2_grondslag (aangifteGedaan : Bool) : Art2_2_Grondslag :=
  if aangifteGedaan then .aangifte else .ambtshalve

/-- Wie geen rechtmatig verblijf heeft, wordt niet ingeschreven, hoe lang hij ook blijft. -/
theorem art2_4_geenRechtmatigVerblijf (p : Perioden) (f : Art2_4_Feiten)
    (h : f.rechtmatigVerblijf = false) : art2_4_inschrijven p f = false := by
  simp [art2_4_inschrijven, h]

/-- **Vier maanden is te kort, 122 dagen niet.** Verder houdt elke voorwaarde de inschrijving tegen: geen adres in de gemeente, een identiteit die niet
vaststaat, een uitgesloten groep of een inschrijving die er al is. -/
theorem art2_4_voorwaarden :
    let f : Art2_4_Feiten := { rechtmatigVerblijf := true, verwachteDagenInNederland := 122, adresInGemeente := true, identiteitVastgesteld := true }
    art2_4_inschrijven {} f = true ∧ art2_4_inschrijven {} { f with verwachteDagenInNederland := 121 } = false ∧
    art2_4_inschrijven {} { f with adresInGemeente := false } = false ∧ art2_4_inschrijven {} { f with identiteitVastgesteld := false } = false ∧
    art2_4_inschrijven {} { f with uitgeslotenCategorie := true } = false ∧ art2_4_inschrijven {} { f with alIngeschreven := true } = false := by decide

/-- Art. 2.5: inschrijving van iemand die komt uit Aruba, Curaçao, Sint Maarten of een openbaar
lichaam pas na overlegging van een verhuisbericht (lid 1), tenzij het college afwijkt omdat het
vertrek anderszins blijkt of betrokkene daar niet ingeschreven was (lid 2). -/
@[artikel "2.5"]
def art2_5_inschrijvingMogelijk (komtUitCaribischGebied verhuisberichtOvergelegd
    collegeWijktAfLid2 : Bool) : Bool :=
  !komtUitCaribischGebied || verhuisberichtOvergelegd || collegeWijktAfLid2

/-- **Wie van Curaçao komt, heeft een verhuisbericht nodig, wie uit Duitsland komt niet.** Blijkt het vertrek op een andere manier, dan kan het college
zonder. -/
theorem art2_5_verhuisbericht : art2_5_inschrijvingMogelijk true false false = false ∧ art2_5_inschrijvingMogelijk true true false = true ∧
    art2_5_inschrijvingMogelijk true false true = true ∧ art2_5_inschrijvingMogelijk false false false = true := by decide

/-- Art. 2.6 lid 2: wat de AMvB kan regelen voor uitgesloten categorieën. -/
@[artikel "2.6" 2]
inductive Art2_6_Regel where
  | nietInschrijven
  | aanmerkenAlsVertrokken
  deriving DecidableEq, Repr

/-! ## § 3. Art. 2.7: de gegevens -/

/-- Art. 2.7 lid 1 onder a: de algemene gegevens. -/
@[artikel "2.7" 1]
inductive Art2_7_AlgemeenGegeven where
  /-- 1°: naam, geboorte, geslacht, ouders, huwelijk/partnerschap, echtgenoot/partner, kinderen,
  overlijden. -/
  | burgerlijkeStaat
  /-- 2°: levenloos geboren of overleden kinderen die zelf geen ingeschrevene zijn. -/
  | overledenKind
  | curatele
  | gezag
  | nationaliteit
  | verblijfsrecht
  /-- 7°: bijhoudingsgemeente, adres, verblijf, vertrek. -/
  | adresEnVerblijf
  | burgerservicenummer
  | bsnVerwanten
  | geslachtsnaamgebruik
  | kieswet
  | paspoortwet
  /-- 13°: gegevens voor de Wet op de Nederlandse identiteitskaart, sinds 1 oktober 2026 (Stb. 2026, 180). -/
  | identiteitskaart
  deriving DecidableEq, Repr

/-- Art. 2.7 lid 1 onder b: de administratieve gegevens. -/
@[artikel "2.7" 1]
inductive Art2_7_AdministratiefGegeven where
  | inschrijvingEnWijzigingBijhoudingsgemeente
  | aktenEnRechtsgrond
  /-- 3°: onjuistheid, strijd met de openbare orde, onderzoek, en andere bijhoudingsgegevens. -/
  | onjuistheidEnOnderzoek
  | verstrekkingsbeperking
  deriving DecidableEq, Repr

/-- Art. 2.7 lid 1: een gegeven op de persoonslijst van een ingezetene. -/
@[artikel "2.7" 1]
inductive Art2_7_Gegeven where
  | algemeen (g : Art2_7_AlgemeenGegeven)
  | administratief (g : Art2_7_AdministratiefGegeven)
  deriving DecidableEq, Repr

/-- Art. 2.7 lid 3: een opgenomen algemeen gegeven blijft opgenomen, behalve bij verwijdering op
grond van art. 2.57 en behalve de Kieswet- en Paspoortwetgegevens en die over de identiteitskaart (11°, 12° en 13°). -/
@[artikel "2.7" 3]
def art2_7_lid3_blijftOpgenomen (g : Art2_7_AlgemeenGegeven) (verwijderdArt2_57 : Bool) : Bool :=
  match g with
  | .kieswet | .paspoortwet | .identiteitskaart => false
  | _ => !verwijderdArt2_57

/-- Art. 2.7 lid 4: de AMvB regelt verwijdering en vernietiging van 11°, 12°, 13° en alle
administratieve gegevens. -/
@[artikel "2.7" 4]
def art2_7_lid4_verwijderingBijAmvb : Art2_7_Gegeven → Bool
  | .algemeen .kieswet | .algemeen .paspoortwet | .algemeen .identiteitskaart => true
  | .administratief _ => true
  | _ => false

/-- **Lid 3 en 4 sluiten op elkaar aan.** Een algemeen gegeven blijft staan, tenzij de AMvB de verwijdering regelt. Vergeet de wetgever bij een nieuw
onderdeel een van beide leden, dan klopt dit niet meer. -/
theorem art2_7_lid3_lid4 (g : Art2_7_AlgemeenGegeven) :
    art2_7_lid3_blijftOpgenomen g false = !art2_7_lid4_verwijderingBijAmvb (.algemeen g) := by cases g <;> rfl

/-- Bevinding: art. 2.7 lid 3 noemt art. 2.57 als enige uitzondering, maar art. 2.56a lid 4
verwijdert ook algemene gegevens (over een overleden kind, 2°). Die verwijdering is in lid 3 niet
genoemd; lid 3 en art. 2.56a lid 4 spreken elkaar daar tegen, tenzij men art. 2.56a lid 4 als
lex specialis leest. -/
theorem art2_7_lid3_overledenKind :
    art2_7_lid3_blijftOpgenomen .overledenKind false = true := rfl

/-! ## Art. 2.8–2.12: gegevens over de burgerlijke staat -/

/-- De geschriften van art. 2.8 lid 2 (feiten buiten Nederland). -/
@[artikel "2.8"]
inductive Art2_8_Geschrift where
  /-- a: akte in de registers van de Nederlandse burgerlijke stand. -/
  | nlAkte
  /-- b: in Nederland gedane rechterlijke uitspraak in kracht van gewijsde. -/
  | nlUitspraak
  /-- c: buitenlandse akte of uitspraak. -/
  | buitenlandseAkte
  /-- c: bij gebreke daarvan een beëdigde verklaring (art. 1:45 BW). -/
  | beedigdeVerklaring (v : BurgerlijkWetboek.Art1_45_Verklaring)
  /-- d: ander buitenlands geschrift van een bevoegde instantie. -/
  | buitenlandsGeschrift
  /-- e: verklaring onder eed of belofte bij een aangewezen ambtenaar. -/
  | verklaringOnderEed
  deriving DecidableEq, Repr

/-- Art. 2.8 lid 2: de rang. b en c zijn gelijkwaardig ("onder b of c"). -/
@[artikel "2.8" 2]
def Art2_8_Geschrift.rang : Art2_8_Geschrift → Nat
  | .nlAkte => 0
  | .nlUitspraak | .buitenlandseAkte | .beedigdeVerklaring _ => 1
  | .buitenlandsGeschrift => 2
  | .verklaringOnderEed => 3

/-- Art. 2.8 lid 2 onder c met art. 1:45 BW: een beëdigde verklaring telt alleen mee als zij aan dat artikel
voldoet en er geen buitenlandse akte of uitspraak is ("bij gebreke daarvan"). -/
@[artikel "2.8" 2]
def Art2_8_Geschrift.bruikbaar (beschikbaar : List Art2_8_Geschrift) : Art2_8_Geschrift → Bool
  | .beedigdeVerklaring v =>
      BurgerlijkWetboek.art1_45_lid1_geldig v && !beschikbaar.contains .buitenlandseAkte
  | _ => true

/-- De laagste rang onder de beschikbare geschriften. -/
def laagsteRang {B : Type} (rang : B → Nat) : List B → Option Nat
  | [] => none
  | b :: bs => some (match laagsteRang rang bs with
      | none => rang b
      | some r => min (rang b) r)

/-- Art. 2.8 lid 2: aan dit geschrift mag het gegeven worden ontleend: het is beschikbaar en
er is geen beschikbaar geschrift van hogere rang. -/
@[artikel "2.8" 2]
def art2_8_lid2_toegestaneBron (beschikbaar : List Art2_8_Geschrift) (g : Art2_8_Geschrift) :
    Bool :=
  let bruikbaar := beschikbaar.filter (·.bruikbaar beschikbaar)
  bruikbaar.contains g && laagsteRang Art2_8_Geschrift.rang bruikbaar == some g.rang

/-- Een verklaring onder eed (onder e) is alleen bruikbaar als er geen enkel ander geschrift is. -/
theorem art2_8_lid2_eedAlsLaatste :
    art2_8_lid2_toegestaneBron [.buitenlandsGeschrift, .verklaringOnderEed] .verklaringOnderEed
      = false ∧
    art2_8_lid2_toegestaneBron [.verklaringOnderEed] .verklaringOnderEed = true := by decide

/-- Bij een Nederlandse uitspraak én een buitenlandse akte zijn beide bruikbaar (gelijke rang). -/
theorem art2_8_lid2_bOfC :
    art2_8_lid2_toegestaneBron [.nlUitspraak, .buitenlandseAkte] .nlUitspraak = true ∧
    art2_8_lid2_toegestaneBron [.nlUitspraak, .buitenlandseAkte] .buitenlandseAkte = true := by
  decide

/-- Een beëdigde verklaring gaat voor op een ander buitenlands geschrift, maar wijkt voor een buitenlandse
akte. Een verklaring van wie wel een geboorteakte kan overleggen, telt niet. -/
example :
    let v : BurgerlijkWetboek.Art1_45_Verklaring :=
      { nietVerifieerbaar := true, geenGeboorteakteMogelijk := true, beedigdVoorHuwelijksambtenaar := true }
    let ongeldig := { v with geenGeboorteakteMogelijk := false }
    art2_8_lid2_toegestaneBron [.beedigdeVerklaring v, .buitenlandsGeschrift] (.beedigdeVerklaring v)
      = true ∧
    art2_8_lid2_toegestaneBron [.beedigdeVerklaring v, .buitenlandseAkte] (.beedigdeVerklaring v)
      = false ∧
    art2_8_lid2_toegestaneBron [.beedigdeVerklaring ongeldig, .buitenlandsGeschrift]
      .buitenlandsGeschrift = true := by decide

/-- Art. 2.8 lid 1 (feiten in Nederland): a (akte in de registers), anders b (andere akte,
besluit, uitspraak of notariële akte). -/
@[artikel "2.8" 1]
inductive Art2_8_Lid1_Geschrift where
  | akteInRegisters
  | ander
  deriving DecidableEq, Repr

@[artikel "2.8" 1]
def art2_8_lid1_bron (akteInRegistersBeschikbaar : Bool) : Art2_8_Lid1_Geschrift :=
  if akteInRegistersBeschikbaar then .akteInRegisters else .ander

/-- Art. 2.8 lid 3: bij een feit in Nederland waarvan een geaccrediteerde consulaire ambtenaar
van een ander land een akte heeft opgemaakt, wordt aan die akte ontleend. -/
@[artikel "2.8" 3]
def art2_8_lid3_consulaireAkte (feitInNederland consulaireAkte : Bool) : Bool :=
  feitInNederland && consulaireAkte

/-- **Een huwelijk op het consulaat in Amsterdam telt, een huwelijk op een consulaat in het buitenland niet via deze weg.** Voor een gewoon feit in Nederland
gaat de akte in de registers voor. -/
theorem art2_8_feitInNederland : art2_8_lid3_consulaireAkte true true = true ∧ art2_8_lid3_consulaireAkte false true = false ∧
    art2_8_lid3_consulaireAkte true false = false ∧ art2_8_lid1_bron true = .akteInRegisters ∧ art2_8_lid1_bron false = .ander := by decide

/-- Art. 2.8a lid 2: de geschriften voor een levenloos geboren kind (feit buiten Nederland). -/
@[artikel "2.8a" 2]
inductive Art2_8a_Geschrift where
  | overlijdensregister
  | buitenlandseAkte
  | buitenlandsGeschrift
  | verklaringOnderEed
  deriving DecidableEq, Repr

/-- Art. 2.8a lid 2: strikte rangorde a, b, c, d. -/
@[artikel "2.8a" 2]
def Art2_8a_Geschrift.rang : Art2_8a_Geschrift → Nat
  | .overlijdensregister => 0
  | .buitenlandseAkte => 1
  | .buitenlandsGeschrift => 2
  | .verklaringOnderEed => 3

@[artikel "2.8a" 2]
def art2_8a_lid2_toegestaneBron (beschikbaar : List Art2_8a_Geschrift) (g : Art2_8a_Geschrift) :
    Bool :=
  beschikbaar.contains g && laagsteRang Art2_8a_Geschrift.rang beschikbaar == some g.rang

/-- Bevinding: art. 2.8a lid 2 zegt dat het gegeven bij gebreke van a–c wordt ontleend aan "een
verklaring als bedoeld onder d, aangevuld met een geschrift als bedoeld onder d". Onderdeel d
beschrijft alleen een verklaring (zo mogelijk aangevuld met een verklaring van een arts of
verloskundige); een "geschrift onder d" bestaat niet. Bedoeld is vermoedelijk de verklaring van
de arts of verloskundige. Het model kent alleen de verklaring zelf. -/
theorem art2_8a_lid2_verklaringAlsLaatste :
    art2_8a_lid2_toegestaneBron [.verklaringOnderEed] .verklaringOnderEed = true := by decide

/-- Art. 2.8a lid 3: ontbreekt de naam op de akte, dan geldt de opgave van de verzoekende ouder. -/
@[artikel "2.8a" 3]
def art2_8a_lid3_naamBron (naamOpAkte : Bool) : String :=
  if naamOpAkte then "akte of geschrift" else "opgave van de ouder"

/-- Feiten bij art. 2.9 (gegevens over een huwelijk of geregistreerd partnerschap, lid 3). -/
@[artikel "2.9"]
structure Art2_9_Feiten where
  /-- Het gegeven wordt ontleend aan art. 2.8 lid 2 onder c, d of e, of lid 3. -/
  buitenlandsOfConsulairGeschrift : Bool
  tenMinsteEenVreemdeling : Bool
  verklaringAfgelegd : Bool
  /-- Lid 2 onder a. -/
  jarenSindsVoltrekking : Nat
  geeindigd : Bool := false
  /-- Lid 2 onder b. -/
  ambtshalve : Bool := false
  /-- Lid 2 onder c: de verblijfsfeiten van de vreemdeling en de dag waarop de gegevens worden
  opgenomen. -/
  verblijf : Option (Vreemdelingenwet2000.Verblijf × Dag) := none
  deriving DecidableEq, Repr

/-- Art. 2.9 lid 2 onder c: rechtmatig verblijf als bedoeld in art. 8 onder b, d of e
Vreemdelingenwet 2000. -/
@[artikel "2.9" 2]
def art2_9_lid2_c_verblijf (v : Vreemdelingenwet2000.Verblijf) (dag : Dag) : Bool :=
  (Vreemdelingenwet2000.art8_gronden v dag).any [Vreemdelingenwet2000.Grond.b, .d, .e].contains

/-- Art. 2.9 lid 2: de verklaring is niet vereist. -/
@[artikel "2.9" 2]
def Art2_9_Feiten.verklaringNietVereist (f : Art2_9_Feiten) : Bool :=
  decide (10 ≤ f.jarenSindsVoltrekking) || f.geeindigd || f.ambtshalve ||
    f.verblijf.any fun (v, dag) => art2_9_lid2_c_verblijf v dag

/-- **Een asielvergunning ontslaat niet meer van de verklaring over een schijnhuwelijk.** Art. 8 onder d van de Vreemdelingenwet 2000 was tot 12 juni 2026
ook de asielvergunning voor onbepaalde tijd. Die wordt niet meer verleend, en de asielvergunning van nu staat onder c. Wie de oude nog heeft, houdt de vrijstelling. -/
theorem art2_9_lid2_c_asiel (vanaf dag : Dag) (h : vanaf ≤ dag) (hv : vanaf < Vreemdelingenwet2000.pactdatum.nr) :
    art2_9_lid2_c_verblijf { status := .andere, vergunningen := [⟨.asiel, vanaf, none⟩] } dag = false ∧
    art2_9_lid2_c_verblijf { status := .andere, vergunningen := [⟨.asielOnbepaald, vanaf, none⟩] } dag = true := by
  constructor
  · simp [art2_9_lid2_c_verblijf, Vreemdelingenwet2000.art8_gronden, Vreemdelingenwet2000.Verblijf.gronden,
      Vreemdelingenwet2000.Verblijf.blijftOver, Vreemdelingenwet2000.art1_vreemdeling,
      Vreemdelingenwet2000.Vergunning.bestaanbaar, Vreemdelingenwet2000.Vergunning.geldtOp, Vreemdelingenwet2000.Vergunningsoort.grond,
      Vreemdelingenwet2000.Verblijf.alsGemeenschapsonderdaan, h]
  · unfold art2_9_lid2_c_verblijf
    rw [Vreemdelingenwet2000.asielOnbepaald_overgang vanaf dag h]
    simp [hv]

/-- Art. 2.9 lid 1: het huwelijksgegeven mag worden opgenomen. -/
@[artikel "2.9" 1]
def art2_9_opneembaar (f : Art2_9_Feiten) : Bool :=
  !f.buitenlandsOfConsulairGeschrift || !f.tenMinsteEenVreemdeling || f.verklaringAfgelegd ||
    f.verklaringNietVereist

/-- **Twee Nederlanders die in het buitenland trouwen, hoeven niets te verklaren; is een van hen vreemdeling, dan wel.** Na tien jaar, na het einde van het
huwelijk of bij opneming door het college zelf hoeft het niet meer. Bij een Nederlandse akte speelt het nooit. -/
theorem art2_9_verklaring :
    let f : Art2_9_Feiten := { buitenlandsOfConsulairGeschrift := true, tenMinsteEenVreemdeling := true, verklaringAfgelegd := false,
                               jarenSindsVoltrekking := 9 }
    art2_9_opneembaar f = false ∧ art2_9_opneembaar { f with tenMinsteEenVreemdeling := false } = true ∧
    art2_9_opneembaar { f with verklaringAfgelegd := true } = true ∧ art2_9_opneembaar { f with jarenSindsVoltrekking := 10 } = true ∧
    art2_9_opneembaar { f with geeindigd := true } = true ∧ art2_9_opneembaar { f with ambtshalve := true } = true ∧
    art2_9_opneembaar { f with buitenlandsOfConsulairGeschrift := false } = true := by decide

/-- Een Unieburger met verblijfsrecht hoeft geen verklaring af te leggen. Een vreemdeling met een
studievergunning (art. 8 onder a) wel. -/
example :
    let f : Art2_9_Feiten :=
      { buitenlandsOfConsulairGeschrift := true, tenMinsteEenVreemdeling := true,
        verklaringAfgelegd := false, jarenSindsVoltrekking := 2 }
    let unieburger : Vreemdelingenwet2000.Verblijf :=
      { status := .gemeenschapsonderdaan .unieburger, verblijfsrechtUnie := true }
    let student : Vreemdelingenwet2000.Verblijf :=
      { status := .andere, vergunningen := [⟨.regulierBepaald .studie, 0, none⟩] }
    art2_9_opneembaar { f with verblijf := some (unieburger, 100) } = true ∧
    art2_9_opneembaar { f with verblijf := some (student, 100) } = false := by decide

/-- Feiten bij art. 2.10. -/
@[artikel "2.10"]
structure Art2_10_Feiten where
  geschrift : Art2_8_Geschrift
  /-- Lid 1: het gegeven gaat over familierechtelijke betrekkingen, huwelijk of partnerschap. -/
  familierechtelijk : Bool
  /-- Lid 1: aannemelijk is dat een geschrift onder c of d kan worden verschaft. -/
  cOfDVerschafbaar : Bool := false
  /-- Lid 2: de Nederlandse openbare orde verzet zich tegen erkenning. -/
  strijdOpenbareOrde : Bool := false
  /-- Lid 3: aannemelijk is dat de gegevens onjuist zijn. -/
  aannemelijkOnjuist : Bool := false
  /-- Lid 4: de gegevens zijn zoveel mogelijk geverifieerd. -/
  geverifieerd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2.10: mag het gegeven aan het geschrift worden ontleend? Lid 2 geldt voor c, d, e (en
consulaire akten, lid 3 van art. 2.8, hier niet apart). -/
@[artikel "2.10"]
def art2_10_ontleenbaar (f : Art2_10_Feiten) : Bool :=
  let g := f.geschrift
  let lid1 := !(g == .verklaringOnderEed && f.familierechtelijk && f.cOfDVerschafbaar)
  let lid2 := !(g != .nlAkte && g != .nlUitspraak && f.strijdOpenbareOrde)
  let lid3 := !((g == .buitenlandsGeschrift || g == .verklaringOnderEed) && f.aannemelijkOnjuist)
  let lid4 := !(g == .verklaringOnderEed && !f.geverifieerd)
  lid1 && lid2 && lid3 && lid4

/-- Art. 2.10 lid 3 laat een buitenlandse akte (onder c) staan, ook als aannemelijk is dat zij
onjuist is; alleen d en e worden dan geweigerd. -/
theorem art2_10_lid3_nietVoorAkten :
    art2_10_ontleenbaar { geschrift := .buitenlandseAkte, familierechtelijk := false,
                          aannemelijkOnjuist := true } = true := rfl

/-- **Een verklaring onder eed is het zwakste bewijs.** Zij moet zijn nagetrokken, en voor familie en huwelijk telt zij niet als er een echt geschrift te krijgen
is. Strijd met de openbare orde, zoals bij een kindhuwelijk, houdt elk buitenlands stuk tegen, maar geen Nederlandse akte of uitspraak. -/
theorem art2_10_eedEnOpenbareOrde (f : Bool) :
    let e : Art2_10_Feiten := { geschrift := .verklaringOnderEed, familierechtelijk := f, geverifieerd := true }
    art2_10_ontleenbaar e = true ∧ art2_10_ontleenbaar { e with geverifieerd := false } = false ∧
    art2_10_ontleenbaar { e with cOfDVerschafbaar := true } = !f ∧ art2_10_ontleenbaar { e with aannemelijkOnjuist := true } = false ∧
    art2_10_ontleenbaar { e with geschrift := .buitenlandsGeschrift, aannemelijkOnjuist := true } = false ∧
    art2_10_ontleenbaar { e with geschrift := .buitenlandsGeschrift, geverifieerd := false, cOfDVerschafbaar := true } = true ∧
    art2_10_ontleenbaar { e with geschrift := .buitenlandseAkte, strijdOpenbareOrde := true } = false ∧
    art2_10_ontleenbaar { e with geschrift := .nlAkte, strijdOpenbareOrde := true } = true ∧
    art2_10_ontleenbaar { e with geschrift := .nlUitspraak, strijdOpenbareOrde := true } = true := by cases f <;> decide

/-- Art. 2.11: geen gegevens over een kind dat bij de inschrijving van de ouder al overleden was
en zelf geen ingeschrevene is, behalve op verzoek van de ouder (art. 2.56a). -/
@[artikel "2.11"]
def art2_11_kindOpnemen (kindOverledenBijInschrijving kindIngeschreven verzoekArt2_56a : Bool) :
    Bool :=
  !kindOverledenBijInschrijving || kindIngeschreven || verzoekArt2_56a

/-- **Een kind dat vóór de komst naar Nederland overleed, staat er niet in, tenzij de ouder erom vraagt.** Een kind dat zelf is ingeschreven of nog leefde wel. -/
theorem art2_11_overledenKind : art2_11_kindOpnemen true false false = false ∧ art2_11_kindOpnemen true false true = true ∧
    art2_11_kindOpnemen true true false = true ∧ art2_11_kindOpnemen false false false = true := by decide

/-- Art. 2.12: van wie advies wordt ingewonnen bij gerede twijfel. -/
@[artikel "2.12"]
inductive Art2_12_Adviseur where
  | ambtenaarBurgerlijkeStand
  | commissieBurgerlijkeStaatEnNationaliteit
  deriving DecidableEq, Repr

/-- Art. 2.12: bij gerede twijfel eerst de ambtenaar van de burgerlijke stand (lid 1); blijft de
twijfel of wil het college afwijken, ook de Commissie (lid 2). -/
@[artikel "2.12"]
def art2_12_adviseurs (geredeTwijfel twijfelBlijftOfAfwijken : Bool) : List Art2_12_Adviseur :=
  if !geredeTwijfel then []
  else if twijfelBlijftOfAfwijken then [.ambtenaarBurgerlijkeStand, .commissieBurgerlijkeStaatEnNationaliteit]
  else [.ambtenaarBurgerlijkeStand]

/-- **De Commissie komt nooit als eerste.** Zij adviseert alleen als de ambtenaar van de burgerlijke stand dat al deed, en alleen bij twijfel. -/
theorem art2_12_volgorde (g t : Bool) : ((art2_12_adviseurs g t).contains .commissieBurgerlijkeStaatEnNationaliteit = (g && t)) ∧
    (art2_12_adviseurs g t).head? = if g then some .ambtenaarBurgerlijkeStand else none := by cases g <;> cases t <;> decide

/-! ## Art. 2.13–2.17: curatele, gezag, nationaliteit en verblijfsrecht -/

/-- De bron van een gegeven (art. 2.13–2.17, 2.24). -/
inductive Bron where
  | curateleEnBewindregister
  | gezagsregister
  /-- Art. 2.14: Rijkswet op het Nederlanderschap en verdragen. -/
  | nationaliteitsrecht
  /-- Art. 2.14 lid 6: Wet betreffende de positie van Molukkers. -/
  | wetPositieMolukkers
  /-- Art. 2.15 lid 4: Wet vaststellingsprocedure staatloosheid. -/
  | vaststellingStaatloosheid
  | mededelingMinisterJenV
  | persoonslijstMoeder
  | aangifte
  | ambtshalve
  | persoonslijstVerwant
  deriving DecidableEq, Repr

/-- Art. 2.13: curatele uit het curatele- en bewindregister (lid 1), gezag uit het
gezagsregister (lid 2). -/
@[artikel "2.13"]
def art2_13_bron : Art2_7_AlgemeenGegeven → Option Bron
  | .curatele => some .curateleEnBewindregister
  | .gezag => some .gezagsregister
  | _ => none

/-- Art. 2.15 lid 3: kan de nationaliteit niet worden vastgesteld, dan wordt dát opgenomen. -/
@[artikel "2.15" 3]
inductive Art2_15_Nationaliteit where
  | vreemd (land : String)
  | onbekend
  /-- Lid 3, tweede zin: de rechter heeft vastgesteld dat betrokkene geen Nederlander is. -/
  | geenNederlanderVolgensRechter
  /-- Lid 4: staatloos. -/
  | staatloos
  deriving DecidableEq, Repr

/-- Art. 2.7 lid 1 onder a, 5°: naast het Nederlanderschap (of de behandeling als Nederlander)
wordt geen vreemde nationaliteit opgenomen. -/
@[artikel "2.7" 1]
def art2_7_nationaliteitenOpnemen (nederlander : Bool) (vreemd : List String) : List String :=
  if nederlander then [] else vreemd

/-- Art. 2.17: bij inschrijving van een vreemdeling worden geboortedatum en nationaliteit die
niet volgens art. 2.8 en 2.15 kunnen worden opgenomen, ontleend aan een mededeling van de Minister
van JenV, voor zover die bij de toelating is vastgesteld. -/
@[artikel "2.17"]
def art2_17_bron (vreemdeling regulierVastTeStellen doorJenVVastgesteld : Bool) : Option Bron :=
  if vreemdeling && !regulierVastTeStellen && doorJenVVastgesteld then some .mededelingMinisterJenV
  else none

/-! ## Art. 2.18–2.23: verblijf, adres en vertrek -/

/-- Art. 2.18: bij inschrijving op de geboorteakte komt het adres van de persoonslijst van de
moeder en is de inschrijvingsdatum de geboortedatum. -/
@[artikel "2.18"]
def art2_18_inschrijvingsdatum (geboortedatum : Dag) : Dag := geboortedatum

/-- Art. 2.19 lid 4 en art. 2.21 lid 3: de opgenomen datum is de dag waarop de aangifte is
ontvangen, of bij ambtshalve opneming de dag van de schriftelijke mededeling van het voornemen. -/
@[artikel "2.19" 4]
def art2_19_datum (aangifteOntvangen : Option Dag) (mededelingVoornemen : Dag) : Dag :=
  aangifteOntvangen.getD mededelingVoornemen

/-- Bevinding: wie zich op tijd meldt (art. 2.38: binnen vijf dagen), krijgt toch de
ontvangstdatum en niet de werkelijke aanvang van het verblijf als datum. Bij adreswijziging
(art. 2.20 lid 3 onder a) telt bij tijdige aangifte wél de opgegeven datum. -/
theorem art2_19_ontvangstdatum (aanvang ontvangst : Dag) :
    art2_19_datum (some ontvangst) aanvang = ontvangst := rfl

/-- Art. 2.20 lid 3: de datum van adreswijziging. -/
@[artikel "2.20" 3]
def art2_20_lid3_datum (aangifte : Option (Dag × Bool)) (opgegeven mededelingVoornemen : Dag) :
    Dag :=
  match aangifte with
  | some (_, true) => opgegeven          -- a: tijdige aangifte, de opgegeven datum
  | some (ontvangen, false) => ontvangen -- b: de dag van ontvangst
  | none => mededelingVoornemen          -- c: ambtshalve

/-- Art. 2.20 lid 1: het adres uit de aangifte, tenzij aannemelijk is dat het onjuist is. -/
@[artikel "2.20" 1]
def art2_20_lid1_ontlenen (aannemelijkOnjuist identiteitVastgesteld : Bool) : Bool :=
  !aannemelijkOnjuist && identiteitVastgesteld

/-- **Een ongeloofwaardig adres neemt het college niet over**, en zonder vaststaande identiteit ook geen geloofwaardig adres. -/
theorem art2_20_schijnadres (i : Bool) : art2_20_lid1_ontlenen true i = false ∧ art2_20_lid1_ontlenen false i = i := by cases i <;> decide

/-- Art. 2.21 lid 1 (en art. 2.43 lid 1): de vertrekdrempel: naar redelijke verwachting
gedurende een jaar ten minste twee derde van de tijd buiten Nederland. -/
@[artikel "2.21" 1]
def art2_21_vertrekdrempel (p : Perioden) (dagenBuitenland : Nat) : Bool :=
  tenMinsteTweeDerde dagenBuitenland p.jaar

/-- Wie een half jaar op reis gaat, hoeft geen vertrek te melden: een half jaar is minder dan
twee derde van een jaar. -/
theorem art2_21_halfJaarGeenVertrek : art2_21_vertrekdrempel {} 183 = false := by decide

/-- Bevinding: tussen de drempels zit een gat. Wie een jaar lang 60% van de tijd in het
buitenland verblijft, hoeft geen vertrek te melden, terwijl een nieuwkomer met dat
verblijfspatroon (40% in Nederland) niet onder de inschrijvingsdrempel van art. 2.4 valt. Wie al
ingezetene is, blijft dat dus bij een verblijf dat voor inschrijving niet genoeg was. -/
theorem art2_21_art2_4_asymmetrie :
    art2_21_vertrekdrempel {} 219 = false ∧ art2_4_verblijfsdrempel {} 73 = false := by decide

/-- Art. 2.21 lid 5: bij vertrek naar Aruba, Curaçao, Sint Maarten of een openbaar lichaam krijgt
de ingezetene kosteloos een verhuisbericht. -/
@[artikel "2.21" 5]
def art2_21_lid5_verhuisbericht (bestemming : Option CaribischGebied) : Bool :=
  bestemming.isSome

/-- **Het verhuisbericht bij vertrek is hetzelfde papier dat bij terugkomst nodig is.** Wie naar Saba gaat krijgt het mee (art. 2.21 lid 5), en wie van Saba komt
wordt zonder dat bericht niet ingeschreven (art. 2.5). Wie naar België gaat krijgt niets. -/
theorem art2_21_art2_5 (g : CaribischGebied) : art2_21_lid5_verhuisbericht (some g) = true ∧
    art2_5_inschrijvingMogelijk true false false = false ∧ art2_21_lid5_verhuisbericht none = false := by cases g <;> decide

/-- Feiten bij art. 2.22 (vertrek onbekend waarheen). -/
@[artikel "2.22"]
structure Art2_22_Feiten where
  nietBereikbaar : Bool
  geenAangifte : Bool
  /-- Na gedegen onderzoek zijn geen gegevens over verblijf of vertrek te achterhalen. -/
  gedegenOnderzoekZonderResultaat : Bool
  deriving DecidableEq, Repr

/-- Art. 2.22 lid 1: ambtshalve opneming van vertrek. -/
@[artikel "2.22" 1]
def art2_22_ambtshalveVertrek (f : Art2_22_Feiten) : Bool :=
  f.nietBereikbaar && f.geenAangifte && f.gedegenOnderzoekZonderResultaat

/-- Art. 2.22 lid 2: de vertrekdatum is de dag van bekendmaking van het voornemen. -/
@[artikel "2.22" 2]
def art2_22_lid2_datum (bekendmakingVoornemen : Dag) : Dag := bekendmakingVoornemen

/-- **Iemand die onvindbaar is, wordt pas uitgeschreven na echt onderzoek.** Is hij bereikbaar, of heeft hij zelf iets gemeld, dan kan het niet. -/
theorem art2_22_onderzoekNodig : art2_22_ambtshalveVertrek ⟨true, true, true⟩ = true ∧ art2_22_ambtshalveVertrek ⟨true, true, false⟩ = false ∧
    art2_22_ambtshalveVertrek ⟨true, false, true⟩ = false ∧ art2_22_ambtshalveVertrek ⟨false, true, true⟩ = false := by decide

/-- **Welke datum er komt te staan, hangt af van wie het meldt.** Bij een geboorte is het de geboortedag. Bij een aangifte die te laat is, en bij opneming door
het college zelf, loopt de datum achter op wat er echt gebeurde. -/
theorem art2_18_tot_2_22_datum (gebeurd ontvangen voornemen : Dag) :
    art2_18_inschrijvingsdatum gebeurd = gebeurd ∧ art2_20_lid3_datum (some (ontvangen, true)) gebeurd voornemen = gebeurd ∧
    art2_20_lid3_datum (some (ontvangen, false)) gebeurd voornemen = art2_19_datum (some ontvangen) voornemen ∧
    art2_20_lid3_datum none gebeurd voornemen = art2_19_datum none voornemen ∧ art2_19_datum none voornemen = art2_22_lid2_datum voornemen :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Art. 2.23: welk briefadres wordt opgenomen. -/
@[artikel "2.23"]
inductive Art2_23_Briefadres where
  /-- Lid 1: op aangifte. -/
  | opAangifte
  /-- Lid 3: het adres van een instemmende briefadresgever. -/
  | briefadresgever
  /-- Lid 3: een adres van de gemeente. -/
  | gemeentehuis
  deriving DecidableEq, Repr

/-- Art. 2.23: een briefadres wordt opgenomen als het woonadres ontbreekt of art. 2.40/2.41
geldt; ambtshalve alleen bij ontbrekend woonadres zonder aangifte. -/
@[artikel "2.23"]
def art2_23_briefadres (woonadresOntbreekt art2_40of2_41 aangifteBriefadres
    briefadresgeverStemtIn : Bool) : Option Art2_23_Briefadres :=
  if (woonadresOntbreekt || art2_40of2_41) && aangifteBriefadres then some .opAangifte
  else if woonadresOntbreekt then
    some (if briefadresgeverStemtIn then .briefadresgever else .gemeentehuis)
  else none

/-- Wie geen woonadres heeft, krijgt altijd een adres: zo nodig dat van de gemeente. Daardoor
heeft iedere ingezetene een adres (art. 1.1 onder f). -/
theorem art2_23_altijdAdres (a b : Bool) :
    (art2_23_briefadres true false a b).isSome = true := by
  cases a <;> cases b <;> rfl

/-- **Met een gewoon huis is een briefadres niet mogelijk**, tenzij iemand in een aangewezen instelling woont of gevaar loopt; dan moet hij er zelf om vragen.
Het adres van de gemeente is het laatste redmiddel. -/
theorem art2_23_metWoonadres (a b : Bool) : art2_23_briefadres false false a b = none ∧
    art2_23_briefadres false true a b = (if a then some .opAangifte else none) ∧ art2_23_briefadres true false true b = some .opAangifte ∧
    art2_23_briefadres true false false true = some .briefadresgever ∧ art2_23_briefadres true false false false = some .gemeentehuis := by
  cases a <;> cases b <;> decide

/-! ## Art. 2.24–2.26 -/

/-- Art. 2.24 lid 1: het BSN wordt opgenomen vóór de eerste verstrekking. -/
@[artikel "2.24" 1]
def art2_24_bsnTijdig (bsnOpgenomen : Bool) (eersteVerstrekking : Bool) : Bool :=
  !eersteVerstrekking || bsnOpgenomen

/-- **Zonder burgerservicenummer gaan er geen gegevens de deur uit.** -/
theorem art2_24_eerstBsn : art2_24_bsnTijdig false true = false ∧ art2_24_bsnTijdig true true = true ∧ art2_24_bsnTijdig false false = true := by decide

/-- Art. 2.25: waarop de opneming van het naamgebruik berust. -/
@[artikel "2.25"]
inductive Art2_25_Grondslag where
  /-- Schriftelijk verzoek van de ingeschrevene. `band` en `ontnomen` bepalen of die krachtens art. 1:9 BW
  bevoegd is. -/
  | verzoek (schriftelijk : Bool) (band : BurgerlijkWetboek.Art1_9_Band) (ontnomen : Bool)
  /-- Een rechterlijke uitspraak als bedoeld in art. 1:9 BW, die de bevoegdheid ontneemt. -/
  | uitspraak
  deriving DecidableEq, Repr

/-- Art. 2.25 (en art. 2.56): gegevens over geslachtsnaamgebruik worden opgenomen op schriftelijk verzoek van
de krachtens art. 1:9 BW bevoegde ingeschrevene, of op grond van een uitspraak daarover. -/
@[artikel "2.25"]
def art2_25_opnemen : Art2_25_Grondslag → Bool
  | .verzoek schriftelijk band ontnomen => schriftelijk && BurgerlijkWetboek.art1_9_bevoegd band ontnomen
  | .uitspraak => true

/-- **Na een scheiding kan de naam van de ex-partner worden opgenomen, maar niet meer na een nieuw huwelijk.** Een mondeling verzoek is niet genoeg. -/
theorem art2_25_naamVanEx : art2_25_opnemen .uitspraak = true ∧
    art2_25_opnemen (.verzoek false (.geeindigd (.echtscheiding true) false) false) = false ∧ art2_25_opnemen (.verzoek true (.geeindigd (.echtscheiding true) false) false) = true ∧
    art2_25_opnemen (.verzoek true (.geeindigd (.echtscheiding true) true) false) = false := by decide

/-- Art. 2.26 (en art. 2.76): waarover een aantekening wordt geplaatst. -/
@[artikel "2.26"]
inductive Aantekening where
  | onjuist
  | strijdOpenbareOrde
  | onderzoek
  | geenIngezeteneMeer
  /-- Art. 2.59 en 2.81 lid 2: geheimhouding (beperking van verstrekking aan derden). -/
  | verstrekkingsbeperking
  deriving DecidableEq, Repr

/-- Art. 2.26: strijd met de openbare orde kan alleen bij een gegeven over de burgerlijke staat. -/
@[artikel "2.26"]
def art2_26_aantekeningMogelijk (a : Aantekening) (g : Art2_7_AlgemeenGegeven) : Bool :=
  match a with
  | .strijdOpenbareOrde => g == .burgerlijkeStaat
  | .verstrekkingsbeperking => false
  | _ => true

/-- **In strijd met de openbare orde kan een huwelijk zijn, geen adres.** Onjuist kan elk gegeven zijn. -/
theorem art2_26_openbareOrde (g : Art2_7_AlgemeenGegeven) : (art2_26_aantekeningMogelijk .strijdOpenbareOrde g = true ↔ g = .burgerlijkeStaat) ∧
    art2_26_aantekeningMogelijk .onjuist g = true ∧ art2_26_aantekeningMogelijk .onderzoek g = true ∧
    art2_26_aantekeningMogelijk .verstrekkingsbeperking g = false := by cases g <;> decide

/-! ## Art. 2.14 en 2.16: bronnen voor Nederlanderschap en verblijfsrecht -/

/-- Art. 2.14: waaraan het gegeven over het Nederlanderschap wordt ontleend. -/
@[artikel "2.14"]
inductive Art2_14_Bron where
  /-- Lid 2: akten in het register van art. 22 lid 1 RWN (of een afschrift uit het register van
  lid 2). -/
  | registerRWN
  /-- Lid 3: bevestiging of uittreksel uitgereikt in de eigen gemeente, of een verklaring van
  afstand daar; of de mededeling van de burgemeester van een andere gemeente. -/
  | uitreikingOfMededelingGemeente
  /-- Lid 4: een Nederlandse uitspraak in kracht van gewijsde (art. 17 RWN). -/
  | uitspraakNederland
  /-- Lid 5: een uitspraak van het Gemeenschappelijk Hof van Justitie (art. 17 RWN). -/
  | uitspraakGemeenschappelijkHof
  /-- Lid 6: behandeling als Nederlander op grond van de Wet betreffende de positie van
  Molukkers. -/
  | wetMolukkers
  deriving DecidableEq, Repr

/-- Art. 2.14 lid 3, laatste zin: bij verkrijging of verlening gaat de uitreiking in de gemeente
voor op het register van lid 2. -/
@[artikel "2.14" 3]
def art2_14_bron (registerAkte uitreikingInGemeente : Bool) : Option Art2_14_Bron :=
  if uitreikingInGemeente then some .uitreikingOfMededelingGemeente
  else if registerAkte then some .registerRWN
  else none

/-- Art. 2.16: gegevens over het verblijfsrecht komen uit mededelingen van de Minister van JenV. -/
@[artikel "2.16"]
def art2_16_bron : Bron := .mededelingMinisterJenV

/-- **De geboortedatum uit de asielprocedure telt alleen als er niets beters is.** Kan het college haar zelf vaststellen, of heeft de minister haar niet
vastgesteld, dan komt zij niet van hem. Zijn mededeling over het verblijfsrecht volgt het college altijd (art. 2.16). -/
theorem art2_17_laatsteRedmiddel (r m : Bool) : art2_17_bron true r m = (if !r && m then some art2_16_bron else none) ∧
    art2_17_bron false r m = none ∧ art2_13_bron .curatele = some .curateleEnBewindregister ∧ art2_13_bron .gezag = some .gezagsregister ∧
    art2_13_bron .nationaliteit = none := by cases r <;> cases m <;> decide

end Wetgeving.WetBasisregistratiePersonen
