import Basis.Verwijzing
import Wetgeving.Rijk.WetBasisregistratiePersonen.H02.Burger
import Wetgeving.Rijk.WetBasisregistratiePersonen.H02.Mededelingen

/-!
# Wet BRP, hoofdstuk 2, afdeling 2: niet-ingezetenen (art. 2.62–2.81)

Bron: BWBR0033715, toestand 1 oktober 2026 (zie `H01/Algemeen.lean`).

Onze Minister houdt de gegevens over niet-ingezetenen bij (art. 1.4 lid 2), via
inschrijfvoorzieningen (RNI-loketten, art. 2.64). Gegevens komen van de betrokkene zelf, van
aangewezen bestuursorganen (art. 2.65) of van de burgerlijke stand (overlijden).
-/

namespace Wetgeving.WetBasisregistratiePersonen

/-! ## § 1. Art. 2.62–2.65: algemeen -/

/-- Art. 2.63 lid 1: afdeling 2 geldt voor wie niet als ingezetene of als ingezetene van een openbaar lichaam is ingeschreven, behalve
wie dat bij zijn overlijden was. De laatste twee feiten gaan over een openbaar lichaam. -/
@[artikel "2.63" 1]
def art2_63_vanToepassing (alsIngezeteneIngeschreven ingezeteneBijOverlijden olIngeschreven olBijOverlijden : Bool) : Bool :=
  !(alsIngezeteneIngeschreven || olIngeschreven) && !(ingezeteneBijOverlijden || olBijOverlijden)

/-- Art. 2.63 lid 3 en 4: wordt de ingeschrevene ingezetene, dan worden de gegevens opnieuw
vastgesteld volgens afdeling 1, behalve het tijdelijk verblijfsadres en de contactgegevens. -/
@[artikel "2.63"]
def art2_63_opnieuwVastTeStellen (tijdelijkVerblijfsadresOfContact : Bool) : Bool :=
  !tijdelijkVerblijfsadresOfContact

/-- Art. 2.64: er zijn voorzieningen in Nederland en in ten minste een van de openbare lichamen. -/
@[artikel "2.64"]
def art2_64_plaatsen (inNederland : Bool) (caribisch : List CaribischGebied) : Bool :=
  inNederland && caribisch.any CaribischGebied.openbaarLichaam

/-- Een loket op Curaçao is niet genoeg: dat is een land, geen openbaar lichaam. -/
theorem art2_64_curacao : art2_64_plaatsen true [.curacao] = false ∧ art2_64_plaatsen true [.curacao, .bonaire] = true := by decide

/-- Art. 2.64: waarvoor die voorzieningen er zijn. -/
@[artikel "2.64"]
inductive Art2_64_Inschrijfvoorziening where
  | inschrijven
  | verzoekenIndienen
  deriving DecidableEq, Repr

/-- Art. 2.65: een aangewezen bestuursorgaan mag om inschrijving verzoeken (art. 2.68) of een
opgave doen (art. 2.70 lid 3 onder a), voor de taken en gevallen waarvoor de AMvB het aanwijst
(art. 2.62). -/
@[artikel "2.65"]
structure Art2_65_Aanwijzing where
  taken : List String
  /-- Geen beperking tot gevallen als `none`. -/
  gevallen : Option (List String) := none
  deriving DecidableEq, Repr

/-- Art. 2.65 lid 1 en 2: wie kan worden aangewezen. Sinds 11 november 2025 ook een bestuursorgaan op Bonaire, Sint Eustatius of Saba. -/
@[artikel "2.65" 1, artikel "2.65" 2]
def art2_65_aanwijsbaar (bestuursorgaan bestuursorgaanBES : Bool) : Bool := bestuursorgaan || bestuursorgaanBES

/-- **Een orgaan op Bonaire kan worden aangewezen, een bedrijf niet.** -/
theorem art2_65_wie : art2_65_aanwijsbaar false true = true ∧ art2_65_aanwijsbaar true false = true ∧ art2_65_aanwijsbaar false false = false := by decide

vereist WetAdministratieveRechtspraakBES art "2" lid 1 voor art2_65_aanwijsbaar omdat "lid 2: wat daar een bestuursorgaan is"

def Art2_65_Aanwijzing.omvat (a : Art2_65_Aanwijzing) (taak geval : String) : Bool :=
  a.taken.contains taak && (a.gevallen.map (·.contains geval)).getD true

/-- **De aanwijzing geldt alleen voor de genoemde taak, en als er gevallen bij staan ook alleen daarvoor.** Een uitkeringsinstantie mag haar dus niet voor iets anders
gebruiken. -/
theorem art2_65_begrensd : let a : Art2_65_Aanwijzing := { taken := ["uitkering"], gevallen := some ["pensioen"] }
    a.omvat "uitkering" "pensioen" = true ∧ a.omvat "uitkering" "bijstand" = false ∧ a.omvat "opsporing" "pensioen" = false ∧
    ({ a with gevallen := none } : Art2_65_Aanwijzing).omvat "uitkering" "bijstand" = true := by decide

/-! ## § 2. Art. 2.66–2.68: de inschrijving -/

/-- Wie om inschrijving als niet-ingezetene verzoekt. -/
@[artikel "2.66"]
inductive Art2_66_Verzoeker where
  /-- Art. 2.67: de betrokkene zelf (of ouders voor kinderen onder 16). -/
  | betrokkene
  /-- Art. 2.68: een aangewezen bestuursorgaan. -/
  | bestuursorgaan
  deriving DecidableEq, Repr

/-- Feiten bij een verzoek om inschrijving. -/
@[artikel "2.66"]
structure Art2_66_Feiten where
  verzoeker : Art2_66_Verzoeker
  alIngeschreven : Bool := false
  /-- Art. 2.67 lid 2: de aangewezen bescheiden zijn overgelegd. -/
  bescheidenOvergelegd : Bool := true
  /-- Art. 2.67 lid 3: in persoon verschenen bij de inschrijfvoorziening, of een AMvB-uitzondering. -/
  inPersoonOfVrijgesteld : Bool := true
  /-- Art. 2.67 lid 4 en 2.68 lid 3. -/
  identiteitVastgesteld : Bool
  /-- Art. 2.67 lid 5 en 2.68 lid 4: betrokkene komt in aanmerking voor inschrijving als
  ingezetene. -/
  ingezeteneWaardig : Bool := false
  /-- Art. 2.67 lid 5: betrokkene komt in aanmerking voor inschrijving als ingezetene van een openbaar lichaam (afdeling 3). -/
  openbaarLichaamWaardig : Bool := false
  /-- Art. 2.68 lid 2: het bestuursorgaan verwerkt zelf gegevens over betrokkene voor zijn taak. -/
  eigenTaak : Bool := true
  deriving DecidableEq, Repr

/-- Art. 2.66–2.68: Onze Minister schrijft in. -/
@[artikel "2.66"]
def art2_66_inschrijven (f : Art2_66_Feiten) : Bool :=
  !f.alIngeschreven && f.identiteitVastgesteld && !f.ingezeteneWaardig &&
    match f.verzoeker with
    | .betrokkene => f.bescheidenOvergelegd && f.inPersoonOfVrijgesteld && !f.openbaarLichaamWaardig
    | .bestuursorgaan => f.eigenTaak

/-- Wie ingezetene moet worden, kan niet kiezen voor de RNI: afdeling 1 gaat voor. -/
theorem art2_67_lid5_ingezetenenNiet (f : Art2_66_Feiten) (h : f.ingezeteneWaardig = true) :
    art2_66_inschrijven f = false := by
  simp [art2_66_inschrijven, h]

/-- **Bevinding: een inwoner van Bonaire kan niet zelf als niet-ingezetene worden ingeschreven, maar een bestuursorgaan kan dat wel vragen.** Art. 2.67 lid 5
sluit sinds 11 november 2025 ook afdeling 3 uit. Art. 2.68 lid 4 is niet aangepast en noemt nog alleen afdeling 1. -/
theorem art2_68_lid4_afdeling3Ontbreekt :
    let f (v : Art2_66_Verzoeker) : Art2_66_Feiten := { verzoeker := v, identiteitVastgesteld := true, openbaarLichaamWaardig := true }
    art2_66_inschrijven (f .betrokkene) = false ∧ art2_66_inschrijven (f .bestuursorgaan) = true := by decide

/-- Bevinding: art. 2.68 eist niet dat de betrokkene in persoon verschijnt; het bestuursorgaan
moet alleen de identiteit "deugdelijk" vaststellen. Een inschrijving door een bestuursorgaan kan
dus zonder verschijning, een inschrijving op eigen verzoek (art. 2.67 lid 3) niet (behoudens een
AMvB-uitzondering). -/
theorem art2_68_zonderVerschijning :
    art2_66_inschrijven { verzoeker := .bestuursorgaan, inPersoonOfVrijgesteld := false,
                          identiteitVastgesteld := true } = true ∧
    art2_66_inschrijven { verzoeker := .betrokkene, inPersoonOfVrijgesteld := false,
                          identiteitVastgesteld := true } = false := by decide

/-- **Een seizoenwerker aan de balie heeft papieren en een vaststaande identiteit nodig, en niemand staat er twee keer in.** Een bestuursorgaan kan alleen vragen om wie het
zelf voor zijn taak kent. -/
theorem art2_66_voorwaarden :
    let f : Art2_66_Feiten := { verzoeker := .betrokkene, identiteitVastgesteld := true }
    art2_66_inschrijven f = true ∧ art2_66_inschrijven { f with bescheidenOvergelegd := false } = false ∧
    art2_66_inschrijven { f with identiteitVastgesteld := false } = false ∧ art2_66_inschrijven { f with alIngeschreven := true } = false ∧
    art2_66_inschrijven { f with verzoeker := .bestuursorgaan, eigenTaak := false } = false ∧
    art2_66_inschrijven { f with verzoeker := .bestuursorgaan, bescheidenOvergelegd := false } = true := by decide

/-! ## § 3. Art. 2.69–2.76: de opneming van persoonsgegevens -/

/-- Art. 2.69 lid 1 onder a: de algemene gegevens over een niet-ingezetene. -/
@[artikel "2.69" 1]
inductive Art2_69_AlgemeenGegeven where
  /-- 1°: naam, geboorte, geslacht en overlijden (geen ouders, huwelijk of kinderen). -/
  | burgerlijkeStaat
  | nationaliteit
  | verblijfsrecht
  /-- 4°: het woonadres (in het buitenland). -/
  | woonadres
  | burgerservicenummer
  | tijdelijkVerblijfsadres
  | contactgegevens
  deriving DecidableEq, Repr

/-- Art. 2.69 lid 1 onder b: de administratieve gegevens. -/
@[artikel "2.69" 1]
inductive Art2_69_AdministratiefGegeven where
  | inschrijving
  | nietIngezetenschap
  | opgaveOfVerzoek
  | bron
  | onjuistheidEnOnderzoek
  | verstrekkingsbeperking
  deriving DecidableEq, Repr

/-- Het overeenkomstige algemene gegeven van art. 2.7, voor zover er een is. -/
def Art2_69_AlgemeenGegeven.alsArt2_7 : Art2_69_AlgemeenGegeven → Option Art2_7_AlgemeenGegeven
  | .burgerlijkeStaat => some .burgerlijkeStaat
  | .nationaliteit => some .nationaliteit
  | .verblijfsrecht => some .verblijfsrecht
  | .woonadres => some .adresEnVerblijf
  | .burgerservicenummer => some .burgerservicenummer
  | .tijdelijkVerblijfsadres | .contactgegevens => none

/-- Tijdelijk verblijfsadres en contactgegevens bestaan alleen bij niet-ingezetenen. Dat zijn
precies de gegevens die art. 2.63 lid 4 niet opnieuw vaststelt. -/
theorem art2_69_alleenNietIngezetenen (g : Art2_69_AlgemeenGegeven) :
    g.alsArt2_7 = none ↔ (g = .tijdelijkVerblijfsadres ∨ g = .contactgegevens) := by
  cases g <;> simp [Art2_69_AlgemeenGegeven.alsArt2_7]

/-- **Opnieuw vastgesteld wordt precies wat ook bij een ingezetene in de registratie staat** (art. 2.63 lid 3 en 4). -/
theorem art2_63_art2_7 (g : Art2_69_AlgemeenGegeven) :
    art2_63_opnieuwVastTeStellen (g == .tijdelijkVerblijfsadres || g == .contactgegevens) = g.alsArt2_7.isSome := by cases g <;> rfl

/-- Art. 2.70: de herkomst van een algemeen gegeven over een niet-ingezetene. -/
@[artikel "2.70"]
inductive Art2_70_Herkomst where
  /-- Lid 1: het BSN, overeenkomstig art. 2.24. -/
  | bsn
  /-- Lid 2: bij inschrijving op eigen verzoek, de bij AMvB aangewezen gegevens. -/
  | inschrijvingOpVerzoek
  /-- Lid 3 onder a: een opgave van een aangewezen bestuursorgaan. -/
  | opgaveBestuursorgaan
  /-- Lid 3 onder b: op verzoek van de ingeschrevene. -/
  | verzoekIngeschrevene
  /-- Lid 3 onder c: mededeling van overlijden door de burgerlijke stand. -/
  | overlijdenBurgerlijkeStand
  deriving DecidableEq, Repr

/-- Art. 2.71: wie art. 2.72–2.75a toepast: het bestuursorgaan bij een eigen opgave (lid 1),
anders Onze Minister (lid 3). -/
@[artikel "2.71"]
def art2_71_toetser : Art2_70_Herkomst → Orgaan
  | .opgaveBestuursorgaan => .aangewezenBestuursorgaan
  | _ => .onzeMinister

/-- **Alleen wat een bestuursorgaan zelf opgeeft, toetst het ook zelf.** Al het andere toetst Onze Minister. -/
theorem art2_71_wieToetst (h : Art2_70_Herkomst) : art2_71_toetser h = .aangewezenBestuursorgaan ↔ h = .opgaveBestuursorgaan := by cases h <;> decide

/-- Art. 2.71 lid 2: moet het bestuursorgaan krachtens wet, verdrag of besluit van een
volkenrechtelijke organisatie gegevens ontlenen aan een buitenlandse opgave, dan doet het dat. -/
@[artikel "2.71" 2]
def art2_71_lid2_buitenlandseOpgave (verplichtDoorWetOfVerdrag : Bool) : Bool :=
  verplichtDoorWetOfVerdrag

/-- Art. 2.72–2.75a: volgens welke regels een gegeven wordt vastgesteld. -/
@[artikel "2.72"]
inductive Art2_72_Regel where
  /-- Art. 2.72: art. 2.8 en 2.10. -/
  | art2_8_en_2_10
  /-- Art. 2.73: art. 2.14 en 2.15. -/
  | art2_14_en_2_15
  /-- Art. 2.74: de gegevens van de Minister van JenV. -/
  | gegevensJenV
  /-- Art. 2.75 en 2.75a: de opgave van de ingeschrevene. -/
  | opgaveIngeschrevene
  /-- Art. 2.70 lid 1 en 2.24. -/
  | art2_24
  deriving DecidableEq, Repr

@[artikel "2.72"]
def art2_72_regel : Art2_69_AlgemeenGegeven → Art2_72_Regel
  | .burgerlijkeStaat => .art2_8_en_2_10
  | .nationaliteit => .art2_14_en_2_15
  | .verblijfsrecht => .gegevensJenV
  | .woonadres | .tijdelijkVerblijfsadres | .contactgegevens => .opgaveIngeschrevene
  | .burgerservicenummer => .art2_24

/-- Bevinding: art. 2.72 verwijst naar art. 2.8 en 2.10, niet naar art. 2.9 (verklaring bij een
huwelijk met een vreemdeling) of 2.12 (advies bij twijfel). Dat past: art. 2.69 kent geen gegevens
over huwelijk. Maar art. 2.10 lid 1 (familierechtelijke betrekkingen) heeft bij niet-ingezetenen
dan ook geen onderwerp. Ook curatele, gezag en een overleden kind komen bij niet-ingezetenen niet
voor. -/
theorem art2_69_geenCurateleGezagOfKind (g : Art2_69_AlgemeenGegeven) :
    g.alsArt2_7 ≠ some .curatele ∧ g.alsArt2_7 ≠ some .gezag ∧
    g.alsArt2_7 ≠ some .overledenKind := by
  cases g <;> simp [Art2_69_AlgemeenGegeven.alsArt2_7]

/-- Art. 2.75: woonadres en tijdelijk verblijfsadres. Uit de opgave, tenzij aannemelijk onjuist
(lid 2); zonder (bruikbare) opgave kunnen zij ambtshalve worden vastgesteld (lid 3). -/
@[artikel "2.75"]
inductive Art2_75_Vaststelling where
  | uitOpgave
  | ambtshalveMogelijk
  deriving DecidableEq, Repr

@[artikel "2.75"]
def art2_75_vaststelling (opgaveGedaan aannemelijkOnjuist : Bool) : Art2_75_Vaststelling :=
  if opgaveGedaan && !aannemelijkOnjuist then .uitOpgave else .ambtshalveMogelijk

/-- Art. 2.75a: contactgegevens alleen uit de opgave, niet ambtshalve. -/
@[artikel "2.75a"]
def art2_75a_opnemen (opgaveGedaan aannemelijkOnjuist : Bool) : Bool :=
  opgaveGedaan && !aannemelijkOnjuist

/-- Contactgegevens worden nooit ambtshalve vastgesteld, een adres wel. -/
theorem art2_75a_nietAmbtshalve :
    art2_75a_opnemen false false = false ∧
    art2_75_vaststelling false false = .ambtshalveMogelijk := ⟨rfl, rfl⟩

/-- **Een ongeloofwaardige opgave telt nergens**, maar alleen het adres kan de minister dan zelf invullen; een telefoonnummer blijft leeg. -/
theorem art2_75_ongeloofwaardig (o : Bool) : art2_75a_opnemen o true = false ∧ art2_75_vaststelling o true = .ambtshalveMogelijk ∧
    art2_75a_opnemen true false = true ∧ art2_75_vaststelling true false = .uitOpgave := by cases o <;> decide

/-! ## § 4. Art. 2.77–2.81: overige bepalingen -/

/-- Art. 2.78 lid 1: een aangewezen bestuursorgaan doet opgave alleen over gegevens die het zelf
voor zijn taak verwerkt; krijgt het zulke gegevens, dan moet het opgave doen. -/
@[artikel "2.78" 1]
def art2_78_lid1_opgaveplicht (eigenTaak kanLeidenTotBijhouding : Bool) : Bool :=
  eigenTaak && kanLeidenTotBijhouding

/-- **Een bestuursorgaan meldt niet wat het toevallig hoort.** Alleen over gegevens uit de eigen taak die iets veranderen aan de registratie. -/
theorem art2_78_toevallig : art2_78_lid1_opgaveplicht false true = false ∧ art2_78_lid1_opgaveplicht true false = false ∧
    art2_78_lid1_opgaveplicht true true = true := by decide

/-- Art. 2.78 lid 3: de ambtenaar van de burgerlijke stand meldt het overlijden terstond aan Onze
Minister. -/
@[artikel "2.78" 3]
def art2_78_lid3_spoed : Spoed := .terstond

/-- Art. 2.79 lid 1 en 3: verzoeken aan Onze Minister gaan via een inschrijfvoorziening; rechten
mogen alleen worden geheven voor handelingen die niet kosteloos moeten zijn. -/
@[artikel "2.79"]
def art2_79_rechtenToegestaan (kosteloosVoorgeschreven : Bool) : Bool := !kosteloosVoorgeschreven

/-- Art. 2.80: op verzoek van Onze Minister is de betrokkene verplicht een identiteitsdocument
over te leggen (art. 1 Wet op de identificatieplicht). De plicht is nageleefd. -/
@[artikel "2.80"]
def art2_80_documentplicht (verzocht : Bool)
    (overgelegd : Option WetOpDeIdentificatieplicht.Document) : Bool :=
  !verzocht || overgelegd.any WetOpDeIdentificatieplicht.art1_identiteitsbewijs

/-- **Wie geen document laat zien, voldoet niet, maar alleen als Onze Minister erom vroeg.** -/
theorem art2_80_zonderDocument (v : Bool) : art2_80_documentplicht v none = !v := by cases v <;> rfl

/-- Art. 2.81 lid 3: de bepalingen over de rechten van de burger die voor niet-ingezetenen van
overeenkomstige toepassing zijn, met Onze Minister in plaats van het college. -/
@[artikel "2.81" 3]
def art2_81_lid3_overeenkomstig : List String :=
  ["2.54 lid 2", "2.54 lid 3", "2.55", "2.56a lid 4", "2.57", "2.58", "2.58a", "2.60", "2.61"]

/-- Art. 2.81: het verzoek van een niet-ingezetene en de vraag of het bestaat. Art. 2.56 (naam-
gebruik) en art. 2.56a lid 1 (opneming van een overleden kind) gelden niet: art. 2.69 kent die
gegevens niet. -/
@[artikel "2.81"]
def art2_81_verzoekMogelijk : Art2_53_Verzoek → Bool
  | .naamgebruik => false
  | .overledenKind => true   -- alleen verwijdering (art. 2.56a lid 4)
  | _ => true

/-- Bevinding: art. 2.81 lid 3 verklaart art. 2.56a lid 4 (verwijdering van gegevens over een
levenloos geboren kind) van overeenkomstige toepassing, maar art. 2.69 kent zulke gegevens niet en
art. 2.56a lid 1 (opneming) is niet van toepassing. Er valt dus niets te verwijderen, tenzij de
gegevens nog uit de tijd van het ingezetenschap stammen; maar dan blijft afdeling 1 gelden
(art. 2.1 lid 3 en 2.63 lid 2). -/
theorem art2_81_lid3_2_56a :
    art2_81_lid3_overeenkomstig.contains "2.56a lid 4" = true ∧
    (([Art2_69_AlgemeenGegeven.burgerlijkeStaat, .nationaliteit, .verblijfsrecht, .woonadres,
       .burgerservicenummer, .tijdelijkVerblijfsadres, .contactgegevens].filterMap
       Art2_69_AlgemeenGegeven.alsArt2_7).contains .overledenKind) = false := by decide

/-- Art. 2.81 lid 1: Onze Minister stelt binnen vier weken na inschrijving een overzicht van de
persoonslijst ter beschikking (art. 2.54 lid 1 voor ingezetenen). -/
@[artikel "2.81" 1]
def art2_81_lid1_uiterlijk (inschrijving : Dag) : Dag := inschrijving + weken 4

/-- Art. 2.81 lid 4: een inzageverzoek kan ook bij elke gemeente. -/
@[artikel "2.81" 4]
def art2_81_lid4_loket : Loket → Bool := fun _ => true

/-- **De rechten van iemand buiten Nederland zijn dezelfde, op het naamgebruik na.** Het overzicht komt binnen dezelfde vier weken (art. 2.54 en 2.81 lid 1), en inzage kan aan elk loket
(art. 2.53 en 2.81 lid 4). -/
theorem art2_81_zoalsIngezetene (d : Dag) (l : Loket) (v : Art2_53_Verzoek) : art2_81_lid1_uiterlijk d = art2_54_uiterlijk d ∧
    art2_81_lid4_loket l = art2_53_loketToegestaan .inzage l ∧ (art2_81_verzoekMogelijk v = true ↔ v ≠ .naamgebruik) := by
  cases l <;> cases v <;> exact ⟨rfl, rfl, by decide⟩

/-! ## Overige artikelen van afdeling 2 -/

/-- Art. 2.62: een aangewezen bestuursorgaan is een orgaan als bedoeld in art. 2.65, voor de taken
en gevallen van de aanwijzing. -/
@[artikel "2.62"]
def art2_62_aangewezen (a : Art2_65_Aanwijzing) (taak geval : String) : Bool := a.omvat taak geval

/-- Art. 2.73: nationaliteit volgens art. 2.14 en 2.15. -/
@[artikel "2.73"]
def art2_73_regel : Art2_72_Regel := art2_72_regel .nationaliteit

/-- Art. 2.74: verblijfsrecht uit de gegevens van de Minister van JenV. -/
@[artikel "2.74"]
def art2_74_regel : Art2_72_Regel := art2_72_regel .verblijfsrecht

theorem art2_73_74 : art2_73_regel = .art2_14_en_2_15 ∧ art2_74_regel = .gegevensJenV :=
  ⟨rfl, rfl⟩

/-- Art. 2.76: bij een niet-ingezetene dezelfde aantekeningen als bij art. 2.26. Het verschil:
art. 2.26 spreekt van een "beslissing" van het college, art. 2.76 van een "vaststelling" door Onze
Minister; dat laatste is via art. 2.81 lid 3 en art. 2.60 onder f toch een besluit. -/
@[artikel "2.76"]
def art2_76_aantekeningMogelijk (a : Aantekening) (g : Art2_69_AlgemeenGegeven) : Bool :=
  match a with
  | .strijdOpenbareOrde => g == .burgerlijkeStaat
  | .verstrekkingsbeperking => false
  | _ => true

/-- **Bij hetzelfde gegeven zijn dezelfde aantekeningen mogelijk**, of iemand nu in Nederland woont (art. 2.26) of niet (art. 2.76). -/
theorem art2_76_art2_26 (a : Aantekening) (g : Art2_69_AlgemeenGegeven) (g' : Art2_7_AlgemeenGegeven) (h : g.alsArt2_7 = some g') :
    art2_76_aantekeningMogelijk a g = art2_26_aantekeningMogelijk a g' := by
  cases g <;> simp [Art2_69_AlgemeenGegeven.alsArt2_7] at h <;> subst h <;> cases a <;> rfl

/-- Art. 2.77: de AMvB regelt hoe verzoeken (art. 2.68) en opgaven (art. 2.70 lid 3) worden
gedaan. -/
@[artikel "2.77"]
def art2_77_regelgever : Orgaan := .kroon

end Wetgeving.WetBasisregistratiePersonen
