import Wetgeving.Rijk.Telecommunicatiewet.H01.Nummer
import Wetgeving.Rijk.WetInlichtingenEnVeiligheidsdiensten2017.H03.Toestemming

/-!
# Wiv 2017: onderzoek van communicatie (art. 46–57)

Bron: zie `H01/Begrippen.lean`. Wie toestemming geeft en hoe lang staat in `Bevoegdheden.lean`, de extra eisen aan het
verzoek in `Inzet.lean` en de bewaartermijnen in `Bewaren.lean`.
-/

namespace Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017

/-- Art. 46 onder a en b: rond een communicatiedienst. -/
@[artikel "46"]
inductive Communicatierol where
  | aanbieder | gebruiker | geen
  deriving DecidableEq, Repr

/-- Wat iemand met een communicatiedienst doet. -/
@[artikel "46"]
structure Communicatiefeiten where
  /-- Onder a: beroeps- of bedrijfsmatig. -/
  beroepOfBedrijf : Bool := false
  /-- Onder a: laat gebruikers met een geautomatiseerd werk communiceren. -/
  laatCommuniceren : Bool := false
  /-- Onder a: verwerkt of slaat gegevens op voor zo'n dienst of zijn gebruikers. -/
  verwerktVoorDienst : Bool := false
  /-- Onder b: heeft een overeenkomst over het gebruik. -/
  overeenkomst : Bool := false
  /-- Onder b: maakt feitelijk gebruik. -/
  feitelijkGebruik : Bool := false
  deriving DecidableEq, Repr

/-- Art. 46 onder a: aanbieder. Anders dan in de Telecommunicatiewet hoeft de dienst niet openbaar te zijn. -/
@[artikel "46"]
def Communicatiefeiten.aanbieder (f : Communicatiefeiten) : Bool :=
  f.beroepOfBedrijf && (f.laatCommuniceren || f.verwerktVoorDienst)

/-- Art. 46 onder b: gebruiker. -/
@[artikel "46"]
def Communicatiefeiten.gebruiker (f : Communicatiefeiten) : Bool := f.overeenkomst || f.feitelijkGebruik

/-- **Ook een hostingbedrijf en een besloten bedrijfsnetwerk zijn aanbieder.** Een vrijwilliger die een mailserver voor
vrienden draait, is dat niet: "beroep of bedrijf" ontbreekt. -/
theorem art46_aanbieder :
    (Communicatiefeiten.aanbieder { beroepOfBedrijf := true, verwerktVoorDienst := true }) = true ∧
      (Communicatiefeiten.aanbieder { laatCommuniceren := true, verwerktVoorDienst := true }) = false ∧
      (Communicatiefeiten.gebruiker { feitelijkGebruik := true }) = true := by decide

/-- Art. 46 onder c en d: waaraan communicatie te herkennen is. Een technisch kenmerk is elk ander kenmerk dan een nummer. -/
@[artikel "46"]
inductive Kenmerk where
  | nummer | technischKenmerk
  deriving DecidableEq, Repr

/-- Art. 46 onder c en d: een nummer is wat art. 1.1 Telecommunicatiewet een nummer noemt; elk ander kenmerk dat bij het overbrengen van
communicatie wordt gebruikt, is een technisch kenmerk. -/
@[artikel "46"]
def Kenmerk.van (a : Telecommunicatiewet.Aanduiding) (gebruiktBijOverbrengen : Bool) : Option Kenmerk :=
  if a.nummer then some .nummer else if gebruiktBijOverbrengen then some .technischKenmerk else none

/-- **Wat bij communicatie wordt gebruikt, valt altijd onder een van de twee.** Een tap kan dus niet stuklopen op de vraag of een
kenmerk een nummer is. -/
theorem art46_altijdKenmerk (a : Telecommunicatiewet.Aanduiding) :
    (Kenmerk.van a true).isSome = true ∧ (Kenmerk.van a false = some .nummer ↔ a.nummer = true) := by
  cases h : a.nummer <;> simp [Kenmerk.van, h]

/-! ## Art. 47: gericht -/

/-- Wat bij het verzoek om een gerichte tap bekend is (art. 47 lid 3, 4 en 6). -/
@[artikel "47" 3]
structure Tapdoelwit where
  kenmerk : Option Kenmerk
  identiteitBekend : Bool
  deriving DecidableEq, Repr

/-- De voorwaarden bij de toestemming voor een gerichte tap. -/
@[artikel "47" 4, artikel "47" 6]
inductive Tapvoorwaarde where
  /-- Lid 4: pas tappen zodra nummer of kenmerk bekend is. -/
  | eerstKenmerk
  /-- Lid 6: de identiteit zo spoedig mogelijk aanvullen. -/
  | identiteitAanvullen
  deriving DecidableEq, Repr

@[artikel "47" 3, artikel "47" 4, artikel "47" 6]
def Tapdoelwit.voorwaarden (t : Tapdoelwit) : List Tapvoorwaarde :=
  (if t.kenmerk.isNone then [.eerstKenmerk] else []) ++ (if t.identiteitBekend then [] else [.identiteitAanvullen])

/-- Art. 47 lid 4: mag er al worden getapt? Een onbekende identiteit houdt de tap niet tegen, een onbekend nummer wel. -/
@[artikel "47" 4, artikel "47" 6]
def Tapdoelwit.tappenMag (t : Tapdoelwit) : Bool := !t.voorwaarden.contains .eerstKenmerk

/-- Art. 47 lid 4: een hulpmiddel om het nummer te vinden, bijvoorbeeld een IMSI-catcher, mag alleen als het nummer onbekend
is. -/
@[artikel "47" 4]
def Tapdoelwit.nummerZoekenMag (t : Tapdoelwit) : Bool := t.voorwaarden.contains .eerstKenmerk

/-- **Eerst het nummer, dan tappen**: tappen en zoeken naar het nummer sluiten elkaar uit. De identiteit mag wel later komen. -/
theorem art47_eerstNummer (t : Tapdoelwit) :
    t.tappenMag = !t.nummerZoekenMag ∧ (t.kenmerk.isSome = true → t.tappenMag = true) := by
  obtain ⟨k, i⟩ := t
  cases k <;> cases i <;> simp [Tapdoelwit.tappenMag, Tapdoelwit.nummerZoekenMag, Tapdoelwit.voorwaarden]

/-- Art. 47 lid 8: welke toestemmingsregel geldt voor telecommunicatie uit of naar andere landen. Zodra een aanbieder moet
meewerken, geldt de gewone regel van lid 2. -/
@[artikel "47" 2, artikel "47" 8]
def tapbevoegdheid (oorsprongOfBestemmingBuitenland militairVerkeer aanbiederNodig : Bool) : Bevoegdheid :=
  if oorsprongOfBestemmingBuitenland && militairVerkeer && !aanbiederNodig then .tapMilitairVerkeer else .tap

/-- **De enige tap zonder minister en zonder toets.** Militair verkeer uit de ether onderscheppen kan het hoofd van de MIVD
zelf toestaan. In elk ander geval beslist de minister en toetst de commissie. -/
theorem art47_lid8_uitzondering (b m a : Bool) :
    (tapbevoegdheid b m a).getoetst = false ↔ b = true ∧ m = true ∧ a = false := by
  cases b <;> cases m <;> cases a <;> decide

/-! ## Art. 48–50: van bulk naar inhoud -/

/-- Wat er met onderschepte bulk gebeurt. -/
@[artikel "48" 1, artikel "49" 1, artikel "49" 2, artikel "50" 1, artikel "50" 4]
inductive Bulkstap where
  | onderscheppen
  /-- Art. 48 lid 1, derde zin: inhoud alleen bekijken om de ontvangst te controleren. -/
  | ontvangstControleren
  | kenmerkenEnIdentiteit
  | selectiecriteriaZoeken
  | selecteren
  /-- Data-analyse op metagegevens. `identificatie`: gericht op het identificeren van personen of organisaties, met een
  verwerking van art. 60 lid 2. -/
  | dataAnalyse (identificatie : Bool)
  /-- Data-analyse op de inhoud: art. 50 lid 1 onder b laat die niet toe. -/
  | dataAnalyseInhoud
  deriving DecidableEq, Repr

/-- Welke toestemming de stap nodig heeft; `none`: de stap mag niet, of heeft geen eigen toestemming (zie `Bulkstap.mag`). -/
@[artikel "48" 1, artikel "48" 2, artikel "49" 4, artikel "50" 2, artikel "50" 4]
def Bulkstap.bevoegdheid : Bulkstap → Option Bevoegdheid
  | .onderscheppen | .ontvangstControleren => some .bulkinterceptie
  | .kenmerkenEnIdentiteit => some .bulkVerkennen
  | .selectiecriteriaZoeken => some .bulkSelectieonderzoek
  | .selecteren => some .bulkSelecteren
  | .dataAnalyse identificatie => if identificatie then some .bulkDataAnalyse else none
  | .dataAnalyseInhoud => none

/-- Mag de stap, met deze toestemmingen? De bulk moet rechtmatig zijn onderschept. Selectiecriteria zoeken (art. 49 lid 2)
kan alleen voor een lopende toestemming om te selecteren. -/
@[artikel "48" 1, artikel "49" 1, artikel "49" 2, artikel "50" 1, artikel "50" 4]
def Bulkstap.mag (s : Bulkstap) (toestemming : List Bevoegdheid) : Bool :=
  s != .dataAnalyseInhoud && toestemming.contains .bulkinterceptie && s.bevoegdheid.all (toestemming.contains ·) &&
    (s != .selectiecriteriaZoeken || toestemming.contains .bulkSelecteren)

/-- **Wie alleen mag onderscheppen, mag de inhoud nog niet kennen.** Van de volgende stappen kan dan alleen data-analyse op
metagegevens die niemand identificeert. -/
theorem bulk_alleenOnderscheppen (s : Bulkstap) :
    s.mag [.bulkinterceptie] = true ↔ s = .onderscheppen ∨ s = .ontvangstControleren ∨ s = .dataAnalyse false := by
  cases s with
  | dataAnalyse i => cases i <;> decide
  | _ => decide

/-- **Elke stap waarbij personen in beeld komen, is getoetst.** Alleen data-analyse op metagegevens zonder identificatie
heeft geen toestemming en dus geen toets nodig. -/
theorem bulk_getoetst (s : Bulkstap) (ts : List Bevoegdheid) (h : s.mag ts = true) :
    s = .dataAnalyse false ∨ s.bevoegdheid.any (·.getoetst) = true := by
  cases s with
  | dataAnalyse i => cases i <;> simp [Bulkstap.bevoegdheid]; decide
  | dataAnalyseInhoud => simp [Bulkstap.mag] at h
  | _ => right; decide

/-- Art. 47 lid 5, 48 lid 4 en 49 lid 5: alleen bij besluit aangewezen ambtenaren mogen de inhoud zien bij het zoeken naar
een nummer, het ontsleutelen, de technische analyse en het onderzoek aan de bulk. De minister kan het aanwijzen aan het hoofd
van de dienst overlaten. -/
@[artikel "47" 5, artikel "48" 4, artikel "49" 5]
def kennisnemenInhoud (aangewezenDoor : Option Verlener) (gemandateerdAanHoofd : Bool) : Bool :=
  aangewezenDoor == some .minister || (gemandateerdAanHoofd && aangewezenDoor == some .hoofd)

/-- Een ambtenaar die het hoofd zonder mandaat aanwijst, mag de inhoud niet zien. -/
theorem kennisneming_mandaat (m : Bool) : kennisnemenInhoud (some .hoofd) m = m ∧ kennisnemenInhoud none m = false := by
  cases m <;> decide

/-- Een selectiecriterium bij een toestemming om te selecteren (art. 50 lid 3). -/
@[artikel "50" 3]
structure Selectiecriterium where
  gemotiveerd : Bool
  vastgesteldDoor : Verlener
  /-- De toestemming van art. 50 lid 2 loopt nog. -/
  toestemmingLoopt : Bool
  deriving DecidableEq, Repr

/-- Art. 50 lid 3: criteria vaststellen kan de minister, het hoofd of een aangewezen ambtenaar; zij verdwijnen terstond met
de toestemming. -/
@[artikel "50" 3]
def Selectiecriterium.bruikbaar (s : Selectiecriterium) : Bool :=
  s.gemotiveerd && doorgemandateerd.contains s.vastgesteldDoor && s.toestemmingLoopt

/-- **De commissie toetst het onderwerp, niet de zoektermen.** Een selectiecriterium dat een ambtenaar vaststelt, is geldig
zonder dat de minister of de commissie het ziet, zolang de getoetste toestemming loopt. -/
theorem art50_lid3_zoektermen : (Selectiecriterium.mk true .aangewezenAmbtenaar true).bruikbaar = true ∧
    Bevoegdheid.bulkSelecteren.getoetst = true ∧ Bevoegdheid.bulkSelecteren.verleners = [.minister] := by decide

/-! ## Art. 51–57: medewerking -/

/-- Art. 51, 55 lid 4 en 56 lid 3: heeft de aanbieder al een plicht volgens de Telecommunicatiewet (art. 13.2 of 13.4)? Dan
geldt die, en niet de plicht van deze wet. -/
@[artikel "51", artikel "55" 4, artikel "56" 3]
def eigenPlichtWiv (opdracht : Bool) (alVerplichtVolgensTelecommunicatiewet : Bool) : Bool :=
  opdracht && !alVerplichtVolgensTelecommunicatiewet

vereist Telecommunicatiewet art "13.2" voor eigenPlichtWiv omdat "art. 51: medewerking bij een tap"
vereist Telecommunicatiewet art "13.4" voor eigenPlichtWiv omdat "art. 55 lid 4 en 56 lid 3: verkeers- en gebruikersgegevens"

/-- Art. 51: geldt § 3.2.5.6.4 (art. 52 en 53)? Bij bulkinterceptie altijd, bij een gerichte tap alleen als art. 13.2
Telecommunicatiewet de aanbieder nog niet verplicht. -/
@[artikel "51"]
def art51_vanToepassing (b : Bevoegdheid) (alVerplichtArt13_2 : Bool) : Bool :=
  b == .bulkinterceptie || (b == .tap && eigenPlichtWiv true alVerplichtArt13_2)

/-- Een openbare telecomaanbieder werkt aan een tap mee volgens de Telecommunicatiewet, maar aan bulkinterceptie volgens deze
wet. -/
theorem art51_bulk (v : Bool) : art51_vanToepassing .bulkinterceptie v = true ∧ art51_vanToepassing .tap true = false := by
  cases v <;> decide

/-- Een opdracht tot medewerking (art. 53). -/
@[artikel "53"]
structure Medewerkingsopdracht where
  /-- Lid 1: voor deze interceptie is al toestemming gegeven. -/
  interceptieToegestaan : Bool
  /-- Lid 2: ook voor de opdracht zelf. -/
  opdrachtToegestaan : Bool
  /-- Lid 4: vooraf overlegd met de aanbieder. -/
  overlegd : Bool
  /-- Lid 4: het is een ongewijzigde verlenging. -/
  ongewijzigdVerlengd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 53 lid 1, 2 en 4: mag de opdracht worden uitgevoerd? -/
@[artikel "53" 1, artikel "53" 2, artikel "53" 4]
def Medewerkingsopdracht.uitvoerbaar (m : Medewerkingsopdracht) : Bool :=
  m.interceptieToegestaan && m.opdrachtToegestaan && (m.overlegd || m.ongewijzigdVerlengd)

/-- Voor medewerking zijn twee toestemmingen nodig, een voor de interceptie en een voor de opdracht. -/
theorem art53_dubbel (m : Medewerkingsopdracht) (h : m.uitvoerbaar = true) : m.interceptieToegestaan = true ∧
    m.opdrachtToegestaan = true := by
  simp only [Medewerkingsopdracht.uitvoerbaar, Bool.and_eq_true] at h
  exact h.1

/-- Art. 53 lid 6: tot wanneer de aanbieder zijn voorzieningen in stand houdt: een jaar na de opdracht, tenzij hij ontheffing
krijgt. -/
@[artikel "53" 6]
def art53_lid6_instandhoudenTot (eindOpdracht : Dag) (ontheffing : Bool) : Dag :=
  if ontheffing then eindOpdracht else (Termijn.jaren 1).eind eindOpdracht

/-- Wie op 1 juni 2023 klaar was, houdt de voorzieningen tot 1 juni 2024 in stand; met ontheffing hoeft dat niet. -/
theorem art53_lid6_jaar : art53_lid6_instandhoudenTot (Datum.nr ⟨2023, 6, 1⟩) false = Datum.nr ⟨2024, 6, 1⟩ ∧
    art53_lid6_instandhoudenTot (Datum.nr ⟨2023, 6, 1⟩) true = Datum.nr ⟨2023, 6, 1⟩ := by decide +kernel

/-- De opdrachten aan een aanbieder of een andere derde. -/
@[artikel "52" 1, artikel "53" 1, artikel "54" 1, artikel "55" 1, artikel "56" 1, artikel "56" 2]
inductive Opdracht where
  /-- Art. 52: technische gegevens die nodig zijn om te kunnen tappen. -/
  | technischeGegevens
  /-- Art. 53. -/
  | medewerking
  /-- Art. 54. -/
  | opgeslagenGegevens
  /-- Art. 55. -/
  | verkeersgegevens
  /-- Art. 56 lid 1. -/
  | gebruikersgegevens
  /-- Art. 56 lid 2: gegevens die de aanbieder niet heeft, achterhalen. -/
  | gebruikersgegevensAchterhalen
  /-- Art. 45 lid 9 en 57. -/
  | ontsleutelen
  deriving DecidableEq, Repr

/-- Welke toestemming een opdracht nodig heeft; `none`: het hoofd van de dienst geeft haar zelf (art. 52 lid 2 en 56 lid 4). -/
@[artikel "52" 2, artikel "53" 2, artikel "54" 2, artikel "55" 2, artikel "56" 4, artikel "57" 2]
def Opdracht.toestemming : Opdracht → Option Bevoegdheid
  | .technischeGegevens | .gebruikersgegevens | .gebruikersgegevensAchterhalen => none
  | .medewerking => some .medewerkingTap
  | .opgeslagenGegevens => some .opgeslagenGegevens
  | .verkeersgegevens => some .verkeersgegevens
  | .ontsleutelen => some .ontsleutelopdrachtCommunicatie

/-- Art. 52 lid 2 en 55 lid 3: is de opdracht goed omschreven? -/
@[artikel "52" 2, artikel "55" 3]
structure Opdrachtinhoud where
  schriftelijk : Bool
  /-- Art. 52 lid 2 onder a of 55 lid 3 onder a: de aanbieder dan wel de gebruiker, aan de hand van een nummer of andere
  aanduiding. -/
  identiteit : Bool
  /-- Art. 55 lid 3 onder b: de locatie van de gebruiker. -/
  locatie : Bool := false
  omschrijvingGegevens : Bool
  /-- Art. 52 lid 2 onder c: een redelijke termijn; art. 55 lid 3 onder d: de periode waarover. -/
  termijnOfPeriode : Bool
  deriving DecidableEq, Repr

/-- Art. 52 lid 2. -/
@[artikel "52" 1, artikel "52" 2]
def Opdrachtinhoud.volgensArt52 (o : Opdrachtinhoud) : Bool :=
  o.schriftelijk && o.identiteit && o.omschrijvingGegevens && o.termijnOfPeriode

/-- Art. 55 lid 3: "a, of b, en c, alsmede d". We lezen: a of b, en altijd c en d. -/
@[artikel "55" 3]
def Opdrachtinhoud.volgensArt55 (o : Opdrachtinhoud) : Bool :=
  o.schriftelijk && (o.identiteit || o.locatie) && o.omschrijvingGegevens && o.termijnOfPeriode

/-- **Verkeersgegevens kunnen op locatie worden gevraagd, zonder dat een persoon of nummer bekend is.** Een opdracht om
technische gegevens moet de aanbieder wel noemen. -/
theorem art55_locatie : (Opdrachtinhoud.mk true false true true true).volgensArt55 = true ∧
    (Opdrachtinhoud.mk true false true true true).volgensArt52 = false := by decide

/-- Art. 53 lid 7 en 13.6 lid 2 Telecommunicatiewet (via art. 52 lid 5, 54 lid 6, 55 lid 6 en 56 lid 6): krijgt degene die
meewerkt zijn kosten vergoed? Voor ontsleutelen (art. 45 lid 9 en 57) regelt de wet geen vergoeding. -/
@[artikel "52" 5, artikel "53" 7, artikel "53" 8, artikel "54" 6, artikel "55" 6, artikel "56" 6]
def Opdracht.kostenvergoeding : Opdracht → Bool
  | .ontsleutelen | .gebruikersgegevensAchterhalen => false
  | _ => true

vereist Telecommunicatiewet art "13.6" lid 2 voor Opdracht.kostenvergoeding
  omdat "art. 52, 54, 55 en 56: overeenkomstige toepassing"

/-- Rust er volgens deze wet een plicht op de aangesprokene? Art. 56 lid 3 noemt alleen "een opdracht als bedoeld in het
eerste lid" en dus niet het achterhalen van lid 2. -/
@[artikel "45" 12, artikel "52" 3, artikel "53" 5, artikel "54" 4, artikel "55" 4, artikel "56" 2, artikel "56" 3, artikel "57" 4]
def Opdracht.verplicht (o : Opdracht) (alVerplichtArt13_4 : Bool) : Bool :=
  match o with
  | .verkeersgegevens | .gebruikersgegevens => eigenPlichtWiv true alVerplichtArt13_4
  | .gebruikersgegevensAchterhalen => false
  | _ => true

/-- **De dienst kan opdragen gegevens te achterhalen, maar niemand is verplicht het te doen.** Art. 56 lid 2 geeft de
bevoegdheid; de medewerkingsplicht van lid 3 en de vergoeding van lid 6 zien alleen op lid 1. -/
theorem art56_lid2_zonderPlicht (o : Opdracht) :
    o.verplicht false = false ↔ o = .gebruikersgegevensAchterhalen := by cases o <;> decide

/-- Waarop een ontsleutelopdracht niet mag zien (art. 57 lid 1, slot). -/
@[artikel "57" 1]
inductive Ontsleutelverzoek where
  | kennisDelen | versleutelingOngedaanMaken | encryptieAfzwakken | achterdeurInbouwen
  deriving DecidableEq, Repr

/-- Art. 57 lid 1: geen verzwakte encryptie en geen achterdeur. Art. 45 lid 9 kent voor opgeslagen gegevens dezelfde
opdracht, maar zonder deze grens. -/
@[artikel "45" 9, artikel "57" 1]
def Ontsleutelverzoek.toegestaan (v : Ontsleutelverzoek) (communicatie : Bool) : Bool :=
  match v with
  | .kennisDelen | .versleutelingOngedaanMaken => true
  | .encryptieAfzwakken | .achterdeurInbouwen => !communicatie

/-- **Het verbod op achterdeuren staat alleen bij communicatie.** Art. 45 lid 9 noemt het niet. Of een achterdeur daar onder
"alle noodzakelijke medewerking" valt, laat de tekst open; de definitie volgt de letter. -/
theorem art45_57_achterdeur (v : Ontsleutelverzoek) :
    v.toegestaan true ≠ v.toegestaan false ↔ v = .encryptieAfzwakken ∨ v = .achterdeurInbouwen := by cases v <;> decide

end Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017
