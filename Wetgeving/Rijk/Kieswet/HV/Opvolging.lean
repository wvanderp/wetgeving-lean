import Wetgeving.Rijk.Kieswet.HC.Termijnen
import Wetgeving.Rijk.Kieswet.HP.Kandidaten

/-!
# Kieswet, hoofdstuk V, W en X: begin en einde van het lidmaatschap, opvolging en tijdelijke vervanging

Bron: BWBR0004627, toestand 1 oktober 2026 (zie `HA/Begrippen.lean`). Met hoofdstuk Xa en art. Y 27–Y 30 en Ya 29c.

De vereisten voor het lidmaatschap en de onverenigbare betrekkingen staan in de Grondwet, de Provinciewet, de Waterschapswet
en de Gemeentewet. Hier is de uitkomst daarvan invoer.
-/

namespace Wetgeving.Kieswet

/-! ## Hoofdstuk V: aannemen en toelaten -/

/-- Art. V 1 lid 1: de kennisgeving gaat uiterlijk de dag na de vaststelling of benoemdverklaring uit. -/
@[artikel "V 1" 1]
def art_V1_lid1_kennisgeving (vaststelling : Dag) : Dag := art_Z12_verschuif (vaststelling + 1)

/-- Waarom iemand is benoemd. -/
inductive Benoeming where
  /-- Bij de vaststelling van de uitslag, of in een plaats die openvalt voor de eerste samenkomst. -/
  | voorEersteSamenkomst
  /-- In een plaats die daarna openvalt. -/
  | tussentijds
  /-- Als tijdelijk vervanger (art. X 12). -/
  | tijdelijkeVervanger
  deriving DecidableEq, Repr

/-- Art. V 2 lid 1 en X 12 lid 1: uiterlijk op de tiende dag na de dagtekening aannemen; tussentijds op de achtentwintigste. -/
@[artikel "V 2" 1, artikel "X 12" 1]
def art_V2_lid1_uiterlijk (b : Benoeming) (dagtekening : Dag) : Dag :=
  art_Z12_verschuif (dagtekening + match b with | .tussentijds => 28 | _ => 10)

/-- Art. V 2 lid 1, 2, 4 en 5: is de benoeming aangenomen? Zwijgen geldt als weigeren, en tot de toelating kan de benoemde
nog terugkomen op zijn aanneming. `ontvangen` is de dag waarop het orgaan de brief kreeg. -/
@[artikel "V 2"]
def art_V2_aangenomen (b : Benoeming) (dagtekening : Dag) (ontvangen : Option Dag) (teruggekomenVoorToelating : Bool) :
    Bool :=
  ontvangen.any (fun d => decide (d ≤ art_V2_lid1_uiterlijk b dagtekening)) && !teruggekomenVoorToelating

/-- Wie niets laat horen, heeft de benoeming niet aangenomen. -/
theorem art_V2_lid2_zwijgen (b : Benoeming) (d : Dag) (t : Bool) : art_V2_aangenomen b d none t = false := rfl

/-- De stukken van art. V 3 en Xa 3. -/
@[artikel "V 3", artikel "Xa 3"]
inductive Stuk where
  /-- Lid 1: verklaring over alle openbare betrekkingen. -/
  | openbareBetrekkingen
  /-- Lid 2: afschrift uit de basisregistratie personen. -/
  | afschriftBrp
  /-- Lid 3 en Xa 3: uittreksel uit de geboorteregisters. -/
  | geboorteuittreksel
  /-- Lid 3 en Xa 3: bewijs van Nederlanderschap. -/
  | bewijsNederlanderschap
  /-- Lid 4: gegevens over het verblijf van art. 10 lid 2 Gemeentewet. -/
  | verblijfsgegevens
  deriving DecidableEq, Repr

/-- Art. V 3 en Xa 3: welke stukken de benoemde inlevert. Bij het kiescollege voor niet-ingezetenen legt wie geen gemachtigde
heeft de stukken van Xa 3 "in aanvulling op" het afschrift over. -/
@[artikel "V 3", artikel "Xa 3"]
def art_V3_stukken (orgaan : Vertegenwoordiging) (alLid buitenNederlandMetGemachtigde unieburger : Bool) : List Stuk :=
  .openbareBetrekkingen ::
    ((if alLid then []
      else if buitenNederlandMetGemachtigde then [.geboorteuittreksel, .bewijsNederlanderschap]
      else .afschriftBrp :: (if orgaan == .kiescollegeNietIngezetenen
        then [.geboorteuittreksel, .bewijsNederlanderschap] else [])) ++
    if orgaan == .gemeenteraad && !unieburger then [.verblijfsgegevens] else [])

/-- Waarover het onderzoek van de geloofsbrief gaat (art. V 4). -/
@[artikel "V 4"]
inductive Onderzoekspunt where
  | vereistenLidmaatschap | onverenigbareBetrekking | verloopOfUitslagVerkiezing | geldigheidKandidatenlijst
  deriving DecidableEq, Repr

/-- Art. V 4 lid 1–3 en V 9 lid 3: de geldigheid van de lijsten staat nooit meer ter discussie; het verloop van de verkiezing
niet bij een tussentijdse benoeming. -/
@[artikel "V 4"]
def art_V4_onderzoekt (tussentijds : Bool) : Onderzoekspunt → Bool
  | .geldigheidKandidatenlijst => false
  | .verloopOfUitslagVerkiezing => !tussentijds
  | _ => true

/-- Art. V 4 lid 1 en Y 25: toelaten wie aan de vereisten voldoet. Wie voor de eerste samenkomst de leeftijd bereikt, telt mee
als oud genoeg. -/
@[artikel "V 4" 1, artikel "Y 25" 1]
def art_V4_lid1_leeftijd (geboren eersteSamenkomst : Datum) (jaren : Nat) : Bool :=
  Datum.leeftijdBereikt geboren eersteSamenkomst jaren

/-- Art. V 5: een ongeldige stemming of onjuiste uitslag houdt de toelating niet tegen van wie er niet door geraakt kan zijn. -/
@[artikel "V 5"]
def art_V5_magToelaten (ongeldigheidOfOnjuistheid kanInvloedHebben stemmingOngeldig nieuweStemmingKanInvloedHebben :
    Bool) : Bool :=
  !ongeldigheidOfOnjuistheid || (!kanInvloedHebben && !(stemmingOngeldig && nieuweStemmingKanInvloedHebben))

/-- Wie een nieuwe stemming vaststelt. -/
inductive Uitschrijver where
  | ministerBZK | gedeputeerdeStaten | dagelijksBestuurWaterschap | college
  /-- Art. Ya 3 lid 1 en Ya 22: het bestuurscollege. -/
  | bestuurscollege
  deriving DecidableEq, Repr

/-- Art. V 6 lid 1 en 2, Xa 4 en Ya 22: aan wie het orgaan meldt en wie de dag bepaalt. Voor het Europees Parlement volgt de
minister via art. Y 25 lid 2. -/
@[artikel "V 6" 1, artikel "V 6" 2, artikel "Xa 4", artikel "Ya 22"]
def art_V6_uitschrijver : Vertegenwoordiging → Uitschrijver
  | .tweedeKamer | .eersteKamer | .kiescollegeNietIngezetenen | .europeesParlement => .ministerBZK
  | .provincialeStaten => .gedeputeerdeStaten
  | .algemeenBestuur => .dagelijksBestuurWaterschap
  | .gemeenteraad => .college
  | .eilandsraad | .kiescollegeCaribisch => .bestuurscollege

/-- Art. V 6 lid 2: de nieuwe stemming is uiterlijk op de dertigste dag na ontvangst van de kennisgeving. -/
@[artikel "V 6" 2]
def art_V6_lid2_uiterlijk (ontvangen : Dag) : Dag := art_Z12_verschuif (ontvangen + 30)

/-- Wat over een kiezer vaststaat bij een nieuwe stemming in een hele gemeente (art. V 7 lid 2). -/
@[artikel "V 7" 2]
structure KiezerHerstemming where
  hoortGeregistreerdInGemeente : Bool
  hoortGeregistreerdElders : Bool := false
  /-- Een kiezerspas of volmacht die in deze gemeente niet is ingeleverd. -/
  pasOfVolmachtNietIngeleverd : Bool := false
  briefstembewijs : Bool := false
  /-- Zijn naam staat op een hier ingeleverde geldige kiezerspas, of als volmachtgever op een volmachtbewijs. -/
  hierIngeleverd : Bool := false
  deriving DecidableEq, Repr

/-- Art. V 7 lid 2: betreft de nieuwe stemming de hele gemeente, dan stemt ook mee wie de eerste keer thuisbleef. -/
@[artikel "V 7" 2]
def art_V7_lid2_bevoegd (k : KiezerHerstemming) : Bool :=
  (k.hoortGeregistreerdInGemeente && !k.pasOfVolmachtNietIngeleverd && !k.briefstembewijs) ||
    (k.hoortGeregistreerdElders && k.hierIngeleverd)

/-- Art. V 7 lid 1: betreft de nieuwe stemming enkele stembureaus, dan stemmen alleen de kiezers die daar toen hun pas
inleverden, tenzij zij ten onrechte waren geregistreerd. -/
@[artikel "V 7" 1]
def art_V7_lid1_bevoegd (geldigePasIngeleverd tenOnrechteGeregistreerd : Bool) : Bool :=
  geldigePasIngeleverd && !tenOnrechteGeregistreerd

/-- Art. V 15 lid 1: de oude leden blijven zitten tot meer dan de helft van de nieuwe geloofsbrieven is goedgekeurd. -/
@[artikel "V 15" 1]
def art_V15_nieuweRaadTreedtAan (goedgekeurd wettelijkAantal : Nat) : Bool := decide (wettelijkAantal < 2 * goedgekeurd)

/-! ## Hoofdstuk W: de opvolging -/

/-- Art. W 1 lid 1: de voorzitter beslist uiterlijk op de veertiende dag nadat hij het weet; bij ontslag met een ingangsdatum
telt die datum. -/
@[artikel "W 1" 1]
def art_W1_lid1_uiterlijk (kennis : Dag) (ingangOntslag : Option Dag) : Dag :=
  art_Z12_verschuif (ingangOntslag.getD kennis + 14)

/-- Wat over een kandidaat bij de opvolging moet vaststaan (art. W 2 lid 1). Of onder h geldt, volgt voor de raad uit art. 11 Gemeentewet; zie
`Samenhang/Gemeentewet.lean`. -/
@[artikel "W 2" 1]
structure Opvolgingsfeiten where
  a_overleden : Bool := false
  b_tijdelijkOntslag : Bool := false
  /-- Onder c: zijn eigen vacature wordt vervuld. -/
  c_eigenVacature : Bool := false
  /-- Onder d: heeft deze vacature geweigerd, stuurde stukken te laat of is niet toegelaten. -/
  d_geweigerdOfNietToegelaten : Bool := false
  /-- Onder e: is al lid of benoemd. -/
  e_lidOfBenoemd : Bool := false
  /-- Onder e: maar alleen als vervanger tijdens een tijdelijk ontslag. -/
  alleenTijdelijkeVervanger : Bool := false
  /-- Onder f: wil niet in aanmerking komen, en heeft dat niet ingetrokken (lid 2). -/
  f_wilNiet : Bool := false
  /-- Onder g: was lid, en ook in zijn plaats moet worden voorzien. -/
  g_eigenPlaatsOpen : Bool := false
  /-- Onder h: niet benoembaar volgens Provinciewet, Waterschapswet, Gemeentewet of WolBES (art. Ya 20). -/
  h_nietBenoembaar : Bool := false
  deriving DecidableEq, Repr

/-- Art. W 2 lid 1: komt deze kandidaat in aanmerking? -/
@[artikel "W 2", artikel "Ya 20"]
def art_W2_inAanmerking (f : Opvolgingsfeiten) : Bool :=
  !(f.a_overleden || f.b_tijdelijkOntslag || f.c_eigenVacature || f.d_geweigerdOfNietToegelaten ||
    (f.e_lidOfBenoemd && !f.alleenTijdelijkeVervanger) || f.f_wilNiet || f.g_eigenPlaatsOpen || f.h_nietBenoembaar)

/-- De verkiezing waaruit wordt opgevolgd. -/
structure Uitslag where
  orgaan : Vertegenwoordiging
  /-- Het totaal van de geldige stemmen. -/
  V : Nat
  /-- Het aantal zetels van het orgaan. -/
  n : Nat
  groep : Groep
  groepszetels : Nat
  /-- Het lot van art. P 15 lid 1. -/
  lot : Nat → Nat := id

/-- De rangschikking van lijst `i` (art. P 19). -/
def Uitslag.rang (u : Uitslag) (i : Nat) : List Nat :=
  art_P19_rangschikking u.orgaan u.V u.n u.groepszetels u.groep (u.groep.getD i ⟨0, []⟩) u.lot

/-- Art. W 1 lid 3 en 4 en Y 27: de kandidaten op de andere lijsten van de groep die de voorkeurdrempel haalden zonder daarop te
zijn gekozen. Voor de Eerste Kamer blijft dit leeg, want daar kent art. U 15 lid 2 deze categorie niet. -/
@[artikel "W 1" 3, artikel "W 1" 4, artikel "Y 27"]
def art_W1_lid3_voorkeur (u : Uitslag) (i : Nat) : List Nat :=
  if u.orgaan == .eersteKamer then []
  else
    let d := art_P15_drempel u.orgaan u.n
    let gekozen := art_P15_gekozen d u.V u.n u.groepszetels u.groep u.lot
    (bovenDrempel d u.V u.n u.groep u.lot).filter fun p =>
      !gekozen.contains p && (u.groep.lijstenVan p).any (· != i)

/-- Art. W 1 lid 1 en 3: wie lijst `i` opvolgt. Een kandidaat elders in de groep met genoeg voorkeurstemmen gaat voor; anders de
hoogst gerangschikte op de lijst zelf. `none`: op deze lijst is niemand over; dan gelden art. W 3 en W 4. -/
@[artikel "W 1" 1, artikel "W 1" 3]
def art_W1_opvolger (u : Uitslag) (i : Nat) (feiten : Nat → Opvolgingsfeiten) : Option Nat :=
  ((art_W1_lid3_voorkeur u i).find? fun p => art_W2_inAanmerking (feiten p)).orElse fun _ =>
    (u.rang i).find? fun p => art_W2_inAanmerking (feiten p)

/-- Art. W 3: is lijst `i` uitgeput, dan gaat de zetel naar een andere lijst van de groep. `volgorde` is de volgorde die art.
P 13 (of U 13) voor die lijsten geeft. -/
@[artikel "W 3"]
def art_W3_opvolger (u : Uitslag) (i : Nat) (volgorde : List Nat) (feiten : Nat → Opvolgingsfeiten) : Option Nat :=
  (art_W1_opvolger u i feiten).orElse fun _ =>
    (volgorde.filter (· != i)).findSome? fun j => (u.rang j).find? fun p => art_W2_inAanmerking (feiten p)

/-- Art. W 4 lid 1: alleen bij minder dan negentien leden gaat de zetel, als de hele groep is uitgeput, naar een andere lijst.
In een groter orgaan blijft de plaats leeg, en in een kiescollege sinds 12 februari 2025 altijd (art. Xa 4a en Ya 29c). -/
@[artikel "W 4" 1, artikel "Xa 4a", artikel "Ya 29c"]
def art_W4_lid1_andereLijst (orgaan : Vertegenwoordiging) (n : Nat) (groepUitgeput : Bool) : Bool :=
  groepUitgeput && decide (n < 19) && orgaan != .kiescollegeNietIngezetenen && orgaan != .kiescollegeCaribisch

/-- Waar een zetel bij opvolging naar een andere lijst kan gaan, zijn alle lijsten gerangschikt (art. P 19 lid 5), ook die zonder zetel. De
opvolger is dus altijd bekend. De Eerste Kamer heeft vijfenzeventig leden en valt hierbuiten. -/
theorem art_W4_rangschikkingBekend (orgaan : Vertegenwoordiging) (n : Nat) (g h : Bool) (he : orgaan ≠ .eersteKamer)
    (hw : art_W4_lid1_andereLijst orgaan n true = true) : art_P19_lid5_nodig orgaan n g h = true := by
  cases orgaan <;> simp_all [art_W4_lid1_andereLijst, art_P19_lid5_nodig]

/-- **Een zetel in een kiescollege verlaat zijn lijst nooit**: niet bij de uitslag als de lijst te weinig kandidaten heeft (art. Pa 25 en
Ya 29), en niet bij de opvolging als zij is uitgeput. -/
theorem art_Xa4a_zetelBlijftLeeg (n : Nat) :
    art_W4_lid1_andereLijst .kiescollegeNietIngezetenen n true = false ∧ art_W4_lid1_andereLijst .kiescollegeCaribisch n true = false ∧
      art_Pa25_zetelsKiescollege 5 [⟨300, 5⟩, ⟨200, 1⟩] = [3, 1] ∧ art_W4_lid1_andereLijst .gemeenteraad n true = decide (n < 19) := by
  refine ⟨by simp [art_W4_lid1_andereLijst], by simp [art_W4_lid1_andereLijst], by decide, ?_⟩
  unfold art_W4_lid1_andereLijst; cases decide (n < 19) <;> rfl

/-- **Bij dertien, vijftien of zeventien leden wordt voor niets gerangschikt.** Art. Pa 25a stopt bij dertien zetels. Voor een kiescollege
van dertien tot negentien leden geldt daarom de hoofdregel, die ook lijsten zonder zetel laat rangschikken; van die lijsten kan nooit een
opvolger komen (art. Xa 4a). -/
theorem art_Pa25a_gat (n : Nat) (h : 13 ≤ n) (h2 : n < 19) :
    art_P19_lid5_nodig .kiescollegeNietIngezetenen n false false = true ∧ art_P19_lid5_nodig .kiescollegeNietIngezetenen 11 false false = false ∧
      art_W4_lid1_andereLijst .kiescollegeNietIngezetenen n true = false := by
  have : ¬ n < 13 := by omega
  simp [art_P19_lid5_nodig, art_W4_lid1_andereLijst, this, h2]

vereist WetKiescollegeNietIngezetenen art "5" lid 1 voor art_W4_lid1_andereLijst omdat "het kiescollege heeft negen tot vijfenveertig leden, naar het aantal geregistreerde kiezers"

/-- De opvolger komt altijd in aanmerking volgens art. W 2. -/
theorem art_W1_opvolgerInAanmerking (u : Uitslag) (i p : Nat) (f : Nat → Opvolgingsfeiten)
    (h : art_W1_opvolger u i f = some p) : art_W2_inAanmerking (f p) = true := by
  unfold art_W1_opvolger at h
  cases h1 : (art_W1_lid3_voorkeur u i).find? fun p => art_W2_inAanmerking (f p) with
  | some q =>
    rw [h1] at h
    simp only [Option.orElse, Option.some.injEq] at h
    have := List.find?_some h1
    rw [← h]; exact this
  | none =>
    rw [h1] at h
    simp only [Option.orElse] at h
    have := List.find?_some h
    exact this

/-! ## Hoofdstuk X: einde van het lidmaatschap en tijdelijke vervanging -/

/-- Waarom een lidmaatschap eindigt. -/
@[artikel "X 1", artikel "X 2", artikel "X 3" 1, artikel "X 7", artikel "X 8", artikel "Y 28"]
inductive Einde where
  /-- Art. X 1 lid 1 en Y 28: onherroepelijk staat vast dat hij niet aan de vereisten voldoet of een onverenigbare betrekking
  vervult. -/
  | vereistenOfBetrekking
  /-- Art. X 3 lid 1: een Kamerlid wordt minister of staatssecretaris of krijgt een ander ambt van art. 57 lid 2 Grondwet. -/
  | ambtArt57
  /-- Art. X 7, X 7a en X 8: vervallenverklaring na een verboden handeling. -/
  | vervallenverklaring
  | ontslag
  | overlijden
  deriving DecidableEq, Repr

/-- Art. X 6, X 12 lid 4 en Xa 1: wie ontslag neemt uit provinciale staten, waterschap, gemeenteraad of een kiescollege, blijft
lid tot zijn opvolger is goedgekeurd of vaststaat dat er geen komt. Kamerleden en tijdelijke vervangers niet. -/
@[artikel "X 6", artikel "X 12" 4]
def art_X6_blijftNogLid (orgaan : Vertegenwoordiging) (vervanger opvolgerGoedgekeurd geenOpvolger : Bool) : Bool :=
  (match orgaan with
    | .tweedeKamer | .eersteKamer | .europeesParlement => false
    | _ => true) && !vervanger && !opvolgerGoedgekeurd && !geenOpvolger

/-- Art. X 3–X 5 lid 3 en Y 29 lid 3: tot de achtste dag na de waarschuwing kan het lid de zaak aan het orgaan voorleggen. -/
@[artikel "X 3" 4, artikel "X 4" 3, artikel "X 4a" 3, artikel "X 5" 3, artikel "Y 29" 3]
def art_X3_uiterlijk (dagtekening : Dag) : Dag := art_Z12_verschuif (dagtekening + 8)

/-- Art. X 7, X 7a en X 8 lid 2, 3 en 5: vervallenverklaring na een kans op mondelinge verdediging; zij werkt pas als de
beroepstermijn voorbij is of op het beroep is beslist. -/
@[artikel "X 7", artikel "X 7a", artikel "X 8"]
def art_X8_vervallenWerkt (verbodenHandeling gelegenheidVerdediging beroepAfgelopen : Bool) : Bool :=
  verbodenHandeling && gelegenheidVerdediging && beroepAfgelopen

/-- Art. X 10 lid 1: de dag van ingang bij zwangerschap: zes tot vier weken voor de vermoedelijke bevalling. -/
@[artikel "X 10" 1]
def art_X10_lid1_ingang (ingang bevalling : Nat) : Bool :=
  decide (bevalling ≤ ingang + weken 6) && decide (ingang + weken 4 ≤ bevalling)

/-- Art. X 10 lid 2: bij ziekte die naar verwachting ten minste acht weken duurt, vanaf de dag na de bekendmaking. -/
@[artikel "X 10" 2]
def art_X10_lid2_ingang (nietBinnenAchtWekenTerug : Bool) (bekendmaking : Dag) : Option Dag :=
  if nietBinnenAchtWekenTerug then some (bekendmaking + 1) else none

/-- Art. X 10 lid 3 en X 12 lid 2: na zestien weken is het lid terug en stopt de vervanger. -/
@[artikel "X 10" 3, artikel "X 12" 2]
def art_X10_lid3_terug (ingang : Nat) : Nat := ingang + weken 16

/-- Art. X 10 lid 4: ten hoogste drie keer per zittingsperiode. -/
@[artikel "X 10" 4]
def art_X10_lid4_magNog (alVerleend : Nat) : Bool := decide (alVerleend < 3)

/-- Art. X 11 lid 1: de beslissing valt uiterlijk op de veertiende dag na indiening. -/
@[artikel "X 11" 1]
def art_X11_lid1_uiterlijk (indiening : Dag) : Dag := art_Z12_verschuif (indiening + 14)

/-- Na de vermoedelijke bevalling duurt het verlof nog tien tot twaalf weken. -/
theorem art_X10_naBevalling (i b : Nat) (h : art_X10_lid1_ingang i b = true) :
    b + weken 10 ≤ art_X10_lid3_terug i ∧ art_X10_lid3_terug i ≤ b + weken 12 := by
  rw [art_X10_lid1_ingang, Bool.and_eq_true] at h
  have h1 : b ≤ i + 42 := of_decide_eq_true h.1
  have h2 : i + 28 ≤ b := of_decide_eq_true h.2
  show b + 70 ≤ i + 112 ∧ i + 112 ≤ b + 84
  omega

/-! ## Voorbeelden -/

/-- Een gemeenteraad van negen: één lijst met twee zetels; nummer 4 haalde een voorkeurzetel. -/
def voorbeelduitslag : Uitslag :=
  { orgaan := .gemeenteraad, V := 900, n := 9, groepszetels := 2, groep := [voorbeeldlijst] }

-- Gekozen zijn 1 en 4. Valt 1 weg, dan volgt nummer 2; wil die niet, dan nummer 3.
example : art_W1_opvolger voorbeelduitslag 0
      (fun p => { c_eigenVacature := p == 1, e_lidOfBenoemd := p == 4 }) = some 2 ∧
    art_W1_opvolger voorbeelduitslag 0
      (fun p => { c_eigenVacature := p == 1, e_lidOfBenoemd := p == 4, f_wilNiet := p == 2 }) = some 3 := by decide

/-! ## Elke eis telt

Verander één getal of voorwaarde, en een stelling hieronder klopt niet meer. -/

/-- **Alle termijnen rond een nieuwe zetel, gerekend vanaf dinsdag 8 september 2026**: kennisgeving, aannemen bij het begin en tussentijds, een nieuwe stemming, de opvolger
aanwijzen, een waarschuwing betwisten en beslissen over een verlof. -/
theorem termijnen_vanafDinsdag : let d := Datum.nr ⟨2026, 9, 8⟩
    [art_V1_lid1_kennisgeving d, art_V2_lid1_uiterlijk .voorEersteSamenkomst d, art_V2_lid1_uiterlijk .tijdelijkeVervanger d, art_V2_lid1_uiterlijk .tussentijds d,
      art_V6_lid2_uiterlijk d, art_W1_lid1_uiterlijk d none, art_X3_uiterlijk d, art_X11_lid1_uiterlijk d] =
    [Datum.nr ⟨2026, 9, 9⟩, Datum.nr ⟨2026, 9, 18⟩, Datum.nr ⟨2026, 9, 18⟩, Datum.nr ⟨2026, 10, 6⟩, Datum.nr ⟨2026, 10, 8⟩, Datum.nr ⟨2026, 9, 22⟩, Datum.nr ⟨2026, 9, 16⟩,
      Datum.nr ⟨2026, 9, 22⟩] := by decide

/-- Wie ontslag neemt per een latere dag, zet de klok voor zijn opvolger pas dan in gang. -/
theorem art_W1_ingangTelt (k i : Dag) : art_W1_lid1_uiterlijk k (some i) = art_W1_lid1_uiterlijk i none := rfl

/-- **Wie de eerste keer thuisbleef, stemt bij een herstemming in de hele gemeente gewoon mee**, maar niet wie elders kon stemmen: met een pas of volmacht die hier niet is
ingeleverd, of per brief. Iemand van buiten stemt alleen mee als hij dat de eerste keer ook hier deed. -/
theorem art_V7_wieMag (p b h : Bool) : art_V7_lid2_bevoegd ⟨true, false, p, b, h⟩ = (!p && !b) ∧ art_V7_lid2_bevoegd ⟨false, true, p, b, h⟩ = h ∧
    art_V7_lid2_bevoegd ⟨false, false, p, b, h⟩ = false := by cases p <;> cases b <;> cases h <;> decide

/-- Bij een herstemming in enkele stembureaus is zelf stemmen de eerste keer wel nodig, en een registratie die niet klopte sluit uit. -/
theorem art_V7_lid1_elkeEis (g t : Bool) : art_V7_lid1_bevoegd g t = true ↔ g = true ∧ t = false := by cases g <;> cases t <;> decide

/-- **Een fout elders houdt een gekozene niet tegen.** Alleen wie door de fout of door de nieuwe stemming zijn zetel kan verliezen, moet wachten. -/
theorem art_V5_wieWacht (f k s n : Bool) : art_V5_magToelaten f k s n = false ↔ f = true ∧ (k = true ∨ (s = true ∧ n = true)) := by
  cases f <;> cases k <;> cases s <;> cases n <;> decide

/-- Wie al lid was, legt alleen zijn openbare betrekkingen over. Een nieuw lid voegt het afschrift toe, bij het kiescollege voor niet-ingezetenen met twee stukken meer. Een
raadslid van buiten de Europese Unie toont altijd zijn verblijfsrecht, ook als het al zitting had. -/
theorem art_V3_perGeval : art_V3_stukken .tweedeKamer true false true = [.openbareBetrekkingen] ∧ art_V3_stukken .gemeenteraad false false true = [.openbareBetrekkingen, .afschriftBrp] ∧
    art_V3_stukken .kiescollegeNietIngezetenen false false true = [.openbareBetrekkingen, .afschriftBrp, .geboorteuittreksel, .bewijsNederlanderschap] ∧
    art_V3_stukken .tweedeKamer false true true = [.openbareBetrekkingen, .geboorteuittreksel, .bewijsNederlanderschap] ∧
    art_V3_stukken .gemeenteraad true false false = [.openbareBetrekkingen, .verblijfsgegevens] := by decide

/-- Zonder verboden handeling, zonder verdediging of tijdens het beroep verliest niemand zijn zetel. -/
theorem art_X8_elkeEis (v g b : Bool) : art_X8_vervallenWerkt v g b = true ↔ v = true ∧ g = true ∧ b = true := by cases v <;> cases g <;> cases b <;> decide

/-- Een vierde tijdelijk ontslag in één zittingsperiode kan niet. -/
theorem art_X10_lid4_drieKeer (n : Nat) : art_X10_lid4_magNog n = true ↔ n ≤ 2 := by simp [art_X10_lid4_magNog]; omega

/-- **Is een lijst uitgeput, dan zoekt de wet verder in de groep**, maar niet op dezelfde lijst. In `voorbeelduitslag` is er maar één lijst: komt daar niemand meer in aanmerking, dan
blijft de plaats leeg. Met een tweede, gelijke lijst en andere kandidaten neemt die de zetel over. -/
theorem art_W3_andereLijst : let tweede : Uitslag := { voorbeelduitslag with groep := voorbeelduitslag.groep ++ [⟨2, [⟨11, 30⟩, ⟨12, 20⟩]⟩] }
    art_W3_opvolger voorbeelduitslag 0 [0] (fun _ => { f_wilNiet := true }) = none ∧ art_W3_opvolger tweede 0 [0, 1] (fun p => { f_wilNiet := decide (p < 11) }) = some 11 := by decide

/-- **Een voorkeurkandidaat elders in de groep gaat voor de volgende op de lijst**, maar niet in de Eerste Kamer. Persoon 4 haalde op de tweede lijst zeventig stemmen, meer dan de
drempel van vijftig, en kreeg geen zetel. Valt persoon 1 weg, dan komt 4 en niet nummer 2 van de eerste lijst. -/
theorem art_W1_voorkeurElders : let u : Uitslag := { orgaan := .gemeenteraad, V := 900, n := 9, groepszetels := 1, groep := [⟨1, [⟨1, 300⟩, ⟨2, 20⟩]⟩, ⟨2, [⟨4, 70⟩]⟩] }
    let weg : Nat → Opvolgingsfeiten := fun p => { c_eigenVacature := p == 1 }
    art_W1_opvolger u 0 weg = some 4 ∧ art_W1_lid3_voorkeur { u with orgaan := .eersteKamer, groep := [⟨1, [⟨1, 300⟩, ⟨2, 20⟩]⟩, ⟨2, [⟨4, 170⟩]⟩] } 0 = [] ∧
      art_W1_opvolger { u with orgaan := .eersteKamer } 0 weg = some 2 := by decide

/-- De laatste dag om een benoeming aan te nemen telt mee, de dag erna niet. Terugkomen kan tot de toelating. -/
theorem art_V2_laatsteDag : let d := Datum.nr ⟨2026, 9, 8⟩
    art_V2_aangenomen .voorEersteSamenkomst d (some (Datum.nr ⟨2026, 9, 18⟩)) false = true ∧ art_V2_aangenomen .voorEersteSamenkomst d (some (Datum.nr ⟨2026, 9, 19⟩)) false = false ∧
      art_V2_aangenomen .voorEersteSamenkomst d (some d) true = false := by decide

/-- **Elk van de acht gronden sluit alleen al uit van opvolging.** Wie lid is als tijdelijk vervanger, kan wel een vaste plaats krijgen. -/
theorem art_W2_elkeGrond : art_W2_inAanmerking {} = true ∧ art_W2_inAanmerking { e_lidOfBenoemd := true, alleenTijdelijkeVervanger := true } = true ∧
    [({ a_overleden := true } : Opvolgingsfeiten), { b_tijdelijkOntslag := true }, { c_eigenVacature := true }, { d_geweigerdOfNietToegelaten := true }, { e_lidOfBenoemd := true },
      { f_wilNiet := true }, { g_eigenPlaatsOpen := true }, { h_nietBenoembaar := true }].any art_W2_inAanmerking = false := by decide

/-- **Een raadslid dat opstapt, blijft zitten tot zijn opvolger er is**, of tot vaststaat dat er geen komt. Een Kamerlid is meteen weg, en een tijdelijk vervanger ook. -/
theorem art_X6_elkeEis (v o g : Bool) : (art_X6_blijftNogLid .gemeenteraad v o g = true ↔ v = false ∧ o = false ∧ g = false) ∧ art_X6_blijftNogLid .tweedeKamer v o g = false := by
  cases v <;> cases o <;> cases g <;> decide

/-- **Een kandidaat van zeventien kan worden toegelaten als hij op tijd jarig is**: uiterlijk op de dag van de eerste samenkomst. -/
theorem art_V4_opTijdJarig : art_V4_lid1_leeftijd ⟨2008, 3, 31⟩ ⟨2026, 3, 31⟩ 18 = true ∧ art_V4_lid1_leeftijd ⟨2008, 4, 1⟩ ⟨2026, 3, 31⟩ 18 = false := by decide

end Wetgeving.Kieswet
