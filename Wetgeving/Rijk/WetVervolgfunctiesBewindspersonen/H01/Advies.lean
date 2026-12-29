import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.Grondwet.H01.Gelijkheid
import Wetgeving.Rijk.WetVervolgfunctiesBewindspersonen.H01.Begrippen

/-!
# Wet regels integriteit en vervolgfuncties bewindspersonen, art. 2: advies over een vervolgfunctie

Bron: BWBR0051611, toestand 2026-02-20.
<https://wetten.overheid.nl/BWBR0051611/2026-02-20>
-/

namespace Wetgeving.WetVervolgfunctiesBewindspersonen

open AlgemeneTermijnenwet (einddag)
open Kalender (jarenLater)

/-! ## Wie vraagt advies (lid 1, 2 en 7) -/

/-- Een publiek ambt na of naast het ambt van bewindspersoon. -/
@[artikel "2" 2]
inductive Ambt where
  | lidEuropeesParlement | lidEuropeseCommissie
  /-- c en, voor het algemeen bestuur van een waterschap, juist niet c. -/
  | lidVan (orgaan : Grondwet.Orgaan)
  | bewindspersoon | raadVanState | rekenkamer | ombudsmanOfSubstituut
  | commissarisVanDeKoning | gedeputeerde | burgemeester | wethouder
  | dagelijksBestuurWaterschap
  /-- Bestuurders van Bonaire, Sint Eustatius en Saba; niet genoemd in lid 2. -/
  | gezaghebber | eilandgedeputeerde
  deriving DecidableEq, Repr

/-- Art. 2 lid 2: voor deze ambten is geen advies nodig. Onderdeel c verwijst naar art. 4 van de Grondwet. -/
@[artikel "2" 2]
def art2_lid2_uitgezonderd : Ambt → Bool
  | .lidVan o => Grondwet.art4_algemeenVertegenwoordigend o
  | .gezaghebber | .eilandgedeputeerde => false
  | _ => true

/-- Een functie die de betrokkene wil aanvaarden. -/
@[artikel "2" 1]
structure Functie where
  tegenBetaling : Bool := true
  opgedragenTaken : Bool := true
  ambt : Option Ambt := none
  deriving DecidableEq, Repr

/-- Zittend, of gewezen met de dag van het ontslag. -/
@[artikel "2" 1]
inductive Status where
  | zittend
  | gewezen (ontslag : Dag)
  deriving DecidableEq, Repr

/-- Art. 2 lid 1 en 2: moet op dag `op` advies worden gevraagd over deze functie? -/
@[artikel "2" 1, artikel "2" 2]
def art2_lid1_adviesNodig (s : Status) (op : Dag) (f : Functie) : Bool :=
  (match s with | .zittend => true | .gewezen o => binnenTweeJaar o op) &&
    art1_dienstverband f.tegenBetaling f.opgedragenTaken && !f.ambt.any art2_lid2_uitgezonderd

/-- **Onbetaald werk valt buiten de wet**, ook als het risico op belangenverstrengeling even groot is. -/
theorem onbetaald_geenAdvies (s : Status) (op : Dag) (f : Functie) (h : f.tegenBetaling = false) : art2_lid1_adviesNodig s op f = false := by
  simp [art2_lid1_adviesNodig, art1_dienstverband, h]

/-- Voor een gewoon betaald dienstverband hangt de plicht alleen van de tijd af: een zittende bewindspersoon moet altijd advies vragen, een gewezen
bewindspersoon tot en met de dag twee jaar na het ontslag. -/
theorem adviesNodig_gewoneBaan (o op : Dag) : art2_lid1_adviesNodig .zittend op {} = true ∧
    (art2_lid1_adviesNodig (.gewezen o) op {} = true ↔ o ≤ op ∧ op ≤ jarenLater o 2) := by
  simp [art2_lid1_adviesNodig, art1_dienstverband, binnenTweeJaar]

/-- **In een waterschap is het dagelijks bestuur vrijgesteld en het algemeen bestuur niet.** Onderdeel c gaat over algemeen vertegenwoordigende organen,
en een waterschap is dat niet; onderdeel l noemt alleen de voorzitter en het dagelijks bestuur. -/
theorem waterschap_alleenDagelijksBestuur (op : Dag) :
    art2_lid1_adviesNodig .zittend op { ambt := some .dagelijksBestuurWaterschap } = false ∧
      art2_lid1_adviesNodig .zittend op { ambt := some (.lidVan .waterschapsbestuur) } = true ∧
      art2_lid1_adviesNodig .zittend op { ambt := some (.lidVan .gemeenteraad) } = false := ⟨rfl, rfl, rfl⟩

/-- **Op Bonaire, Sint Eustatius en Saba is een eilandsraadslid vrijgesteld, maar de gezaghebber en een eilandgedeputeerde niet.** De burgemeester en de
wethouder, die in een gemeente hetzelfde doen, zijn dat wel. -/
theorem eiland_bestuurVergeten : art2_lid2_uitgezonderd (.lidVan .eilandsraad) = true ∧
    art2_lid2_uitgezonderd .gezaghebber = false ∧ art2_lid2_uitgezonderd .eilandgedeputeerde = false ∧
    art2_lid2_uitgezonderd .burgemeester = true ∧ art2_lid2_uitgezonderd .wethouder = true := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Art. 2 lid 7: wie de Minister-President over het verzoek moet informeren. Alleen "een bewindspersoon", niet een gewezen. -/
@[artikel "2" 7]
def art2_lid7_informeertMP : Status → Bool
  | .zittend => true
  | .gewezen _ => false

/-- Na het ontslag hoort de Minister-President niets van het verzoek, al blijft het advies zelf even hard nodig. -/
theorem art2_lid7_gewezenNiet (o op : Dag) (h : binnenTweeJaar o op = true) :
    art2_lid1_adviesNodig (.gewezen o) op {} = true ∧ art2_lid7_informeertMP (.gewezen o) = false ∧ art2_lid7_informeertMP .zittend = true := by
  simp [art2_lid1_adviesNodig, art1_dienstverband, h, art2_lid7_informeertMP]

/-! ## Het advies (lid 3 tot en met 6) -/

/-- Art. 2 lid 3: waarop het adviescollege let. -/
@[artikel "2" 3]
inductive Toetspunt where
  /-- a onder i: vertrouwelijke inzichten geven de nieuwe werkgever een voordeel. -/
  | vertrouwelijkeInzichten
  /-- a onder ii: een sterk vermoeden van een beloning voor eerdere gunsten. -/
  | beloningVoorGunsten
  /-- b: de geheimhoudingsplicht. -/
  | geheimhouding
  /-- c: het verbod van art. 3. -/
  | terugNaarMinisterie
  /-- c: het verbod van art. 4. -/
  | zakelijkContact
  deriving DecidableEq, Repr

/-- Art. 2 lid 5: de drie uitkomsten. -/
@[artikel "2" 5]
inductive Oordeel where
  | aanvaardbaar | onderVoorwaarden | nietAanvaardbaar
  deriving DecidableEq, Repr

/-- Art. 2 lid 5: het advies gaat in op alle toetspunten van lid 3. -/
@[artikel "2" 3, artikel "2" 5]
def art2_lid5_gemotiveerd (besproken : List Toetspunt) : Bool :=
  [Toetspunt.vertrouwelijkeInzichten, .beloningVoorGunsten, .geheimhouding, .terugNaarMinisterie, .zakelijkContact].all (besproken.contains ·)

/-- Geen toetspunt kan worden overgeslagen. -/
theorem art2_lid5_alles (l : List Toetspunt) : art2_lid5_gemotiveerd l = true ↔ ∀ t, t ∈ l := by
  simp only [art2_lid5_gemotiveerd, List.all_eq_true, List.contains_iff_mem]
  constructor
  · intro h t; exact h t (by cases t <;> simp)
  · intro h t _; exact h t

/-- Art. 2 lid 4 en 6: hoe vaak het college gelegenheid moet geven om te worden gehoord. Altijd één keer, en opnieuw bij een voornemen dat niet gunstig
is. -/
@[artikel "2" 4, artikel "2" 6]
def art2_hoorgelegenheden : Oordeel → Nat
  | .aanvaardbaar => 1
  | .onderVoorwaarden | .nietAanvaardbaar => 2

/-- Een tweede gelegenheid is er precies als het advies niet onvoorwaardelijk gunstig wordt. -/
theorem art2_lid6_opnieuw (o : Oordeel) : art2_hoorgelegenheden o = 2 ↔ o ≠ .aanvaardbaar := by cases o <;> decide

/-! ## De termijn (lid 8 en 9) -/

/-- Art. 2 lid 9: wat er tijdens de behandeling is gebeurd. -/
@[artikel "2" 9]
structure Behandeling where
  /-- a: de betrokkene "wordt gehoord". De gelegenheid alleen is niet genoeg. -/
  gehoord : Bool := false
  /-- b -/
  informatieGevraagd : Bool := false
  /-- c: in overleg verlengd. -/
  verlengd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2 lid 8 en 9: twee weken, of vier. -/
@[artikel "2" 8, artikel "2" 9]
def Behandeling.weken (b : Behandeling) : Nat := if b.gehoord || b.informatieGevraagd || b.verlengd then 4 else 2

/-- Art. 2 lid 8 en 9: de laatste dag voor het advies. De Algemene termijnenwet schuift een einde in het weekend of op een feestdag op. -/
@[artikel "2" 8, artikel "2" 9]
def art2_adviesUiterlijk (verzoek : Dag) (b : Behandeling) : Option Dag := einddag verzoek (.weken b.weken)

/-- **Vier weken is het maximum, ook als beide partijen meer tijd willen.** Verlengen in overleg geeft niet meer tijd dan een hoorzitting, en redenen
tellen niet op. -/
theorem art2_lid9_maximum (v : Dag) (b : Behandeling) : b.weken ≤ 4 ∧
    (b.weken = 2 ↔ b = {}) ∧ art2_adviesUiterlijk v { verlengd := true } = art2_adviesUiterlijk v { gehoord := true, informatieGevraagd := true, verlengd := true } := by
  refine ⟨?_, ?_, rfl⟩
  · unfold Behandeling.weken; split <;> decide
  · obtain ⟨g, i, l⟩ := b
    cases g <;> cases i <;> cases l <;> decide

/-- Een verzoek van 21 april 2026: twee weken later is het Bevrijdingsdag, dus het advies mag een dag later komen. Na een hoorzitting is het 19 mei. -/
theorem art2_lid8_bevrijdingsdag : art2_adviesUiterlijk (Datum.nr ⟨2026, 4, 21⟩) {} = some (Datum.nr ⟨2026, 5, 6⟩) ∧
    art2_adviesUiterlijk (Datum.nr ⟨2026, 4, 21⟩) { gehoord := true } = some (Datum.nr ⟨2026, 5, 19⟩) := by decide +kernel

/-! ## Openbaarheid (lid 10 tot en met 12) -/

/-- Art. 2 lid 10: de naam en het aanvaarde dienstverband staan op dag `op` op de website. Dat eindigt twee jaar na het ontslag. -/
@[artikel "2" 10]
def art2_lid10_naamOpWebsite (ontslag aanvaard op : Dag) : Bool := decide (aanvaard ≤ op) && binnenTweeJaar ontslag op

/-- Art. 2 lid 10: de gewezen bewindspersoon meldt de aanvaarding "binnen twee weken". -/
@[artikel "2" 10]
def art2_lid10_meldenUiterlijk (aanvaard : Dag) : Option Dag := einddag aanvaard (.weken 2)

/-- Art. 2 lid 11: het advies wordt openbaar "binnen twee weken nadat het desbetreffende dienstverband is aanvaard". Wordt niets aanvaard, dan begint
de termijn niet. -/
@[artikel "2" 11]
def art2_lid11_adviesOpenbaarUiterlijk (aanvaard : Option Dag) : Option Dag := aanvaard.bind (einddag · (.weken 2))

/-- Art. 2 lid 11: het advies staat "gedurende een periode van twee jaar" op de website, te rekenen vanaf de publicatie. -/
@[artikel "2" 11]
def art2_lid11_adviesOpWebsite (gepubliceerd op : Dag) : Bool := binnenTweeJaar gepubliceerd op

/-- **Zegt de betrokkene de baan af, dan blijft een negatief advies geheim.** Bij aanvaarding valt de laatste dag voor publicatie samen met die voor de
melding, zodat het college het pas die dag kan weten. -/
theorem art2_lid11_afgezien (a : Dag) : art2_lid11_adviesOpenbaarUiterlijk none = none ∧
    art2_lid11_adviesOpenbaarUiterlijk (some a) = art2_lid10_meldenUiterlijk a := ⟨rfl, rfl⟩

/-- **De naam verdwijnt eerder van de website dan het advies.** Ontslag op 23 februari 2026, baan aanvaard en advies gepubliceerd op 24 januari 2028: een
maand later is de naam weg, terwijl het advies nog bijna twee jaar blijft staan. -/
theorem naam_korterDanAdvies :
    let ontslag := Datum.nr ⟨2026, 2, 23⟩; let aanvaard := Datum.nr ⟨2028, 1, 24⟩
    art2_lid10_naamOpWebsite ontslag aanvaard (Datum.nr ⟨2028, 2, 23⟩) = true ∧
      art2_lid10_naamOpWebsite ontslag aanvaard (Datum.nr ⟨2028, 2, 24⟩) = false ∧
      art2_lid11_adviesOpWebsite aanvaard (Datum.nr ⟨2030, 1, 24⟩) = true ∧
      art2_lid11_adviesOpWebsite aanvaard (Datum.nr ⟨2030, 1, 25⟩) = false := by decide +kernel

/-- Een document in een adviesprocedure. -/
@[artikel "2" 11, artikel "2" 12]
inductive Document where
  | advies
  /-- Lid 12: "Documenten betreffende het verzoek om een advies". -/
  | betreffendeHetVerzoek
  deriving DecidableEq, Repr

/-- Art. 2 lid 12: alleen de stukken rond het verzoek zijn niet openbaar; voor het advies zelf geldt lid 11. -/
@[artikel "2" 12]
def art2_lid12_nietOpenbaar : Document → Bool
  | .advies => false
  | .betreffendeHetVerzoek => true

end Wetgeving.WetVervolgfunctiesBewindspersonen
