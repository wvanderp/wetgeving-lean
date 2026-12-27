import Basis.VerkeerdeVerwijzing
import Basis.Kalender
import Wetgeving.Rijk.Comptabiliteitswet2016.H01.Begrippen

/-!
# Comptabiliteitswet 2016, hoofdstuk 7 § 1: de Algemene Rekenkamer (art. 7.1–7.11)

Bron: BWBR0039429, toestand van 4 juni 2026.
<https://wetten.overheid.nl/BWBR0039429/2026-06-04>
-/

namespace Wetgeving.Comptabiliteitswet2016

/-! ## Samenstelling en benoeming (art. 7.1–7.4 en 7.6) -/

/-- De samenstelling van de Algemene Rekenkamer (art. 7.1 lid 1 en 7.3). -/
@[artikel "7.1" 1, artikel "7.3" 1]
structure Rekenkamer where
  gewoon : Nat
  buitengewoon : Nat
  secretaris : Bool
  deriving DecidableEq, Repr

/-- Art. 7.1 lid 1 en 7.3 lid 1: precies drie leden in gewone dienst, hooguit drie in buitengewone dienst, en een secretaris. -/
@[artikel "7.1" 1, artikel "7.3" 1]
def Rekenkamer.voltallig (r : Rekenkamer) : Bool := r.gewoon == 3 && decide (r.buitengewoon ≤ 3) && r.secretaris

/-- Art. 7.1 lid 4: is de aanbevelingslijst lang genoeg? "ten minste vier kandidaten". De Kamer hoeft haar niet te volgen. -/
@[artikel "7.1" 3, artikel "7.1" 4]
def aanbevelingInOrde (kandidaten : List Nat) : Bool := decide (4 ≤ kandidaten.length)

/-- Wie een koninklijk besluit over de top van de Rekenkamer voordraagt (art. 7.1 lid 2 en 7.3 lid 2). -/
@[artikel "7.1" 2, artikel "7.3" 2]
inductive Rekenkamerfunctie where
  | president | secretaris
  deriving DecidableEq, Repr

/-- Art. 7.1 lid 2 en 7.3 lid 2: is de benoeming in orde? De president komt uit de drie gewone leden, op voordracht van de minister van Binnenlandse Zaken; de secretaris op voordracht van de Rekenkamer zelf. -/
@[artikel "7.1" 2, artikel "7.3" 2]
def Rekenkamerfunctie.benoembaar (voordrachtRekenkamer voordrachtBZK gewoonLid : Bool) : Rekenkamerfunctie → Bool
  | .president => voordrachtBZK && gewoonLid
  | .secretaris => voordrachtRekenkamer

/-- **Haar secretaris kiest de Rekenkamer zelf, haar president niet.** Een buitengewoon lid kan geen president worden. Zonder derde gewoon lid is zij niet voltallig. -/
theorem rekenkamer_top (a b : Bool) (n : Nat) : Rekenkamerfunctie.president.benoembaar true false true = false ∧ Rekenkamerfunctie.president.benoembaar a b false = false ∧ Rekenkamerfunctie.president.benoembaar a true true = true ∧ Rekenkamerfunctie.secretaris.benoembaar true a b = true ∧ Rekenkamerfunctie.secretaris.benoembaar false a b = false ∧
    ((Rekenkamer.mk n 0 true).voltallig = true ↔ n = 3) ∧ ((Rekenkamer.mk 3 n true).voltallig = true ↔ n ≤ 3) ∧ (Rekenkamer.mk 3 n false).voltallig = false := by
  cases a <;> cases b <;> simp [Rekenkamerfunctie.benoembaar, Rekenkamer.voltallig]

/-- Een kandidaat of zittend lid (art. 7.4). -/
@[artikel "7.4" 1, artikel "7.4" 2, artikel "7.4" 3]
structure Rekenkamerlid where
  nederlander : Bool
  /-- Lid 2: een andere openbare betrekking met vaste beloning, of lid van een gekozen publiek college zoals een gemeenteraad. -/
  openbareBetrekking : Bool
  /-- Lid 2: ontheffing bij koninklijk besluit, de Rekenkamer gehoord. -/
  ontheffing : Bool
  /-- Lid 2: de onverenigbaarheid volgt ook uit een ander wettelijk voorschrift. -/
  ookElders : Bool
  /-- Lid 3: een betrekking die onafhankelijkheid of vertrouwen schaadt (oordeel). -/
  ongewensteBetrekking : Bool
  deriving DecidableEq, Repr

/-- Art. 7.4 lid 2 en 3: is er geen onverenigbare betrekking? Geldt ook voor de secretaris. -/
@[artikel "7.4" 2, artikel "7.4" 3]
def Rekenkamerlid.betrekkingenToegestaan (l : Rekenkamerlid) : Bool := (!l.openbareBetrekking || (l.ontheffing && !l.ookElders)) && !l.ongewensteBetrekking

/-- Art. 7.4 lid 1–3: kan deze persoon lid zijn? -/
@[artikel "7.4" 1, artikel "7.4" 2, artikel "7.4" 3]
def Rekenkamerlid.magLidZijn (l : Rekenkamerlid) : Bool := l.nederlander && l.betrekkingenToegestaan

/-- **Een Rekenkamerlid kan met ontheffing in een gemeenteraad zitten, maar niet als een andere wet het ook verbiedt.** Voor een ongewenste nevenfunctie bestaat geen ontheffing. -/
theorem rekenkamerlid_ontheffing (o e : Bool) : (Rekenkamerlid.mk true true o e false).magLidZijn = (o && !e) ∧ (Rekenkamerlid.mk true false o e true).magLidZijn = false ∧ (Rekenkamerlid.mk true false o e false).magLidZijn = true ∧ (Rekenkamerlid.mk false false o e false).magLidZijn = false := by cases o <;> cases e <;> decide

/-- Art. 7.6: voor wie de eed wordt afgelegd. -/
@[artikel "7.6" 1, artikel "7.6" 2]
inductive Eedafnemer where
  | koning
  /-- Door de Koning gemachtigd, in een vergadering van het college. -/
  | president (gemachtigd inCollegevergadering : Bool)
  deriving DecidableEq, Repr

/-- Art. 7.6: is de eed geldig afgenomen? De president kan zichzelf niet beëdigen; ambtenaren beëdigt hij altijd (art. 7.11 lid 4). -/
@[artikel "7.6" 1, artikel "7.6" 2]
def Eedafnemer.geldig (vanPresident : Bool) : Eedafnemer → Bool
  | .koning => true
  | .president gemachtigd vergadering => !vanPresident && gemachtigd && vergadering

/-- De president legt de eed altijd bij de Koning af. -/
theorem eed_president (g v p : Bool) : (Eedafnemer.president g v).geldig true = false ∧ ((Eedafnemer.president g v).geldig false = true ↔ g = true ∧ v = true) ∧ Eedafnemer.koning.geldig p = true := by cases g <;> cases v <;> cases p <;> decide

/-! ## Ontslag (art. 7.5) -/

/-- Art. 7.5 lid 1: ingang van ontslag op verzoek of wegens leeftijd: "de eerste dag van de volgende maand". -/
@[artikel "7.5" 1]
def ontslagIngang (aanleiding : Datum) : Datum := if aanleiding.maand = 12 then ⟨aanleiding.jaar + 1, 1, 1⟩ else ⟨aanleiding.jaar, aanleiding.maand + 1, 1⟩

/-- Art. 7.5 lid 1: de laatste dag in dienst is altijd de laatste dag van de maand; de ingang is een bestaande datum. -/
theorem ontslagIngang_voorbeeld : ontslagIngang (Datum.plusJaren ⟨1956, 12, 1⟩ 70) = ⟨2027, 1, 1⟩ ∧ ontslagIngang (Datum.plusJaren ⟨1957, 1, 31⟩ 70) = ⟨2027, 2, 1⟩ ∧ (Datum.nr (ontslagIngang ⟨2028, 2, 3⟩)) = Datum.nr ⟨2028, 2, 29⟩ + 1 := by decide +kernel

theorem ontslagIngang_geldig (d : Datum) (h : d.geldig = true) : (ontslagIngang d).geldig = true ∧ (ontslagIngang d).dag = 1 := by
  obtain ⟨j, m, g⟩ := d
  simp only [Datum.geldig, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, _⟩, _⟩ := h
  have hm : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12 := by omega
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ontslagIngang, Datum.geldig, Kalender.maandLengte] <;> (try split) <;> omega

/-- Bepalingen van hoofdstuk 6A van de Wet rechtspositie rechterlijke ambtenaren die voor de Rekenkamer uitvallen (art. 7.5 lid 2). Het tweede deel is het lid of onderdeel; leeg: het hele artikel. -/
@[artikel "7.5" 2]
def ontslagregelsUitgezonderd : List (String × String) :=
  [("46b", ""), ("46c", "b"), ("46c", "c"), ("46ca", "1b"), ("46ca", "1c"), ("46ca", "2"), ("46ca", "3"), ("46d", ""), ("46i", "1c"), ("46k", ""), ("46q", "")]

/-- Art. 7.5 lid 2: geldt deze bepaling voor een Rekenkamerlid? -/
@[artikel "7.5" 2]
def ontslagregelGeldt (artikel onderdeel : String) : Bool := !(ontslagregelsUitgezonderd.contains (artikel, onderdeel) || ontslagregelsUitgezonderd.contains (artikel, ""))

vereist WetRechtspositieRechterlijkeAmbtenaren art "46c" voor ontslagregelGeldt omdat "gronden voor een disciplinaire maatregel"
vereist WetRechtspositieRechterlijkeAmbtenaren art "46ca" voor ontslagregelGeldt omdat "disciplinaire maatregelen, ook ontslag"
vereist WetRechtspositieRechterlijkeAmbtenaren art "46l" voor ontslagregelGeldt omdat "ontslag bij ongeschiktheid, onverenigbaar ambt en verlies van het Nederlanderschap"

/-- De maatregelen van art. 46ca lid 1 Wet rechtspositie rechterlijke ambtenaren. -/
@[artikel "7.5" 2]
inductive Tuchtmaatregel where
  | berisping | inhoudingSalaris | schorsing | ontslag
  deriving DecidableEq, Repr

/-- Het onderdeel van art. 46ca waarin de maatregel staat. -/
@[artikel "7.5" 2]
def Tuchtmaatregel.onderdeel : Tuchtmaatregel → String
  | .berisping => "1a" | .inhoudingSalaris => "1b" | .schorsing => "1c" | .ontslag => "1d"

/-- Art. 7.5 lid 2: wie de maatregel aan een Rekenkamerlid oplegt. `none`: niemand, hij is uitgezonderd. -/
@[artikel "7.5" 2]
def Tuchtmaatregel.opgelegdDoor (m : Tuchtmaatregel) : Option String :=
  if !ontslagregelGeldt "46ca" m.onderdeel then none else if m = .berisping then some "president van de Algemene Rekenkamer" else some "Hoge Raad"

/-- **Voor een Rekenkamerlid is het een berisping of ontslag; daartussen zit niets.** Korten op salaris en schorsen als straf vallen uit. En anders dan een rechter kan het lid al worden ontslagen omdat het zijn ambtsplichten verwaarloost: het verbod daarop, art. 46ca lid 2, geldt voor de Rekenkamer niet. -/
theorem tucht_allesOfNiets (m : Tuchtmaatregel) : (m.opgelegdDoor = none ↔ m = .inhoudingSalaris ∨ m = .schorsing) ∧ Tuchtmaatregel.berisping.opgelegdDoor = some "president van de Algemene Rekenkamer" ∧ Tuchtmaatregel.ontslag.opgelegdDoor = some "Hoge Raad" ∧ ontslagregelGeldt "46ca" "2" = false ∧ ontslagregelGeldt "46c" "a" = true ∧ ontslagregelGeldt "46l" "1a" = true := by
  cases m <;> decide +kernel

/-- Art. 7.5 lid 2 onder e: de Rekenkamer doet zelf de voordracht "bedoeld in de artikelen 46i, vierde lid, en 46l, tweede lid". -/
@[artikel "7.5" 2]
def art7_5_voordracht : List (String × Nat) := [("46i", 4), ("46l", 2)]

/-- De leden van die artikelen die in de geldende tekst (toestand 1 januari 2026) over een voordracht voor ontslag of een ander ambt bij koninklijk besluit gaan. -/
@[artikel "7.5" 2]
def wrraVoordracht : List (String × Nat) := [("46i", 5), ("46l", 2)]

/-- **De verwijzing voor ontslag wegens ziekte is verouderd.** Art. 46i lid 4 verlengt nu de termijn van twee jaar; de voordracht staat in lid 5. Bij art. 46l klopt het nog. -/
@[verkeerdeVerwijzing in "7.5" lid 2 onder "e", staat WetRechtspositieRechterlijkeAmbtenaren "46i" lid 4, bedoeld WetRechtspositieRechterlijkeAmbtenaren "46i" lid 5]
theorem art7_5_verouderdeVerwijzing : art7_5_voordracht.filter (!wrraVoordracht.contains ·) = [("46i", 4)] ∧ wrraVoordracht.contains ("46i", 5) = true := by decide +kernel

vereist WetRechtspositieRechterlijkeAmbtenaren art "46i" voor art7_5_voordracht omdat "ontslag wegens ziekte op eigen verzoek"

/-- Waarom een lid vertrekt (art. 7.5 lid 1–3). -/
@[artikel "7.5" 1, artikel "7.5" 2, artikel "7.5" 3]
inductive Vertrekreden where
  | eigenVerzoek | leeftijd
  /-- Een grond uit hoofdstuk 6A van de Wet rechtspositie rechterlijke ambtenaren. -/
  | wrraGrond
  /-- Lid 3: een ongewenste betrekking (art. 7.4 lid 3). -/
  | ongewensteBetrekking
  | politiekeOnvrede
  deriving DecidableEq, Repr

/-- Art. 7.5: wordt het lid door de Hoge Raad ontslagen? `none`: het is geen reden voor ontslag. -/
@[artikel "7.5" 1, artikel "7.5" 2, artikel "7.5" 3]
def Vertrekreden.doorHogeRaad : Vertrekreden → Option Bool
  | .eigenVerzoek | .leeftijd => some false
  | .wrraGrond | .ongewensteBetrekking => some true
  | .politiekeOnvrede => none

/-! ## Vergaderen en besluiten (art. 7.2, 7.8–7.10) -/

/-- Art. 7.1 lid 1 en 7.2 lid 1: hoeveel leden het college telt voor een zaak: de gewone leden en de opgeroepen buitengewone leden. -/
@[artikel "7.1" 1, artikel "7.2" 1, artikel "7.2" 2]
def collegeleden (gewoon opgeroepen : Nat) : Nat := gewoon + opgeroepen

/-- Een stemming in het college (art. 7.9). -/
@[artikel "7.9" 1, artikel "7.9" 2, artikel "7.9" 3]
structure Collegestemming where
  leden : Nat
  aanwezig : Nat
  voor : Nat
  tegen : Nat
  presidentVoor : Bool
  deriving DecidableEq, Repr

/-- Art. 7.9 lid 3: is de meerderheid van de leden aanwezig? -/
@[artikel "7.9" 3]
def Collegestemming.quorum (s : Collegestemming) : Bool := decide (s.leden < 2 * s.aanwezig)

/-- Art. 7.9: is het voorstel aangenomen? Bij gelijke stand beslist de president. -/
@[artikel "7.9" 1, artikel "7.9" 2, artikel "7.9" 3]
def Collegestemming.aangenomen (s : Collegestemming) : Bool := s.quorum && (decide (s.tegen < s.voor) || (s.voor == s.tegen && s.presidentVoor))

/-- **Zijn er maar twee van de drie leden, dan beslist de president eigenlijk alleen**: bij onenigheid staakt de stemming, en dan geldt zijn of haar stem. Alleen kan de president niets besluiten. Met zijn drieën kan de president wel worden overstemd. -/
theorem president_beslist (p : Bool) : (Collegestemming.mk (collegeleden 3 0) 2 1 1 p).aangenomen = p ∧ (Collegestemming.mk (collegeleden 3 0) 1 1 0 p).aangenomen = false ∧ (Collegestemming.mk (collegeleden 3 0) 3 2 1 p).aangenomen = true ∧ (Collegestemming.mk (collegeleden 3 0) 3 1 2 p).aangenomen = false ∧
    (Collegestemming.mk (collegeleden 3 1) 2 2 0 p).quorum = false := by cases p <;> decide

/-- Een lid in gewone dienst, voor de vervanging van de president (art. 7.8 lid 3). -/
@[artikel "7.8" 3]
structure Lidgegevens where
  naam : String
  benoemd : Dag
  aanwezig : Bool
  deriving DecidableEq, Repr

/-- Van twee leden degene die het langst geleden is benoemd. -/
@[artikel "7.8" 3]
def eerstBenoemde (a b : Lidgegevens) : Lidgegevens := if b.benoemd < a.benoemd then b else a

/-- Art. 7.8 lid 3: wie de president waarneemt: het aanwezige lid in gewone dienst "dat naar rang van benoeming het oudst is". -/
@[artikel "7.8" 3]
def waarnemer (gewoneLeden : List Lidgegevens) : Option Lidgegevens :=
  match gewoneLeden.filter (·.aanwezig) with
  | [] => none
  | l :: rest => some (rest.foldl eerstBenoemde l)

/-- **Niet de oudste in jaren neemt waar, maar wie het langst zit.** Is die er niet, dan het andere lid. -/
theorem waarnemer_langstZittend (a : Bool) : let x : Lidgegevens := ⟨"X", 100, a⟩; let y : Lidgegevens := ⟨"Y", 200, true⟩
    waarnemer [y, x] = some (if a then x else y) ∧ waarnemer [] = none ∧ waarnemer [{ x with aanwezig := false }] = none := by cases a <;> decide

/-- Art. 7.8 lid 2: welke stukken de president in het college brengt: alle, behalve wat het reglement van orde uitzondert. -/
@[artikel "7.8" 1, artikel "7.8" 2, artikel "7.7"]
def stukNaarCollege (uitgezonderdInReglement reglementInStaatscourant : Bool) : Bool := !(uitgezonderdInReglement && reglementInStaatscourant)

/-- Art. 7.10: mag een lid of de secretaris bij deze zaak zijn? `graad`: de graad van bloed- of aanverwantschap met de betrokkene; 0 is het lid zelf, `none` geen familie. -/
@[artikel "7.10" 1, artikel "7.10" 2]
def magMeebeslissen (graad : Option Nat) (partner eigenRekening : Bool) : Bool := graad.all (fun g => decide (3 < g)) && !partner && !eigenRekening

/-- **Over de zaak van een oom of tante mag een lid niet meebeslissen, over die van een kind van die oom wel**: een oom is familie in de derde graad, een volle neef in de vierde. -/
theorem verschoning_graad (g : Nat) (p : Bool) : (magMeebeslissen (some g) false false = true ↔ 3 < g) ∧ magMeebeslissen none true p = false ∧ magMeebeslissen none p true = false ∧ magMeebeslissen none false false = true ∧ stukNaarCollege true true = false ∧ stukNaarCollege true false = true ∧ stukNaarCollege false p = true := by
  cases p <;> simp [magMeebeslissen, stukNaarCollege]

/-- De ambtenaren van de Rekenkamer (art. 7.11). -/
@[artikel "7.11" 1, artikel "7.11" 2, artikel "7.11" 3, artikel "7.11" 4]
structure Rekenkamerambtenaar where
  /-- Lid 1: aangenomen door het college, of door de secretaris als het college dat opdroeg. -/
  doorSecretaris : Bool
  secretarisGemachtigd : Bool
  /-- Lid 4: beëdigd door de president. -/
  beedigdDoorPresident : Bool
  /-- Lid 3: een afwijkende arbeidsvoorwaarde, en of de Rekenkamer daarom vroeg en zij in de cao staat. -/
  afwijkendeVoorwaarde : Bool
  opVerzoekInCao : Bool
  deriving DecidableEq, Repr

@[inherit_doc Rekenkamerambtenaar, artikel "7.11" 1, artikel "7.11" 2, artikel "7.11" 3, artikel "7.11" 4]
def Rekenkamerambtenaar.inOrde (a : Rekenkamerambtenaar) : Bool := (!a.doorSecretaris || a.secretarisGemachtigd) && a.beedigdDoorPresident && (!a.afwijkendeVoorwaarde || a.opVerzoekInCao)

/-- De cao van het Rijk geldt, en afwijken kan alleen als de Rekenkamer het zelf vraagt. -/
theorem rekenkamerambtenaar_cao (d m b : Bool) : (Rekenkamerambtenaar.mk d m b true false).inOrde = false ∧ (Rekenkamerambtenaar.mk false m true true true).inOrde = true ∧ (Rekenkamerambtenaar.mk true false b false false).inOrde = false ∧ (Rekenkamerambtenaar.mk d m false false false).inOrde = false ∧ (Rekenkamerambtenaar.mk true true true false false).inOrde = true := by
  cases d <;> cases m <;> cases b <;> decide

end Wetgeving.Comptabiliteitswet2016
