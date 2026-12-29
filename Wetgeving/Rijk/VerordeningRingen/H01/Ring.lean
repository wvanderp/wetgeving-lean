import Basis.Verwijzing
import Basis.VerkeerdeVerwijzing
import Basis.Kalender
import Basis.Tijd

/-!
# Verordening ringen: bestuur, vergadering en stemmen in een ring van notarissen

Bron: BWBR0011167, toestand 26 december 2026. <https://wetten.overheid.nl/BWBR0011167/2026-12-26>

Een ring is een afdeling van de Koninklijke Notariële Beroepsorganisatie.

Keuze: "ten minste tien dagen voor de vergadering" telt de dag van de vergadering niet mee. De zin over dagen die niet meetellen, betrekken
wij alleen op de spoedtermijn van drie dagen, waar hij bij staat.
-/

namespace Wetgeving.VerordeningRingen

/-! ## Bestuur (art. 1 en 1a) -/

/-- Art. 1 lid 3: het begin van de zittingstermijn. `gekozen`: de dag van de ringvergadering; `defungeert`: de dag waarop de voorganger
aftreedt, `none` bij een vacature. -/
@[artikel "1" 3]
def art1_lid3_begin (gekozen : Datum) (defungeert : Option Dag) : Dag :=
  match defungeert with
  | none => gekozen.nr
  | some d => max d (Kalender.maandenLater (Datum.nr { gekozen with dag := 1 }) 1)

/-- Wie een belangenconflict meldt (art. 1a). -/
@[artikel "1a"]
inductive Melder where
  | voorzitter | plaatsvervangendVoorzitter | anderBestuurslid
  deriving DecidableEq, Repr

/-- Wie iets beoordeelt of moet horen. -/
inductive Instantie where
  | ringvoorzitter | plaatsvervangendRingvoorzitter | geheelRingbestuur | voorzitterLedenraad
  deriving DecidableEq, Repr

/-- Art. 1a lid 1: moet het bestuurslid dit melden? -/
@[artikel "1a" 1]
def art1a_lid1_meldplicht (mogelijkConflict afbreukrisico : Bool) : Bool := mogelijkConflict || afbreukrisico

/-- Art. 1a lid 2 en 3: bij wie de melding terechtkomt. -/
@[artikel "1a" 2, artikel "1a" 3]
def art1a_ontvanger : Melder → Instantie
  | .voorzitter => .plaatsvervangendRingvoorzitter
  | _ => .ringvoorzitter

/-- Art. 1a lid 2 en 3: wie beoordeelt of tijdelijk terugtreden is aangewezen: bij twijfel het hele bestuur. -/
@[artikel "1a" 2, artikel "1a" 3]
def art1a_beoordelaar (m : Melder) (twijfel : Bool) : Instantie := if twijfel then .geheelRingbestuur else art1a_ontvanger m

/-- Art. 1a lid 4: overleg met de voorzitter van de ledenraad, alleen bij een melding van de ringvoorzitter. -/
@[artikel "1a" 4]
def art1a_lid4_overleg (m : Melder) : Bool := m == .voorzitter

/-- **Niemand beoordeelt alleen zijn eigen melding.** Bij twijfel beslist wel het hele bestuur, en daar zit de melder zelf in: de verordening
sluit die niet uit. -/
theorem art1a_nietZelf (m : Melder) :
    (m = .voorzitter → art1a_beoordelaar m false ≠ .ringvoorzitter) ∧
      (m = .plaatsvervangendVoorzitter → art1a_beoordelaar m false ≠ .plaatsvervangendRingvoorzitter) ∧
      art1a_beoordelaar m true = .geheelRingbestuur := by cases m <;> decide

/-- De voorzitter van de ledenraad hoort het alleen als de ringvoorzitter zelf een conflict meldt, en dat is het geval waarin de
plaatsvervanger ontvangt. -/
theorem art1a_lid4_alleenVoorzitter (m : Melder) :
    art1a_lid4_overleg m = true ↔ art1a_ontvanger m = .plaatsvervangendRingvoorzitter := by cases m <;> decide

/-! ## Oproeping en agenda (art. 2 en 5 lid 2) -/

/-- Art. 2 lid 2: de laatste dag voor de oproeping. Bij spoed liggen er drie volle dagen tussen. -/
@[artikel "2" 2]
def art2_lid2_oproepUiterlijk (vergadering : Dag) (spoed : Bool) : Dag := if spoed then vergadering - 4 else vergadering - 10

/-- Art. 2 lid 4: een voorstel van een lid is ten minste zeven dagen voor de vergadering binnen. -/
@[artikel "2" 4]
def art2_lid4_voorstelUiterlijk (vergadering : Dag) : Dag := vergadering - 7

/-- Art. 5 lid 2: leden stellen een kandidaat voor de ledenraad ten minste vier weken voor de vergadering. -/
@[artikel "5" 2]
def art5_lid2_kandidaatUiterlijk (vergadering : Dag) : Dag := vergadering - weken 4

/-- **Wie op de oproeping wacht, kan geen kandidaat meer stellen.** Tien dagen vooraf oproepen is genoeg, maar kandidaten moeten dan al
achttien dagen binnen zijn. Voor een gewoon voorstel zijn er na de oproeping nog drie dagen; bij spoed is ook die termijn voorbij. -/
theorem oproep_teLaatVoorKandidaat (v : Nat) (h : 28 ≤ v) :
    art5_lid2_kandidaatUiterlijk v + 18 = art2_lid2_oproepUiterlijk v false ∧
      art2_lid2_oproepUiterlijk v false + 3 = art2_lid4_voorstelUiterlijk v ∧
      art2_lid4_voorstelUiterlijk v < art2_lid2_oproepUiterlijk v true := by
  have h1 : v - 28 + 18 = v - 10 := by omega
  have h2 : v - 10 + 3 = v - 7 := by omega
  have h3 : v - 7 < v - 4 := by omega
  exact ⟨h1, h2, h3⟩

/-- Art. 2 lid 6: zoveel leden kunnen een vergadering afdwingen: ten minste tien procent. -/
@[artikel "2" 6]
def art2_lid6_genoeg (leden verzoekers : Nat) : Bool := decide (leden ≤ 10 * verzoekers)

/-- Art. 5 lid 1: tien procent van de leden, of twintig leden, kan een kandidaat voor de ledenraad stellen. -/
@[artikel "5" 1]
def art5_lid1_genoeg (leden steun : Nat) : Bool := decide (leden ≤ 10 * steun) || decide (20 ≤ steun)

/-- **In een ring met meer dan tweehonderd leden is een kandidaat stellen makkelijker dan een vergadering afdwingen.** In een kleinere ring is
het gelijk. -/
theorem kandidaat_makkelijker (leden : Nat) :
    (∃ n, art5_lid1_genoeg leden n = true ∧ art2_lid6_genoeg leden n = false) ↔ 200 < leden := by
  simp only [art5_lid1_genoeg, art2_lid6_genoeg, Bool.or_eq_true, decide_eq_true_eq, decide_eq_false_iff_not]
  constructor
  · rintro ⟨n, h1, h2⟩; omega
  · intro h; exact ⟨20, by omega, by omega⟩

/-- Art. 2 lid 7: is er vier weken na het verzoek geen vergadering, dan mogen de verzoekers haar zelf beleggen, op kosten van de ring. -/
@[artikel "2" 7]
def art2_lid7_zelfBeleggen (verzoek : Dag) (gehouden : Option Dag) : Bool := !gehouden.any (· ≤ verzoek + weken 4)

/-- Het bestuur kan het verzoek ook negeren: dan begint het zelf beleggen na vier weken, en een vergadering een dag te laat telt niet. -/
theorem art2_lid7_teLaat (v : Dag) :
    art2_lid7_zelfBeleggen v none = true ∧ art2_lid7_zelfBeleggen v (some (v + 28)) = false ∧
      art2_lid7_zelfBeleggen v (some (v + 29)) = true := by
  simp [art2_lid7_zelfBeleggen, weken]

/-! ## Stemmen (art. 4 en 6) -/

/-- Art. 4 lid 2: hoeveel stemmen iemand mag uitbrengen, met zoveel volmachten: nooit meer dan twee, en een bestuurslid van de ring niet voor
een ander. -/
@[artikel "4" 1, artikel "4" 2]
def art4_lid2_stemmen (bestuurslid : Bool) (volmachten : Nat) : Nat := if bestuurslid then 1 else min 2 (1 + volmachten)

/-- Een stemming; blanco en ongeldige stemmen tellen niet mee. -/
@[artikel "4" 3, artikel "6" 1]
structure Stemming where
  voor : Nat
  tegen : Nat
  /-- Leden van de ring. -/
  leden : Nat
  /-- Aanwezig of vertegenwoordigd. -/
  aanwezig : Nat
  deriving DecidableEq, Repr

/-- Art. 4 lid 3 en 5: volstrekte meerderheid; bij staking is het voorstel verworpen. -/
@[artikel "4" 3, artikel "4" 5]
def art4_lid3_aangenomen (s : Stemming) : Bool := decide (s.tegen < s.voor)

/-- Art. 6 lid 1: schorsing of ontslag: twee derde van de geldige stemmen, met een derde van de leden aanwezig of vertegenwoordigd.

De bepaling noemt "artikel 5 leden 5 en 8", maar art. 5 heeft zeven leden. De schorsing staat in lid 6. -/
@[artikel "6" 1]
def art6_lid1_aangenomen (s : Stemming) : Bool :=
  decide (2 * (s.voor + s.tegen) ≤ 3 * s.voor) && decide (0 < s.voor) && decide (s.leden ≤ 3 * s.aanwezig)

verkeerdeVerwijzing in "6" lid 1, staat "5" lid 8, bedoeld "5" lid 6, omdat "art. 5 heeft zeven leden; de schorsing staat in lid 6"

/-- Wat voor ontslag genoeg is, is ook een gewone meerderheid. Andersom niet: met zes tegen vier gaat een voorstel door, maar een ontslag
niet. -/
theorem art6_lid1_strenger (s : Stemming) (h : art6_lid1_aangenomen s = true) : art4_lid3_aangenomen s = true := by
  simp only [art6_lid1_aangenomen, art4_lid3_aangenomen, Bool.and_eq_true, decide_eq_true_eq] at *; omega

theorem art6_lid1_echtStrenger :
    art4_lid3_aangenomen ⟨6, 4, 10, 10⟩ = true ∧ art6_lid1_aangenomen ⟨6, 4, 10, 10⟩ = false ∧
      art6_lid1_aangenomen ⟨20, 10, 91, 30⟩ = false ∧ art6_lid1_aangenomen ⟨20, 10, 90, 30⟩ = true := by decide

/-- Stemt iedereen die er is, dan is voor een ontslag ten minste twee negende van de hele ring nodig. -/
theorem art6_lid1_tweeNegende (s : Stemming) (h : art6_lid1_aangenomen s = true) (hs : s.voor + s.tegen = s.aanwezig) :
    2 * s.leden ≤ 9 * s.voor := by
  simp only [art6_lid1_aangenomen, Bool.and_eq_true, decide_eq_true_eq] at h; omega

/-- Art. 1 lid 5, 5 lid 6 en 6 lid 2: een schorsing eindigt na drie maanden, tenzij dan over ontslag is beslist. `none`: ontslagen. -/
@[artikel "1" 5, artikel "5" 6, artikel "6" 2]
def art6_lid2_einde (geschorst : Dag) (ontslag : Option Dag) : Option Dag :=
  if ontslag.any (· ≤ Kalender.maandenLater geschorst 3) then none else some (Kalender.maandenLater geschorst 3)

/-- Een schorsing van 15 januari 2027 eindigt op 15 april; een ontslagbesluit van 16 april komt te laat om haar te laten doorlopen. -/
theorem art6_lid2_teLaat :
    let g := Datum.nr ⟨2027, 1, 15⟩
    art6_lid2_einde g (some (Datum.nr ⟨2027, 4, 15⟩)) = none ∧
      art6_lid2_einde g (some (Datum.nr ⟨2027, 4, 16⟩)) = some (Datum.nr ⟨2027, 4, 15⟩) := by decide +kernel

/-- Art. 5 lid 5 onder a: de zittingsduur in de ledenraad, in jaren: drie, en na directe herbenoeming nog drie. -/
@[artikel "5" 5]
def art5_lid5_jaren (herbenoemd : Bool) : Nat := if herbenoemd then 6 else 3

vereist WetOpHetNotarisambt art "67" lid 1 voor art5_lid5_jaren omdat "representatieve afvaardiging in de ledenraad (art. 5 lid 3)"

/-- Een herbenoeming verdubbelt de termijn; een derde termijn is er niet. -/
theorem art5_lid5_hoogstensZes (b : Bool) : art5_lid5_jaren b ≤ 6 ∧ art5_lid5_jaren true = 2 * art5_lid5_jaren false := by cases b <;> decide

/-- Wie in april is gekozen als opvolger van iemand die al weg is, begint op 1 mei; blijft de voorganger tot juli, dan pas dan. In een vacature
begint de termijn meteen. -/
theorem art1_lid3_voorbeelden :
    art1_lid3_begin ⟨2027, 4, 15⟩ (some (Datum.nr ⟨2027, 4, 1⟩)) = Datum.nr ⟨2027, 5, 1⟩ ∧
      art1_lid3_begin ⟨2027, 4, 15⟩ (some (Datum.nr ⟨2027, 7, 1⟩)) = Datum.nr ⟨2027, 7, 1⟩ ∧
      art1_lid3_begin ⟨2027, 4, 15⟩ none = Datum.nr ⟨2027, 4, 15⟩ := by decide +kernel

/-- Twee stemmen per persoon is het maximum, hoeveel volmachten iemand ook heeft; een bestuurslid heeft er altijd één. -/
theorem art4_lid2_hoogstensTwee (b : Bool) (n : Nat) : art4_lid2_stemmen b n ≤ 2 ∧ art4_lid2_stemmen true n = 1 := by
  unfold art4_lid2_stemmen; constructor
  · split <;> omega
  · rfl

/-- Het afbreukrisico voor het notariaat is een eigen grond: ook zonder belangenconflict moet het worden gemeld. -/
theorem art1a_lid1_afbreukrisico (c : Bool) : art1a_lid1_meldplicht c true = true := by cases c <;> rfl

end Wetgeving.VerordeningRingen
