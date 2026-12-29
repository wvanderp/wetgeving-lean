import Wetgeving.Rijk.Kieswet.HD.Registratie
import Wetgeving.Rijk.WetOpDeIdentificatieplicht.H01.Documenten

/-!
# Kieswet, hoofdstuk J, K en L: stemmen in het stemlokaal, met een kiezerspas en bij volmacht

Bron: BWBR0004627, toestand 1 oktober 2026 (zie `HA/Begrippen.lean`). De termijnen voor verzoeken staan in
`HC/Termijnen.lean`; briefstemmen in `HJ/Briefstemmen.lean`; wat de volmachtgever moet doen in `HJ/Volmachtgever.lean`.
-/

namespace Wetgeving.Kieswet

open Wetgeving.WetOpDeIdentificatieplicht (Document art1_identiteitsbewijs)

/-! ## Art. J 1, J 1a en J 4a: openingstijden, in minuten na middernacht -/

/-- Art. J 1 lid 2: van half acht tot negen uur 's avonds. -/
@[artikel "J 1" 2]
def art_J1_lid2_tijden : Nat × Nat := (uur 7 30, uur 21)

/-- Art. J 1a lid 1 en 2 en J 4a lid 2: burgemeester en wethouders mogen eerder of later beginnen en eerder sluiten, niet later. Zo'n
bureau is ten minste acht uur aaneen open; voor een mobiel stembureau (art. J 4a) geldt dat minimum niet.

Interpretatiekeuze: ook een mobiel stembureau sluit uiterlijk om negen uur. Art. J 4a lid 2 laat de zittingstijden vrij, maar art. J 1
lid 2 laat de stemming om negen uur eindigen. -/
@[artikel "J 1a" 1, artikel "J 1a" 2, artikel "J 4a" 2]
def art_J1a_toegestaan (open_ dicht : Nat) (mobiel : Bool) : Bool :=
  decide (open_ < dicht) && decide (dicht ≤ art_J1_lid2_tijden.2) && (mobiel || decide (open_ + uur 8 ≤ dicht))

/-- De gewone openingstijden voldoen ook aan de eisen voor afwijkende tijden. -/
theorem art_J1_gewoneTijden : art_J1a_toegestaan (uur 7 30) (uur 21) false = true := by decide

/-- Een niet-mobiel stembureau opent op zijn laatst om één uur 's middags. -/
theorem art_J1a_lid2_uiterlijkEenUur (o d : Nat) (h : art_J1a_toegestaan o d false = true) : o ≤ uur 13 := by
  simp only [art_J1a_toegestaan, Bool.and_eq_true, decide_eq_true_eq, Bool.false_or] at h
  have h2 : d ≤ 1260 := h.1.2
  have h3 : o + 480 ≤ d := h.2
  show o ≤ 780
  omega

/-- Art. J 1a lid 3 en J 4a lid 4: de stemmen van zo'n bureau worden geteld op een tijdstip dat burgemeester en wethouders vaststellen,
"doch niet voor eenentwintig uur". Tot 2026 was dat precies negen uur. -/
@[artikel "J 1a" 3, artikel "J 4a" 4]
def art_J1a_lid3_tellingToegestaan (telling : Nat) : Bool := decide (art_J1_lid2_tijden.2 ≤ telling)

/-- Art. J 1a lid 4 en J 4a lid 5: begint het tellen niet meteen na de stemming, dan staan de aantallen ingenomen passen en volmachten al
in het proces-verbaal. -/
@[artikel "J 1a" 4, artikel "J 4a" 5]
def art_J1a_lid4_aantallenVooraf (dicht telling : Nat) : Bool := decide (dicht < telling)

/-- **Wie eerder sluit, telt nooit meteen.** De stembus blijft dan dicht tot ten minste negen uur, en daarom moet het bureau vóór die tijd
vastleggen hoeveel kiezers er zijn geweest. Alleen wie om negen uur sluit, kan direct beginnen. -/
theorem art_J1a_eerderDicht (o d t : Nat) (m : Bool) (h : art_J1a_toegestaan o d m = true) (ht : art_J1a_lid3_tellingToegestaan t = true) :
    (d < uur 21 → art_J1a_lid4_aantallenVooraf d t = true) ∧ (art_J1a_lid4_aantallenVooraf d t = false → d = uur 21 ∧ t = uur 21) := by
  simp only [art_J1a_toegestaan, Bool.and_eq_true] at h
  have h1 : d ≤ 1260 := of_decide_eq_true h.1.2
  have h2 : 1260 ≤ t := of_decide_eq_true ht
  show (d < 1260 → decide (d < t) = true) ∧ (decide (d < t) = false → d = 1260 ∧ t = 1260)
  simp only [decide_eq_true_eq, decide_eq_false_iff_not]
  omega

/-- Wat een lid van het stembureau tijdens de stemming doet. -/
@[artikel "J 13a", artikel "J 25", artikel "J 26", artikel "J 37", artikel "J 38"]
inductive Stembureautaak where
  /-- Art. J 25: document en pas controleren (de voorzitter). -/
  | identiteitVaststellen
  /-- Art. J 25 lid 5 en 7: het volgnummer nagaan en de pas innemen (het tweede lid). -/
  | pasInnemen
  /-- Art. J 26 lid 3: bij de stembus (het derde lid). -/
  | stembusBewaken
  /-- Art. J 37: de orde handhaven (de voorzitter). -/
  | ordeHandhaven
  /-- Art. J 38: verklaren dat de zitting niet door kan gaan (de voorzitter). -/
  | zittingSchorsen
  deriving DecidableEq, Repr

/-- Art. J 13a: de leden mogen hun taken tijdens de stemming onderling anders verdelen, behalve die van art. J 37 en J 38. -/
@[artikel "J 13a"]
def art_J13a_andersTeVerdelen : Stembureautaak → Bool
  | .ordeHandhaven | .zittingSchorsen => false
  | _ => true

/-- Wie een taak mag doen, naar de wettelijke rol en de eigen verdeling van het bureau. -/
@[artikel "J 13a"]
def Stembureautaak.doorVoorzitterVereist (t : Stembureautaak) (andersVerdeeld : Bool) : Bool :=
  (t == .identiteitVaststellen && !andersVerdeeld) || !art_J13a_andersTeVerdelen t

/-- Een ander lid mag de passen controleren, maar alleen de voorzitter kan iemand tot de orde roepen of de zitting stilleggen. -/
theorem art_J13a_voorzitterBlijft (t : Stembureautaak) :
    t.doorVoorzitterVereist true = true ↔ t = .ordeHandhaven ∨ t = .zittingSchorsen := by
  cases t <;> decide

/-- Art. J 10: een werkgever geeft gelegenheid om te stemmen als dat niet buiten werktijd kan, voor ten hoogste twee uur. -/
@[artikel "J 10"]
def art_J10_verplicht (kanBuitenWerktijd : Bool) (minutenAfwezig : Nat) : Bool :=
  !kanBuitenWerktijd && decide (minutenAfwezig ≤ uur 2)

/-- Art. J 12 lid 1: steeds de voorzitter en twee leden aanwezig. -/
@[artikel "J 12" 1]
def art_J12_lid1_aanwezig (voorzitter : Bool) (leden : Nat) : Bool := voorzitter && decide (2 ≤ leden)

/-- Art. J 13 en Na 5 lid 2: bij staking beslist de voorzitter, in het stembureau en in het gemeentelijk stembureau. -/
@[artikel "J 13", artikel "Na 5" 2]
def art_J13_beslissing (voor tegen : Nat) (voorzitter : Bool) : Bool :=
  if voor = tegen then voorzitter else decide (tegen < voor)

/-- **Met de kleinste bezetting kunnen de stemmen niet staken.** Is alleen het verplichte drietal er (art. J 12) en stemt ieder, dan beslist de
meerderheid en komt het niet op de voorzitter aan. -/
theorem art_J12_J13_drietal (voor tegen : Nat) (ht : voor + tegen = 1 + 2) :
    art_J12_lid1_aanwezig true 2 = true ∧ art_J13_beslissing voor tegen true = art_J13_beslissing voor tegen false := by
  have : voor ≠ tegen := by omega
  exact ⟨by decide, by simp [art_J13_beslissing, this]⟩

/-! ## Art. J 5, J 11, K 1 en L 14: waar -/

/-- Waarmee iemand stemt. -/
inductive Pas where
  | stempas | kiezerspas
  /-- Hoofdstuk L § 2: volmachtbewijs op schriftelijke aanvraag. -/
  | schriftelijkeVolmacht
  /-- Hoofdstuk L § 3: een stempas die in een volmacht is omgezet. -/
  | volmachtOpStempas
  /-- Hoofdstuk L § 3: een kiezerspas die in een volmacht is omgezet. -/
  | volmachtOpKiezerspas
  deriving DecidableEq, Repr

def Pas.isVolmacht : Pas → Bool
  | .stempas | .kiezerspas => false
  | _ => true

/-- Art. J 5, J 11, K 1 en L 14 lid 1: kan met deze pas in dit stemlokaal worden gestemd? `eigenGemeente` is de gemeente waar de
kiezer (bij volmacht: de volmachtgever) is geregistreerd. Buiten het gebied van het orgaan kan het alleen in de lokalen die
burgemeester en wethouders aanwijzen (art. J 5 lid 2 en K 1 lid 2); voor de stempas alleen in de eigen gemeente.
`lidStembureau` is art. J 11: wie in dat bureau werkt, kan daar stemmen, behalve bij de gemeenteraad. -/
@[artikel "J 5", artikel "J 11", artikel "K 1", artikel "L 14" 1]
def stemlokaalToegestaan (orgaan : Vertegenwoordiging) (pas : Pas)
    (eigenGemeente binnenGebied aangewezenBuitenGebied lidStembureau : Bool) : Bool :=
  let plaats := binnenGebied || aangewezenBuitenGebied
  match pas with
  | .stempas => (eigenGemeente && plaats) ||
      (lidStembureau && orgaan != .gemeenteraad && orgaan != .eilandsraad)
  | .volmachtOpStempas => eigenGemeente && plaats
  | .kiezerspas | .volmachtOpKiezerspas | .schriftelijkeVolmacht => plaats

/-! ## Art. J 7a: ongeldige stempassen -/

/-- Art. J 7a lid 2: waarom een stempas ongeldig is. -/
@[artikel "J 7a" 2]
inductive OngeldigeStempas where
  | a_kiezerspasOfVolmacht | b_vervangen | c_briefstembewijs | d_geenKiezerOfOverleden | e_ontvreemd
  deriving DecidableEq, Repr

/-- Art. J 8 lid 5: na de gronden a, c, d en e komt er geen nieuwe stempas. Is de pas al eens vervangen (b), dan kan het
wel. -/
@[artikel "J 8" 5]
def art_J8_lid5_nieuweStempas : Option OngeldigeStempas → Bool
  | none | some .b_vervangen => true
  | _ => false

/-! ## Art. J 24, J 25, K 11 en L 17: toelating -/

/-- Waarvan de vermissing is gemeld. Sinds 1 oktober 2026 staat de identiteitskaart in een eigen wet. -/
@[artikel "J 24" 2]
inductive Vermissing where
  /-- Art. 5a Paspoortwet: een reisdocument. -/
  | reisdocument
  /-- Art. 7 Wet op de Nederlandse identiteitskaart. -/
  | identiteitskaart
  /-- Bijvoorbeeld een rijbewijs. -/
  | anders
  deriving DecidableEq, Repr

/-- Het identiteitsdocument: art. J 24 lid 1 onder a, of de bevestiging van een gemelde vermissing met een ander document
met naam en foto (lid 2). -/
@[artikel "J 24"]
inductive Identificatie where
  | document (d : Document)
  | vermissingGemeld (v : Vermissing) (bevestigingAutoriteit documentMetNaamEnFoto : Bool)
  | geen
  deriving DecidableEq, Repr

@[artikel "J 24" 1, artikel "J 24" 2]
def Identificatie.geldig : Identificatie → Bool
  | .document d => art1_identiteitsbewijs d
  | .vermissingGemeld v b f => v != .anders && b && f
  | .geen => false

vereist Paspoortwet art "5a" voor Identificatie.geldig omdat "lid 2: het melden van een vermist reisdocument"
vereist WetOpDeNederlandseIdentiteitskaart art "7" voor Identificatie.geldig omdat "lid 2: het melden van een vermiste identiteitskaart"

/-- **Wie zijn identiteitskaart kwijt is, kan met een bevestiging van de melding stemmen; wie zijn rijbewijs kwijt is niet**, hoewel hij met
dat rijbewijs zelf wel had kunnen stemmen. -/
theorem art_J24_lid2_vermissing (r : WetOpDeIdentificatieplicht.Rijbewijs) (h : WetOpDeIdentificatieplicht.art1_lid1_4_rijbewijs r = true) :
    (Identificatie.vermissingGemeld .identiteitskaart true true).geldig = true ∧
    (Identificatie.vermissingGemeld .anders true true).geldig = false ∧ (Identificatie.document (.rijbewijs r)).geldig = true :=
  ⟨rfl, rfl, by simpa [Identificatie.geldig, art1_identiteitsbewijs] using h⟩

/-- Wat het stembureau vaststelt over degene die komt stemmen. -/
structure Aanmelding where
  identificatie : Identificatie
  pas : Pas
  pasEcht : Bool := true
  /-- Het volgnummer staat in het uittreksel van ongeldige stempassen. -/
  nummerOngeldig : Bool := false
  /-- De gegevens op het document en de pas komen overeen. Bij een volmacht: met die van de gemachtigde. -/
  gegevensKomenOvereen : Bool := true
  /-- Art. L 17 lid 2: kopie van het identiteitsdocument van de volmachtgever. -/
  kopieVolmachtgever : Bool := false
  deriving DecidableEq, Repr

/-- De uitkomst aan de tafel van het stembureau. -/
inductive Toelating where
  | toegelaten
  /-- Art. J 25 lid 2. -/
  | geenGeldigDocument
  /-- Art. J 25 lid 4: de pas wordt ingenomen. -/
  | pasNietEcht
  /-- Art. J 25 lid 5: de pas wordt ingenomen. -/
  | pasOngeldig
  /-- Art. J 25 lid 6. -/
  | gegevensVerschillen
  /-- Art. L 17 lid 2. -/
  | kopieOntbreekt
  deriving DecidableEq, Repr

/-- Art. J 25 lid 2–7, K 11 lid 2 en L 17: de controles in de volgorde van de wet. Bij de kiezerspas vervalt lid 5: art. K 11
verklaart lid 2 tot en met 4 en 6 tot en met 10 van toepassing. De plaats van de kopie bij een volmacht noemt de wet niet; hier
komt zij als laatste. -/
@[artikel "J 25", artikel "K 11", artikel "L 17"]
def art_J25_toelating (a : Aanmelding) : Toelating :=
  if !a.identificatie.geldig then .geenGeldigDocument
  else if !a.pasEcht then .pasNietEcht
  else if a.pas != .kiezerspas && a.nummerOngeldig then .pasOngeldig
  else if !a.gegevensKomenOvereen then .gegevensVerschillen
  else if (a.pas == .volmachtOpStempas || a.pas == .volmachtOpKiezerspas) && !a.kopieVolmachtgever then .kopieOntbreekt
  else .toegelaten

/-- Zonder geldig document komt niemand door de controle, welke pas hij ook heeft. -/
theorem art_J24_documentVereist (a : Aanmelding) (h : art_J25_toelating a = .toegelaten) :
    a.identificatie.geldig = true := by
  cases hg : a.identificatie.geldig with
  | true => rfl
  | false => simp [art_J25_toelating, hg] at h

/-- Art. J 25 lid 4 en 5: het bureau neemt een valse of ongeldige pas in, en de pas van wie is toegelaten (lid 7). Klopt het
document niet, dan houdt de kiezer zijn pas. -/
@[artikel "J 25"]
def Toelating.pasIngenomen : Toelating → Bool
  | .toegelaten | .pasNietEcht | .pasOngeldig => true
  | _ => false

/-- Art. J 27 lid 1: na een vergissing eenmaal een nieuw stembiljet (ook voor een statenlid: art. T 4 lid 3). -/
@[artikel "J 27" 1, artikel "T 4" 3]
def art_J27_nieuwBiljet (alGekregen : Nat) : Bool := decide (alGekregen < 1)

/-- Art. J 30: na sluitingstijd stemt alleen wie dan al in het lokaal of bij de ingang is. -/
@[artikel "J 30"]
def art_J30_magNog (nu sluiting : Nat) (aanwezigBijSluiting : Bool) : Bool :=
  decide (nu < sluiting) || aanwezigBijSluiting

/-- Art. J 35 lid 1: ieder mag in het stemlokaal zijn zolang de orde en de voortgang niet lijden. -/
@[artikel "J 35" 1]
def art_J35_magVerblijven (tijdensZitting ordeVerstoord voortgangBelemmerd : Bool) : Bool :=
  tijdensZitting && !ordeVerstoord && !voortgangBelemmerd

/-! ## Hoofdstuk K: de kiezerspas -/

/-- Welke andere manier van stemmen iemand al heeft. -/
structure Verstrekt where
  kiezerspas : Bool := false
  /-- Volmacht op schriftelijke aanvraag. -/
  volmacht : Bool := false
  briefstembewijs : Bool := false
  deriving DecidableEq, Repr

/-- Art. K 2 en K 8 lid 2: de kiezerspas wordt alleen geweigerd aan wie niet is geregistreerd of al bij volmacht of per brief
stemt. -/
@[artikel "K 2", artikel "K 8" 2]
def art_K8_lid2_toewijzen (geregistreerd : Bool) (v : Verstrekt) : Bool :=
  geregistreerd && !v.volmacht && !v.briefstembewijs

/-! ## Hoofdstuk L: volmacht -/

/-- Een schriftelijke aanvraag (art. L 8 en L 10). -/
@[artikel "L 10"]
structure Volmachtaanvraag where
  zelfAangewezen : Bool := true
  verstrekt : Verstrekt := {}
  gemachtigdeBereid : Bool := true
  /-- De gemachtigde is geregistreerd binnen het gebied van de verkiezing. -/
  gemachtigdeInGebied : Bool := true
  deriving DecidableEq, Repr

/-- Art. L 10 en L 2 lid 2: toewijzen als geen afwijzingsgrond geldt. -/
@[artikel "L 10", artikel "L 2" 2]
def art_L10_toewijzen (a : Volmachtaanvraag) : Bool :=
  a.zelfAangewezen && !(a.verstrekt.kiezerspas || a.verstrekt.briefstembewijs) && a.gemachtigdeBereid &&
    a.gemachtigdeInGebied

/-- Kiezerspas, schriftelijke volmacht en briefstembewijs sluiten elkaar uit: wie een kiezerspas heeft, krijgt geen
schriftelijke volmacht, en andersom. -/
theorem art_K2_L2_sluitenUit (a : Volmachtaanvraag) (g : Bool) :
    (a.verstrekt.kiezerspas = true → art_L10_toewijzen a = false) ∧
    (a.verstrekt.volmacht = true → art_K8_lid2_toewijzen g a.verstrekt = false) := by
  constructor <;> intro h <;> simp [art_L10_toewijzen, art_K8_lid2_toewijzen, h]

/-- Art. L 14 en L 15: volmacht door overdracht van de pas: beiden tekenen, en niet in een stemlokaal. -/
@[artikel "L 14", artikel "L 15" 1]
def art_L14_geldig (getekendDoorKiezer medeOndertekend inStemlokaal : Bool) : Bool :=
  getekendDoorKiezer && medeOndertekend && !inStemlokaal

/-- Art. L 5: een schriftelijke volmacht kan na verlening niet meer worden ingetrokken; de overdracht van een pas wel, tot de
gemachtigde heeft gestemd. Een aanvraag kan worden ingetrokken tot daarop is beslist (lid 3). -/
@[artikel "L 5"]
def art_L5_intrekbaar (p : Pas) (verleend gestemd : Bool) : Bool :=
  match p with
  | .schriftelijkeVolmacht => !verleend
  | .volmachtOpStempas | .volmachtOpKiezerspas => !gestemd
  | _ => false

/-- Art. L 3 en L 4: de gemachtigde brengt ten hoogste twee volmachtstemmen uit, tegelijk met zijn eigen stem. -/
@[artikel "L 3", artikel "L 4"]
def art_L3_L4_toegestaan (volmachten : Nat) (tegelijkMetEigenStem : Bool) : Bool :=
  decide (volmachten = 0) || (tegelijkMetEigenStem && decide (volmachten ≤ 2))

/-- Eén kiezer brengt dus nooit meer dan drie stemmen uit. -/
theorem art_L4_hoogstensDrie (v : Nat) (t : Bool) (h : art_L3_L4_toegestaan v t = true) : 1 + v ≤ 3 := by
  simp [art_L3_L4_toegestaan] at h; omega

/-- Art. B 6 en Pa 21: wie vastzit, stemt alleen bij volmacht. Voor het kiescollege voor niet-ingezetenen bestaan volmacht en
kiezerspas niet: daar stemt iedereen per brief (art. Pa 20). -/
@[artikel "Pa 20", artikel "Pa 21", artikel "B 6"]
def art_Pa21_kanVolmachtOfKiezerspas : Vertegenwoordiging → Bool
  | .kiescollegeNietIngezetenen => false
  | .eersteKamer => false
  | _ => true

/-! ## Voorbeelden -/

/-- Een kiezer met een geldige identiteitskaart en een eigen stempas. -/
def voorbeeldAanmelding : Aanmelding := { identificatie := .document (.identiteitskaart true), pas := .stempas }

example : art_J25_toelating voorbeeldAanmelding = .toegelaten ∧
    art_J25_toelating { voorbeeldAanmelding with identificatie := .document (.identiteitskaart false) } =
      .geenGeldigDocument ∧
    art_J25_toelating { voorbeeldAanmelding with pas := .volmachtOpStempas } = .kopieOntbreekt := by decide

/-! ## Elke eis telt

Verander één getal of voorwaarde, en een stelling hieronder klopt niet meer. -/

/-- **Wie op tijd in de rij staat, mag stemmen, hoe laat het ook wordt.** Om klokslag negen is de tijd voorbij voor wie dan nog moet komen. -/
theorem art_J30_klokslag : [uur 20 59, uur 21, uur 22].map (art_J30_magNog · (uur 21) false) = [true, false, false] ∧ art_J30_magNog (uur 22) (uur 21) true = true := by decide

/-- De meerderheid beslist, en bij gelijke stemmen de voorzitter. -/
theorem art_J13_meerderheid (v : Bool) : art_J13_beslissing 3 2 v = true ∧ art_J13_beslissing 2 3 v = false ∧ art_J13_beslissing 2 2 v = v := by cases v <;> decide

/-- **Wie zijn pas heeft omgeruild of laten stelen, krijgt geen nieuwe.** Alleen een pas die nooit kwam, zoekraakte of al eens is vervangen, wordt opnieuw uitgereikt. -/
theorem art_J8_alleenVervangen (o : OngeldigeStempas) : (art_J8_lid5_nieuweStempas (some o) = true ↔ o = .b_vervangen) ∧ art_J8_lid5_nieuweStempas none = true := by cases o <;> decide

/-- Twee uur vrij om te stemmen kan nog, twee uur en een minuut niet, en wie buiten werktijd kan gaan, heeft er geen recht op. -/
theorem art_J10_tweeUur : art_J10_verplicht false 120 = true ∧ art_J10_verplicht false 121 = false ∧ art_J10_verplicht true 60 = false := by decide

/-- Vergissen mag één keer. -/
theorem art_J27_eenKeer (n : Nat) : art_J27_nieuwBiljet n = true ↔ n = 0 := by simp [art_J27_nieuwBiljet]

/-- Meekijken kan tijdens de zitting, zolang de orde en de voortgang er niet onder lijden. -/
theorem art_J35_elkeEis (t o v : Bool) : art_J35_magVerblijven t o v = true ↔ t = true ∧ o = false ∧ v = false := by cases t <;> cases o <;> cases v <;> decide

/-- **Een vals of ongeldig bewijs blijft in het stemlokaal.** Wie alleen zijn paspoort vergat, of wiens gegevens niet kloppen, houdt zijn pas. -/
theorem art_J25_ingenomen (t : Toelating) : t.pasIngenomen = false ↔ t = .geenGeldigDocument ∨ t = .gegevensVerschillen ∨ t = .kopieOntbreekt := by cases t <;> decide

/-- **Een lid van het stembureau stemt waar het werkt**, ook buiten de eigen gemeente, maar niet voor de gemeenteraad of de eilandsraad. -/
theorem art_J11_lidStembureau (o : Vertegenwoordiging) : stemlokaalToegestaan o .stempas false true false true = false ↔ o = .gemeenteraad ∨ o = .eilandsraad := by cases o <;> decide

/-- Een stempas werkt in de eigen gemeente, een kiezerspas in het hele gebied, en allebei in een lokaal dat buiten het gebied is aangewezen. -/
theorem art_J5_K1_waar (o : Vertegenwoordiging) (e g b : Bool) : stemlokaalToegestaan o .stempas e g b false = (e && (g || b)) ∧ stemlokaalToegestaan o .kiezerspas e g b false = (g || b) ∧
    stemlokaalToegestaan o .volmachtOpStempas e g b true = (e && (g || b)) := by cases e <;> cases g <;> cases b <;> simp [stemlokaalToegestaan]

/-- **Spijt van een schriftelijke volmacht kan niet meer na de verlening**, van een overgedragen pas wel, tot de ander heeft gestemd. -/
theorem art_L5_spijt (v g : Bool) : art_L5_intrekbaar .schriftelijkeVolmacht v g = !v ∧ art_L5_intrekbaar .volmachtOpStempas v g = !g ∧ art_L5_intrekbaar .volmachtOpKiezerspas v g = !g := ⟨rfl, rfl, rfl⟩

/-- Een pas overdragen vraagt twee handtekeningen, en gebeurt niet in het stemlokaal. -/
theorem art_L14_elkeEis (k m s : Bool) : art_L14_geldig k m s = true ↔ k = true ∧ m = true ∧ s = false := by cases k <;> cases m <;> cases s <;> decide

/-- **Twee volmachten mogen, drie niet, en nooit zonder zelf te stemmen.** -/
theorem art_L4_twee (n : Nat) : (art_L3_L4_toegestaan n true = true ↔ n ≤ 2) ∧ (art_L3_L4_toegestaan n false = true ↔ n = 0) := by simp [art_L3_L4_toegestaan]; omega

/-- Alleen in de Eerste Kamer en het kiescollege voor niet-ingezetenen bestaan deze volmacht en kiezerspas niet. -/
theorem art_Pa21_alleen (o : Vertegenwoordiging) : art_Pa21_kanVolmachtOfKiezerspas o = false ↔ o = .eersteKamer ∨ o = .kiescollegeNietIngezetenen := by cases o <;> decide

/-- Een kiezerspas is er voor wie geregistreerd is en nog geen volmacht of briefstembewijs heeft. -/
theorem art_K8_elkeEis (g k v b : Bool) : art_K8_lid2_toewijzen g ⟨k, v, b⟩ = true ↔ g = true ∧ v = false ∧ b = false := by cases g <;> cases k <;> cases v <;> cases b <;> decide

/-- Zolang het bureau niets anders afspreekt, controleert de voorzitter ook de documenten; de pas innemen en de stembus bewaken doen de andere leden. -/
theorem art_J13a_zonderAfspraak (t : Stembureautaak) : t.doorVoorzitterVereist false = false ↔ t = .pasInnemen ∨ t = .stembusBewaken := by cases t <;> decide

end Wetgeving.Kieswet
