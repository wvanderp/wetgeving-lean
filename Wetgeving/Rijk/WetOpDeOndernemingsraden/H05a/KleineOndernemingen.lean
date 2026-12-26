import Wetgeving.Rijk.WetOpDeOndernemingsraden.H02.Instelling
import Wetgeving.Rijk.WetOpDeOndernemingsraden.H03.Samenstelling
import Wetgeving.Rijk.WetOpDeOndernemingsraden.H04a.Instemming
import Wetgeving.Rijk.WetOpDeOndernemingsraden.H05.Schakels

/-!
# Wet op de ondernemingsraden, hoofdstuk VA (art. 35b–35d): personeelsvergadering en personeelsvertegenwoordiging

Bron: BWBR0002747, toestand van 18 februari 2023.
<https://wetten.overheid.nl/BWBR0002747/2023-02-18>
-/

namespace Wetgeving.WetOpDeOndernemingsraden

/-- Art. 35b lid 1, 35c lid 1 en 35d lid 1: de ondergrens van tien personen. -/
@[artikel "35b" 1, artikel "35c" 1, artikel "35d" 1]
def grensVergadering : Nat := 10

/-! ## De personeelsvertegenwoordiging (art. 35c lid 1 en 2, 35d lid 1) -/

/-- Een ingestelde personeelsvertegenwoordiging (art. 35c lid 1). -/
@[artikel "35c" 1]
structure Vertegenwoordiging where
  leden : Nat
  /-- Rechtstreeks gekozen, bij geheime schriftelijke stemming, door en uit het personeel. -/
  goedGekozen : Bool
  deriving DecidableEq, Repr

/-- Art. 35c lid 1: minstens drie goed gekozen personen. -/
@[artikel "35c" 1]
def Vertegenwoordiging.geldig (v : Vertegenwoordiging) : Bool := decide (3 ≤ v.leden) && v.goedGekozen

/-- De medezeggenschap in een onderneming van welke omvang ook. -/
@[artikel "35b" 1, artikel "35c" 1, artikel "35d" 1]
structure Bedrijf where
  personen : Nat
  /-- Er is een ondernemingsraad, verplicht of vrijwillig. -/
  ondernemingsraad : Bool := false
  vertegenwoordiging : Option Vertegenwoordiging := none
  deriving DecidableEq, Repr

/-- Art. 35c lid 1 en 35d lid 1: welke personeelsvertegenwoordiging hier kan bestaan; `none` als er een ondernemingsraad is, of als die er moet zijn. -/
@[artikel "35c" 1, artikel "35d" 1]
def Bedrijf.soortVertegenwoordiging (b : Bedrijf) : Option Orgaan :=
  if b.ondernemingsraad || decide (grensOndernemingsraad ≤ b.personen) then none
  else if grensVergadering ≤ b.personen then some .personeelsvertegenwoordiging else some .kleinePersoneelsvertegenwoordiging

/-- Art. 35c lid 1 en 2 en 35d: moet de ondernemer haar instellen? Alleen bij 10 tot 50 personen, als de meerderheid van het personeel het vraagt. Art. 35d neemt
lid 2 niet over. -/
@[artikel "35c" 2, artikel "35d" 1]
def Bedrijf.vertegenwoordigingVerplicht (b : Bedrijf) (verzoekers : Nat) : Bool :=
  b.soortVertegenwoordiging == some .personeelsvertegenwoordiging && decide (b.personen < 2 * verzoekers)

/-- **In een bedrijf van negen kan het personeel niets afdwingen**, ook niet als iedereen erom vraagt. Bij tien zijn zes verzoekers genoeg en vijf te weinig. -/
theorem vertegenwoordiging_afdwingen : (Bedrijf.mk 9 false none).vertegenwoordigingVerplicht 9 = false ∧
    (Bedrijf.mk 10 false none).vertegenwoordigingVerplicht 6 = true ∧ (Bedrijf.mk 10 false none).vertegenwoordigingVerplicht 5 = false := by decide

/-! ## De personeelsvergadering (art. 35b) -/

/-- Art. 35b lid 1 en 8: de ondernemer moet het personeel bijeenroepen: 10 tot 50 personen, zonder ondernemingsraad en zonder (geldige)
personeelsvertegenwoordiging. -/
@[artikel "35b" 1, artikel "35b" 8]
def Bedrijf.vergaderplicht (b : Bedrijf) : Bool :=
  decide (grensVergadering ≤ b.personen) && decide (b.personen < grensOndernemingsraad) && !b.ondernemingsraad && !b.vertegenwoordiging.any (·.geldig)

/-- **Tussen tien en vijftig is er altijd iets**: een raad, een vertegenwoordiging of een vergadering. Vanaf vijftig is de raad verplicht, onder de tien hoeft er
niets. -/
theorem altijdMedezeggenschap (b : Bedrijf) (d : Dag) :
    (50 ≤ b.personen → (Onderneming.mk b.personen false .geen none).grond d = some .wet) ∧
    (10 ≤ b.personen → b.personen < 50 → b.ondernemingsraad = true ∨ b.vertegenwoordiging.any (·.geldig) = true ∨ b.vergaderplicht = true) ∧
    (b.personen < 10 → b.vergaderplicht = false) := by
  refine ⟨(grens_vijftig _ d).2, fun h1 h2 => ?_, fun h => ?_⟩
  · cases ho : b.ondernemingsraad <;> cases hv : b.vertegenwoordiging.any (·.geldig) <;>
      simp [Bedrijf.vergaderplicht, grensVergadering, grensOndernemingsraad, ho, hv, h1, h2]
  · simp [Bedrijf.vergaderplicht, grensVergadering, Nat.not_le.2 h]

/-- Een personeelsvertegenwoordiging van twee mensen, of een die de baas heeft aangewezen, bevrijdt de ondernemer niet van de vergaderingen. -/
theorem schijnvertegenwoordiging (n l : Nat) (h1 : 10 ≤ n) (h2 : n < 50) (hl : l < 3) (g : Bool) :
    (Bedrijf.mk n false (some ⟨l, g⟩)).vergaderplicht = true ∧ (Bedrijf.mk n false (some ⟨5, false⟩)).vergaderplicht = true := by
  simp [Bedrijf.vergaderplicht, Vertegenwoordiging.geldig, grensVergadering, grensOndernemingsraad, h1, h2, Nat.not_le.2 hl]

/-- Art. 35b lid 1 en 5: een vierde van het personeel. -/
@[artikel "35b" 1, artikel "35b" 5]
def eenVierde (deel geheel : Nat) : Bool := decide (geheel ≤ 4 * deel)

/-- Een kalenderjaar van vergaderen (art. 35b lid 1 en 4). -/
@[artikel "35b" 1, artikel "35b" 4]
structure Vergaderjaar where
  /-- Gehouden vergaderingen; per vergadering of de algemene gang van zaken is besproken, met cijfers en sociaal beleid (lid 4). -/
  vergaderingen : List Bool
  /-- Gemotiveerde verzoeken uit het personeel: hoeveel mensen vroegen het, en kwam de vergadering er? -/
  verzoeken : List (Nat × Bool) := []
  deriving DecidableEq, Repr

/-- Art. 35b lid 1 en 4: het jaar voldoet: minstens twee vergaderingen, minstens eenmaal de algemene gang van zaken, en elk verzoek van een vierde gehonoreerd. -/
@[artikel "35b" 1, artikel "35b" 4]
def Vergaderjaar.voldoet (j : Vergaderjaar) (b : Bedrijf) : Bool :=
  !b.vergaderplicht || (decide (2 ≤ j.vergaderingen.length) && j.vergaderingen.any id && j.verzoeken.all fun (n, gehouden) => !eenVierde n b.personen || gehouden)

/-- **Tien van de veertig kunnen een vergadering afdwingen, negen niet.** -/
theorem vergadering_afdwingen (n : Nat) : (Vergaderjaar.mk [true, false] [(n, false)]).voldoet ⟨40, false, none⟩ = true ↔ n < 10 := by
  simp only [Vergaderjaar.voldoet, eenVierde]
  have : (Bedrijf.mk 40 false none).vergaderplicht = true := by decide
  simp [this]; omega

/-- Een voorgenomen besluit dat het personeel raakt (art. 35b lid 5). -/
@[artikel "35b" 5]
structure IngrijpendBesluit where
  /-- Hoeveel personen hun plaats kunnen verliezen of een belangrijke verandering van arbeid, arbeidsvoorwaarden of arbeidsomstandigheden kunnen krijgen. -/
  geraakt : Nat
  /-- Het onderwerp is al inhoudelijk geregeld in een cao of publiekrechtelijke regeling. -/
  inhoudelijkInCao : Bool := false
  deriving DecidableEq, Repr

/-- Art. 35b lid 5: het personeel moet in een vergadering kunnen adviseren. -/
@[artikel "35b" 5]
def IngrijpendBesluit.adviesNodig (i : IngrijpendBesluit) (b : Bedrijf) : Bool := b.vergaderplicht && eenVierde i.geraakt b.personen && !i.inhoudelijkInCao

/-- **Wie vier van zijn twintig mensen ontslaat, hoeft het personeel niet om advies te vragen; bij vijf wel.** -/
theorem ontslag_eenVierde (c : Bool) : (IngrijpendBesluit.mk 4 c).adviesNodig ⟨20, false, none⟩ = false ∧
    (IngrijpendBesluit.mk 5 false).adviesNodig ⟨20, false, none⟩ = true := by cases c <;> decide

/-- Wie het overleg voert (art. 35b lid 3). Ruimer dan art. 23 lid 5: de ondernemer zelf kan het ook doen. -/
@[artikel "35b" 3]
inductive Gespreksleider where
  | ondernemer
  | bestuurder
  /-- Iemand uit de onderneming die bevoegd is namens de ondernemer met het personeel te overleggen. -/
  | bevoegdWerknemer
  deriving DecidableEq, Repr

/-- Art. 35b lid 3: de ondernemer zelf als hij de onderneming bestuurt, anders de bestuurder; bij verhindering een bevoegde werknemer. -/
@[artikel "35b" 3]
def Gespreksleider.mag (ondernemerBestuurtZelf verhinderd : Bool) : Gespreksleider → Bool
  | .ondernemer => ondernemerBestuurtZelf
  | .bestuurder => !ondernemerBestuurtZelf
  | .bevoegdWerknemer => verhinderd

/-- Zonder verhindering is er precies één die het woord voert. -/
theorem gespreksleider_een (z : Bool) (a b : Gespreksleider) (ha : a.mag z false = true) (hb : b.mag z false = true) : a = b := by
  cases z <;> cases a <;> cases b <;> first | rfl | simp_all [Gespreksleider.mag]

/-- Art. 35b lid 8: tegenover wie nog geen zes maanden in de onderneming werkt, gelden de verplichtingen niet. -/
@[artikel "35b" 8]
def art35b_lid8_geldtVoor (p : Personeelslid) : Bool := p.werkende.werkzaam && decide (6 ≤ p.maandenWerkzaam)

/-- **Wie vier maanden in dienst is, mag wel de ondernemingsraad kiezen, maar heeft geen recht op de personeelsvergadering.** -/
theorem vierMaanden (o : Nat) : let p : Personeelslid := ⟨⟨.inDienst false, ⟨false, false⟩, [o], o⟩, 4⟩
    p.kiesgerechtigd = true ∧ art35b_lid8_geldtVoor p = false := by exact ⟨rfl, rfl⟩

/-! ## Rechten van de vertegenwoordiging (art. 35c lid 3–7) -/

/-- De letter van art. 27 lid 1. -/
@[artikel "27" 1]
def Instemmingsonderwerp.letter : Instemmingsonderwerp → Char
  | .pensioenWinstOfSpaar _ => 'a' | .arbeidsEnRusttijden | .vakantie => 'b' | .beloningOfFunctiewaardering => 'c' | .arbeidsomstandigheden => 'd'
  | .aanstellingOntslagBevordering => 'e' | .personeelsopleiding => 'f' | .personeelsbeoordeling => 'g' | .bedrijfsmaatschappelijkWerk => 'h'
  | .werkoverleg => 'i' | .klachten => 'j' | .persoonsgegevens => 'k' | .personeelsvolgsysteem => 'l' | .meldingMisstand => 'm'

/-- Art. 35c lid 3, 35d lid 2 en 34 lid 6 met 35 lid 1: over welke onderwerpen het orgaan instemmingsrecht heeft. Onder b telt voor een vertegenwoordiging alleen
"een arbeids- en rusttijdenregeling", niet de vakantieregeling. -/
@[artikel "35c" 3, artikel "35d" 2, artikel "35c" 4]
def Orgaan.instemmingOver (o : Orgaan) (i : Instemmingsonderwerp) : Bool :=
  o.geldt nr!"27" (some 1) (some i.letter) &&
    (i != .vakantie || !(o == .personeelsvertegenwoordiging || o == .kleinePersoneelsvertegenwoordiging))

/-- **Een personeelsvertegenwoordiging heeft drie van de vijftien instemmingsrechten**: werktijden, arbeidsomstandigheden en de klokkenluidersregeling. Zij kan
dus geen camera's op de werkvloer tegenhouden (onder l); een centrale raad kan dat wel. -/
theorem vertegenwoordiging_instemming (i : Instemmingsonderwerp) (o : Orgaan)
    (ho : o = .personeelsvertegenwoordiging ∨ o = .kleinePersoneelsvertegenwoordiging) :
    (o.instemmingOver i = true ↔ i = .arbeidsEnRusttijden ∨ i = .arbeidsomstandigheden ∨ i = .meldingMisstand) ∧
    Orgaan.centraleRaad.instemmingOver i = true := by
  have h : ∀ i ∈ Instemmingsonderwerp.alle, ∀ o ∈ [Orgaan.personeelsvertegenwoordiging, .kleinePersoneelsvertegenwoordiging],
      (o.instemmingOver i = true ↔ i = .arbeidsEnRusttijden ∨ i = .arbeidsomstandigheden ∨ i = .meldingMisstand) ∧
      Orgaan.centraleRaad.instemmingOver i = true := by decide +kernel
  exact h i i.mem_alle o (by rcases ho with rfl | rfl <;> simp)

/-- Art. 35c lid 4: het besluit van de vertegenwoordiging loopt zoals bij een raad: schriftelijk voorgelegd en toegelicht, en eerst overleg. Anders dan bij art. 27
lid 2 hoeft dat niet in een overlegvergadering. -/
@[artikel "35c" 4, artikel "35d" 3]
def vertegenwoordigingKonBeslissen (t : Instemmingstraject) : Bool := t.raadKonBeslissen

/-- Ook een kleine vertegenwoordiging kan niet per ommegaande instemmen zonder dat er is gepraat. -/
theorem vertegenwoordiging_eerstOverleg (t : Instemmingstraject) (h : t.overlegmomenten = 0) : vertegenwoordigingKonBeslissen t = false := by
  simp [vertegenwoordigingKonBeslissen, Instemmingstraject.raadKonBeslissen, h]

/-- Wat een vertegenwoordiging wil organiseren (art. 35c lid 5). -/
@[artikel "35c" 5]
inductive Vertegenwoordigingshulp where
  | commissie
  /-- `gratisOfUitBudget`: hij rekent niets, of wordt uit het vaste bedrag betaald. -/
  | deskundige (gratisOfUitBudget : Bool)
  deriving DecidableEq, Repr

/-- Art. 35c lid 5: is de toestemming van de ondernemer nodig? Een ondernemingsraad hoeft het alleen te melden (art. 15 en 22 lid 2). -/
@[artikel "35c" 5, artikel "35d" 3]
def Vertegenwoordigingshulp.toestemmingNodig : Vertegenwoordigingshulp → Bool
  | .commissie => true
  | .deskundige gratisOfUitBudget => !gratisOfUitBudget

/-- Een vakbondsadviseur die niets rekent, mag altijd komen; elke andere hulp vraagt toestemming. -/
theorem hulp_gratis (h : Vertegenwoordigingshulp) : h.toestemmingNodig = false ↔ h = .deskundige true := by
  cases h with
  | commissie => decide
  | deskundige g => cases g <;> decide

/-- Art. 35c lid 6: moet een inlichting op papier? Alleen over pensioen, en alleen als de ondernemer haar al op papier heeft. -/
@[artikel "35c" 6, artikel "35b" 6, artikel "35b" 7, artikel "35d" 3]
def pensioeninformatieSchriftelijk (overPensioen heeftSchriftelijk : Bool) : Bool := overPensioen && heeftSchriftelijk

/-- **Wat bij een ondernemingsraad altijd op papier moet als hij dat vraagt, mag hier mondeling**, behalve bij pensioen. -/
theorem informatie_mondeling (s : Bool) : pensioeninformatieSchriftelijk false s = false ∧ pensioeninformatieSchriftelijk true true = true := ⟨rfl, rfl⟩

/-- Art. 35c lid 7: over pensioen moet de ondernemer praten als de vertegenwoordiging dat gemotiveerd vraagt. Art. 35d noemt dit lid niet. -/
@[artikel "35c" 7, artikel "35d" 3]
def pensioenoverlegVerplicht (o : Orgaan) (gemotiveerdVerzoek : Bool) : Bool := o == .personeelsvertegenwoordiging && gemotiveerdVerzoek

/-- **Onder de tien personen kan de vertegenwoordiging geen pensioenoverleg afdwingen.** -/
theorem pensioenoverleg_klein (v : Bool) : pensioenoverlegVerplicht .kleinePersoneelsvertegenwoordiging v = false ∧ pensioenoverlegVerplicht .personeelsvertegenwoordiging v = v := by
  cases v <;> decide

/-! ## Elke eis telt

Laat één eis weg, en de uitkomst verandert. Zo valt het op als een voorwaarde bij het overnemen van de tekst is vergeten. -/

/-- Alleen over pensioen, en alleen als het er al op papier is, moet de informatie schriftelijk. -/
theorem pensioeninformatie_elkeEis (p s : Bool) : pensioeninformatieSchriftelijk p s = true ↔ p = true ∧ s = true := by cases p <;> cases s <;> decide

/-- Een jaar met één vergadering, of zonder de algemene gang van zaken, voldoet niet. -/
theorem vergaderjaar_elkeEis (b : Bool) : let bedrijf : Bedrijf := ⟨20, false, none⟩
    (Vergaderjaar.mk [b, false] []).voldoet bedrijf = b ∧ (Vergaderjaar.mk [true] []).voldoet bedrijf = false := by cases b <;> decide

/-- Een vertegenwoordiging heeft minstens drie goed gekozen leden, en bestaat niet naast een ondernemingsraad. -/
theorem vertegenwoordiging_elkeEis (g : Bool) (n : Nat) (v : Option Vertegenwoordiging) : (Vertegenwoordiging.mk 3 g).geldig = g ∧ (Vertegenwoordiging.mk 2 g).geldig = false ∧ (Bedrijf.mk n true v).soortVertegenwoordiging = none ∧
    (Bedrijf.mk 49 false v).soortVertegenwoordiging = some .personeelsvertegenwoordiging ∧ (Bedrijf.mk 50 false v).soortVertegenwoordiging = none := by cases g <;> simp [Vertegenwoordiging.geldig, Bedrijf.soortVertegenwoordiging, grensOndernemingsraad, grensVergadering]

/-- Bij zes maanden dienst gelden de plichten van art. 35b, en bij verhindering kan een bevoegde werknemer het overleg voeren. -/
theorem zesMaanden (o n : Nat) (z : Bool) : (art35b_lid8_geldtVoor ⟨⟨.inDienst false, ⟨false, false⟩, [o], o⟩, n⟩ = true ↔ 6 ≤ n) ∧ Gespreksleider.bevoegdWerknemer.mag z true = true := by
  simp [art35b_lid8_geldtVoor, Personeelslid.maandenWerkzaam, Werkende.werkzaam, Zeggenschap.bestuurder, Gespreksleider.mag]
  exact decide_eq_true_iff

/-- Is het onderwerp al in de cao geregeld, of is er een ondernemingsraad, dan vraagt de ondernemer de personeelsvergadering geen advies. -/
theorem personeelsadvies_uitzonderingen (n : Nat) : (IngrijpendBesluit.mk n true).adviesNodig ⟨20, false, none⟩ = false ∧ (IngrijpendBesluit.mk n false).adviesNodig ⟨20, true, none⟩ = false := by
  simp [IngrijpendBesluit.adviesNodig, Bedrijf.vergaderplicht]

end Wetgeving.WetOpDeOndernemingsraden
