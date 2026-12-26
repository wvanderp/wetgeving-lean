import Wetgeving.Rijk.WetOpDeOndernemingsraden.H02.Instelling
import Wetgeving.Rijk.WetOpDeOndernemingsraden.H03.Samenstelling

/-!
# Wet op de ondernemingsraden, art. 7, 8, 10, 11, 14–16 en 48: reglement, commissies en deskundigen

Bron: BWBR0002747, toestand van 18 februari 2023.
<https://wetten.overheid.nl/BWBR0002747/2023-02-18>

Art. 48 (het voorlopige reglement) staat hier omdat het de regels van art. 8 overneemt.
-/

namespace Wetgeving.WetOpDeOndernemingsraden

open Wetgeving.Kalender (jarenLater)

/-! ## De voorzitter (art. 7) -/

/-- Wie de raad bij de rechter vertegenwoordigt (art. 7). -/
@[artikel "7"]
inductive Raadsfunctie where
  | voorzitter | plaatsvervangendVoorzitter | lid | secretaris
  deriving DecidableEq, Repr

/-- Art. 7: de voorzitter vertegenwoordigt de raad in rechte, en alleen als hij is verhinderd een plaatsvervanger. -/
@[artikel "7"]
def Raadsfunctie.vertegenwoordigt (voorzitterVerhinderd : Bool) : Raadsfunctie → Bool
  | .voorzitter => !voorzitterVerhinderd
  | .plaatsvervangendVoorzitter => voorzitterVerhinderd
  | .lid | .secretaris => false

/-- **Er is altijd precies één functie die namens de raad optreedt.** -/
theorem vertegenwoordiger_een (v : Bool) (f g : Raadsfunctie) (hf : f.vertegenwoordigt v = true) (hg : g.vertegenwoordigt v = true) : f = g := by
  cases v <;> cases f <;> cases g <;> first | rfl | simp_all [Raadsfunctie.vertegenwoordigt]

/-! ## Het reglement (art. 8, 10, 14) -/

/-- Wat de wet aan het reglement van de ondernemingsraad overlaat (art. 6, 9, 10, 12 en 14). -/
@[artikel "8" 1, artikel "10", artikel "14" 1, artikel "14" 2]
inductive Reglementsonderwerp where
  /-- Art. 6 lid 1: een ander aantal leden. -/
  | afwijkendLedental
  /-- Art. 6 lid 1: plaatsvervangende leden. -/
  | plaatsvervangers
  /-- Art. 6 lid 5. -/
  | diensttijd
  /-- Art. 9 lid 3. -/
  | kiesgroepen
  /-- Art. 9 lid 4: voorzieningen voor een goede vertegenwoordiging van groepen. -/
  | vertegenwoordigingGroepen
  /-- Art. 10: kandidaatstelling, inrichting van de verkiezingen, uitslag en tussentijdse vacatures. -/
  | verkiezingen
  /-- Art. 12 lid 2. -/
  | zittingsduur
  /-- Art. 14 lid 2 onder a. -/
  | gevallenVanBijeenkomst
  /-- b -/
  | bijeenroeping
  /-- c -/
  | quorum
  /-- d -/
  | stemrecht
  /-- e -/
  | secretariaat
  /-- f -/
  | agenda
  /-- g -/
  | agendatermijn
  /-- h -/
  | verslagen
  deriving DecidableEq, Repr

/-- Art. 10 en 14 lid 2: wat er "in ieder geval" in staat. De groepsvoorzieningen van art. 9 lid 4 zijn alleen nodig als zij bevorderlijk zijn. -/
@[artikel "9" 4, artikel "10", artikel "14" 2]
def Reglementsonderwerp.verplicht (groepsvoorzieningBevorderlijk : Bool) : Reglementsonderwerp → Bool
  | .afwijkendLedental | .plaatsvervangers | .diensttijd | .kiesgroepen | .zittingsduur => false
  | .vertegenwoordigingGroepen => groepsvoorzieningBevorderlijk
  | _ => true

/-- Art. 6 lid 1: alleen over het ledental en de plaatsvervangers moet de ondernemer het eens zijn. Over de rest wordt hij alleen gehoord (art. 8). -/
@[artikel "6" 1, artikel "8" 1]
def Reglementsonderwerp.toestemmingOndernemer : Reglementsonderwerp → Bool
  | .afwijkendLedental | .plaatsvervangers => true
  | _ => false

@[artikel "8" 1]
def Reglementsonderwerp.alle : List Reglementsonderwerp :=
  [.afwijkendLedental, .plaatsvervangers, .diensttijd, .kiesgroepen, .vertegenwoordigingGroepen, .verkiezingen, .zittingsduur,
    .gevallenVanBijeenkomst, .bijeenroeping, .quorum, .stemrecht, .secretariaat, .agenda, .agendatermijn, .verslagen]

theorem Reglementsonderwerp.mem_alle (o : Reglementsonderwerp) : o ∈ alle := by cases o <;> decide

/-- Een vastgesteld reglement (art. 8 lid 1). -/
@[artikel "8" 1]
structure Reglement where
  geregeld : List Reglementsonderwerp
  toestemmingOndernemer : Bool := false
  /-- Het bevat niets dat in strijd is met de wet of een goede toepassing ervan in de weg staat (oordeel). -/
  geenStrijd : Bool
  /-- De ondernemer kon vooraf zijn standpunt geven. -/
  ondernemerGehoord : Bool
  /-- Hoeveel dagen vóór een vergadering de agenda uiterlijk bekend moet zijn (art. 14 lid 2 onder g). -/
  agendaDagen : Nat
  deriving DecidableEq, Repr

/-- Art. 14 lid 2 onder g: de agenda komt niet later dan zeven dagen vóór de vergadering. -/
@[artikel "14" 2]
def art14_lid2_agendaDagen : Nat := 7

/-- Art. 8 lid 1, 10 en 14: het reglement voldoet. -/
@[artikel "8" 1, artikel "10", artikel "14" 1, artikel "14" 2]
def Reglement.voldoet (r : Reglement) (groepsvoorzieningBevorderlijk : Bool) : Bool :=
  r.geenStrijd && r.ondernemerGehoord && decide (art14_lid2_agendaDagen ≤ r.agendaDagen) &&
    (Reglementsonderwerp.alle.filter (·.verplicht groepsvoorzieningBevorderlijk)).all r.geregeld.contains &&
    (r.toestemmingOndernemer || !r.geregeld.any (·.toestemmingOndernemer))

/-- **De raad kan zichzelf niet uitbreiden zonder de ondernemer.** -/
theorem reglement_uitbreiding (r : Reglement) (g : Bool) (h : .afwijkendLedental ∈ r.geregeld) (ht : r.toestemmingOndernemer = false) :
    r.voldoet g = false := by
  have : r.geregeld.any (·.toestemmingOndernemer) = true := List.any_eq_true.2 ⟨_, h, rfl⟩
  simp [Reglement.voldoet, ht, this]

/-- Een reglement zonder quorum of zonder regels voor de verkiezingen is niet af. -/
theorem reglement_onaf (r : Reglement) (g : Bool) (o : Reglementsonderwerp) (ho : o = .quorum ∨ o = .verkiezingen) (h : r.geregeld.contains o = false) :
    r.voldoet g = false := by
  have : (Reglementsonderwerp.alle.filter (·.verplicht g)).all r.geregeld.contains = false :=
    List.all_eq_false.2 ⟨o, List.mem_filter.2 ⟨o.mem_alle, by rcases ho with rfl | rfl <;> rfl⟩, by rw [h]; decide⟩
  simp [Reglement.voldoet, this]

/-- Art. 14 lid 2 onder g: is de agenda op tijd bekend? Alleen bij spoed mag het later dan het reglement zegt. -/
@[artikel "14" 2]
def Reglement.agendaTijdig (r : Reglement) (bekend vergadering : Dag) (spoed : Bool) : Bool := spoed || decide (bekend + r.agendaDagen ≤ vergadering)

/-- **Een week van tevoren, wat het reglement ook zegt.** Een geldig reglement kan die termijn verlengen, niet verkorten. -/
theorem agenda_week (r : Reglement) (g : Bool) (h : r.voldoet g = true) (b v : Dag) (ht : r.agendaTijdig b v false = true) : b + 7 ≤ v := by
  simp only [Reglement.voldoet, Bool.and_eq_true, decide_eq_true_eq] at h
  simp only [Reglement.agendaTijdig, Bool.false_or, decide_eq_true_eq] at ht
  exact Nat.le_trans (Nat.add_le_add_left h.1.1.2 b) ht

/-- Een verordening van de Sociaal-Economische Raad over de inhoud van reglementen (art. 8 lid 2). -/
@[artikel "8" 2]
structure Reglementsverordening where
  goedgekeurdDoorMinister : Bool
  /-- Alleen voor een groep ondernemingen; dan wordt de bedrijfscommissie gehoord. -/
  alleenGroep : Bool
  bedrijfscommissieGehoord : Bool
  bekendgemaaktStaatscourant : Option Dag
  deriving DecidableEq, Repr

/-- Art. 8 lid 2 en 3: de laatste dag waarop raden hun reglement hebben aangepast: een jaar na de bekendmaking. `none`: de verordening bindt niet. -/
@[artikel "8" 2, artikel "8" 3]
def Reglementsverordening.aangepastVoor (v : Reglementsverordening) : Option Dag :=
  if v.goedgekeurdDoorMinister && (!v.alleenGroep || v.bedrijfscommissieGehoord) then v.bekendgemaaktStaatscourant.map (jarenLater · 1) else none

/-- Zonder goedkeuring van de minister hoeft geen raad iets te wijzigen. -/
theorem verordening_goedkeuring (g b : Bool) (d : Option Dag) : (Reglementsverordening.mk false g b d).aangepastVoor = none := rfl

/-- Welk reglement geldt (art. 8 en 48). -/
@[artikel "48" 1, artikel "48" 2]
structure Reglementen where
  /-- Art. 48: door de ondernemer die een raad moet instellen, na het horen van de vakbonden. -/
  voorlopig : Option Reglement
  vakbondenGehoord : Bool
  /-- Het reglement van de raad zelf, met de dag waarop het is vastgesteld. -/
  eigen : Option (Reglement × Dag)
  deriving DecidableEq, Repr

/-- Art. 48 lid 1 en 2: tot de raad zijn eigen reglement vaststelt, geldt het voorlopige. Daarop zijn alleen de eerste twee volzinnen van art. 8 lid 1 van
toepassing: het mag niet in strijd met de wet zijn, maar de raad hoeft vooraf niet te worden gehoord. -/
@[artikel "48" 1, artikel "48" 2]
def Reglementen.geldend (r : Reglementen) (op : Dag) : Option Reglement :=
  match r.eigen with
  | some (e, d) => if d ≤ op then some e else voorlopig
  | none => voorlopig
where voorlopig := r.voorlopig.filter fun v => v.geenStrijd && r.vakbondenGehoord

/-- **Zodra de raad een eigen reglement heeft, is dat van de ondernemer verleden tijd.** -/
theorem voorlopig_vervalt (r : Reglementen) (e : Reglement) (d op : Dag) (h : r.eigen = some (e, d)) (hd : d ≤ op) : r.geldend op = some e := by
  simp [Reglementen.geldend, h, hd]

/-! ## Bekendmaken (art. 11) -/

/-- Wie de verkiezingsuitslag krijgt (art. 11 lid 1). -/
@[artikel "11" 1]
inductive Uitslagontvanger where
  | ondernemer | personeel | lijstindieners
  deriving DecidableEq, Repr

/-- Art. 11: de raad heeft de uitslag aan alle drie bekendgemaakt, en namen en functies hangen blijvend op een vrij toegankelijke plaats. -/
@[artikel "11" 1, artikel "11" 2]
def art11_voldaan (bekendgemaaktAan : List Uitslagontvanger) (blijvendVrijToegankelijk : Bool) : Bool :=
  [Uitslagontvanger.ondernemer, .personeel, .lijstindieners].all bekendgemaaktAan.contains && blijvendVrijToegankelijk

/-- Alleen een mail aan het personeel is niet genoeg: ook de ondernemer en de indieners krijgen de uitslag. -/
theorem art11_iedereen (l : List Uitslagontvanger) (b : Bool) (h : art11_voldaan l b = true) (o : Uitslagontvanger) : l.contains o = true := by
  simp only [art11_voldaan, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h
  cases o
  · exact h.1.1
  · exact h.1.2.1
  · exact h.1.2.2

/-! ## Commissies (art. 15) -/

/-- De drie soorten commissies (art. 15 lid 2–4). -/
@[artikel "15" 2, artikel "15" 3, artikel "15" 4]
inductive Commissiesoort where
  /-- Lid 2: voor een onderwerp. -/
  | vast
  /-- Lid 3: voor een onderdeel van de onderneming. -/
  | onderdeel
  /-- Lid 4: bereidt voor, voor een bepaalde tijd. -/
  | voorbereiding
  deriving DecidableEq, Repr

/-- Een ingestelde commissie (art. 15). -/
@[artikel "15" 1, artikel "15" 2, artikel "15" 3, artikel "15" 4]
structure Commissie where
  soort : Commissiesoort
  raadsleden : Nat
  /-- Andere leden, met per lid of hij in het betrokken onderdeel werkt (telt bij lid 3). -/
  anderen : List Bool
  /-- Lid 1: redelijkerwijze nodig voor de taak (oordeel). -/
  nodig : Bool
  /-- Lid 1: het voornemen ging schriftelijk, met taak, samenstelling, bevoegdheden en werkwijze, naar de ondernemer. -/
  voorgelegd : Bool
  /-- Lid 1: de ondernemer maakte bezwaar; `some b`: de uitspraak van de kantonrechter (`true`: de commissie mag er komen). -/
  bezwaar : Bool := false
  kantonrechter : Option Bool := none
  /-- Lid 4: het besluit noemt een bepaalde tijd. -/
  bepaaldeTijd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 15: de commissie is geldig ingesteld. In elke commissie zit minstens een raadslid; in een onderdeelcommissie zijn de anderen "uitsluitend" uit dat
onderdeel. -/
@[artikel "15" 1, artikel "15" 2, artikel "15" 3, artikel "15" 4]
def Commissie.geldig (c : Commissie) : Bool :=
  c.nodig && c.voorgelegd && (!c.bezwaar || c.kantonrechter == some true) && decide (1 ≤ c.raadsleden) &&
    match c.soort with
    | .vast => true
    | .onderdeel => c.anderen.all id
    | .voorbereiding => c.bepaaldeTijd

/-- Wat de raad aan een commissie wil overlaten (art. 15 lid 2–4). -/
@[artikel "15" 2, artikel "15" 3, artikel "15" 4]
inductive Raadsbevoegdheid where
  /-- Rechten zoals advies en instemming. -/
  | rechten
  /-- "het voeren van rechtsgedingen" -/
  | rechtsgedingen
  deriving DecidableEq, Repr

/-- Art. 15 lid 2–4: kan de raad deze bevoegdheid overdragen? Alleen bij een vaste commissie eist de wet een meerderheid van raadsleden. -/
@[artikel "15" 2, artikel "15" 3, artikel "15" 4]
def Commissie.overdraagbaar (c : Commissie) (b : Raadsbevoegdheid) : Bool :=
  c.geldig && b != .rechtsgedingen && match c.soort with
    | .vast => decide (c.anderen.length < c.raadsleden)
    | .onderdeel => true
    | .voorbereiding => false

/-- **Procederen doet de raad altijd zelf.** -/
theorem commissie_procedeertNooit (c : Commissie) : c.overdraagbaar .rechtsgedingen = false := by simp [Commissie.overdraagbaar]

/-- **In een onderdeelcommissie kan één raadslid genoeg zijn.** Daar kunnen acht collega's uit de fabriek met één raadslid instemming geven of weigeren; in
een vaste commissie van dezelfde samenstelling kan dat niet. -/
theorem onderdeel_zonderMeerderheid :
    let c (s : Commissiesoort) : Commissie := ⟨s, 1, List.replicate 8 true, true, true, false, none, true⟩
    (c .onderdeel).overdraagbaar .rechten = true ∧ (c .vast).overdraagbaar .rechten = false ∧ (c .voorbereiding).overdraagbaar .rechten = false := by
  decide

/-- Bij bezwaar van de ondernemer kan de raad niet doorzetten zonder de kantonrechter. -/
theorem commissie_bezwaar (c : Commissie) (h : c.bezwaar = true) (hk : c.kantonrechter = none) (b : Raadsbevoegdheid) : c.overdraagbaar b = false := by
  simp [Commissie.overdraagbaar, Commissie.geldig, h, hk]

/-- Art. 15 lid 5: commissieleden van buiten de raad kunnen op dezelfde gronden worden uitgesloten (art. 13). -/
@[artikel "15" 5]
def art15_lid5_uitsluitbaar (v : Uitsluitingsverzoeker) (b : Belemmering) (gehoord termijnBepaald : Bool) : Bool :=
  art13_uitsluitbaar v b gehoord termijnBepaald

/-- Een collega kan geen commissielid laten uitsluiten, en niemand kan dat zonder het lid te horen. -/
theorem art15_lid5_grenzen (v : Uitsluitingsverzoeker) (b : Belemmering) (g t : Bool) (h : art15_lid5_uitsluitbaar v b g t = true) :
    v ≠ .ander ∧ g = true := by cases v <;> cases b <;> cases g <;> cases t <;> simp_all [art15_lid5_uitsluitbaar, art13_uitsluitbaar]

/-! ## Deskundigen (art. 16) -/

/-- Wie de raad of een commissie in een vergadering uitnodigt (art. 16 lid 1 en 4). -/
@[artikel "16" 1, artikel "16" 2, artikel "16" 3]
inductive Genodigde where
  | deskundige
  | bestuurder
  /-- Een commissaris, bestuurslid of ander uit art. 24 lid 2. -/
  | toezichthouderOfBestuurslid
  deriving DecidableEq, Repr

/-- Art. 16 lid 3: alleen een deskundige kan ook schriftelijk adviseren. Allen kunnen in de vergadering vragen krijgen (lid 2). -/
@[artikel "16" 1, artikel "16" 2, artikel "16" 3, artikel "16" 4]
def Genodigde.magGevraagd (schriftelijkAdvies : Bool) (g : Genodigde) : Bool := !schriftelijkAdvies || g == .deskundige

/-- Een bestuurder of commissaris kan de raad wel in de vergadering bevragen, maar niet om een schriftelijk advies vragen. -/
theorem schriftelijk_alleenDeskundige (g : Genodigde) : g.magGevraagd true = true ↔ g = .deskundige := by cases g <;> decide

/-! ## Elke eis telt

Laat één eis weg, en de uitkomst verandert. Zo valt het op als een voorwaarde bij het overnemen van de tekst is vergeten. -/

/-- Een compleet reglement is geldig als het niet met de wet botst, de ondernemer is gehoord en de agenda minstens een week vooraf komt. -/
theorem reglement_elkeEis (s h g : Bool) (n : Nat) : (Reglement.mk Reglementsonderwerp.alle true s h n).voldoet g = true ↔ s = true ∧ h = true ∧ 7 ≤ n := by
  have ha : (Reglementsonderwerp.alle.filter (·.verplicht g)).all Reglementsonderwerp.alle.contains = true := by cases g <;> decide
  have hn : decide (art14_lid2_agendaDagen ≤ n) = true ↔ 7 ≤ n := decide_eq_true_iff
  simp only [Reglement.voldoet, ha, Bool.and_true, Bool.true_or, Bool.and_eq_true, hn, and_assoc]

/-- De negen onderwerpen die er altijd in staan. -/
theorem reglement_verplicht : Reglementsonderwerp.alle.filter (·.verplicht false) =
    [.verkiezingen, .gevallenVanBijeenkomst, .bijeenroeping, .quorum, .stemrecht, .secretariaat, .agenda, .agendatermijn, .verslagen] := by decide

/-- Bij spoed mag de agenda later. -/
theorem agenda_spoed (r : Reglement) (b v : Dag) : r.agendaTijdig b v true = true := rfl

/-- Een verordening voor een deel van de ondernemingen vraagt eerst de bedrijfscommissie; raden hebben daarna een jaar. -/
theorem verordening_jaar (b : Bool) : (Reglementsverordening.mk true true b (some (Datum.nr ⟨2026, 3, 1⟩))).aangepastVoor = (if b then some (Datum.nr ⟨2027, 3, 1⟩) else none) ∧
    (Reglementsverordening.mk true false false (some (Datum.nr ⟨2026, 3, 1⟩))).aangepastVoor = some (Datum.nr ⟨2027, 3, 1⟩) := by cases b <;> decide +kernel

/-- Een voorlopig reglement telt alleen als het niet met de wet botst en de vakbonden zijn gehoord. -/
theorem voorlopig_elkeEis (s g : Bool) (d : Dag) : let r : Reglement := ⟨[], false, s, false, 7⟩
    (Reglementen.mk (some r) g none).geldend d = if s && g then some r else none := by cases s <;> cases g <;> rfl

/-- Voor een commissie: nodig, vooraf voorgelegd, met minstens één raadslid; een onderdeelcommissie zonder mensen van buiten, een voorbereidingscommissie voor bepaalde tijd. -/
theorem commissie_elkeEis (n v u t : Bool) : (Commissie.mk .vast 1 [u] n v false none t).geldig = (n && v) ∧ (Commissie.mk .onderdeel 1 [u] n v false none t).geldig = (n && v && u) ∧
    (Commissie.mk .voorbereiding 1 [u] n v false none t).geldig = (n && v && t) ∧ (Commissie.mk .vast 0 [u] n v false none t).geldig = false := by
  cases n <;> cases v <;> cases u <;> cases t <;> decide

/-- Een vaste commissie heeft pas bevoegdheden als de raadsleden er de meerderheid hebben: twee tegen één wel, één tegen één niet. -/
theorem vasteCommissie_meerderheid : (Commissie.mk .vast 2 [true] true true false none false).overdraagbaar .rechten = true ∧
    (Commissie.mk .vast 1 [true] true true false none false).overdraagbaar .rechten = false := by decide

end Wetgeving.WetOpDeOndernemingsraden
