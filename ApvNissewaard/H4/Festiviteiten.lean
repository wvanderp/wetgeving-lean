import ApvNissewaard.H4.Kalender
import ApvNissewaard.Basis.Besluit

/-!
# Hoofdstuk 4, afdeling 1 — geluidhinder: festiviteiten en onversterkte muziek (4:1–4:5)

Brontekst: `bron/tekst/H4.md`, artikelen 4:1 t/m 4:5.

Opbouw:
* 4:1 definities (inrichting type A/B, collectief/incidenteel, onversterkte muziek);
* de twee geluidstabellen: 4:2 lid 6 (festiviteiten) en 4:5 lid 2 (onversterkte muziek),
  met stellingen over hun onderlinge verhouding;
* 4:2 aanwijzing van collectieve festiviteiten (bekendmaking, geen maximum);
* 4:3 meldingen van incidentele festiviteiten (termijnen, maximaal 10 per kalenderjaar);
* `art4_geldendRegime`: welke norm geldt op een gegeven moment in een inrichting.

Interpretatiekeuzes en bronverwijzingen staan in `BEVINDINGEN_H4.md`.
-/

namespace Apv.H4

open Apv

/-! ## 4:1 Definities -/

/-- Type inrichting volgens het Activiteitenbesluit milieubeheer (type A, B of C). -/
inductive InrichtingType where
  | A | B | C | buitenInrichting
  deriving DecidableEq, Repr

/-- APV 4:1, "inrichting": "met dien verstande dat de artikelen 4:2 tot en met 4:5 uitsluitend
van toepassing zijn op inrichtingen type A of type B". 4:4 valt in dit bereik en is vervallen. -/
def art4_1_afd1VanToepassing : InrichtingType → Bool
  | .A | .B => true
  | .C | .buitenInrichting => false

/-- APV 4:1. De historische kwalificatie onder art. 1.1 Wet milieubeheer wordt aangeleverd. -/
def art4_1_inrichting : InrichtingType → Bool
  | .buitenInrichting => false
  | _ => true

/-- APV 4:1. De houder drijft de inrichting. De titel waaronder dat gebeurt kan verschillen. -/
def art4_1_houder (type : InrichtingType) (drijftInrichting : Bool) : Bool :=
  art4_1_inrichting type && drijftInrichting

/-- Een festiviteit, voor zover 4:1 er iets over zegt: aan hoeveel inrichtingen zij
specifiek verbonden is. -/
structure Festiviteit where
  /-- Aantal inrichtingen waaraan de festiviteit specifiek gebonden is. -/
  gebondenInrichtingen : Nat

/-- Open norm uit 4:1: wat "een klein aantal" inrichtingen is, beslist het college.
Een parameter, geen definitie (README, conventie 3). -/
structure Art4_1_Oordeel where
  kleinAantal : Nat → Prop
  [dec : DecidablePred kleinAantal]

/-- APV 4:1, "incidentele festiviteit: festiviteit of activiteit die gebonden is aan één of
een klein aantal inrichtingen". -/
def art4_1_incidenteel (o : Art4_1_Oordeel) (f : Festiviteit) : Prop :=
  f.gebondenInrichtingen = 1 ∨ (1 ≤ f.gebondenInrichtingen ∧ o.kleinAantal f.gebondenInrichtingen)

/-- APV 4:1, "collectieve festiviteit: festiviteit die niet specifiek aan één of een klein
aantal inrichtingen is verbonden". -/
def art4_1_collectief (o : Art4_1_Oordeel) (f : Festiviteit) : Prop :=
  ¬ (f.gebondenInrichtingen = 1 ∨
      (1 ≤ f.gebondenInrichtingen ∧ o.kleinAantal f.gebondenInrichtingen))

/-- De twee definities van 4:1 verdelen de festiviteiten precies: elke festiviteit is óf
collectief óf incidenteel, nooit beide. -/
theorem art4_1_collectief_iff_niet_incidenteel (o : Art4_1_Oordeel) (f : Festiviteit) :
    art4_1_collectief o f ↔ ¬ art4_1_incidenteel o f := Iff.rfl

/-- Een stuk muziek bestaat uit elementen die wel of niet elektronisch versterkt zijn. -/
structure Muziek where
  elementen : List Bool   -- `true` = elektronisch versterkt element

/-- APV 4:1, "onversterkte muziek: muziek die niet elektronisch is versterkt", gelezen met
4:5 lid 3: zodra één element versterkt is, is het geheel versterkte muziek. -/
def art4_1_onversterkt (m : Muziek) : Bool := m.elementen.all (· == false)

/-- APV 4:5 lid 3: "Als versterkte elementen worden gecombineerd met onversterkte elementen,
wordt het hele samenspel beschouwd als versterkte muziek en is dit artikel niet van
toepassing." -/
def art4_5_lid3_versterkt (m : Muziek) : Bool := m.elementen.any (· == true)

/-- 4:1 en 4:5 lid 3 sluiten op elkaar aan: muziek is onversterkt precies als ze volgens
4:5 lid 3 niet als versterkt geldt. -/
theorem art4_5_lid3_consistent_met_4_1 (m : Muziek) :
    art4_1_onversterkt m = !art4_5_lid3_versterkt m := by
  obtain ⟨l⟩ := m
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases b <;> simp_all [art4_1_onversterkt, art4_5_lid3_versterkt]

/-! ## De geluidstabellen van 4:2 lid 6 en 4:5 lid 2 -/

/-- Grootheid in de tabellen: L_Ar,LT (langtijdgemiddeld beoordelingsniveau) en L_Amax. -/
inductive Grootheid where
  | LArLT | LAmax
  deriving DecidableEq, Repr

/-- Meetpunt in de tabellen. -/
inductive Meetpunt where
  /-- "op de gevel van gevoelige gebouwen" (4:2: "op een hoogte van 1,5 meter") -/
  | gevel
  /-- "in in- en aanpandige gevoelige gebouwen" -/
  | inpandig
  deriving DecidableEq, Repr

/-- Dagperiode, avondperiode, nachtperiode. -/
inductive Periode where
  | dag | avond | nacht
  deriving DecidableEq, Repr

/-- APV 4:2 lid 6, tabelkop: "Dagperiode 07.00-19.00, Avondperiode 19.00-23.00,
Nachtperiode 23.00-02.00". Halfopen intervallen (zoals `Basis.tussen`). Tussen 02.00 en
07.00 uur noemt de tabel **geen** periode: dan `none`. -/
def art4_2_lid6_periode (minuut : Nat) : Option Periode :=
  if tussen (hm 7 0) (hm 19 0) minuut then some .dag
  else if tussen (hm 19 0) (hm 23 0) minuut then some .avond
  else if hm 23 0 ≤ minuut ∨ minuut < hm 2 0 then some .nacht
  else none

/-- APV 4:5 lid 2, tabelkop: "7.00-19.00 uur, 19.00-23.00 uur, 23.00-7.00 uur". Deze
tabel dekt het hele etmaal. -/
def art4_5_lid2_periode (minuut : Nat) : Periode :=
  if tussen (hm 7 0) (hm 19 0) minuut then .dag
  else if tussen (hm 19 0) (hm 23 0) minuut then .avond
  else .nacht

/-- APV 4:2 lid 6: de tabel met geluidsnormen tijdens festiviteiten, in dB(A). -/
def art4_2_lid6_norm : Grootheid → Meetpunt → Periode → Nat
  | .LArLT, .gevel,    .dag => 68 | .LArLT, .gevel,    .avond => 63 | .LArLT, .gevel,    .nacht => 58
  | .LArLT, .inpandig, .dag => 53 | .LArLT, .inpandig, .avond => 48 | .LArLT, .inpandig, .nacht => 43
  | .LAmax, .gevel,    .dag => 78 | .LAmax, .gevel,    .avond => 73 | .LAmax, .gevel,    .nacht => 68
  | .LAmax, .inpandig, .dag => 63 | .LAmax, .inpandig, .avond => 58 | .LAmax, .inpandig, .nacht => 53

/-- APV 4:5 lid 2: de tabel voor onversterkte muziek, in dB(A). -/
def art4_5_lid2_norm : Grootheid → Meetpunt → Periode → Nat
  | .LArLT, .gevel,    .dag => 50 | .LArLT, .gevel,    .avond => 45 | .LArLT, .gevel,    .nacht => 40
  | .LArLT, .inpandig, .dag => 35 | .LArLT, .inpandig, .avond => 30 | .LArLT, .inpandig, .nacht => 25
  | .LAmax, .gevel,    .dag => 70 | .LAmax, .gevel,    .avond => 65 | .LAmax, .gevel,    .nacht => 60
  | .LAmax, .inpandig, .dag => 55 | .LAmax, .inpandig, .avond => 50 | .LAmax, .inpandig, .nacht => 45

/-- Alle grootheden, meetpunten en perioden: voor uitputtende controles. -/
def alleCellen : List (Grootheid × Meetpunt × Periode) :=
  [.LArLT, .LAmax].flatMap fun g => [.gevel, .inpandig].flatMap fun m =>
    [.dag, .avond, .nacht].map fun p => (g, m, p)

theorem alleCellen_volledig (g : Grootheid) (m : Meetpunt) (p : Periode) :
    (g, m, p) ∈ alleCellen := by
  cases g <;> cases m <;> cases p <;> decide

/-- Tijdens een festiviteit is elke norm (in elke cel) **ruimer** dan de norm voor
onversterkte muziek: minstens 8 dB(A). Precies: L_Ar,LT +18 dB(A), L_Amax +8 dB(A). -/
theorem art4_2_lid6_ruimer_dan_art4_5 (g : Grootheid) (m : Meetpunt) (p : Periode) :
    art4_2_lid6_norm g m p =
      art4_5_lid2_norm g m p + (match g with | .LArLT => 18 | .LAmax => 8) := by
  cases g <;> cases m <;> cases p <;> rfl

/-- Gevolg: een festiviteitsnorm is nooit strenger dan de onversterkte-muzieknorm. -/
theorem art4_2_lid6_nooit_strenger (g : Grootheid) (m : Meetpunt) (p : Periode) :
    art4_5_lid2_norm g m p + 8 ≤ art4_2_lid6_norm g m p := by
  rw [art4_2_lid6_ruimer_dan_art4_5]; cases g <;> simp

/-- Interne consistentie van beide tabellen: binnen ligt de norm steeds 15 dB(A) lager dan
op de gevel. -/
theorem art4_2_lid6_inpandig_15_lager (g : Grootheid) (p : Periode) :
    art4_2_lid6_norm g .inpandig p + 15 = art4_2_lid6_norm g .gevel p := by
  cases g <;> cases p <;> rfl

theorem art4_5_lid2_inpandig_15_lager (g : Grootheid) (p : Periode) :
    art4_5_lid2_norm g .inpandig p + 15 = art4_5_lid2_norm g .gevel p := by
  cases g <;> cases p <;> rfl

/-- Interne consistentie: van dag naar avond en van avond naar nacht gaat de norm steeds
precies 5 dB(A) omlaag, in beide tabellen. -/
theorem art4_2_lid6_stappen_van_5 (g : Grootheid) (m : Meetpunt) :
    art4_2_lid6_norm g m .dag = art4_2_lid6_norm g m .avond + 5 ∧
    art4_2_lid6_norm g m .avond = art4_2_lid6_norm g m .nacht + 5 := by
  cases g <;> cases m <;> decide

theorem art4_5_lid2_stappen_van_5 (g : Grootheid) (m : Meetpunt) :
    art4_5_lid2_norm g m .dag = art4_5_lid2_norm g m .avond + 5 ∧
    art4_5_lid2_norm g m .avond = art4_5_lid2_norm g m .nacht + 5 := by
  cases g <;> cases m <;> decide

/-- Het verschil L_Amax − L_Ar,LT is in de festiviteitentabel 10 dB(A), maar in de tabel
voor onversterkte muziek 20 dB(A). Geen fout, wel een opvallend verschil in systematiek. -/
theorem art4_2_art4_5_piekmarge (m : Meetpunt) (p : Periode) :
    art4_2_lid6_norm .LAmax m p = art4_2_lid6_norm .LArLT m p + 10 ∧
    art4_5_lid2_norm .LAmax m p = art4_5_lid2_norm .LArLT m p + 20 := by
  cases m <;> cases p <;> decide

/-- **Gat in de tabel van 4:2 lid 6**: precies tussen 02.00 en 07.00 uur noemt de
tabel geen periode. -/
theorem art4_2_lid6_gat_02_07 (minuut : Nat) :
    art4_2_lid6_periode minuut = none ↔ (hm 2 0 ≤ minuut ∧ minuut < hm 7 0) := by
  unfold art4_2_lid6_periode
  by_cases h1 : tussen (hm 7 0) (hm 19 0) minuut <;>
  by_cases h2 : tussen (hm 19 0) (hm 23 0) minuut <;>
  by_cases h3 : (hm 23 0 ≤ minuut ∨ minuut < hm 2 0) <;>
  simp only [h1, h2, h3, ite_true, ite_false, reduceCtorEq, false_iff, true_iff] <;>
  simp only [tussen, hm] at h1 h2 h3 ⊢ <;> omega

/-- De tabel van 4:5 dekt het hele etmaal: dag, avond en nacht sluiten aan. -/
theorem art4_5_lid2_periode_dag_iff (minuut : Nat) :
    art4_5_lid2_periode minuut = .dag ↔ tussen (hm 7 0) (hm 19 0) minuut := by
  unfold art4_5_lid2_periode
  split
  · simp_all
  · split <;> simp_all

/-- Buiten het gat (02.00–07.00) kennen beide tabellen dezelfde periode toe. -/
theorem art4_2_art4_5_zelfde_periode (minuut : Nat) (p : Periode)
    (h : art4_2_lid6_periode minuut = some p) : art4_5_lid2_periode minuut = p := by
  unfold art4_2_lid6_periode at h
  unfold art4_5_lid2_periode
  by_cases h1 : tussen (hm 7 0) (hm 19 0) minuut <;>
  by_cases h2 : tussen (hm 19 0) (hm 23 0) minuut <;>
  by_cases h3 : (hm 23 0 ≤ minuut ∨ minuut < hm 2 0) <;>
  simp_all

/-! ## 4:5 lid 1: waar gelden de waarden van de tabel? -/

/-- Waar gemeten wordt (4:5 lid 1 onder a en b). -/
inductive Meetlocatie where
  /-- Op de gevel van een gevoelig gebouw. -/
  | gevelGebouw
  /-- Op de grens van een gevoelig terrein (lid 1 onder b). -/
  | grensTerrein
  /-- In een in- of aanpandig gevoelig gebouw; `toestemming`: de gebruiker staat
  geluidsmetingen toe (lid 1 onder a). -/
  | inpandig (toestemming : Bool)
  /-- In een in- of aanpandige woning gelden ook de externe ruimtebegrippen van lid 1 c. -/
  | inpandigeWoning (toestemming geluidsgevoeligeRuimte verblijfsruimte : Bool)
  deriving DecidableEq, Repr

/-- APV 4:5 lid 1 onder a en b: welke kolom van de tabel op een meetlocatie geldt, of geen.
* onder a: binnenwaarden gelden niet zonder toestemming voor metingen;
* onder b: de gevelwaarden gelden ook op de grens van een gevoelig terrein. -/
def art4_5_lid1_meetpunt : Meetlocatie → Option Meetpunt
  | .gevelGebouw => some .gevel
  | .grensTerrein => some .gevel
  | .inpandig true => some .inpandig
  | .inpandig false => none
  | .inpandigeWoning toestemming gevoelig verblijf =>
    if toestemming && (gevoelig || verblijf) then some .inpandig else none

/-- APV 4:2 lid 6 en 4:3 lid 7. De gevelwaarde geldt op 1,5 m hoogte. De
toestemmings- en woningvoorwaarden horen bij 4:5 lid 1. -/
def art4_2_lid6_meetpunt (locatie : Meetlocatie) (gevelOpHoogteVan150Cm : Bool) :
    Option Meetpunt :=
  match locatie with
  | .gevelGebouw => if gevelOpHoogteVan150Cm then some .gevel else none
  | .inpandig _ | .inpandigeWoning .. => some .inpandig
  | .grensTerrein => none

/-- APV 4:2 lid 6 en 4:3 lid 8: het beoordelingsniveau omvat onversterkte muziek en is
bepaald zonder muziektoeslag en bedrijfsduurcorrectie. Voor 4:5 lid 1 d geldt de laatste eis. -/
structure Geluidsmeting where
  niveauTiendeDbA : Int
  onversterkteMuziekInbegrepen : Bool
  muziektoeslagToegepast : Bool
  bedrijfsduurcorrectieToegepast : Bool

def art4_2_lid6_metingBruikbaar (meting : Geluidsmeting) : Bool :=
  meting.onversterkteMuziekInbegrepen && !meting.muziektoeslagToegepast &&
    !meting.bedrijfsduurcorrectieToegepast

def art4_5_lid1d_metingBruikbaar (meting : Geluidsmeting) : Bool :=
  !meting.bedrijfsduurcorrectieToegepast

/-- APV 4:5 lid 1 + 2: de toepasselijke grenswaarde voor onversterkte muziek binnen een
inrichting op een meetlocatie en tijdstip. -/
def art4_5_grenswaarde (g : Grootheid) (loc : Meetlocatie) (minuut : Nat) : Option Nat :=
  (art4_5_lid1_meetpunt loc).map fun mp => art4_5_lid2_norm g mp (art4_5_lid2_periode minuut)

/-- Zonder toestemming van de bewoner is er binnen geen grenswaarde (4:5 lid 1 onder a). -/
theorem art4_5_lid1a_zonder_toestemming_geen_binnennorm (g : Grootheid) (minuut : Nat) :
    art4_5_grenswaarde g (.inpandig false) minuut = none := rfl

example : art4_5_grenswaarde .LArLT .grensTerrein (hm 23 30) = some 40 := by decide
example : art4_5_grenswaarde .LAmax (.inpandig true) (hm 12 0) = some 55 := by decide

/-! ## 4:2 Aanwijzing collectieve festiviteiten -/

/-- Een dagdeel. De APV definieert "dagdeel" niet; we volgen de perioden van de tabel
in 4:5 lid 2 (dag 07–19, avond 19–23, nacht 23–07). -/
inductive Dagdeel where
  | dag | avond | nacht
  /-- Gedateerd venster uit een aanwijzing of melding, bijvoorbeeld 20.00–24.00 uur. -/
  | tijdvak (van tot : Nat)
  deriving DecidableEq, Repr

/-- Eén "dag of dagdeel" uit 4:2 lid 1 onder b en 4:3 lid 1/2: een hele dag (`deel = none`)
of één dagdeel van die dag. -/
structure Eenheid where
  datum : Nat
  deel : Option Dagdeel := none
  deriving DecidableEq, Repr

/-- Het kalenderjaar van een eenheid. -/
def Eenheid.jaar (e : Eenheid) : Nat := Kalender.jaarVan e.datum

/-- Een nachtelijk dagdeel is toegerekend aan de datum waarop het begint. -/
def Eenheid.omvat (e : Eenheid) (datum minuut : Nat) : Bool :=
  minuut < hm 24 0 &&
    match e.deel with
    | none => datum == e.datum
    | some .dag => datum == e.datum && decide (tussen (hm 7 0) (hm 19 0) minuut)
    | some .avond => datum == e.datum && decide (tussen (hm 19 0) (hm 23 0) minuut)
    | some .nacht =>
      (datum == e.datum && decide (hm 23 0 ≤ minuut)) ||
        (datum == e.datum + 1 && decide (minuut < hm 7 0))
    | some (.tijdvak van tot) =>
      datum == e.datum && decide (tot ≤ hm 24 0 ∧ tussen van tot minuut)

/-- Een aanwijzing door het college (4:2 lid 1 onder b, lid 2, lid 3). -/
structure Art4_2_Aanwijzing where
  /-- Het kalenderjaar waarvoor wordt aangewezen ("per kalenderjaar"). -/
  jaar : Nat
  /-- De aangewezen dagen of dagdelen. -/
  eenheden : List Eenheid
  /-- Lid 1 onder b: geluid; lid 2: verlichting sportbeoefening. -/
  geluid : Bool
  verlichting : Bool
  /-- Lid 3: aangewezen deel of delen van de gemeente. Geen selectie geldt gemeentebreed. -/
  gebied : Option (Nat → Bool) := none
  /-- Lid 1 onder b en lid 2 vragen een collectieve festiviteit. -/
  collectieveFestiviteit : Bool := true
  /-- Datum van bekendmaking (lid 4). -/
  bekendgemaakt : Nat
  /-- Lid 5: de festiviteit was redelijkerwijs niet te voorzien. -/
  onvoorzien : Bool := false
  /-- Lid 5: het college heeft de aanwijzing terstond gedaan. -/
  terstondAangewezen : Bool := false

/-- APV 4:2 lid 1 onder a: "Koningsdag (27 april)". Letterlijk: de datum 27 april. -/
def art4_2_lid1a_koningsdag (d : Datum) : Bool := d.geldig && d.maand == 4 && d.dag == 27

/-- De APV legt Koningsdag vast op 27 april. Valt 27 april op zondag, dan wordt
Koningsdag op zaterdag 26 april gevierd (zoals in 2025). Dan geldt de vrijstelling van
lid 1 onder a letterlijk op de zondag, niet op de dag van de festiviteiten. -/
theorem art4_2_koningsdag_verschuift :
    art4_2_lid1a_koningsdag (Kalender.koningsdag 2025) = false ∧
    art4_2_lid1a_koningsdag ⟨2025, 4, 27⟩ = true := by decide

/-- APV 4:2 lid 4 (met lid 5): de aanwijzing is tijdig bekendgemaakt als dat ten minste vier
weken vóór het begin van het kalenderjaar gebeurde, of als de festiviteit redelijkerwijs niet
te voorzien was (lid 5: "terstond"). -/
def art4_2_lid4_tijdig (a : Art4_2_Aanwijzing) : Bool :=
  decide (a.bekendgemaakt + weken 4 ≤ Kalender.beginJaar a.jaar)

/-- APV 4:2 lid 5 wijkt af voor geluid via lid 1. De jaarlijkse bekendmaking blijft gelden
voor de verlichting van lid 2. -/
def art4_2_lid5_terstond (a : Art4_2_Aanwijzing) : Bool :=
  a.onvoorzien && a.terstondAangewezen

def art4_2_kalenderjaarGeldig (a : Art4_2_Aanwijzing) : Bool :=
  !a.eenheden.isEmpty && a.eenheden.all (fun e => e.jaar == a.jaar)

/-- APV 4:2 lid 1 b, leden 2–5. Toets de aanwijzing per soort, locatie en moment. -/
def art4_2_aangewezen (a : Art4_2_Aanwijzing) (voorGeluid : Bool) (locatie datum minuut : Nat) :
    Bool :=
  a.collectieveFestiviteit && art4_2_kalenderjaarGeldig a &&
    (if voorGeluid then a.geluid && (art4_2_lid4_tijdig a || art4_2_lid5_terstond a)
     else a.verlichting && art4_2_lid4_tijdig a) &&
    decide (a.bekendgemaakt ≤ datum) && a.gebied.all (fun geldigGebied => geldigGebied locatie) &&
    a.eenheden.any (fun e => e.omvat datum minuut)

/-- Voorbeeld lid 4: een aanwijzing voor 2026, bekendgemaakt op 5 december 2025, is te laat
(minder dan vier weken voor 1 januari 2026); op 1 november 2025 is zij tijdig. -/
def aanwijzingGeluid (jaar : Nat) (bekendgemaakt : Datum) : Art4_2_Aanwijzing :=
  { jaar, eenheden := [], geluid := true, verlichting := false,
    bekendgemaakt := bekendgemaakt.nr }

example : art4_2_lid4_tijdig (aanwijzingGeluid 2026 ⟨2025, 12, 5⟩) = false := by decide
example : art4_2_lid4_tijdig (aanwijzingGeluid 2026 ⟨2025, 11, 1⟩) = true := by decide

/-! ## 4:3 Melding incidentele festiviteiten -/

/-- Waarvoor gemeld wordt: lid 1 (geluidsnormen) of lid 2 (verlichting sportbeoefening). -/
inductive Meldingsoort where
  | geluid | verlichting
  deriving DecidableEq, Repr

/-- Een melding van een incidentele festiviteit door de houder van een inrichting. -/
structure Art4_3_Melding where
  soort : Meldingsoort
  /-- De dag of het dagdeel van de festiviteit. -/
  eenheid : Eenheid
  /-- Bij een meerdaagse festiviteit is dit de gezamenlijke eerste aanvangsdag. -/
  aanvangsdag : Option Nat := none
  /-- Dag waarop de melding is ingeleverd of de onmiddellijke toestemming is verleend. -/
  gedaanOp : Nat
  /-- Lid 4: formulier volledig en naar waarheid ingevuld, ingeleverd op de juiste plaats. -/
  formulierInOrde : Bool := true
  /-- De activiteit valt onder 4:1 en de melder drijft de betrokken inrichting. -/
  incidenteleFestiviteit : Bool := true
  doorHouder : Bool := true
  /-- Lid 5: het college heeft op verzoek van de houder een redelijkerwijs onvoorziene
  festiviteit terstond toegestaan. -/
  terstondToegestaan : Bool := false
  deriving DecidableEq, Repr

/-- APV 4:3 lid 1: melding "ten minste twee weken voor de aanvang van de festiviteit". -/
def art4_3_lid1_tijdig (m : Art4_3_Melding) : Bool :=
  decide (m.gedaanOp + weken 2 ≤ m.aanvangsdag.getD m.eenheid.datum)

/-- APV 4:3 lid 2: melding "ten minste tien werkdagen voor de aanvang van de festiviteit".
Werkdagen strikt tussen melding en aanvang (`Kalender.werkdagenTussen`). -/
def art4_3_lid2_tijdig (m : Art4_3_Melding) : Bool :=
  decide (10 ≤ Kalender.werkdagenTussen m.gedaanOp (m.aanvangsdag.getD m.eenheid.datum))

/-- APV 4:3 lid 3. Het college stelt het formulier voor de melding vast. -/
def art4_3_lid3_formulierVastgesteld (orgaan : Bestuursorgaan) : Prop :=
  orgaan =.college

/-- De termijn die bij de soort melding hoort. -/
def art4_3_tijdig (m : Art4_3_Melding) : Bool :=
  match m.soort with
  | .geluid => art4_3_lid1_tijdig m
  | .verlichting => art4_3_lid2_tijdig m

/-- APV 4:3 lid 4 en 5: de melding is gedaan als het formulier volledig, naar waarheid en
tijdig op de juiste plaats is ingeleverd (lid 4), of geldt als gedaan als het college een
onvoorziene festiviteit terstond toestaat (lid 5). -/
def art4_3_lid4_gedaan (m : Art4_3_Melding) : Bool :=
  m.incidenteleFestiviteit && m.doorHouder &&
    decide (m.aanvangsdag.getD m.eenheid.datum ≤ m.eenheid.datum) &&
    ((m.formulierInOrde && art4_3_tijdig m) || m.terstondToegestaan)

/-- Aantal geldige meldingen van een soort in kalenderjaar `j`. -/
def art4_3_aantal (s : Meldingsoort) (j : Nat) (l : List Art4_3_Melding) : Nat :=
  (l.filter fun m => m.soort == s && m.eenheid.jaar == j).length

/-- APV 4:3 lid 1/2: een nieuwe melding is toegestaan als zij gedaan is en het maximum van
10 dagen of dagdelen per kalenderjaar (voor die soort) daarmee niet wordt overschreden.
Interpretatie: een hele dag en een dagdeel tellen allebei als één. -/
def art4_3_toegestaan (eerder : List Art4_3_Melding) (m : Art4_3_Melding) : Bool :=
  art4_3_lid4_gedaan m && decide (art4_3_aantal m.soort m.eenheid.jaar (m :: eerder) ≤ 10)

/-- Een reeks meldingen verwerken: elke melding wordt getoetst tegen de eerder toegestane. -/
def art4_3_verwerk : List Art4_3_Melding → List Art4_3_Melding
  | [] => []
  | m :: ms =>
    let acc := art4_3_verwerk ms
    if art4_3_toegestaan acc m &&
        !(acc.any (fun eerder => eerder.soort == m.soort && eerder.eenheid == m.eenheid))
    then m :: acc else acc

/-- **Bovengrens 4:3**: hoe een inrichting ook meldt, per soort en per kalenderjaar worden
nooit meer dan 10 dagen of dagdelen toegestaan. -/
theorem art4_3_hoogstens_tien (ms : List Art4_3_Melding) (s : Meldingsoort) (j : Nat) :
    art4_3_aantal s j (art4_3_verwerk ms) ≤ 10 := by
  induction ms with
  | nil => simp [art4_3_aantal, art4_3_verwerk]
  | cons m ms ih =>
    simp only [art4_3_verwerk]
    split
    · rename_i hm
      simp only [art4_3_toegestaan, Bool.and_eq_true, decide_eq_true_eq] at hm
      by_cases hs : (m.soort == s && m.eenheid.jaar == j) = true
      · simp only [Bool.and_eq_true, beq_iff_eq] at hs
        obtain ⟨h1, h2⟩ := hs
        subst h1; subst h2
        exact hm.1.2
      · simpa [art4_3_aantal, List.filter_cons, hs] using ih
    · exact ih

/-- **Lid 1 en lid 2 tellen apart**: meldingen voor verlichting tellen niet mee voor het
maximum voor geluid (en omgekeerd). Een inrichting kan zo op 20 verschillende dagen of
dagdelen een vrijstelling hebben. -/
theorem art4_3_lid1_lid2_apart (m : Art4_3_Melding) (l : List Art4_3_Melding) (j : Nat)
    (h : m.soort = .verlichting) : art4_3_aantal .geluid j (m :: l) = art4_3_aantal .geluid j l := by
  simp [art4_3_aantal, h]

/-- Een melding van soort `s`, gedaan op `gedaan`, voor een festiviteit op `aanvang`. -/
def meldingOp (s : Meldingsoort) (gedaan aanvang : Datum) : Art4_3_Melding :=
  { soort := s, eenheid := { datum := aanvang.nr }, gedaanOp := gedaan.nr }

/-- **Termijnen van lid 1 en lid 2 zijn onvergelijkbaar**. "Twee weken" (lid 1) en
"tien werkdagen" (lid 2) zijn niet hetzelfde, en geen van beide is steeds strenger:
* melding op zondag 1 maart 2026 voor zaterdag 14 maart 2026: tien werkdagen ertussen
  (lid 2 gehaald), maar minder dan twee weken (lid 1 niet);
* melding op woensdag 17 december 2025 voor woensdag 31 december 2025: precies twee weken
  (lid 1 gehaald), maar door de Kerstdagen maar zeven werkdagen (lid 2 niet). -/
theorem art4_3_termijnen_onvergelijkbaar :
    (art4_3_lid1_tijdig (meldingOp .geluid ⟨2026, 3, 1⟩ ⟨2026, 3, 14⟩) = false ∧
     art4_3_lid2_tijdig (meldingOp .verlichting ⟨2026, 3, 1⟩ ⟨2026, 3, 14⟩) = true) ∧
    (art4_3_lid1_tijdig (meldingOp .geluid ⟨2025, 12, 17⟩ ⟨2025, 12, 31⟩) = true ∧
     art4_3_lid2_tijdig (meldingOp .verlichting ⟨2025, 12, 17⟩ ⟨2025, 12, 31⟩) = false) := by
  decide

/-- Wel algemeen: een melding die lid 2 haalt, ligt minstens 11 dagen vóór de aanvang. -/
theorem art4_3_lid2_minstens_11_dagen (m : Art4_3_Melding) (h : art4_3_lid2_tijdig m = true) :
    m.gedaanOp + 11 ≤ m.aanvangsdag.getD m.eenheid.datum := by
  simp only [art4_3_lid2_tijdig, decide_eq_true_eq] at h
  have := Kalender.werkdagenTussen_le m.gedaanOp (m.aanvangsdag.getD m.eenheid.datum)
  omega

/-- APV 4:3 lid 6: de houder stelt de direct omwonenden ten minste vijf werkdagen voor de
aanvang in kennis. (Geen voorwaarde voor de geldigheid van de melding: lid 1 noemt alleen de
melding aan het college.) -/
def art4_3_lid6_omwonendenTijdig (kennisgeving aanvang : Nat) : Bool :=
  decide (5 ≤ Kalender.werkdagenTussen kennisgeving aanvang)

def art4_3_lid6_nageleefd (kennisgevingenPerDirectOmwonende : List (Option Nat)) (aanvang : Nat) :
    Bool :=
  kennisgevingenPerDirectOmwonende.all (fun kennisgeving =>
    kennisgeving.any (fun datum => art4_3_lid6_omwonendenTijdig datum aanvang))

/-- APV 4:3 lid 10: overtreding van de plicht ramen en deuren gesloten te houden bij muziek,
"behoudens voor het onmiddellijk doorlaten van personen of goederen". -/
def art4_3_lid10_overtreding (muziekgeluid openStaan doorlaten : Bool) : Bool :=
  muziekgeluid && openStaan && !doorlaten

/-- APV 4:3 leden 1–2. De lijst betreft één inrichting en heeft de nieuwste meldingen vooraan.
Alleen verwerkte meldingen kunnen de vrijstelling op het opgegeven moment activeren. -/
def art4_3_festiviteitGeldt (meldingen : List Art4_3_Melding)
    (soort : Meldingsoort) (datum minuut : Nat) : Bool :=
  (art4_3_verwerk meldingen).any (fun melding =>
    melding.soort == soort && decide (melding.gedaanOp ≤ datum) &&
      melding.eenheid.omvat datum minuut)

/-- APV 4:2 lid 2 en 4:3 lid 2. De vrijstelling ziet op de buitenverlichting voor sport.
Een vrijstelling voor geluid werkt hier niet door. -/
def art4_sportverlichtingVrijgesteld (type : InrichtingType) (buitenverlichtingVoorSport : Bool)
    (aanwijzingen : List Art4_2_Aanwijzing) (meldingen : List Art4_3_Melding)
    (locatie : Nat) (datum : Datum) (minuut : Nat) : Bool :=
  art4_1_afd1VanToepassing type && buitenverlichtingVoorSport && datum.geldig &&
    (aanwijzingen.any (fun a => art4_2_aangewezen a false locatie datum.nr minuut) ||
      art4_3_festiviteitGeldt meldingen .verlichting datum.nr minuut)

/-- Een melding van een te laat ingeleverd formulier geldt niet, tenzij het college de
festiviteit terstond heeft toegestaan (lid 5). -/
theorem art4_3_te_laat_alleen_via_lid5 (m : Art4_3_Melding) (h : art4_3_tijdig m = false)
    (hg : art4_3_lid4_gedaan m = true) : m.terstondToegestaan = true := by
  simp_all [art4_3_lid4_gedaan]

/-! ## 4:4 (vervallen) -/

/-- APV 4:4 "Verboden incidentele festiviteiten": **vervallen**. Het artikel legt geen norm op;
deze declaratie legt alleen vast dat het artikel bekeken is. -/
def art4_4_vervallen : Bool := true

/-! ## Welke norm geldt? (4:1, 4:2 lid 1/6/7, 4:3 lid 1/7/9, 4:5 lid 1/5) -/

/-- De situatie in en rond een inrichting op een bepaald moment. -/
structure Geluidsituatie where
  type : InrichtingType
  /-- Minuut van de dag. -/
  minuut : Nat
  /-- Het is de dag van 4:2 lid 1 onder a (27 april). -/
  koningsdag : Bool := false
  /-- Er geldt hier een aangewezen collectieve festiviteit (4:2 lid 1 onder b, lid 3). -/
  collectief : Bool := false
  /-- Er geldt een gedane melding van een incidentele festiviteit (4:3 lid 1). -/
  incidenteel : Bool := false
  /-- Het geluid komt uit het bebouwde gedeelte van de inrichting (4:2 lid 7, 4:3 lid 9). -/
  uitBebouwdGedeelte : Bool := true
  /-- Het gaat om onversterkte muziek (4:1, 4:5 lid 3). -/
  onversterkt : Bool := false
  deriving DecidableEq, Repr

/-- Welk regime de geluidsnorm bepaalt. -/
inductive Regime where
  /-- Inrichting type C of geen inrichting: afdeling 1 (4:2–4:5) is niet van toepassing. -/
  | buitenAfdeling
  /-- Festiviteit: de tabel van 4:2 lid 6 in deze periode. -/
  | festiviteitstabel (p : Periode)
  /-- Geen grenswaarde uit de hier gemodelleerde tabellen (02.00–07.00 of buitenruimte).
  Een algemene zorgplicht, aanwijzingsvoorwaarden en hogere regels kunnen wel gelden. -/
  | geenNorm
  /-- Onversterkte muziek: de tabel van 4:5 lid 2. -/
  | onversterkteMuziek (p : Periode)
  /-- De normen van het Activiteitenbesluit (buiten de APV). -/
  | activiteitenbesluit
  deriving DecidableEq, Repr

/-- De samenhang van 4:1, 4:2 lid 1/6/7, 4:3 lid 1/7/9 en 4:5 lid 1/5.
Interpretatie: de tabel van 4:2 lid 6 ("tijdens de op grond van het eerste lid
aangewezen dagen") geldt ook op Koningsdag. -/
def art4_geldendRegime (s : Geluidsituatie) : Regime :=
  if !art4_1_afd1VanToepassing s.type then .buitenAfdeling
  else if s.koningsdag || s.collectief || s.incidenteel then
    if s.uitBebouwdGedeelte then
      match art4_2_lid6_periode s.minuut with
      | some p => .festiviteitstabel p
      | none => .geenNorm
    else .geenNorm
  else if s.onversterkt then .onversterkteMuziek (art4_5_lid2_periode s.minuut)
  else .activiteitenbesluit

/-- APV 4:5 lid 5 is in de formalisering overbodig maar consistent: tijdens een festiviteit
geldt de tabel van 4:5 nooit. (4:2 lid 1 en 4:3 lid 1 schakelen 4:5 al uit.) -/
theorem art4_5_lid5_festiviteit_geen_4_5 (s : Geluidsituatie)
    (h : (s.koningsdag || s.collectief || s.incidenteel) = true) (p : Periode) :
    art4_geldendRegime s ≠ .onversterkteMuziek p := by
  unfold art4_geldendRegime
  simp only [h, ite_true]
  split
  · simp
  · split
    · split <;> simp
    · simp

/-- Voor een type B-inrichting geeft de APV-tabel op Koningsdag om 03.00 uur geen waarde.
De uitzonderings- en samenloopvragen staan in de bevindingen. -/
theorem art4_2_koningsdag_nacht_geen_norm :
    art4_geldendRegime { type := .B, minuut := hm 3 0, koningsdag := true } = .geenNorm := by
  decide

/-- Geluid uit de buitenruimte (bijvoorbeeld een terras of tuin van de inrichting) heeft
tijdens een festiviteit geen tabelwaarde: 4:2 lid 7 en 4:3 lid 9 beperken de tabel tot het
bebouwde gedeelte, terwijl de vrijstelling van lid 1 voor de hele inrichting geldt. -/
theorem art4_2_buitenruimte_geen_norm (m : Nat) :
    art4_geldendRegime
      { type := .A, minuut := m, incidenteel := true, uitBebouwdGedeelte := false }
      = .geenNorm := by
  simp [art4_geldendRegime, art4_1_afd1VanToepassing]

/-- Een type C-inrichting valt buiten afdeling 1, ook tijdens een festiviteit. -/
theorem art4_1_type_C_buiten (s : Geluidsituatie) (h : s.type = .C) :
    art4_geldendRegime s = .buitenAfdeling := by
  simp [art4_geldendRegime, h, art4_1_afd1VanToepassing]

/-- De norm in dB(A) die de APV oplegt, als die er is. -/
def art4_grenswaarde (s : Geluidsituatie) (g : Grootheid) (mp : Meetpunt) : Option Nat :=
  match art4_geldendRegime s with
  | .festiviteitstabel p => some (art4_2_lid6_norm g mp p)
  | .onversterkteMuziek p => some (art4_5_lid2_norm g mp p)
  | _ => none

/-- De toepasselijke geluidsregeling op basis van de kalender, concrete aanwijzingen en het
meldingendossier van de inrichting. `muziek` betreft de feitelijk ten gehore gebrachte muziek. -/
def art4_geluidsituatie (type : InrichtingType) (locatie : Nat) (datum : Datum)
    (tijd : Moment) (aanwijzingen : List Art4_2_Aanwijzing) (meldingen : List Art4_3_Melding)
    (uitBebouwdGedeelte : Bool) (muziek : Option Muziek) : Geluidsituatie :=
  { type
    minuut := tijd.minuut
    koningsdag := art4_2_lid1a_koningsdag datum
    collectief := datum.geldig && aanwijzingen.any (fun a =>
      art4_2_aangewezen a true locatie datum.nr tijd.minuut)
    incidenteel := datum.geldig && art4_3_festiviteitGeldt meldingen .geluid datum.nr tijd.minuut
    uitBebouwdGedeelte
    onversterkt := muziek.any art4_1_onversterkt }

/-- Toets 4:2 lid 6, 4:3 leden 7–9 of 4:5 leden 1–2 op het feitelijke meetpunt. Een lege
uitkomst geeft aan dat er geen bruikbare vergelijking met deze APV-tabellen is. -/
def art4_geluidsnormOverschreden (s : Geluidsituatie) (g : Grootheid) (locatie : Meetlocatie)
    (gevelOpHoogteVan150Cm : Bool) (meting : Geluidsmeting) : Option Bool :=
  match art4_geldendRegime s with
  | .festiviteitstabel p =>
    if art4_2_lid6_metingBruikbaar meting then
      (art4_2_lid6_meetpunt locatie gevelOpHoogteVan150Cm).map (fun punt =>
        decide ((art4_2_lid6_norm g punt p : Int) * 10 < meting.niveauTiendeDbA))
    else none
  | .onversterkteMuziek p =>
    if art4_5_lid1d_metingBruikbaar meting then
      (art4_5_lid1_meetpunt locatie).map (fun punt =>
        decide ((art4_5_lid2_norm g punt p : Int) * 10 < meting.niveauTiendeDbA))
    else none
  | _ => none

example :
    let a : Art4_2_Aanwijzing :=
      { jaar := 2024
        eenheden := [⟨(Datum.nr ⟨2024, 5, 17⟩), some (.tijdvak (hm 20 0) (hm 24 0))⟩]
        geluid := true
        verlichting := false
        gebied := some (· == 1)
        bekendgemaakt := (Datum.nr ⟨2023, 11, 22⟩) }
    let datum := (Datum.nr ⟨2024, 5, 17⟩)
    art4_2_aangewezen a true 1 datum (hm 20 0) = true ∧
      art4_2_aangewezen a true 2 datum (hm 20 0) = false ∧
      art4_2_aangewezen a true 1 datum (hm 19 59) = false ∧
      art4_2_aangewezen a false 1 datum (hm 20 0) = false := by decide

example : art4_geluidsnormOverschreden { type := .B, minuut := hm 12 0, onversterkt := true }
    .LArLT (.inpandigeWoning true false false) true ⟨351, true, false, false⟩ = none := by decide

example : art4_geluidsnormOverschreden { type := .B, minuut := hm 12 0, onversterkt := true }
    .LArLT (.inpandigeWoning true true false) true ⟨351, true, false, false⟩ = some true := by decide

/-- Een gemelde incidentele festiviteit maakt de APV-norm nooit strenger dan zonder melding
(voor onversterkte muziek binnen de tabeluren). -/
theorem art4_festiviteit_nooit_strenger (s : Geluidsituatie) (g : Grootheid) (mp : Meetpunt)
    (n₀ n₁ : Nat)
    (h₀ : art4_grenswaarde
            { s with koningsdag := false, collectief := false, incidenteel := false,
                     onversterkt := true } g mp = some n₀)
    (h₁ : art4_grenswaarde { s with incidenteel := true } g mp = some n₁) :
    n₀ ≤ n₁ := by
  simp only [art4_grenswaarde, art4_geldendRegime] at h₀ h₁
  revert h₀ h₁
  cases hT : art4_1_afd1VanToepassing s.type <;> simp only [Bool.not_false, Bool.not_true,
    ite_true, ite_false, Bool.false_eq_true, Bool.or_true, Bool.or_false]
  · intro h₀; cases h₀
  · cases hB : s.uitBebouwdGedeelte
    · simp
    · simp only [ite_true]
      cases hP : art4_2_lid6_periode s.minuut with
      | none => simp
      | some p =>
        simp only [Option.some.injEq]
        intro h₀ h₁; subst h₀; subst h₁
        rw [art4_2_art4_5_zelfde_periode s.minuut p hP]
        have := art4_2_lid6_nooit_strenger g mp p
        omega

/-- Voorbeelden. -/
example : art4_grenswaarde { type := .B, minuut := hm 22 0, collectief := true } .LArLT .gevel
    = some 63 := by decide
example : art4_grenswaarde { type := .B, minuut := hm 22 0, onversterkt := true } .LArLT .gevel
    = some 45 := by decide
example : art4_grenswaarde { type := .B, minuut := hm 1 30, incidenteel := true } .LAmax .inpandig
    = some 53 := by decide

/-
Kruisverwijzingen in 4:1–4:5 (gecontroleerd):
* 4:1 "artikelen 4:2 tot en met 4:5": bestaan, maar 4:4 is vervallen.
* 4:2 lid 1 → 4:5: bestaat, en 4:5 lid 5 sluit omgekeerd festiviteiten uit: consistent
  (`art4_5_lid5_festiviteit_geen_4_5`).
* 4:2 lid 3 en lid 4 → "het eerste lid onder b en het tweede lid": bestaan. Lid 3 is in de
  bron genummerd als "3.3.".
* 4:2 lid 6, tweede alinea, → "het zesde lid": verwijst naar zichzelf; bedoeld als de tabel. ok.
* 4:2 lid 7 → "de geluidwaarde, bedoeld in het **zevende** lid": verwijst naar zichzelf;
  bedoeld is het zesde lid. Vergelijk 4:3 lid 9, dat wel juist naar "het zevende lid"
  (= 4:3 lid 7) verwijst.
* 4:3 lid 1 → 4:5: bestaat. 4:3 lid 7 → "de tabel in artikel 4:2 lid 6": bestaat, klopt.
* 4:3 lid 8/9 → "het zevende lid": klopt.
* 4:5 lid 1 → "het tweede lid opgenomen tabel": klopt. 4:5 lid 5 → "het eerste lid" en
  4:2/4:3: kloppen. 4:5 heeft geen lid 4.
* De historische doelartikelen van het Activiteitenbesluit staan in de betreffende bronmap.
-/

end Apv.H4
