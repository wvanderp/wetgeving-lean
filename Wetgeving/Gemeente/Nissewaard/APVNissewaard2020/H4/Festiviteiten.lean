import Basis.Verwijzing
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.Basis.Besluit
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.Werkdagen
import Wetgeving.Rijk.ActiviteitenbesluitMilieubeheer.H03.Sportverlichting
import Wetgeving.Rijk.InvoeringsbesluitOmgevingswet.H07.Geluid
import Wetgeving.Gemeente.Nissewaard.CollectieveFestiviteitenNissewaard.H01.Vanaf2025
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender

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

namespace Wetgeving.APVNissewaard2020.H4

open Wetgeving.APVNissewaard2020
open Wetgeving (Kalender.beginJaar Kalender.jaarVan)
open Wetgeving.ActiviteitenbesluitMilieubeheer (Inrichtingfeiten Inrichtingtype Gebouw art1_2_type
  art1_1_gevoeligGebouw art1_1_gevoeligTerrein)
open Wetgeving.InvoeringsbesluitOmgevingswet (Activiteitfeiten)
open Wetgeving.CollectieveFestiviteitenNissewaard (Plaats)

/-! ## 4:1 Definities -/

/-- APV 4:1, "inrichting": art. 1.1 Wet milieubeheer zoals die luidde op 31 december 2023. Dat is
hier het begrip van lid 4: een bedrijvigheid uit een aangewezen categorie. -/
@[artikel "4:1"]
def art4_1_inrichting (i : Inrichtingfeiten) : Bool :=
  Wetgeving.WetMilieubeheer.art1_1_lid4_inrichting i.bedrijvigheid

/-- APV 4:1, "inrichting": "met dien verstande dat de artikelen 4:2 tot en met 4:5 uitsluitend
van toepassing zijn op inrichtingen type A of type B als bedoeld in het Activiteitenbesluit
milieubeheer". 4:4 valt in dit bereik en is vervallen. -/
@[artikel "4:1"]
def art4_1_afd1VanToepassing (i : Inrichtingfeiten) : Bool :=
  art1_2_type i == some .A || art1_2_type i == some .B

/-- APV 4:1. De houder drijft de inrichting. De titel waaronder dat gebeurt kan verschillen. -/
@[artikel "4:1"]
def art4_1_houder (i : Inrichtingfeiten) (drijftInrichting : Bool) : Bool :=
  art4_1_inrichting i && drijftInrichting

/-- Wat onder 4:2–4:5 valt, is een inrichting in de zin van 4:1. -/
theorem art4_1_afd1_is_inrichting (i : Inrichtingfeiten)
    (h : art4_1_afd1VanToepassing i = true) : art4_1_inrichting i = true := by
  have hs := Wetgeving.ActiviteitenbesluitMilieubeheer.type_isSome i
  simp only [art4_1_inrichting, ← hs]
  simp only [art4_1_afd1VanToepassing, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h <;> simp [h]

/-- Voorbeeldinrichtingen: een café met keuken (type B), hetzelfde bedrijf met een buitenpodium voor
6.000 bezoekers (vergunningplichtig, dus type C), en een bed and breakfast voor zes personen (geen
aangewezen categorie). -/
def voorbeeldCafe : Inrichtingfeiten :=
  { bedrijvigheid := { bedrijfsmatig := true, binnenBegrenzingPlegen := true,
                       kenmerken := { activiteiten := [.horeca none 0] } }
    typeA := { activiteiten := [.voedingsmiddelen false] } }
def voorbeeldTypeC : Inrichtingfeiten :=
  { voorbeeldCafe with vergunning := { muziekBuitenBezoekers := 6000 } }
def voorbeeldLogies : Inrichtingfeiten :=
  { bedrijvigheid := { bedrijfsmatig := true, binnenBegrenzingPlegen := true,
                       kenmerken := { activiteiten := [.horeca (some 6) 0] } } }

theorem art4_1_voorbeelden :
    (art4_1_inrichting voorbeeldCafe = true ∧ art4_1_afd1VanToepassing voorbeeldCafe = true) ∧
    (art4_1_inrichting voorbeeldTypeC = true ∧ art4_1_afd1VanToepassing voorbeeldTypeC = false) ∧
    (art4_1_inrichting voorbeeldLogies = false ∧
      art4_1_afd1VanToepassing voorbeeldLogies = false) := by decide

/-- Een festiviteit, voor zover 4:1 er iets over zegt: aan hoeveel inrichtingen zij
specifiek verbonden is. -/
structure Festiviteit where
  /-- Aantal inrichtingen waaraan de festiviteit specifiek gebonden is. -/
  gebondenInrichtingen : Nat
  /-- Open norm uit 4:1: het college vindt dit "een klein aantal". Alleen van belang bij twee of meer
  inrichtingen. -/
  kleinAantal : Bool := false
  deriving DecidableEq, Repr

/-- APV 4:1, "incidentele festiviteit: festiviteit of activiteit die gebonden is aan één of
een klein aantal inrichtingen". -/
@[artikel "4:1"]
def art4_1_incidenteel (f : Festiviteit) : Bool :=
  f.gebondenInrichtingen == 1 || (decide (1 ≤ f.gebondenInrichtingen) && f.kleinAantal)

/-- APV 4:1, "collectieve festiviteit: festiviteit die niet specifiek aan één of een klein
aantal inrichtingen is verbonden". -/
@[artikel "4:1"]
def art4_1_collectief (f : Festiviteit) : Bool :=
  !(f.gebondenInrichtingen == 1 || (decide (1 ≤ f.gebondenInrichtingen) && f.kleinAantal))

/-- De twee definities van 4:1 verdelen de festiviteiten precies: elke festiviteit is óf
collectief óf incidenteel, nooit beide. -/
theorem art4_1_collectief_iff_niet_incidenteel (f : Festiviteit) :
    art4_1_collectief f = !art4_1_incidenteel f := rfl

/-- Een jubileum van één café is incidenteel, een kermis is aan geen inrichting gebonden en dus
collectief, wat het college ook van het aantal vindt. -/
theorem art4_1_festiviteit_voorbeelden (klein : Bool) :
    art4_1_incidenteel ⟨1, klein⟩ = true ∧ art4_1_collectief ⟨0, klein⟩ = true := by
  cases klein <;> decide

/-- Een stuk muziek bestaat uit elementen die wel of niet elektronisch versterkt zijn. -/
structure Muziek where
  elementen : List Bool   -- `true` = elektronisch versterkt element

/-- APV 4:1, "onversterkte muziek: muziek die niet elektronisch is versterkt", gelezen met
4:5 lid 3: zodra één element versterkt is, is het geheel versterkte muziek. -/
@[artikel "4:1"]
def art4_1_onversterkt (m : Muziek) : Bool := m.elementen.all (· == false)

/-- APV 4:5 lid 3: "Als versterkte elementen worden gecombineerd met onversterkte elementen,
wordt het hele samenspel beschouwd als versterkte muziek en is dit artikel niet van
toepassing." -/
@[artikel "4:5" 3]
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
@[artikel "4:2" 6]
def art4_2_lid6_periode (minuut : Nat) : Option Periode :=
  if tussen (hm 7 0) (hm 19 0) minuut then some .dag
  else if tussen (hm 19 0) (hm 23 0) minuut then some .avond
  else if hm 23 0 ≤ minuut ∨ minuut < hm 2 0 then some .nacht
  else none

/-- APV 4:5 lid 2, tabelkop: "7.00-19.00 uur, 19.00-23.00 uur, 23.00-7.00 uur". Deze
tabel dekt het hele etmaal. -/
@[artikel "4:5" 2]
def art4_5_lid2_periode (minuut : Nat) : Periode :=
  if tussen (hm 7 0) (hm 19 0) minuut then .dag
  else if tussen (hm 19 0) (hm 23 0) minuut then .avond
  else .nacht

/-- APV 4:2 lid 6: de tabel met geluidsnormen tijdens festiviteiten, in dB(A). -/
@[artikel "4:2" 6]
def art4_2_lid6_norm : Grootheid → Meetpunt → Periode → Nat
  | .LArLT, .gevel,    .dag => 68 | .LArLT, .gevel,    .avond => 63 | .LArLT, .gevel,    .nacht => 58
  | .LArLT, .inpandig, .dag => 53 | .LArLT, .inpandig, .avond => 48 | .LArLT, .inpandig, .nacht => 43
  | .LAmax, .gevel,    .dag => 78 | .LAmax, .gevel,    .avond => 73 | .LAmax, .gevel,    .nacht => 68
  | .LAmax, .inpandig, .dag => 63 | .LAmax, .inpandig, .avond => 58 | .LAmax, .inpandig, .nacht => 53

/-- APV 4:5 lid 2: de tabel voor onversterkte muziek, in dB(A). -/
@[artikel "4:5" 2]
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

/-- Een ruimte in een gebouw, met de feiten voor beide begrippen van 4:5 lid 1 onder c. -/
structure Binnenruimte where
  /-- Voor "geluidsgevoelige ruimte" (art. 1 Wet geluidhinder). -/
  wgh : Wetgeving.WetGeluidhinder.Ruimte := { binnenWoning := false, gebruik := [] }
  /-- Voor "verblijfsruimte" (art. 1.1 onder d Besluit geluidhinder). -/
  bgh : Wetgeving.BesluitGeluidhinder.Ruimtesoort := .overig
  deriving DecidableEq, Repr

/-- Waar gemeten wordt (4:5 lid 1 onder a en b). Of het gebouw of terrein "gevoelig" is, volgt uit
art. 1.1 van het Activiteitenbesluit. -/
inductive Meetlocatie where
  /-- Op de gevel van een gebouw. -/
  | gevelGebouw (g : Gebouw)
  /-- Op de grens van een terrein (lid 1 onder b); `bijInrichting`: het hoort bij de inrichting. -/
  | grensTerrein (t : Wetgeving.BesluitGeluidhinder.Terrein) (bijInrichting : Bool)
  /-- In een in- of aanpandig gebouw; `toestemming`: de gebruiker staat geluidsmetingen toe
  (lid 1 onder a). -/
  | inpandig (g : Gebouw) (toestemming : Bool) (ruimte : Binnenruimte)
  deriving DecidableEq, Repr

/-- APV 4:5 lid 1 onder c: "voor zover het woningen betreft" gelden de binnenwaarden alleen in
geluidsgevoelige ruimten en verblijfsruimten. -/
@[artikel "4:5" 1]
def art4_5_lid1c_ruimte (g : Gebouw) (r : Binnenruimte) : Bool :=
  !Wetgeving.BesluitGeluidhinder.woning g.soort true g.bewoning ||
    Wetgeving.WetGeluidhinder.art1_geluidsgevoeligeRuimte r.wgh ||
    Wetgeving.BesluitGeluidhinder.art1_1_lid1d_verblijfsruimte g.soort r.bgh

/-- APV 4:5 lid 1 onder a en b: welke kolom van de tabel op een meetlocatie geldt, of geen.
* onder a: binnenwaarden gelden niet zonder toestemming voor metingen;
* onder b: de gevelwaarden gelden ook op de grens van een gevoelig terrein. -/
@[artikel "4:5" 1]
def art4_5_lid1_meetpunt : Meetlocatie → Option Meetpunt
  | .gevelGebouw g => if art1_1_gevoeligGebouw g then some .gevel else none
  | .grensTerrein t bij => if art1_1_gevoeligTerrein t bij then some .gevel else none
  | .inpandig g toestemming ruimte =>
    if art1_1_gevoeligGebouw g && toestemming && art4_5_lid1c_ruimte g ruimte then some .inpandig
    else none

/-- APV 4:2 lid 6 en 4:3 lid 7. De gevelwaarde geldt op 1,5 m hoogte. De
toestemmings- en woningvoorwaarden horen bij 4:5 lid 1. -/
@[artikel "4:2" 6]
def art4_2_lid6_meetpunt (locatie : Meetlocatie) (gevelOpHoogteVan150Cm : Bool) :
    Option Meetpunt :=
  match locatie with
  | .gevelGebouw g =>
    if art1_1_gevoeligGebouw g && gevelOpHoogteVan150Cm then some .gevel else none
  | .inpandig g .. => if art1_1_gevoeligGebouw g then some .inpandig else none
  | .grensTerrein .. => none

/-- Een woning van derden, en de slaapkamer en badkamer daarin. -/
def voorbeeldWoning : Gebouw := { bewoning := { bestemmingsplan := true } }
def voorbeeldSlaapkamer : Binnenruimte := { wgh := ⟨true, [.slaapkamer], []⟩ }
def voorbeeldBadkamer : Binnenruimte := { wgh := ⟨true, [.overig], []⟩ }

/-- APV 4:2 lid 6 en 4:3 lid 8: het beoordelingsniveau omvat onversterkte muziek en is
bepaald zonder muziektoeslag en bedrijfsduurcorrectie. Voor 4:5 lid 1 d geldt de laatste eis. -/
structure Geluidsmeting where
  niveauTiendeDbA : Int
  onversterkteMuziekInbegrepen : Bool
  muziektoeslagToegepast : Bool
  bedrijfsduurcorrectieToegepast : Bool

@[artikel "4:2" 6]
def art4_2_lid6_metingBruikbaar (meting : Geluidsmeting) : Bool :=
  meting.onversterkteMuziekInbegrepen && !meting.muziektoeslagToegepast &&
    !meting.bedrijfsduurcorrectieToegepast

@[artikel "4:5" 1]
def art4_5_lid1d_metingBruikbaar (meting : Geluidsmeting) : Bool :=
  !meting.bedrijfsduurcorrectieToegepast

/-- APV 4:5 lid 1 + 2: de toepasselijke grenswaarde voor onversterkte muziek binnen een
inrichting op een meetlocatie en tijdstip. -/
@[artikel "4:5" 1]
def art4_5_grenswaarde (g : Grootheid) (loc : Meetlocatie) (minuut : Nat) : Option Nat :=
  (art4_5_lid1_meetpunt loc).map fun mp => art4_5_lid2_norm g mp (art4_5_lid2_periode minuut)

/-- Zonder toestemming van de bewoner is er binnen geen grenswaarde (4:5 lid 1 onder a). -/
theorem art4_5_lid1a_zonder_toestemming_geen_binnennorm (g : Grootheid) (b : Gebouw)
    (r : Binnenruimte) (minuut : Nat) :
    art4_5_grenswaarde g (.inpandig b false r) minuut = none := by
  simp [art4_5_grenswaarde, art4_5_lid1_meetpunt]

/-- Bij een gebouw dat niet gevoelig is (een loods, of de eigen woning van de houder), geeft 4:5
geen grenswaarde, waar men ook meet. -/
theorem art4_5_ongevoelig_geen_norm (g : Grootheid) (b : Gebouw) (r : Binnenruimte) (o : Bool)
    (minuut : Nat) (h : art1_1_gevoeligGebouw b = false) :
    art4_5_grenswaarde g (.gevelGebouw b) minuut = none ∧
      art4_5_grenswaarde g (.inpandig b o r) minuut = none := by
  simp [art4_5_grenswaarde, art4_5_lid1_meetpunt, h]

/-- 's Nachts bij een woonboot en overdag in een slaapkamer; in de badkamer geldt niets, en op de
gevel van de eigen bedrijfswoning evenmin. -/
example : art4_5_grenswaarde .LArLT (.grensTerrein .ligplaatsWoonschip false) (hm 23 30) = some 40 :=
  by decide
example : art4_5_grenswaarde .LAmax (.inpandig voorbeeldWoning true voorbeeldSlaapkamer) (hm 12 0)
    = some 55 := by decide
example : art4_5_grenswaarde .LAmax (.inpandig voorbeeldWoning true voorbeeldBadkamer) (hm 12 0)
    = none := by decide
example : art4_5_grenswaarde .LArLT (.gevelGebouw { voorbeeldWoning with bijInrichting := true })
    (hm 12 0) = none := by decide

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
@[artikel "4:2"]
structure Art4_2_Aanwijzing where
  /-- Het kalenderjaar waarvoor wordt aangewezen ("per kalenderjaar"). -/
  jaar : Nat
  /-- De aangewezen dagen of dagdelen. -/
  eenheden : List Eenheid
  /-- Lid 1 onder b: geluid; lid 2: verlichting sportbeoefening. -/
  geluid : Bool
  verlichting : Bool
  /-- Lid 3: aangewezen deel of delen van de gemeente. Zonder beperking geldt zij gemeentebreed. -/
  gebied : Plaats → Bool := fun _ => true
  /-- De festiviteit; lid 1 onder b en lid 2 vragen een collectieve (4:1). -/
  festiviteit : Festiviteit
  /-- Datum van bekendmaking (lid 4). -/
  bekendgemaakt : Nat
  /-- Lid 5: de festiviteit was redelijkerwijs niet te voorzien. -/
  onvoorzien : Bool := false
  /-- Lid 5: het college heeft de aanwijzing terstond gedaan. -/
  terstondAangewezen : Bool := false

/-- APV 4:2 lid 1 onder a: "Koningsdag (27 april)". Letterlijk: de datum 27 april. -/
@[artikel "4:2" 1]
def art4_2_lid1a_koningsdag (d : Datum) : Bool := d.geldig && d.maand == 4 && d.dag == 27

/-- De APV legt Koningsdag vast op 27 april. Valt 27 april op zondag, dan wordt
Koningsdag op zaterdag 26 april gevierd (zoals in 2025). Dan geldt de vrijstelling van
lid 1 onder a letterlijk op de zondag, niet op de dag van de festiviteiten. -/
theorem art4_2_koningsdag_verschuift :
    art4_2_lid1a_koningsdag (Wetgeving.AlgemeneTermijnenwet.koningsdag 2025) = false ∧
    art4_2_lid1a_koningsdag ⟨2025, 4, 27⟩ = true := by decide

/-- APV 4:2 lid 4 (met lid 5): de aanwijzing is tijdig bekendgemaakt als dat ten minste vier
weken vóór het begin van het kalenderjaar gebeurde, of als de festiviteit redelijkerwijs niet
te voorzien was (lid 5: "terstond"). -/
@[artikel "4:2" 4]
def art4_2_lid4_tijdig (a : Art4_2_Aanwijzing) : Bool :=
  decide (a.bekendgemaakt + weken 4 ≤ Kalender.beginJaar a.jaar)

/-- APV 4:2 lid 5 wijkt af voor geluid via lid 1. De jaarlijkse bekendmaking blijft gelden
voor de verlichting van lid 2. -/
@[artikel "4:2" 5]
def art4_2_lid5_terstond (a : Art4_2_Aanwijzing) : Bool :=
  a.onvoorzien && a.terstondAangewezen

@[artikel "4:2"]
def art4_2_kalenderjaarGeldig (a : Art4_2_Aanwijzing) : Bool :=
  !a.eenheden.isEmpty && a.eenheden.all (fun e => e.jaar == a.jaar)

/-- APV 4:2 lid 1 b, leden 2–5. Toets de aanwijzing per soort, locatie en moment. -/
@[artikel "4:2" 1]
def art4_2_aangewezen (a : Art4_2_Aanwijzing) (voorGeluid : Bool) (locatie : Plaats)
    (datum minuut : Nat) : Bool :=
  art4_1_collectief a.festiviteit && art4_2_kalenderjaarGeldig a &&
    (if voorGeluid then a.geluid && (art4_2_lid4_tijdig a || art4_2_lid5_terstond a)
     else a.verlichting && art4_2_lid4_tijdig a) &&
    decide (a.bekendgemaakt ≤ datum) && a.gebied locatie &&
    a.eenheden.any (fun e => e.omvat datum minuut)

/-- **Een aanwijzing voor de lichten van het sportveld geeft geen vrijbrief voor geluid**, en andersom: lid 1 en lid 2 zijn elk een eigen
aanwijzing. -/
theorem art4_2_geluidOfVerlichting (a : Art4_2_Aanwijzing) (l : Plaats) (d m : Nat) :
    (a.geluid = false → art4_2_aangewezen a true l d m = false) ∧ (a.verlichting = false → art4_2_aangewezen a false l d m = false) := by
  constructor <;> intro h <;> simp [art4_2_aangewezen, h]

/-- **De avond eindigt om 23.00 uur en dan begint de nacht, die tot 07.00 uur de volgende dag duurt.** Zo sluiten de drie dagdelen aan zonder
gat of overlap. -/
theorem Eenheid.dagdelen_sluitenAan (d : Nat) :
    let in_ (deel : Dagdeel) (dag uur minuut : Nat) := Eenheid.omvat ⟨d, some deel⟩ dag (hm uur minuut)
    in_ .dag d 6 59 = false ∧ in_ .dag d 7 0 = true ∧ in_ .dag d 18 59 = true ∧ in_ .dag d 19 0 = false ∧
    in_ .avond d 18 59 = false ∧ in_ .avond d 19 0 = true ∧ in_ .avond d 22 59 = true ∧ in_ .avond d 23 0 = false ∧
    in_ .nacht d 22 59 = false ∧ in_ .nacht d 23 0 = true ∧ in_ .nacht (d + 1) 6 59 = true ∧ in_ .nacht (d + 1) 7 0 = false := by
  simp [Eenheid.omvat, tussen, hm]

/-- Voorbeeld lid 4: een aanwijzing voor 2026, bekendgemaakt op 5 december 2025, is te laat
(minder dan vier weken voor 1 januari 2026); op 1 november 2025 is zij tijdig. -/
def aanwijzingGeluid (jaar : Nat) (bekendgemaakt : Datum) : Art4_2_Aanwijzing :=
  { jaar, eenheden := [], geluid := true, verlichting := false, festiviteit := ⟨0, false⟩,
    bekendgemaakt := bekendgemaakt.nr }

example : art4_2_lid4_tijdig (aanwijzingGeluid 2026 ⟨2025, 12, 5⟩) = false := by decide
example : art4_2_lid4_tijdig (aanwijzingGeluid 2026 ⟨2025, 11, 1⟩) = true := by decide

/-- De aanwijzing van het college op grond van 4:2 lid 1 onder b, uit het vastgestelde besluit. Ieder
tijdvak heeft een eigen gebied (lid 3) en wordt daarom een eigen aanwijzing. Het besluit noemt
geluid; over sportverlichting (lid 2) is geen besluit gevonden. Het gaat om markten, kermissen en
festivals in een kern of gebied: zij zijn aan geen enkele inrichting gebonden. -/
@[artikel "4:2" 1]
def art4_2_lid1b_uitBesluit (b : Wetgeving.CollectieveFestiviteitenNissewaard.Besluit) :
    List Art4_2_Aanwijzing :=
  b.tijdvakken.map fun v =>
    { jaar := b.jaar
      eenheden := [⟨v.datum.nr, some (.tijdvak (hm v.vanUur 0) (hm v.totUur 0))⟩]
      geluid := true
      verlichting := false
      festiviteit := ⟨0, false⟩
      gebied := v.gebied.bevat
      bekendgemaakt := b.bekendgemaakt.nr }

/-- De aanwijzingen uit alle besluiten van het college. Elke aanwijzing draagt haar eigen dag, zodat vanzelf het besluit van het jaar
zelf geldt. -/
@[artikel "4:2"]
def art4_2_aanwijzingen : List Art4_2_Aanwijzing :=
  Wetgeving.CollectieveFestiviteitenNissewaard.besluiten.flatMap art4_2_lid1b_uitBesluit

/-- De besluiten sinds 2024 zijn op tijd bekendgemaakt (lid 4), dat voor 2020 niet. -/
theorem art4_2_lid4_besluiten :
    art4_2_aanwijzingen.all (fun a => art4_2_lid4_tijdig a == decide (a.jaar ≠ 2020)) = true := by decide +kernel

/-! ## 4:3 Melding incidentele festiviteiten -/

/-- Waarvoor gemeld wordt: lid 1 (geluidsnormen) of lid 2 (verlichting sportbeoefening). -/
inductive Meldingsoort where
  | geluid | verlichting
  deriving DecidableEq, Repr

/-- Een melding van een incidentele festiviteit door de houder van een inrichting. -/
@[artikel "4:3"]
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
  /-- De festiviteit; lid 1 en 2 vragen een incidentele (4:1). -/
  festiviteit : Festiviteit
  /-- De melder drijft de inrichting en is dus houder (4:1). -/
  melderDrijftInrichting : Bool
  /-- Lid 5: het college heeft op verzoek van de houder een redelijkerwijs onvoorziene
  festiviteit terstond toegestaan. -/
  terstondToegestaan : Bool := false
  deriving DecidableEq, Repr

/-- APV 4:3 lid 1: melding "ten minste twee weken voor de aanvang van de festiviteit". -/
@[artikel "4:3" 1]
def art4_3_lid1_tijdig (m : Art4_3_Melding) : Bool :=
  decide (m.gedaanOp + weken 2 ≤ m.aanvangsdag.getD m.eenheid.datum)

/-- APV 4:3 lid 2: melding "ten minste tien werkdagen voor de aanvang van de festiviteit".
Dezelfde telling als bij 2:25 (`H2.meldingVooraf`): de dag van aanvang telt niet mee, de dag van de
melding wel. -/
@[artikel "4:3" 2]
def art4_3_lid2_tijdig (m : Art4_3_Melding) : Bool :=
  H2.meldingVooraf 10 (m.aanvangsdag.getD m.eenheid.datum) (some m.gedaanOp)

/-- APV 4:3 lid 3. Het college stelt het formulier voor de melding vast. -/
@[artikel "4:3" 3]
def art4_3_lid3_formulierVastgesteld (orgaan : Bestuursorgaan) : Prop :=
  orgaan =.college

/-- De termijn die bij de soort melding hoort. -/
@[artikel "4:3"]
def art4_3_tijdig (m : Art4_3_Melding) : Bool :=
  match m.soort with
  | .geluid => art4_3_lid1_tijdig m
  | .verlichting => art4_3_lid2_tijdig m

/-- APV 4:3 lid 4 en 5: de melding is gedaan als het formulier volledig, naar waarheid en
tijdig op de juiste plaats is ingeleverd (lid 4), of geldt als gedaan als het college een
onvoorziene festiviteit terstond toestaat (lid 5). Alleen de houder van een inrichting type A of B
(4:1) kan melden, en alleen een incidentele festiviteit. -/
@[artikel "4:3" 4]
def art4_3_lid4_gedaan (i : Inrichtingfeiten) (m : Art4_3_Melding) : Bool :=
  art4_1_afd1VanToepassing i && art4_1_houder i m.melderDrijftInrichting &&
    art4_1_incidenteel m.festiviteit &&
    decide (m.aanvangsdag.getD m.eenheid.datum ≤ m.eenheid.datum) &&
    ((m.formulierInOrde && art4_3_tijdig m) || m.terstondToegestaan)

/-- Aantal geldige meldingen van een soort in kalenderjaar `j`. -/
@[artikel "4:3"]
def art4_3_aantal (s : Meldingsoort) (j : Nat) (l : List Art4_3_Melding) : Nat :=
  (l.filter fun m => m.soort == s && m.eenheid.jaar == j).length

/-- APV 4:3 lid 1/2: een nieuwe melding is toegestaan als zij gedaan is en het maximum van
10 dagen of dagdelen per kalenderjaar (voor die soort) daarmee niet wordt overschreden.
Interpretatie: een hele dag en een dagdeel tellen allebei als één. -/
@[artikel "4:3" 1]
def art4_3_toegestaan (i : Inrichtingfeiten) (eerder : List Art4_3_Melding) (m : Art4_3_Melding) : Bool :=
  art4_3_lid4_gedaan i m && decide (art4_3_aantal m.soort m.eenheid.jaar (m :: eerder) ≤ 10)

/-- Een reeks meldingen verwerken: elke melding wordt getoetst tegen de eerder toegestane. -/
@[artikel "4:3"]
def art4_3_verwerk (i : Inrichtingfeiten) : List Art4_3_Melding → List Art4_3_Melding
  | [] => []
  | m :: ms =>
    let acc := art4_3_verwerk i ms
    if art4_3_toegestaan i acc m &&
        !(acc.any (fun eerder => eerder.soort == m.soort && eerder.eenheid == m.eenheid))
    then m :: acc else acc

/-- **Bovengrens 4:3**: hoe een inrichting ook meldt, per soort en per kalenderjaar worden
nooit meer dan 10 dagen of dagdelen toegestaan. -/
theorem art4_3_hoogstens_tien (i : Inrichtingfeiten) (ms : List Art4_3_Melding) (s : Meldingsoort) (j : Nat) :
    art4_3_aantal s j (art4_3_verwerk i ms) ≤ 10 := by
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
  { soort := s, eenheid := { datum := aanvang.nr }, gedaanOp := gedaan.nr
    festiviteit := ⟨1, true⟩, melderDrijftInrichting := true }

/-- **Termijnen van lid 1 en lid 2 zijn onvergelijkbaar**. "Twee weken" (lid 1) en
"tien werkdagen" (lid 2) zijn niet hetzelfde, en geen van beide is steeds strenger:
* melding op zondag 1 maart 2026 voor zaterdag 14 maart 2026: vóór de tiende werkdag
  vooraf, maandag 2 maart (lid 2 gehaald), maar minder dan twee weken (lid 1 niet);
* melding op woensdag 17 december 2025 voor woensdag 31 december 2025: precies twee weken
  (lid 1 gehaald), maar door Kerstmis is de tiende werkdag vooraf maandag 15 december (lid 2 niet). -/
theorem art4_3_termijnen_onvergelijkbaar :
    (art4_3_lid1_tijdig (meldingOp .geluid ⟨2026, 3, 1⟩ ⟨2026, 3, 14⟩) = false ∧
     art4_3_lid2_tijdig (meldingOp .verlichting ⟨2026, 3, 1⟩ ⟨2026, 3, 14⟩) = true) ∧
    (art4_3_lid1_tijdig (meldingOp .geluid ⟨2025, 12, 17⟩ ⟨2025, 12, 31⟩) = true ∧
     art4_3_lid2_tijdig (meldingOp .verlichting ⟨2025, 12, 17⟩ ⟨2025, 12, 31⟩) = false) := by
  decide +kernel

/-- Melden op vrijdag 26 januari 2024 voor vrijdag 9 februari 2024 is precies tien werkdagen vooraf;
maandag 29 januari is te laat. -/
example : art4_3_lid2_tijdig (meldingOp .verlichting ⟨2024, 1, 26⟩ ⟨2024, 2, 9⟩) = true ∧
    art4_3_lid2_tijdig (meldingOp .verlichting ⟨2024, 1, 29⟩ ⟨2024, 2, 9⟩) = false := by
  decide +kernel

/-- Wel algemeen: een melding die lid 2 haalt, ligt minstens 10 dagen vóór de aanvang. -/
theorem art4_3_lid2_minstens_10_dagen (m : Art4_3_Melding) (h : art4_3_lid2_tijdig m = true) :
    m.gedaanOp + 10 ≤ m.aanvangsdag.getD m.eenheid.datum := by
  simp only [art4_3_lid2_tijdig, H2.meldingVooraf] at h
  split at h
  · rename_i a b ha hb
    cases ha
    exact Nat.le_trans (Nat.add_le_add_right (of_decide_eq_true h) 10)
      (H2.werkdagenVooraf_le _ _ _ hb)
  · cases h

/-- APV 4:3 lid 6: de houder stelt de direct omwonenden ten minste vijf werkdagen voor de
aanvang in kennis. (Geen voorwaarde voor de geldigheid van de melding: lid 1 noemt alleen de
melding aan het college.) -/
@[artikel "4:3" 6]
def art4_3_lid6_omwonendenTijdig (kennisgeving aanvang : Nat) : Bool :=
  H2.meldingVooraf 5 aanvang (some kennisgeving)

/-- APV 4:3 lid 6: de plicht rust op de houder van een inrichting type A of B (4:1). Bij een andere
inrichting valt er niets na te leven. -/
@[artikel "4:3" 6]
def art4_3_lid6_nageleefd (i : Inrichtingfeiten)
    (kennisgevingenPerDirectOmwonende : List (Option Nat)) (aanvang : Nat) : Bool :=
  !art4_1_afd1VanToepassing i || kennisgevingenPerDirectOmwonende.all (fun kennisgeving =>
    kennisgeving.any (fun datum => art4_3_lid6_omwonendenTijdig datum aanvang))

/-- APV 4:3 lid 10: overtreding van de plicht ramen en deuren gesloten te houden bij muziek,
"behoudens voor het onmiddellijk doorlaten van personen of goederen". Zij geldt alleen in een
inrichting type A of B (4:1). -/
@[artikel "4:3" 10]
def art4_3_lid10_overtreding (i : Inrichtingfeiten) (muziekgeluid openStaan doorlaten : Bool) :
    Bool :=
  art4_1_afd1VanToepassing i && muziekgeluid && openStaan && !doorlaten

/-- Een café moet de deur dichthouden en de buren op tijd inlichten; een inrichting type C niet. Op
vrijdag 2 februari 2024 inlichten voor vrijdag 9 februari is op tijd, op maandag 5 februari niet. -/
example : art4_3_lid10_overtreding voorbeeldCafe true true false = true ∧
    art4_3_lid10_overtreding voorbeeldTypeC true true false = false ∧
    art4_3_lid6_nageleefd voorbeeldCafe [some (⟨2024, 2, 2⟩ : Datum).nr] (⟨2024, 2, 9⟩ : Datum).nr = true ∧
    art4_3_lid6_nageleefd voorbeeldCafe [some (⟨2024, 2, 5⟩ : Datum).nr] (⟨2024, 2, 9⟩ : Datum).nr = false ∧
    art4_3_lid6_nageleefd voorbeeldTypeC [none] (⟨2024, 2, 9⟩ : Datum).nr = true := by decide +kernel

/-- APV 4:3 leden 1–2. De lijst betreft één inrichting en heeft de nieuwste meldingen vooraan.
Alleen verwerkte meldingen kunnen de vrijstelling op het opgegeven moment activeren. -/
@[artikel "4:3"]
def art4_3_festiviteitGeldt (i : Inrichtingfeiten) (meldingen : List Art4_3_Melding)
    (soort : Meldingsoort) (datum minuut : Nat) : Bool :=
  (art4_3_verwerk i meldingen).any (fun melding =>
    melding.soort == soort && decide (melding.gedaanOp ≤ datum) &&
      melding.eenheid.omvat datum minuut)

/-- APV 4:2 lid 2 en 4:3 lid 2: de festiviteit die de buitenverlichting voor sport vrijstelt, in de
termen van art. 22.239 van het omgevingsplan (de opvolger van art. 3.148 Activiteitenbesluit). Een
vrijstelling voor geluid werkt hier niet door. Het volgnummer is hier het maximum 10: eerdere dagen
geven dezelfde uitkomst (`art22_73_tien_dagen`), en meer dan 10 kan niet
(`art4_3_hoogstens_tien`). -/
@[artikel "4:2" 2, artikel "4:3" 2]
def art4_sportverlichtingFestiviteit (i : Inrichtingfeiten)
    (aanwijzingen : List Art4_2_Aanwijzing) (meldingen : List Art4_3_Melding)
    (locatie : Plaats) (t : Moment) : Option Wetgeving.InvoeringsbesluitOmgevingswet.Festiviteit :=
  if !art4_1_afd1VanToepassing i then none
  else if aanwijzingen.any (fun a => art4_2_aangewezen a false locatie t.dag t.minuut) then
    some (.aangewezen true)
  else if art4_3_festiviteitGeldt i meldingen .verlichting t.dag t.minuut then some (.eigen 10 10)
  else none

/-- De verlichting is op dit moment in strijd met art. 22.239 van het omgevingsplan, rekening
houdend met 4:2 lid 2 en 4:3 lid 2. -/
@[artikel "4:2" 2, artikel "4:3" 2]
def art4_sportverlichting_overtreding (i : Inrichtingfeiten)
    (aanwijzingen : List Art4_2_Aanwijzing) (meldingen : List Art4_3_Melding)
    (locatie : Plaats) (t : Moment) (aan sportOfOnderhoud : Bool) : Bool :=
  Wetgeving.InvoeringsbesluitOmgevingswet.art22_239_overtreding
    { aan, minuut := t.minuut, sportOfOnderhoud
      festiviteit := art4_sportverlichtingFestiviteit i aanwijzingen meldingen locatie t }

/-- Buiten type A en B leidt geen enkele melding tot een vrijstelling, ook niet na toestemming
volgens lid 5. -/
theorem art4_3_alleen_typeA_of_B (i : Inrichtingfeiten) (h : art4_1_afd1VanToepassing i = false)
    (ms : List Art4_3_Melding) : art4_3_verwerk i ms = [] := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp [art4_3_verwerk, art4_3_toegestaan, art4_3_lid4_gedaan, h, ih]

/-- Een melding van een te laat ingeleverd formulier geldt niet, tenzij het college de
festiviteit terstond heeft toegestaan (lid 5). -/
theorem art4_3_te_laat_alleen_via_lid5 (i : Inrichtingfeiten) (m : Art4_3_Melding)
    (h : art4_3_tijdig m = false) (hg : art4_3_lid4_gedaan i m = true) : m.terstondToegestaan = true := by
  simp_all [art4_3_lid4_gedaan]

/-! ## 4:4 (vervallen) -/

/-- APV 4:4 "Verboden incidentele festiviteiten": **vervallen**. Het artikel legt geen norm op;
deze declaratie legt alleen vast dat het artikel bekeken is. -/
def art4_4_vervallen : Bool := true

/-! ## Welke norm geldt? (4:1, 4:2 lid 1/6/7, 4:3 lid 1/7/9, 4:5 lid 1/5) -/

/-- De situatie in en rond een inrichting op een bepaald moment. -/
structure Geluidsituatie where
  inrichting : Inrichtingfeiten
  /-- Minuut van de dag. -/
  minuut : Nat
  /-- 4:2 lid 1 onder a, uit de datum (`art4_geluidsituatie`). -/
  koningsdag : Bool := false
  /-- 4:2 lid 1 onder b, uit de aanwijzingen (`art4_geluidsituatie`). -/
  collectief : Bool := false
  /-- 4:3 lid 1, uit de meldingen (`art4_geluidsituatie`). -/
  incidenteel : Bool := false
  /-- Het geluid komt uit het bebouwde gedeelte van de inrichting (4:2 lid 7, 4:3 lid 9). -/
  uitBebouwdGedeelte : Bool := true
  /-- Het gaat om onversterkte muziek (4:1, 4:5 lid 3). -/
  onversterkt : Bool := false
  /-- Feiten voor het omgevingsplan: gelden de geluidregels van § 22.3.4 (art. 22.41)? -/
  activiteit : Activiteitfeiten := { plaats := .bouwwerk, milieubelastend := true }

/-- Welk regime de geluidsnorm bepaalt. -/
inductive Regime where
  /-- Inrichting type C of geen inrichting: afdeling 1 (4:2–4:5) is niet van toepassing. -/
  | buitenAfdeling
  /-- Festiviteit: de tabel van 4:2 lid 6 in deze periode. -/
  | festiviteitstabel (p : Periode)
  /-- Geen grenswaarde uit de APV-tabellen (02.00–07.00 of buitenruimte), terwijl 4:2 lid 1 of
  4:3 lid 1 de landelijke normen opzij zet. -/
  | geenNorm
  /-- Onversterkte muziek: de tabel van 4:5 lid 2. -/
  | onversterkteMuziek (p : Periode)
  /-- De landelijke normen: tot 1 januari 2024 art. 2.17 Activiteitenbesluit, daarna art. 22.63 van
  het omgevingsplan (`art4_landelijkeNorm`). -/
  | landelijk (p : Periode)
  deriving DecidableEq, Repr

/-- De samenhang van 4:1, 4:2 lid 1/6/7, 4:3 lid 1/7/9 en 4:5 lid 1/5.
Interpretatie: de tabel van 4:2 lid 6 ("tijdens de op grond van het eerste lid
aangewezen dagen") geldt ook op Koningsdag. -/
@[artikel "4:1", artikel "4:2" 1, artikel "4:2" 6, artikel "4:2" 7, artikel "4:3" 1, artikel "4:3" 7, artikel "4:3" 9, artikel "4:5" 1, artikel "4:5" 5]
def art4_geldendRegime (s : Geluidsituatie) : Regime :=
  if !art4_1_afd1VanToepassing s.inrichting then .buitenAfdeling
  else if s.koningsdag || s.collectief || s.incidenteel then
    if s.uitBebouwdGedeelte then
      match art4_2_lid6_periode s.minuut with
      | some p => .festiviteitstabel p
      | none => .geenNorm
    else .geenNorm
  else if s.onversterkt then .onversterkteMuziek (art4_5_lid2_periode s.minuut)
  else .landelijk (art4_5_lid2_periode s.minuut)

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
    art4_geldendRegime { inrichting := voorbeeldCafe, minuut := hm 3 0, koningsdag := true } = .geenNorm := by
  decide

/-- Geluid uit de buitenruimte (bijvoorbeeld een terras of tuin van de inrichting) heeft
tijdens een festiviteit geen tabelwaarde: 4:2 lid 7 en 4:3 lid 9 beperken de tabel tot het
bebouwde gedeelte, terwijl de vrijstelling van lid 1 voor de hele inrichting geldt. -/
theorem art4_2_buitenruimte_geen_norm (i : Inrichtingfeiten) (m : Nat)
    (h : art4_1_afd1VanToepassing i = true) :
    art4_geldendRegime
      { inrichting := i, minuut := m, incidenteel := true, uitBebouwdGedeelte := false }
      = .geenNorm := by
  simp [art4_geldendRegime, h]

/-- Een type C-inrichting valt buiten afdeling 1, ook tijdens een festiviteit. -/
theorem art4_1_type_C_buiten (s : Geluidsituatie) (h : art1_2_type s.inrichting = some .C) :
    art4_geldendRegime s = .buitenAfdeling := by
  simp [art4_geldendRegime, h, art4_1_afd1VanToepassing]

/-! ### De landelijke normen -/

/-- Dezelfde grootheid en periode in het omgevingsplan, en de kolom van de tabel. -/
def Grootheid.inOmgevingsplan : Grootheid → Wetgeving.InvoeringsbesluitOmgevingswet.Grootheid
  | .LArLT => .LArLT
  | .LAmax => .LAmax
def Periode.inOmgevingsplan : Periode → Wetgeving.InvoeringsbesluitOmgevingswet.Periode
  | .dag => .dag
  | .avond => .avond
  | .nacht => .nacht
def Meetpunt.inOmgevingsplan : Meetpunt → Wetgeving.InvoeringsbesluitOmgevingswet.Meetplaats
  | .gevel => .gevel
  | .inpandig => .binnenInOfAanpandig

/-- De landelijke norm op 9 februari 2024: art. 22.63 van het omgevingsplan (bruidsschat). -/
def art4_landelijkeNorm (g : Grootheid) (mp : Meetpunt) (p : Periode) : Nat :=
  Wetgeving.InvoeringsbesluitOmgevingswet.art22_63_waarde mp.inOmgevingsplan g.inOmgevingsplan
    p.inOmgevingsplan

/-- De periode uit de kop van 4:5 lid 2 is die van het omgevingsplan. -/
theorem art4_periode_omgevingsplan (minuut : Nat) :
    (art4_5_lid2_periode minuut).inOmgevingsplan =
      Wetgeving.InvoeringsbesluitOmgevingswet.periodeVan minuut := by
  by_cases h1 : tussen (hm 7 0) (hm 19 0) minuut
  · rw [show art4_5_lid2_periode minuut = .dag from ite_eq_left h1]
    exact (show Wetgeving.InvoeringsbesluitOmgevingswet.periodeVan minuut = .dag from ite_eq_left h1).symm
  · by_cases h2 : tussen (hm 19 0) (hm 23 0) minuut
    · rw [show art4_5_lid2_periode minuut = .avond from (ite_eq_right h1).trans (ite_eq_left h2)]
      exact (show Wetgeving.InvoeringsbesluitOmgevingswet.periodeVan minuut = .avond from (ite_eq_right h1).trans (ite_eq_left h2)).symm
    · rw [show art4_5_lid2_periode minuut = .nacht from (ite_eq_right h1).trans (ite_eq_right h2)]
      exact (show Wetgeving.InvoeringsbesluitOmgevingswet.periodeVan minuut = .nacht from (ite_eq_right h1).trans (ite_eq_right h2)).symm

/-- APV 4:1 en 4:2 verwijzen naar het Activiteitenbesluit van 31 december 2023. Voor een gewone
inrichting staat in art. 2.17 van dat besluit dezelfde waarde als nu in het omgevingsplan. -/
theorem art4_landelijkeNorm_is_activiteitenbesluit (g : Grootheid) (mp : Meetpunt) (minuut : Nat) :
    Wetgeving.ActiviteitenbesluitMilieubeheer.art2_17_waarde
        { grootheid := match g with | .LArLT => .LArLT | .LAmax => .LAmax
          meetpunt := match mp with | .gevel => .gevel | .inpandig => .inpandig true true
          minuut } =
      some (art4_landelijkeNorm g mp (art4_5_lid2_periode minuut)) := by
  have h : ∀ p : Periode, p = art4_5_lid2_periode minuut →
      Wetgeving.ActiviteitenbesluitMilieubeheer.Regime.algemeen.dagdeel minuut =
        (match p with | .dag => .dag | .avond => .avond | .nacht => .nacht) := by
    intro p hp; subst hp
    by_cases h1 : tussen (hm 7 0) (hm 19 0) minuut
    · rw [show art4_5_lid2_periode minuut = .dag from ite_eq_left h1]
      exact (show Wetgeving.ActiviteitenbesluitMilieubeheer.Regime.dagdeel .algemeen minuut = .dag from ite_eq_left h1)
    · by_cases h2 : tussen (hm 19 0) (hm 23 0) minuut
      · rw [show art4_5_lid2_periode minuut = .avond from (ite_eq_right h1).trans (ite_eq_left h2)]
        exact (show Wetgeving.ActiviteitenbesluitMilieubeheer.Regime.dagdeel .algemeen minuut = .avond from (ite_eq_right h1).trans (ite_eq_left h2))
      · rw [show art4_5_lid2_periode minuut = .nacht from (ite_eq_right h1).trans (ite_eq_right h2)]
        exact (show Wetgeving.ActiviteitenbesluitMilieubeheer.Regime.dagdeel .algemeen minuut = .nacht from (ite_eq_right h1).trans (ite_eq_right h2))
  have h' := h _ rfl
  revert h'
  generalize art4_5_lid2_periode minuut = p
  intro h'
  cases g <;> cases mp <;> cases p <;>
    simp [Wetgeving.ActiviteitenbesluitMilieubeheer.art2_17_waarde, h'] <;> decide

/-- **De tabel van 4:5 lid 2 is de landelijke norm.** Onversterkte muziek krijgt dus geen eigen,
soepeler waarde. De APV doet iets anders: zonder 4:5 blijft onversterkte muziek bij de meting buiten
beschouwing (art. 22.70 lid 1 onder i omgevingsplan; art. 2.18 lid 1 onder f Activiteitenbesluit). -/
theorem art4_5_lid2_is_landelijke_norm (g : Grootheid) (mp : Meetpunt) (p : Periode) :
    art4_5_lid2_norm g mp p = art4_landelijkeNorm g mp p := by
  cases g <;> cases mp <;> cases p <;> decide

/-- De norm in dB(A) die op dit moment geldt, als die er is. De landelijke norm geldt alleen als de
activiteit onder § 22.3.4 van het omgevingsplan valt. -/
@[artikel "4:2" 6, artikel "4:5" 2]
def art4_grenswaarde (s : Geluidsituatie) (g : Grootheid) (mp : Meetpunt) : Option Nat :=
  match art4_geldendRegime s with
  | .festiviteitstabel p => some (art4_2_lid6_norm g mp p)
  | .onversterkteMuziek p => some (art4_5_lid2_norm g mp p)
  | .landelijk p =>
    if Wetgeving.InvoeringsbesluitOmgevingswet.par22_3_4_regelt s.activiteit then
      some (art4_landelijkeNorm g mp p) else none
  | .buitenAfdeling | .geenNorm => none

/-- De toepasselijke geluidsregeling op basis van de kalender, concrete aanwijzingen en het
meldingendossier van de inrichting. `muziek` betreft de feitelijk ten gehore gebrachte muziek. -/
@[artikel "4:2" 1, artikel "4:3" 1]
def art4_geluidsituatie (inrichting : Inrichtingfeiten) (locatie : Plaats) (t : Moment)
    (aanwijzingen : List Art4_2_Aanwijzing) (meldingen : List Art4_3_Melding)
    (uitBebouwdGedeelte : Bool) (muziek : Option Muziek) : Geluidsituatie :=
  { inrichting
    minuut := t.minuut
    koningsdag := art4_2_lid1a_koningsdag t.datum
    collectief := aanwijzingen.any (fun a => art4_2_aangewezen a true locatie t.dag t.minuut)
    incidenteel := art4_3_festiviteitGeldt inrichting meldingen .geluid t.dag t.minuut
    uitBebouwdGedeelte
    onversterkt := muziek.any art4_1_onversterkt }

/-- De festiviteit in de termen van art. 22.73 van het omgevingsplan (en art. 2.21
Activiteitenbesluit). Volgnummer 10 is de bovengrens van 4:3 lid 1; zie
`art4_sportverlichtingFestiviteit`. -/
@[artikel "4:2" 1, artikel "4:3" 1]
def art4_festiviteit (s : Geluidsituatie) :
    Option Wetgeving.InvoeringsbesluitOmgevingswet.Festiviteit :=
  if !art4_1_afd1VanToepassing s.inrichting then none
  else if s.koningsdag || s.collectief then some (.aangewezen true)
  else if s.incidenteel then some (.eigen 10 10)
  else none

/-- **Bevinding.** 4:2 lid 1 en 4:3 lid 1 zetten de landelijke normen zonder voorwaarde opzij. De
hogere regel (art. 22.73 omgevingsplan, daarvoor art. 2.21 Activiteitenbesluit) doet dat alleen
voor zover naleving redelijkerwijs niet te vergen is. Is naleving wél te vergen, dan blijven de
landelijke waarden bij een festiviteit dus naast de APV-tabel gelden. -/
theorem art4_2_verder_dan_art22_73 (s : Geluidsituatie)
    (ha : art4_1_afd1VanToepassing s.inrichting = true)
    (hf : (s.koningsdag || s.collectief || s.incidenteel) = true) :
    Wetgeving.InvoeringsbesluitOmgevingswet.art22_73_waardenGeldenNiet false (art4_festiviteit s) =
        true ∧
    Wetgeving.InvoeringsbesluitOmgevingswet.art22_73_waardenGeldenNiet true (art4_festiviteit s) =
        false := by
  simp only [art4_festiviteit, ha, Bool.not_true, Bool.false_eq_true, ite_false]
  cases h : s.koningsdag || s.collectief
  · simp only [h, Bool.false_or] at hf
    simp only [hf, ite_true, Bool.false_eq_true, ite_false]
    decide
  · simp only [ite_true]
    decide

/-- Toets 4:2 lid 6, 4:3 leden 7–9, 4:5 leden 1–2 of de landelijke norm op het feitelijke meetpunt.
Een lege uitkomst geeft aan dat er geen bruikbare vergelijking met deze tabellen is. Voor de
landelijke norm gelden dezelfde meetpunten als in 4:5 lid 1 (art. 2.17 lid 1 onder c, d en f
Activiteitenbesluit). -/
@[artikel "4:2" 6, artikel "4:3" 7, artikel "4:3" 8, artikel "4:3" 9, artikel "4:5" 1, artikel "4:5" 2]
def art4_geluidsnormOverschreden (s : Geluidsituatie) (g : Grootheid) (locatie : Meetlocatie)
    (gevelOpHoogteVan150Cm : Bool) (meting : Geluidsmeting) : Option Bool :=
  let punt := match art4_geldendRegime s with
    | .festiviteitstabel _ =>
      if art4_2_lid6_metingBruikbaar meting then art4_2_lid6_meetpunt locatie gevelOpHoogteVan150Cm
      else none
    | _ => if art4_5_lid1d_metingBruikbaar meting then art4_5_lid1_meetpunt locatie else none
  punt.bind fun mp => (art4_grenswaarde s g mp).map fun norm =>
    decide ((norm : Int) * 10 < meting.niveauTiendeDbA)

set_option maxRecDepth 4000 in
/-- **Het besluit voor 2024 toegepast.** Vrijdag 17 mei 2024, 22.00 uur, versterkte muziek in een
café. In Geervliet is Paardenmarkt en geldt 63 dB(A) op de gevel; in Zuidland is niets aangewezen en
geldt de landelijke 45 dB(A). -/
theorem art4_2_paardenmarkt :
    let t := Moment.op ⟨2024, 5, 17⟩ 22 0
    let s (k : Wetgeving.APVNissewaard2020.Bijlage1.Kern) :=
      art4_geluidsituatie voorbeeldCafe ⟨k, false⟩ t art4_2_aanwijzingen [] true (some ⟨[true]⟩)
    art4_grenswaarde (s .geervliet) .LArLT .gevel = some 63 ∧
    art4_grenswaarde (s .zuidland) .LArLT .gevel = some 45 := by decide +kernel

set_option maxRecDepth 4000 in
/-- **De jaarwisseling van 2026 op 2027.** In heel de gemeente geldt op oudejaarsavond de ruimere tabel van 4:2: 63 dB(A) tot 23.00 uur, dan
58. Na middernacht neemt het besluit voor 2027 het over. Tussen 02.00 en 04.00 uur is er geen grens, daarna geldt weer de landelijke
40 dB(A). -/
theorem art4_2_jaarwisseling2027 (k : Wetgeving.APVNissewaard2020.Bijlage1.Kern) :
    let s (t : Moment) := art4_geluidsituatie voorbeeldCafe ⟨k, false⟩ t art4_2_aanwijzingen [] true (some ⟨[true]⟩)
    art4_grenswaarde (s (.op ⟨2026, 12, 31⟩ 22 0)) .LArLT .gevel = some 63 ∧
    art4_grenswaarde (s (.op ⟨2026, 12, 31⟩ 23 30)) .LArLT .gevel = some 58 ∧
    art4_grenswaarde (s (.op ⟨2027, 1, 1⟩ 1 30)) .LArLT .gevel = some 58 ∧
    art4_geldendRegime (s (.op ⟨2027, 1, 1⟩ 3 0)) = .geenNorm ∧
    art4_grenswaarde (s (.op ⟨2027, 1, 1⟩ 4 0)) .LArLT .gevel = some 40 := by
  cases k <;> decide +kernel

/-- Art. 2 van de aanwijzingsbesluiten volgt de APV: tijdens een aangewezen festiviteit geldt de tabel van 4:2 lid 6 precies voor het
bebouwde gedeelte van een inrichting type A of B, op de uren waarvoor de tabel een waarde heeft. -/
theorem art4_2_besluitBereik (s : Geluidsituatie) (h : s.collectief = true) :
    (∃ p, art4_geldendRegime s = .festiviteitstabel p) ↔
      Wetgeving.CollectieveFestiviteitenNissewaard.art2_bereik (art4_1_afd1VanToepassing s.inrichting)
        s.uitBebouwdGedeelte = true ∧ (art4_2_lid6_periode s.minuut).isSome = true := by
  unfold art4_geldendRegime Wetgeving.CollectieveFestiviteitenNissewaard.art2_bereik
  cases art4_1_afd1VanToepassing s.inrichting <;> cases s.uitBebouwdGedeelte <;>
    cases art4_2_lid6_periode s.minuut <;> simp [h]

/-- **Bevinding.** Tijdens het Spijkenisse Festival is de nacht tot 03.00 uur aangewezen, maar de tabel
van 4:2 lid 6 houdt op om 02.00 uur. Om 02.30 uur geldt er in de APV dus geen enkele grens. -/
theorem art4_2_festival_zonder_norm :
    let s := art4_geluidsituatie voorbeeldCafe ⟨.spijkenisse, true⟩ (Moment.op ⟨2024, 8, 31⟩ 2 30)
      art4_2_aanwijzingen [] true (some ⟨[true]⟩)
    art4_geldendRegime s = .geenNorm := by decide +kernel

/-- 35,1 dB(A) onversterkte muziek overdag: in de slaapkamer te veel, in de badkamer geen norm. -/
example :
    let s : Geluidsituatie := { inrichting := voorbeeldCafe, minuut := hm 12 0, onversterkt := true }
    art4_geluidsnormOverschreden s .LArLT (.inpandig voorbeeldWoning true voorbeeldBadkamer) true
      ⟨351, true, false, false⟩ = none ∧
    art4_geluidsnormOverschreden s .LArLT (.inpandig voorbeeldWoning true voorbeeldSlaapkamer) true
      ⟨351, true, false, false⟩ = some true := by decide

/-- Sportverlichting om 23.30 uur: alleen met een tijdige melding toegestaan. Een complex type C kan
zich niet op de APV beroepen (4:1), terwijl het verbod wel geldt. -/
theorem art4_3_lid2_sportverlichting :
    let t := Moment.op ⟨2024, 6, 14⟩ 23 30
    let m : Art4_3_Melding :=
      { soort := .verlichting, eenheid := { datum := t.dag }, gedaanOp := t.dag - 30
        festiviteit := ⟨1, true⟩, melderDrijftInrichting := true }
    let uit (i : Inrichtingfeiten) (ms : List Art4_3_Melding) :=
      art4_sportverlichting_overtreding i [] ms ⟨.spijkenisse, false⟩ t true true
    uit voorbeeldCafe [] = true ∧ uit voorbeeldCafe [m] = false ∧ uit voorbeeldTypeC [m] = true := by
  decide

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
  cases hT : art4_1_afd1VanToepassing s.inrichting <;> simp only [Bool.not_false, Bool.not_true,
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
example : art4_grenswaarde { inrichting := voorbeeldCafe, minuut := hm 22 0, collectief := true } .LArLT .gevel
    = some 63 := by decide
example : art4_grenswaarde { inrichting := voorbeeldCafe, minuut := hm 22 0, onversterkt := true } .LArLT .gevel
    = some 45 := by decide
example : art4_grenswaarde { inrichting := voorbeeldCafe, minuut := hm 1 30, incidenteel := true } .LAmax .inpandig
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
* Art. 2.17–2.21 en 3.148 Activiteitenbesluit: `Wetgeving/Rijk/ActiviteitenbesluitMilieubeheer`; de
  opvolgers art. 22.63, 22.73 en 22.239 omgevingsplan: `Wetgeving/Rijk/InvoeringsbesluitOmgevingswet`.
-/

end Wetgeving.APVNissewaard2020.H4
