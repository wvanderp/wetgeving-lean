import Basis.Verwijzing
import Basis.Kalender

/-!
# Vreemdelingenwet 2000, art. 1, 8, 9 en 12: vreemdeling, rechtmatig verblijf en document

Bron: BWBR0011823, toestand 1 januari 2024 uit de BWB-repository, geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0011823/2024-02-09>

De APV vraagt in 2:28a lid 2 b, 3:6 lid 2 h en lid 3 om de verblijfstitel "indien van toepassing",
en in 2:28b lid 2 c, 3:7 lid 1 g en 3:14 lid 1 b of iemand in strijd met de wet verblijft of werkt.
Hier volgt het verblijfsrecht uit de feiten op een dag. Of de minister een vergunning had moeten
verlenen, wordt niet beoordeeld: alleen de verleende vergunning telt.
-/

namespace Wetgeving.Vreemdelingenwet2000

/-- Art. 1, gemeenschapsonderdanen: de zes groepen. -/
@[artikel "1"]
inductive Gemeenschapsonderdaan where
  /-- 1° onderdaan van een EU-lidstaat. -/
  | unieburger
  /-- 2° familielid daarvan met de nationaliteit van een derde staat. -/
  | familielidUnieburger
  /-- 3° onderdaan van een EER-staat. -/
  | eerOnderdaan
  | familielidEer
  /-- 5° onderdaan van Zwitserland. -/
  | zwitser
  | familielidZwitser
  deriving DecidableEq, Repr

/-- 1°, 3° en 5°: zelf onderdaan van een EU-lidstaat, EER-staat of Zwitserland. -/
def Gemeenschapsonderdaan.zelfOnderdaan : Gemeenschapsonderdaan → Bool
  | .unieburger | .eerOnderdaan | .zwitser => true
  | _ => false

/-- De nationaliteit, voor zover de wet die gebruikt. -/
inductive Status where
  | nederlander
  /-- Moet op grond van een wettelijke bepaling als Nederlander worden behandeld. -/
  | alsNederlanderBehandeld
  | gemeenschapsonderdaan (soort : Gemeenschapsonderdaan)
  | andere
  deriving DecidableEq, Repr

/-- Art. 1: vreemdeling. -/
@[artikel "1"]
def art1_vreemdeling : Status → Bool
  | .nederlander | .alsNederlanderBehandeld => false
  | _ => true

/-- De beperkingen waaronder een vergunning van art. 14 kan zijn verleend (art. 14 lid 3; de lijst
staat in art. 3.4 lid 1 Vreemdelingenbesluit 2000, a–s). -/
inductive Beperking where
  | gezinslid
  | economischNietActief
  | zelfstandige
  | kennismigrant
  | europeseBlauweKaart
  | seizoenarbeid
  | overplaatsingBinnenOnderneming
  | arbeidInLoondienst
  | grensoverschrijdendeDienstverlening
  | onderzoek
  | lerendWerken
  | nietGeprivilegieerdMilitair
  | studie
  | zoekenNaarArbeid
  | uitwisseling
  | medischeBehandeling
  | tijdelijkHumanitair
  | afwachtenNederlanderschap
  | nietTijdelijkHumanitair
  /-- Art. 3.4 lid 4: een andere beperking, bij ministeriële regeling. -/
  | andere
  deriving DecidableEq, Repr

/-- De vergunningen van art. 8 onder a–d. -/
inductive Vergunningsoort where
  /-- Art. 14. -/
  | regulierBepaald (beperking : Beperking)
  /-- Art. 20. -/
  | regulierOnbepaald
  /-- Art. 28. -/
  | asielBepaald
  /-- Art. 33. -/
  | asielOnbepaald
  /-- Art. 45a; `internationaleBescherming`: de aantekening van art. 45c lid 1 staat op het
  document. -/
  | euLangdurigIngezetene (internationaleBescherming : Bool)
  deriving DecidableEq, Repr

/-- Een verleende vergunning, geldig van `vanaf` tot (niet tot en met) `tot`. Een intrekking
vervroegt `tot`. -/
structure Vergunning where
  soort : Vergunningsoort
  vanaf : Dag
  tot : Option Dag := none
  deriving DecidableEq, Repr

def Vergunning.geldtOp (v : Vergunning) (d : Dag) : Bool :=
  decide (v.vanaf ≤ d) && v.tot.all (fun t => decide (d < t))

/-- De lopende procedures van art. 8 onder f–h. -/
inductive Procedure where
  /-- f: aanvraag tot verlening van een vergunning van art. 14 of 28. -/
  | eersteAanvraag
  /-- g: aanvraag om een vergunning van art. 20, 33 of 45a, of om verlenging of wijziging. -/
  | verlengingOfOnbepaald
  /-- h: bezwaar of beroep. -/
  | rechtsmiddel
  deriving DecidableEq, Repr

/-- Art. 12: de vrije termijn. De lengte staat in art. 3.3 Vreemdelingenbesluit 2000. -/
@[artikel "12"]
structure VrijeTermijn where
  inreis : Dag
  dagen : Nat
  /-- Aanhef: bij binnenkomst voldaan aan de verplichtingen bij grensoverschrijding. -/
  binnenkomstInOrde : Bool := true
  /-- a: neemt de regels bij of krachtens de wet in acht. -/
  regelsInAcht : Bool := true
  /-- b: voldoende middelen voor verblijf en terugreis (open norm). -/
  voldoendeMiddelen : Bool := true
  /-- c: verricht arbeid voor een werkgever in strijd met de Wet arbeid vreemdelingen. -/
  arbeidInStrijdMetWav : Bool := false
  /-- d: gevaar voor de openbare orde of de nationale veiligheid (open norm). -/
  gevaar : Bool := false
  deriving DecidableEq, Repr

/-- Art. 12: verblijf in de vrije termijn is op dag `d` toegestaan. De dag van inreis telt als
eerste dag. -/
@[artikel "12"]
def art12_toegestaan (v : VrijeTermijn) (d : Dag) : Bool :=
  v.binnenkomstInOrde && v.regelsInAcht && v.voldoendeMiddelen && !v.arbeidInStrijdMetWav &&
    !v.gevaar && decide (v.inreis ≤ d) && decide (d < v.inreis + v.dagen)

/-- De verblijfsfeiten van een persoon. -/
structure Verblijf where
  status : Status
  vergunningen : List Vergunning := []
  /-- e: houdt verblijf op grond van een regeling krachtens het VWEU of de EER-Overeenkomst. -/
  verblijfsrechtUnie : Bool := false
  /-- Art. 9 lid 2: duurzaam verblijfsrecht (art. 16 Richtlijn 2004/38/EG). -/
  duurzaamVerblijfsrecht : Bool := false
  /-- f–h: lopende procedure, met of uitzetting achterwege dient te blijven. -/
  procedure : Option (Procedure × Bool) := none
  /-- i. -/
  vrijeTermijn : Option VrijeTermijn := none
  /-- j: beletselen tegen uitzetting (art. 64). -/
  uitzettingsbeletsel : Bool := false
  /-- k: bedenktijd voor aangifte van mensenhandel (art. 273f Sr). -/
  bedenktijdMensenhandel : Bool := false
  /-- l: Associatiebesluit 1/80 EEG/Turkije. -/
  associatiebesluit : Bool := false
  /-- m: wacht op overdracht volgens de Dublinverordening. -/
  wachtOpDublinoverdracht : Bool := false
  deriving DecidableEq, Repr

/-- De gronden van art. 8, a–m. -/
inductive Grond where
  | a | b | c | d | e | f | g | h | i | j | k | l | m
  deriving DecidableEq, Repr

/-- De grond die een vergunning geeft. -/
def Vergunningsoort.grond : Vergunningsoort → Grond
  | .regulierBepaald _ => .a
  | .regulierOnbepaald => .b
  | .asielBepaald => .c
  | .asielOnbepaald => .d
  | .euLangdurigIngezetene bescherming => if bescherming then .d else .b

def Procedure.grond : Procedure → Grond
  | .eersteAanvraag => .f
  | .verlengingOfOnbepaald => .g
  | .rechtsmiddel => .h

/-- Art. 8 e: gemeenschapsonderdaan met verblijf op grond van het Unierecht. -/
@[artikel "8"]
def Verblijf.alsGemeenschapsonderdaan (v : Verblijf) : Bool :=
  match v.status with
  | .gemeenschapsonderdaan _ => v.verblijfsrechtUnie
  | _ => false

/-- Alle gronden van art. 8 waarop de vreemdeling op dag `dag` rechtmatig verblijft. -/
@[artikel "8"]
def art8_gronden (v : Verblijf) (dag : Dag) : List Grond :=
  if !art1_vreemdeling v.status then [] else
  (v.vergunningen.filter (·.geldtOp dag)).map (·.soort.grond) ++
  (if v.alsGemeenschapsonderdaan then [.e] else []) ++
  (match v.procedure with
    | some (p, true) => [p.grond]
    | _ => []) ++
  (if v.vrijeTermijn.any (art12_toegestaan · dag) then [.i] else []) ++
  (if v.uitzettingsbeletsel then [.j] else []) ++
  (if v.bedenktijdMensenhandel then [.k] else []) ++
  (if v.associatiebesluit then [.l] else []) ++
  (if v.wachtOpDublinoverdracht then [.m] else [])

/-- Art. 8: de vreemdeling heeft rechtmatig verblijf ("uitsluitend" op deze gronden). -/
@[artikel "8"]
def art8_rechtmatigVerblijf (v : Verblijf) (dag : Dag) : Bool := !(art8_gronden v dag).isEmpty

/-- **Koppelpunt APV 2:28b lid 2 c, 3:7 lid 1 g en 3:14 lid 1 b**: de persoon verblijft in Nederland
in strijd met de wet. Een Nederlander kan dat niet. -/
def verblijftInStrijd (v : Verblijf) (dag : Dag) : Bool :=
  art1_vreemdeling v.status && !art8_rechtmatigVerblijf v dag

/-- **Koppelpunt APV 3:7 lid 1 g en 3:14 lid 1 b**: verblijft of werkt in strijd met het bepaalde bij of
krachtens de Vreemdelingenwet 2000. De wet kent geen algemeen arbeidsverbod; werken in strijd ermee is
werken buiten de beperking van de vergunning (art. 14 lid 3), een vaststelling per geval. -/
def verblijftOfWerktInStrijd (v : Verblijf) (dag : Dag) (arbeidBuitenBeperking : Bool) : Bool :=
  verblijftInStrijd v dag || (art1_vreemdeling v.status && arbeidBuitenBeperking)

theorem nederlander_nooitInStrijd (v : Verblijf) (h : v.status = .nederlander) (d : Dag) :
    verblijftInStrijd v d = false := by simp [verblijftInStrijd, h, art1_vreemdeling]

/-! ## Art. 9: het document -/

/-- Art. 9 lid 1–3: de minister verschaft op deze grond een document of schriftelijke verklaring;
`verzoek` telt alleen in de vrije termijn (lid 3). -/
@[artikel "9"]
def art9_documentVoor (v : Verblijf) (verzoek : Bool) : Grond → Bool
  | .e =>
    match v.status with
    | .gemeenschapsonderdaan s => !s.zelfOnderdaan || v.duurzaamVerblijfsrecht
    | _ => false
  | .i => verzoek
  | _ => true

@[artikel "9"]
def art9_document (v : Verblijf) (dag : Dag) (verzoek : Bool) : Bool :=
  (art8_gronden v dag).any (art9_documentVoor v verzoek)

/-- **Koppelpunt APV 2:28a lid 2 b en 3:6 lid 2 h en lid 3** (`verblijfstitelNodig`): "indien van
toepassing". De verblijfstitel is van toepassing op iedere vreemdeling, behalve de burger van een
EU-lidstaat, EER-staat of Zwitserland die op grond van het Unierecht verblijft: diens verblijfsrecht
hangt niet van een titel af, en vóór het duurzame verblijfsrecht geeft art. 9 lid 2 hem geen
document. -/
def verblijfstitelNodig (v : Verblijf) : Bool :=
  match v.status with
  | .nederlander | .alsNederlanderBehandeld => false
  | .gemeenschapsonderdaan s => !(s.zelfOnderdaan && v.verblijfsrechtUnie)
  | .andere => true

/-- Een Unieburger zonder duurzaam verblijfsrecht verblijft rechtmatig zonder document: een
aanvraagformulier dat van iedere vreemdeling een verblijfstitel eist, vraagt van hem iets wat niet
bestaat. -/
theorem unieburger_zonderDocument (d : Dag) (verzoek : Bool) :
    let v : Verblijf := { status := .gemeenschapsonderdaan .unieburger, verblijfsrechtUnie := true }
    art8_rechtmatigVerblijf v d = true ∧ art9_document v d verzoek = false ∧
      verblijfstitelNodig v = false := by
  cases verzoek <;> exact ⟨rfl, rfl, rfl⟩

/-- Arbeid in strijd met de Wav beëindigt de vrije termijn (art. 12 lid 1 c). Wie alleen daarop zijn
verblijf baseert, verblijft dan zelf ook onrechtmatig. -/
theorem vrijeTermijn_eindigtDoorIllegaleArbeid (t : VrijeTermijn) (d : Dag)
    (h : t.arbeidInStrijdMetWav = true) :
    verblijftInStrijd { status := .andere, vrijeTermijn := some t } d = true := by
  simp [verblijftInStrijd, art1_vreemdeling, art8_rechtmatigVerblijf, art8_gronden,
    art12_toegestaan, h, Verblijf.alsGemeenschapsonderdaan]

/-- Een studievergunning die op 1 februari 2024 afliep, geeft op 9 februari geen verblijf meer, tenzij
een verlengingsaanvraag loopt. -/
example :
    let v : Verblijf := {
      status := .andere
      vergunningen := [⟨.regulierBepaald .studie, Datum.nr ⟨2023, 2, 1⟩, some (Datum.nr ⟨2024, 2, 1⟩)⟩] }
    verblijftInStrijd v (Datum.nr ⟨2024, 1, 31⟩) = false ∧
    verblijftInStrijd v (Datum.nr ⟨2024, 2, 9⟩) = true ∧
    verblijftInStrijd { v with procedure := some (.verlengingOfOnbepaald, true) }
      (Datum.nr ⟨2024, 2, 9⟩) = false := by decide +kernel

end Wetgeving.Vreemdelingenwet2000
