import Wetgeving.Europa.Procedureverordening.H02.RechtOmTeBlijven
import Wetgeving.Europa.Procedureverordening.H05.Beroep
import Wetgeving.Rijk.Vreemdelingenwet2000.H03.Overgangsrecht2026

/-!
# Vreemdelingenwet 2000, art. 1, 8, 9, 12, 66a lid 6 en 7 en 67 lid 3: vreemdeling, rechtmatig verblijf en document

Bron: BWBR0011823, toestand 17 december 2026. <https://wetten.overheid.nl/BWBR0011823/2026-12-17>

Art. 1, 8 en 9 zijn op 12 juni 2026 gewijzigd (Stb. 2026, 127), art. 12 op 1 juli 2025 (Stb. 2025, 124). Of een asielzoeker de beslissing hier mag
afwachten, volgt nu uit art. 10 en 68 van de Procedureverordening.

Art. 8 zegt niet alles. Een inreisverbod of een ongewenstverklaring neemt het rechtmatig verblijf weg (art. 66a lid 6 en 7, art. 67 lid 3), op een paar
uitzonderingen na. `gronden` geeft de gronden van art. 8 zelf; `art8_gronden` geeft wat er na zo'n verbod van overblijft.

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
  /-- b: alleen nog voor langdurig ingezetenen. De grond voor vermogende vreemdelingen verviel op 17 april 2024; bestaande vergunningen blijven te verlengen (Stb. 2024, 83, art. IV). -/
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

/-- De vergunningen van art. 8 onder a–d. De EU-vergunning en die van art. 33 staan er allebei bij onder d. -/
inductive Vergunningsoort where
  /-- Art. 14. -/
  | regulierBepaald (beperking : Beperking)
  /-- Art. 20. -/
  | regulierOnbepaald
  /-- Art. 28: de verblijfsvergunning asiel. Sinds 12 juni 2026 heeft zij geen einddatum meer; zie `Asielvergunning.lean`. -/
  | asiel
  /-- Art. 33 (oud): asiel voor onbepaalde tijd. Wordt niet meer verleend; een bestaande vergunning houdt haar oude recht. -/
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

/-- Stb. 2026, 127, art. IX lid 2: op een "reeds verleende" vergunning van art. 33 blijft het oude recht gelden. Een vergunning van dat soort die pas
vanaf 12 juni 2026 zou gelden, kan niet bestaan. -/
def Vergunning.bestaanbaar (v : Vergunning) : Bool := v.soort != .asielOnbepaald || decide (v.vanaf < pactdatum.nr)

/-- De lopende procedures van art. 8 onder f–h. `achterwege`: uitzetting dient achterwege te blijven, bij of krachtens deze wet (art. 3.1
Vreemdelingenbesluit 2000) of door een rechterlijke beslissing. -/
@[artikel "8"]
inductive Procedure where
  /-- f 1°: aanvraag van een vergunning van art. 14. -/
  | eersteAanvraag (achterwege : Bool)
  /-- f (oud): een asielaanvraag van vóór 12 juni 2026; daarop blijft het oude onderdeel f van toepassing (`stb2026_127_artIX_lid6_oudRecht`).
  `eerste`: het is zijn eerste asielaanvraag. -/
  | oudeAsielaanvraag (achterwege eerste : Bool)
  /-- f 2°: aanvraag van een vergunning van art. 28. -/
  | asielaanvraag (situatie : Procedureverordening.Verzoekersituatie)
  /-- g: aanvraag om een vergunning van art. 20 of 45a, of om verlenging of wijziging van een vergunning van art. 14. -/
  | verlengingOfOnbepaald (achterwege : Bool)
  /-- h 1°: bezwaar of beroep dat niet over een asielaanvraag gaat, of (oud) wel over een van vóór 12 juni 2026. `doorRechter`: de uitzetting blijft achterwege door een rechterlijke
  beslissing, en niet alleen door de wet. -/
  | rechtsmiddel (achterwege : Bool) (doorRechter : Bool := false)
  /-- h 2°: beroep over asiel. `beroepOpen`: de beroepstermijn loopt nog of er is op tijd beroep ingesteld. `toegestaan`: de rechter laat hem
  blijven. -/
  | asielrechtsmiddel (besluit : Procedureverordening.Beslissing) (nietBegeleideMinderjarige beroepOpen toegestaan : Bool)
  deriving DecidableEq, Repr

/-- Art. 8 onder f–h: de vreemdeling mag de uitkomst hier afwachten. Bij asiel beslist de verordening: art. 10 tijdens de aanvraag en art. 68 lid 2 en
4 tijdens het beroep. De wet noemt lid 3 en lid 4 van art. 10 allebei; Nederland gebruikt dus elke uitzondering. -/
@[artikel "8"]
def Procedure.magAfwachten : Procedure → Bool
  | .eersteAanvraag a | .oudeAsielaanvraag a _ | .verlengingOfOnbepaald a => a
  | .rechtsmiddel a r => a || r
  | .asielaanvraag s => Procedureverordening.art10_magBlijven true s
  | .asielrechtsmiddel b m o t => Procedureverordening.art68_magBlijven b m o t

/-- Een lopende asielaanvraag, van vóór of na 12 juni 2026. -/
def Procedure.isAsielaanvraag : Procedure → Bool
  | .oudeAsielaanvraag .. | .asielaanvraag _ => true
  | _ => false

/-- Een lopende *eerste* asielaanvraag. -/
def Procedure.isEersteAsielaanvraag : Procedure → Bool
  | .oudeAsielaanvraag _ eerste => eerste
  | .asielaanvraag s => s.volgendVerzoek == .geen
  | _ => false

/-- Een rechter heeft bepaald dat de vreemdeling de beslissing op zijn bezwaar of beroep hier mag afwachten. -/
def Procedure.doorRechterToegestaan : Procedure → Bool
  | .rechtsmiddel _ doorRechter => doorRechter
  | .asielrechtsmiddel _ _ _ toegestaan => toegestaan
  | _ => false

/-- Art. 66a: het inreisverbod dat tegen iemand geldt. -/
@[artikel "66a" 6, artikel "66a" 7]
inductive Inreisverbod where
  /-- Lid 6; ook wie alleen is gesignaleerd ter fine van weigering van de toegang. -/
  | gewoon
  /-- Lid 7: na een veroordeling voor een misdrijf waarop drie jaar of meer staat, bij gevaar of ernstige bedreiging, of wegens internationale betrekkingen. -/
  | zwaar
  deriving DecidableEq, Repr

/-- Art. 12 lid 2: de termijn is ten hoogste 360 dagen. Tot 1 juli 2025 was dat 180. -/
@[artikel "12" 2]
def art12_lid2_maximum : Nat := 360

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
  /-- Art. 9 lid 5: duurzaam verblijfsrecht (art. 16 Richtlijn 2004/38/EG). -/
  duurzaamVerblijfsrecht : Bool := false
  /-- f–h: lopende procedure. -/
  procedure : Option Procedure := none
  /-- i. -/
  vrijeTermijn : Option VrijeTermijn := none
  /-- j: beletselen tegen uitzetting (art. 64). -/
  uitzettingsbeletsel : Bool := false
  /-- k: bedenktijd voor aangifte van mensenhandel (art. 273f Sr). -/
  bedenktijdMensenhandel : Bool := false
  /-- l: Associatiebesluit 1/80 EEG/Turkije. -/
  associatiebesluit : Bool := false
  /-- m: wacht op overdracht volgens de Asiel- en migratiebeheerverordening (vroeger: Dublin). -/
  wachtOpDublinoverdracht : Bool := false
  /-- Art. 66a: het inreisverbod dat nu geldt. -/
  inreisverbod : Option Inreisverbod := none
  /-- Art. 67: hij is ongewenst verklaard. -/
  ongewenstVerklaard : Bool := false
  deriving DecidableEq, Repr

/-- De gronden van art. 8, a–m. -/
inductive Grond where
  | a | b | c | d | e | f | g | h | i | j | k | l | m
  deriving DecidableEq, Repr

/-- De grond die een vergunning geeft. -/
def Vergunningsoort.grond : Vergunningsoort → Grond
  | .regulierBepaald _ => .a
  | .regulierOnbepaald => .b
  | .asiel => .c
  | .asielOnbepaald => .d
  | .euLangdurigIngezetene bescherming => if bescherming then .d else .b

def Procedure.grond : Procedure → Grond
  | .eersteAanvraag _ | .oudeAsielaanvraag .. | .asielaanvraag _ => .f
  | .verlengingOfOnbepaald _ => .g
  | .rechtsmiddel .. | .asielrechtsmiddel .. => .h

/-- Art. 8 e: gemeenschapsonderdaan met verblijf op grond van het Unierecht. -/
@[artikel "8"]
def Verblijf.alsGemeenschapsonderdaan (v : Verblijf) : Bool :=
  match v.status with
  | .gemeenschapsonderdaan _ => v.verblijfsrechtUnie
  | _ => false

/-- De gronden van art. 8 die op dag `dag` voor de vreemdeling opgaan, zonder te letten op een inreisverbod of ongewenstverklaring. -/
@[artikel "8"]
def Verblijf.gronden (v : Verblijf) (dag : Dag) : List Grond :=
  if !art1_vreemdeling v.status then [] else
  (v.vergunningen.filter fun x => x.bestaanbaar && x.geldtOp dag).map (·.soort.grond) ++
  (if v.alsGemeenschapsonderdaan then [.e] else []) ++
  ((v.procedure.filter (·.magAfwachten)).map (·.grond)).toList ++
  (if v.vrijeTermijn.any (art12_toegestaan · dag) then [.i] else []) ++
  (if v.uitzettingsbeletsel then [.j] else []) ++
  (if v.bedenktijdMensenhandel then [.k] else []) ++
  (if v.associatiebesluit then [.l] else []) ++
  (if v.wachtOpDublinoverdracht then [.m] else [])

/-- Art. 66a lid 7: bij een zwaar inreisverbod blijft alleen het verblijf tijdens een eerste asielaanvraag over. -/
@[artikel "66a" 7]
def art66a_lid7_blijft (v : Verblijf) (r : Grond) : Bool := r == .f && v.procedure.any (·.isEersteAsielaanvraag)

/-- Art. 66a lid 6: bij een gewoon inreisverbod blijven over: a. het verblijf tijdens een eerste asielaanvraag, b. grond j, c. het verblijf dat een
rechter tijdens bezwaar of beroep heeft toegestaan. -/
@[artikel "66a" 6]
def art66a_lid6_blijft (v : Verblijf) (r : Grond) : Bool :=
  art66a_lid7_blijft v r || r == .j || (r == .h && v.procedure.any (·.doorRechterToegestaan))

/-- Art. 67 lid 3: na een ongewenstverklaring blijft alleen het verblijf tijdens een asielaanvraag over, ook een volgende, zolang hij de behandeling
in Nederland mag afwachten. Dat laatste zit al in grond f. -/
@[artikel "67" 3]
def art67_lid3_blijft (v : Verblijf) (r : Grond) : Bool := r == .f && v.procedure.any (·.isAsielaanvraag)

/-- Een grond van art. 8 blijft over naast het inreisverbod en de ongewenstverklaring. Gelden zij allebei, dan moet hij beide overleven. -/
def Verblijf.blijftOver (v : Verblijf) (r : Grond) : Bool :=
  (match v.inreisverbod with
    | none => true
    | some .gewoon => art66a_lid6_blijft v r
    | some .zwaar => art66a_lid7_blijft v r) &&
  (!v.ongewenstVerklaard || art67_lid3_blijft v r)

/-- Alle gronden waarop de vreemdeling op dag `dag` rechtmatig verblijft: art. 8, "in afwijking" waarvan art. 66a lid 6 en 7 en art. 67 lid 3 gelden. -/
@[artikel "8", artikel "66a" 6, artikel "66a" 7, artikel "67" 3]
def art8_gronden (v : Verblijf) (dag : Dag) : List Grond := (v.gronden dag).filter v.blijftOver

/-- Zonder inreisverbod of ongewenstverklaring beslist art. 8 alleen. -/
theorem art8_gronden_zonderVerbod (v : Verblijf) (dag : Dag) (hi : v.inreisverbod = none) (ho : v.ongewenstVerklaard = false) :
    art8_gronden v dag = v.gronden dag := by
  have : v.blijftOver = fun _ => true := by funext r; simp [Verblijf.blijftOver, hi, ho]
  simp [art8_gronden, this]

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

/-- Art. 9 lid 1, 2, 5 en 6: de minister verschaft op deze grond een document, verblijfstitel of schriftelijke verklaring;
`verzoek` telt alleen in de vrije termijn (lid 6). -/
@[artikel "9" 1, artikel "9" 2, artikel "9" 5, artikel "9" 6]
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

/-- Welk lid van art. 9 het document geeft. -/
@[artikel "9"]
def art9_lid (s : Status) : Grond → Nat
  | .c => 2
  | .e => match s with
    | .gemeenschapsonderdaan g => if g.zelfOnderdaan then 5 else 1
    | _ => 1
  | .i => 6
  | _ => 1

/-- Art. 9 lid 8 onder a: voor "de bescheiden, bedoeld in het eerste, zesde en zevende lid" kan de minister regels en modellen vaststellen. Onder b
en c doet hij dat voor de verblijfstitel van lid 2. -/
@[artikel "9" 8]
def art9_lid8_regelsMogelijk (lid : Nat) : Bool := [1, 6, 7].contains lid || lid == 2

/-- **Voor het document van een Unieburger met duurzaam verblijf ontbreekt nu de grondslag voor een model.** Tot 12 juni 2026 noemde de wet lid 1 tot
en met 3, en daar hoorde dit document (toen lid 2, nu lid 5) bij. -/
theorem art9_lid8_duurzaamVerblijfOntbreekt :
    art9_lid (.gemeenschapsonderdaan .unieburger) .e = 5 ∧ art9_lid8_regelsMogelijk 5 = false := ⟨rfl, rfl⟩

/-- **Koppelpunt APV 2:28a lid 2 b en 3:6 lid 2 h en lid 3** (`verblijfstitelNodig`): "indien van
toepassing". De verblijfstitel is van toepassing op iedere vreemdeling, behalve de burger van een
EU-lidstaat, EER-staat of Zwitserland die op grond van het Unierecht verblijft: diens verblijfsrecht
hangt niet van een titel af, en vóór het duurzame verblijfsrecht geeft art. 9 lid 5 hem geen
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
  simp [verblijftInStrijd, art1_vreemdeling, art8_rechtmatigVerblijf, art8_gronden, Verblijf.gronden,
    art12_toegestaan, h, Verblijf.alsGemeenschapsonderdaan]

/-- Een studievergunning die op 1 februari 2024 afliep, geeft op 9 februari geen verblijf meer, tenzij
een verlengingsaanvraag loopt. -/
example :
    let v : Verblijf := {
      status := .andere
      vergunningen := [⟨.regulierBepaald .studie, Datum.nr ⟨2023, 2, 1⟩, some (Datum.nr ⟨2024, 2, 1⟩)⟩] }
    verblijftInStrijd v (Datum.nr ⟨2024, 1, 31⟩) = false ∧
    verblijftInStrijd v (Datum.nr ⟨2024, 2, 9⟩) = true ∧
    verblijftInStrijd { v with procedure := some (.verlengingOfOnbepaald true) }
      (Datum.nr ⟨2024, 2, 9⟩) = false := by decide +kernel

/-- **Wie voor het eerst asiel vraagt, verblijft hier rechtmatig tot er is beslist.** Hij hoeft daarvoor niets te bewijzen. -/
theorem asielzoeker_rechtmatig (d : Dag) :
    art8_gronden { status := .andere, procedure := some (.asielaanvraag {}) } d = [.f] := rfl

/-- Wie een gevaar is voor de openbare orde, verliest dat recht, behalve als terugkeer tot refoulement zou leiden. -/
theorem asielzoeker_gevaar (d : Dag) (refoulement : Bool) :
    verblijftInStrijd { status := .andere, procedure := some (.asielaanvraag { gevaar := true, refoulement }) } d = !refoulement := by
  cases refoulement <;> rfl

/-- Na afwijzing in een gewone procedure loopt het rechtmatig verblijf door zolang beroep openstaat. Is de zaak versneld behandeld, dan alleen als de
rechter het toestaat. -/
theorem asielberoep_verschil (d : Dag) (toegestaan : Bool) :
    verblijftInStrijd { status := .andere, procedure := some (.asielrechtsmiddel (.ongegrond false false) false true toegestaan) } d = false ∧
    verblijftInStrijd { status := .andere, procedure := some (.asielrechtsmiddel (.ongegrond true false) false true toegestaan) } d = !toegestaan := by
  cases toegestaan <;> exact ⟨rfl, rfl⟩

/-- Een vergunning van art. 33 van vóór 12 juni 2026 geeft nog steeds rechtmatig verblijf onder d; een latere bestaat niet. -/
theorem asielOnbepaald_overgang (v d : Dag) (h : v ≤ d) :
    art8_gronden { status := .andere, vergunningen := [⟨.asielOnbepaald, v, none⟩] } d = if v < pactdatum.nr then [.d] else [] := by
  by_cases hv : v < pactdatum.nr <;>
    simp [art8_gronden, Verblijf.gronden, Verblijf.blijftOver, art1_vreemdeling, Vergunning.bestaanbaar, Vergunning.geldtOp, Vergunningsoort.grond, Verblijf.alsGemeenschapsonderdaan, h, hv]

/-! ## Art. 66a en 67: inreisverbod en ongewenstverklaring -/

/-- **Een ongewenst verklaarde vreemdeling verblijft hier alleen rechtmatig als hij op een asielaanvraag wacht.** Geen vergunning, geen verblijfsrecht
van een Unieburger en geen ziekte helpt hem. -/
theorem art67_lid3_alleenAsielaanvraag (v : Verblijf) (dag : Dag) (h : v.ongewenstVerklaard = true)
    (hp : v.procedure.any (·.isAsielaanvraag) = false) : art8_rechtmatigVerblijf v dag = false := by
  have : v.blijftOver = fun _ => false := by funext r; simp [Verblijf.blijftOver, art67_lid3_blijft, h, hp]
  simp [art8_rechtmatigVerblijf, art8_gronden, this]

/-- **Een zwaar inreisverbod laat alleen een eerste asielaanvraag over.** -/
theorem art66a_lid7_alleenEersteAanvraag (v : Verblijf) (dag : Dag) (h : v.inreisverbod = some .zwaar)
    (hp : v.procedure.any (·.isEersteAsielaanvraag) = false) : art8_rechtmatigVerblijf v dag = false := by
  have : v.blijftOver = fun _ => false := by funext r; simp [Verblijf.blijftOver, art66a_lid7_blijft, h, hp]
  simp [art8_rechtmatigVerblijf, art8_gronden, this]

/-- Een zwaar inreisverbod laat nooit meer over dan een gewoon. -/
theorem art66a_lid7_strenger (v : Verblijf) (r : Grond) (h : art66a_lid7_blijft v r = true) : art66a_lid6_blijft v r = true := by
  simp [art66a_lid6_blijft, h]

/-- Een zieke die niet kan reizen (grond j) verblijft met een gewoon inreisverbod rechtmatig, met een zwaar of als ongewenst verklaarde niet. -/
theorem art66a_67_ziek (dag : Dag) :
    let ziek : Verblijf := { status := .andere, uitzettingsbeletsel := true }
    art8_gronden { ziek with inreisverbod := some .gewoon } dag = [.j] ∧ art8_gronden { ziek with inreisverbod := some .zwaar } dag = [] ∧
      art8_gronden { ziek with ongewenstVerklaard := true } dag = [] := ⟨rfl, rfl, rfl⟩

/-- **Een volgende asielaanvraag helpt een ongewenst verklaarde wel, maar niet iemand met een inreisverbod.** Art. 67 lid 3 noemt "een aanvraag", art. 66a lid 6
en 7 "een eerste aanvraag". Dit volgende verzoek mag hij volgens de Procedureverordening hier afwachten. -/
theorem art66a_67_volgendeAanvraag (dag : Dag) (i : Inreisverbod) :
    let v : Verblijf := { status := .andere, procedure := some (.asielaanvraag { volgendVerzoek := .ander }) }
    art8_gronden { v with ongewenstVerklaard := true } dag = [.f] ∧ art8_gronden { v with inreisverbod := some i } dag = [] := by
  cases i <;> exact ⟨rfl, rfl⟩

/-- **Bevinding: wie met een inreisverbod in beroep gaat tegen een gewone afwijzing van zijn asielaanvraag, mag blijven van de verordening, maar heeft
volgens de wet geen rechtmatig verblijf.** Art. 68 lid 2 van de Procedureverordening geeft het recht om te blijven vanzelf. Art. 66a lid 6 onder c maakt
alleen een uitzondering als een rechter het heeft bepaald. -/
theorem art66a_lid6_beroepZonderRechter (dag : Dag) (toegestaan : Bool) :
    let besluit : Procedureverordening.Beslissing := .ongegrond false false
    Procedureverordening.art68_magBlijven besluit false true toegestaan = true ∧
      art8_rechtmatigVerblijf { status := .andere, procedure := some (.asielrechtsmiddel besluit false true toegestaan), inreisverbod := some .gewoon } dag
        = toegestaan := by cases toegestaan <;> exact ⟨rfl, rfl⟩

end Wetgeving.Vreemdelingenwet2000
