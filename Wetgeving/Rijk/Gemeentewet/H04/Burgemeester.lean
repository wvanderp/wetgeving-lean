import Wetgeving.Rijk.Gemeentewet.H03.Vergadering

/-!
# Gemeentewet, hoofdstuk IV: de burgemeester (art. 61–81bis)

Bron: BWBR0005416, toestand 1 oktober 2026.
<https://wetten.overheid.nl/BWBR0005416/2026-10-01>

De eed (art. 65), de onverenigbare betrekkingen (art. 68) en de verboden handelingen (art. 69) staan in `H02/Samenstelling.lean`,
bezoldiging en nevenfuncties (art. 66 en 67) grotendeels in `H03/Wethouders.lean`, kennisgeving aan de raad (art. 81) in
`H03/Vergadering.lean`. De bevoegdheden van de burgemeester staan in hoofdstuk XI.
-/

namespace Wetgeving.Gemeentewet

/-! ## Art. 61–61c en 63: benoeming, herbenoeming en ontslag -/

/-- Art. 61 lid 1 en 61a lid 1: het einde van een (her)benoeming voor zes jaar: de eerste dag waarop zij niet meer geldt. -/
@[artikel "61" 1, artikel "61a" 1]
def ambtstermijnBurgemeester (ingang : Dag) : Dag := Kalender.jarenLater ingang 6

/-- Art. 61 lid 2–4: de stappen voor een aanbeveling, in volgorde. -/
@[artikel "61" 2, artikel "61" 3, artikel "61" 4]
inductive Benoemingsstap where
  /-- Lid 2: het college geeft wensen en bedenkingen over de eisen. -/
  | collegeOverEisen
  /-- Lid 2: de raad overlegt met de commissaris over de eisen. -/
  | overlegMetCommissaris
  /-- Lid 3: de raad stelt uit zijn midden een vertrouwenscommissie in. -/
  | vertrouwenscommissie
  /-- Lid 3: de commissaris geeft een opgave van de sollicitanten met zijn oordeel. -/
  | opgaveSollicitanten
  /-- Lid 4: de commissie brengt verslag uit aan raad en commissaris. -/
  | verslag
  /-- Lid 5. -/
  | aanbeveling
  deriving DecidableEq, Repr

@[inherit_doc Benoemingsstap, artikel "61" 2, artikel "61" 3, artikel "61" 4]
def Benoemingsstap.volgorde : List Benoemingsstap :=
  [.collegeOverEisen, .overlegMetCommissaris, .vertrouwenscommissie, .opgaveSollicitanten, .verslag, .aanbeveling]

/-- Art. 61 lid 3: welke kandidaten de vertrouwenscommissie mag beoordelen: ieder die solliciteerde. Vindt de commissaris iemand niet in
beginsel geschikt, dan meldt de commissie hem dat onverwijld. -/
@[artikel "61" 3]
def art61_lid3_magBeoordelen (gesolliciteerd geschiktVolgensCommissaris gemeldAanCommissaris : Bool) : Bool :=
  gesolliciteerd && (geschiktVolgensCommissaris || gemeldAanCommissaris)

/-- De aanbeveling voor de benoeming (art. 61 lid 5–7). -/
@[artikel "61" 5]
structure Aanbeveling where
  personen : Nat
  /-- Lid 6: de raad motiveert dat het geval bijzonder is. -/
  bijzonderGevalGemotiveerd : Bool := false
  /-- Lid 6: de minister vindt het geval ook bijzonder. -/
  ministerVindtBijzonder : Bool := false
  deriving DecidableEq, Repr

/-- Art. 61 lid 5: de laatste dag voor de aanbeveling: vier maanden nadat gesolliciteerd kon worden. -/
@[artikel "61" 5]
def art61_lid5_uiterlijk (gelegenheidSollicitatie : Dag) : Option Dag :=
  AlgemeneTermijnenwet.einddag gelegenheidSollicitatie (.maanden 4)

/-- Art. 61 lid 5 en 6: let de minister op deze aanbeveling? Twee personen, of één in een bijzonder geval. -/
@[artikel "61" 5, artikel "61" 6]
def Aanbeveling.telt (a : Aanbeveling) : Bool :=
  a.personen == 2 || (a.personen == 1 && a.bijzonderGevalGemotiveerd && a.ministerVindtBijzonder)

/-- **De raad kan de minister niet met één naam binden.** Hoe goed hij het bijzondere geval ook motiveert, een enkelvoudige aanbeveling telt
alleen als de minister het geval ook bijzonder vindt. Bij twee namen heeft hij dat oordeel niet. -/
theorem Aanbeveling.eenNaam (motivering minister : Bool) :
    (Aanbeveling.mk 1 motivering minister).telt = (motivering && minister) ∧ (Aanbeveling.mk 2 motivering minister).telt = true := by
  cases motivering <;> cases minister <;> decide

/-- Art. 61 lid 7, 61a lid 6 en 61b lid 7: mag de minister van de aanbeveling afwijken? Bij benoeming alleen op zwaarwegende gronden en
gemotiveerd; bij herbenoeming en ontslag ook op gronden uit het advies van de commissaris. -/
@[artikel "61" 7, artikel "61a" 5, artikel "61a" 6, artikel "61b" 6, artikel "61b" 7]
def ministerMagAfwijken (eersteBenoeming zwaarwegend uitAdviesCommissaris gemotiveerd : Bool) : Bool :=
  if eersteBenoeming then zwaarwegend && gemotiveerd else zwaarwegend || uitAdviesCommissaris

/-- Art. 61 lid 8: welke fiscale gegevens de minister krijgt: vergrijp- en verzuimboeten en strafbeschikkingen, ook als de termijn om ze
op te leggen al voorbij was toen de feiten bleken. -/
@[artikel "61" 8]
def art61_lid8_verstrekken (boeteOfStrafbeschikking opgelegd hadGekundMaarTermijnVerstreken : Bool) : Bool :=
  boeteOfStrafbeschikking && (opgelegd || hadGekundMaarTermijnVerstreken)

vereist AlgemeneWetInzakeRijksbelastingen art "76" voor art61_lid8_verstrekken omdat "de fiscale strafbeschikking"

/-- Art. 61a lid 2: de uiterste dag voor de aanbeveling over herbenoeming: vier maanden voor de eerste dag van de maand van ingang. -/
@[artikel "61a" 2]
def art61a_lid2_uiterlijk (ingang : Datum) : Datum :=
  if 4 < ingang.maand then ⟨ingang.jaar, ingang.maand - 4, 1⟩ else ⟨ingang.jaar - 1, ingang.maand + 8, 1⟩

example : art61a_lid2_uiterlijk ⟨2024, 9, 15⟩ = ⟨2024, 5, 1⟩ ∧ art61a_lid2_uiterlijk ⟨2024, 2, 1⟩ = ⟨2023, 10, 1⟩ := by decide

/-- Art. 61a lid 3 en 4: eerst overleg met de commissaris, dan een vertrouwenscommissie, dan pas de aanbeveling. -/
@[artikel "61a" 3, artikel "61a" 4]
def art61a_voorbereid (overlegCommissaris vertrouwenscommissie : Bool) : Bool := overlegCommissaris && vertrouwenscommissie

/-- Een aanbeveling tot ontslag wegens een verstoorde verhouding (art. 61b lid 2–5). -/
@[artikel "61b" 2]
structure Ontslagaanbeveling where
  /-- Lid 3: overleg met de commissaris vóór de verklaring. -/
  overlegVooraf : Bool
  /-- Lid 4: de dag waarop de raad de verhouding verstoord verklaarde. -/
  verklaring : Dag
  /-- De dag waarop de raad de aanbeveling behandelt en vaststelt. -/
  behandeling : Dag
  /-- Lid 5: uren tussen bezorging van de oproeping en de aanvang. -/
  urenVooraf : Nat
  /-- Lid 5: de oproeping noemt het voorstel. -/
  vermeldVoorstel : Bool
  deriving DecidableEq, Repr

/-- Art. 61b lid 2–5: is de aanbeveling goed tot stand gekomen? Ten minste twee weken en ten hoogste drie maanden na de verklaring. -/
@[artikel "61b" 2, artikel "61b" 3, artikel "61b" 4, artikel "61b" 5]
def Ontslagaanbeveling.inOrde (a : Ontslagaanbeveling) : Bool :=
  a.overlegVooraf && decide (a.verklaring + weken 2 ≤ a.behandeling) &&
    decide (a.behandeling ≤ Kalender.maandenLater a.verklaring 3) && decide (48 ≤ a.urenVooraf) && a.vermeldVoorstel

/-- Overhaast ontslag kan niet: de raad moet twee keer besluiten, op verschillende dagen. -/
theorem Ontslagaanbeveling.nietInEenVergadering (a : Ontslagaanbeveling) (h : a.inOrde = true) : a.verklaring < a.behandeling := by
  simp only [inOrde, Bool.and_eq_true, decide_eq_true_eq] at h
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) h.1.1.1.2

/-- Art. 61b lid 1: de Kroon kan de burgemeester "te allen tijde" ontslaan. Een aanbeveling van de raad is daar niet voor nodig. -/
@[artikel "61b" 1]
def art61b_lid1_kanOntslaan (_aanbevelingRaad : Option Ontslagaanbeveling) (voordrachtMinister : Bool) : Bool := voordrachtMinister

/-- De stukken en beraadslagingen rond benoeming, herbenoeming en ontslag (art. 61c). -/
@[artikel "61c"]
inductive Art61c_Stuk where
  /-- Beraadslagingen, het aparte verslag daarvan en de stukken van en naar de raad. -/
  | beraadslagingOfStuk
  /-- De aanbeveling voor de benoeming (art. 61 lid 5); `plaats` is de plaats van de persoon, vanaf 1. -/
  | benoeming (plaats : Nat)
  /-- De enkelvoudige aanbeveling (art. 61 lid 6). -/
  | enkelvoudigeBenoeming
  | herbenoeming | ontslag
  deriving DecidableEq, Repr

/-- Art. 61c: is dit openbaar? Van de aanbeveling voor de benoeming alleen de eerste naam. -/
@[artikel "61c" 1, artikel "61c" 2, artikel "61c" 3]
def Art61c_Stuk.openbaar : Art61c_Stuk → Bool
  | .beraadslagingOfStuk => false
  | .benoeming p => p == 1
  | _ => true

/-- Art. 63: alleen een Nederlander kan burgemeester worden. Voor een wethouder geldt die eis niet (art. 36a met art. 10). -/
@[artikel "63"]
def art63_benoembaar (nederlander : Bool) : Bool := nederlander

/-- Art. 64: burgemeester in meer gemeenten, als die bij de benoeming samen niet meer dan 10.000 inwoners hebben. -/
@[artikel "64"]
def art64_toegestaan (inwonersPerGemeente : List Nat) : Bool :=
  decide (inwonersPerGemeente.length ≤ 1) || decide (inwonersPerGemeente.sum ≤ 10000)

/-- Twee gemeenten van 5.000 mag, van 5.000 en 5.001 niet. Eén grote gemeente mag altijd. -/
example : art64_toegestaan [5000, 5000] = true ∧ art64_toegestaan [5000, 5001] = false ∧ art64_toegestaan [900000] = true := by
  decide

/-! ## Art. 62: schorsing -/

/-- Wat de burgemeester buiten functie houdt (art. 62). -/
@[artikel "62"]
structure Buitenfunctiestelling where
  /-- Lid 2: de dag waarop de minister bepaalde dat hij zijn functie niet uitoefent. -/
  doorMinister : Option Dag := none
  /-- De dag van het koninklijk besluit over de schorsing, en of hij is geschorst. -/
  omtrentSchorsing : Option (Dag × Bool) := none
  deriving DecidableEq, Repr

/-- Art. 62: is de burgemeester op deze dag buiten functie? Het besluit van de minister vervalt als er niet binnen een maand een besluit
over de schorsing is. Dat besluit neemt daarna zijn plaats in. -/
@[artikel "62" 1, artikel "62" 2, artikel "62" 3]
def Buitenfunctiestelling.geldt (b : Buitenfunctiestelling) (dag : Dag) : Bool :=
  match b.omtrentSchorsing.filter (·.1 ≤ dag) with
  | some (_, geschorst) => geschorst
  | none => b.doorMinister.any fun m => decide (m ≤ dag) && decide (dag ≤ Kalender.maandenLater m 1)

/-- Laat de Kroon niets horen, dan is de burgemeester na een maand weer in functie. -/
theorem Buitenfunctiestelling.vervalt (m d : Dag) (h : Kalender.maandenLater m 1 < d) :
    ({ doorMinister := some m } : Buitenfunctiestelling).geldt d = false := by
  have : ¬ d ≤ Kalender.maandenLater m 1 := Nat.not_le_of_lt h
  simp [geldt, this]

/-! ## Art. 66 lid 8 en 70–73: rechtspositie, woonplaats en afwezigheid -/

/-- Art. 66 lid 8: beslag, verrekening en korting (art. 44a–44j) gelden voor de burgemeester net zo. -/
@[artikel "66" 8]
abbrev BezoldigingBurgemeester := Bezoldiging

/-- Art. 67: de regels over nevenfuncties. Anders dan bij de wethouder (art. 41b) hoeft een functie uit hoofde van het ambt niet te
worden gemeld of openbaar gemaakt. -/
@[artikel "67" 1, artikel "67" 2, artikel "67" 3]
def Nevenfunctie.burgemeesterInOrde (n : Nevenfunctie) : Bool :=
  !n.ongewenst && (n.ambtshalve || (n.gemeld && n.openbaar && n.inkomstenOpenbaar))

/-- Buiten de ambtshalve functies geldt voor een burgemeester en een voltijdse wethouder hetzelfde. -/
theorem Nevenfunctie.gelijkVoorVoltijdsWethouder (n : Nevenfunctie) (h : n.ambtshalve = false) :
    n.burgemeesterInOrde = n.wethouderInOrde false := by
  simp [burgemeesterInOrde, wethouderInOrde, h, Bool.and_assoc]

/-- Art. 70: het ambt ontheft van wettelijke verplichtingen tot persoonlijke diensten. -/
@[artikel "70"]
def art70_moetDienstVerrichten (wettelijkePersoonlijkeDienst isBurgemeester : Bool) : Bool :=
  wettelijkePersoonlijkeDienst && !isBurgemeester

/-- Een ontheffing van de woonplicht (art. 71 lid 2 en 3). -/
@[artikel "71" 2, artikel "71" 3]
structure Woonplichtontheffing where
  vanaf : Dag
  /-- Lid 2: hoogstens een jaar, door de raad; in maanden. -/
  doorRaad : Nat
  /-- Lid 3: verlengingen door de commissaris, in bijzondere gevallen en na het horen van de raad; in maanden. -/
  verlengingen : List Nat := []
  deriving DecidableEq, Repr

/-- Art. 71 lid 2 en 3: is de ontheffing toegestaan? -/
@[artikel "71" 2, artikel "71" 3]
def Woonplichtontheffing.toegestaan (o : Woonplichtontheffing) : Bool :=
  decide (o.doorRaad ≤ 12) && decide (o.verlengingen.length ≤ 2) && o.verlengingen.all (fun m => decide (m ≤ 12))

/-- Art. 71 lid 1: de woonplaats is in de gemeente, of in een van zijn gemeenten; anders is ontheffing nodig. -/
@[artikel "71" 1]
def art71_voldaan (woontInEenVanZijnGemeenten : Bool) (o : Option Woonplichtontheffing) (dag : Dag) : Bool :=
  woontInEenVanZijnGemeenten || o.any fun o =>
    o.toegestaan && decide (o.vanaf ≤ dag) && decide (dag < Kalender.maandenLater o.vanaf (o.doorRaad + o.verlengingen.sum))

/-- Langer dan drie jaar buiten de gemeente wonen kan niet. Bij een wethouder staat er geen grens aan het aantal verlengingen
(art. 36a lid 3). -/
theorem Woonplichtontheffing.maximaalDrieJaar (o : Woonplichtontheffing) (h : o.toegestaan = true) :
    o.doorRaad + o.verlengingen.sum ≤ 36 := by
  obtain ⟨v, r, l⟩ := o
  simp only [toegestaan, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  match l, h2, h3 with
  | [], _, _ => exact Nat.le_trans h1 (by decide)
  | [a], _, h3 => simp at h3 ⊢; omega
  | [a, b], _, h3 => simp at h3 ⊢; omega
  | _ :: _ :: _ :: _, h2, _ => simp at h2

/-- Art. 72: mag de burgemeester zolang weg? Meer dan zes weken alleen met toestemming, die er niet komt als het belang van de gemeente
zich verzet. De zes weken worden niet verlengd als de laatste dag een weekend- of feestdag is (lid 2). -/
@[artikel "72" 1, artikel "72" 2]
def art72_magWeg (vertrek terug : Dag) (toestemming belangVerzetZich : Bool) : Bool :=
  decide (terug ≤ vertrek + weken 6) || (toestemming && !belangVerzetZich)

/-- Art. 73 lid 1: de onderwerpen van de rechtspositie die bij of krachtens AMvB worden geregeld, "voor zover dit niet bij de wet is
geschied". Lid 2: de kosten kunnen ten laste van de gemeente komen. -/
@[artikel "73" 1, artikel "73" 2]
inductive Art73_Onderwerp where
  | benoemingSchorsingOntslag | geschiktheid | ziekte | arbeidsbescherming | georganiseerdOverleg | overig
  deriving DecidableEq, Repr

@[inherit_doc Art73_Onderwerp, artikel "73" 1]
def Art73_Onderwerp.amvbNodig (_ : Art73_Onderwerp) (inWetGeregeld : Bool) : Bool := !inWetGeregeld

/-! ## Art. 74 en 76: post en ambtsteken -/

/-- Art. 74 lid 2: moet de burgemeester de ontvangst van een stuk aan de raad in de volgende vergadering melden? Hij opent alle stukken aan
raad en college (lid 1). -/
@[artikel "74" 1, artikel "74" 2]
def art74_moetMelden (gerichtAan : Orgaan) (terstondAanDeOrde : Bool) : Bool := gerichtAan == .raad && !terstondAanDeOrde

/-- Art. 76: de onderscheidingstekenen en wanneer hij ze draagt, staan in een koninklijk besluit; de gemeente gaat er niet over. -/
@[artikel "76"]
inductive Art76_Regelgever where
  | kroon
  deriving DecidableEq, Repr

/-! ## Art. 77–80: waarneming -/

/-- Een raadslid, voor de volgorde van waarneming. `P` is het type van de personen. -/
@[artikel "77"]
structure Art77_Raadslid (P : Type) where
  persoon : P
  /-- Hoe lang hij zitting heeft, in dagen. De wet zegt niet of onderbroken periodes samen tellen; dat is invoer. -/
  zittingsduur : Nat
  geboren : Nat
  deriving DecidableEq, Repr

/-- Art. 77: gaat `a` voor `b`? Langst zittend, en bij gelijke duur de oudste in jaren. -/
@[artikel "77" 1, artikel "77" 2]
def art77_gaatVoor {P : Type} (a b : Art77_Raadslid P) : Bool :=
  decide (b.zittingsduur < a.zittingsduur) || (a.zittingsduur == b.zittingsduur && decide (a.geboren ≤ b.geboren))

/-- Art. 77: het raadslid dat zonder aanwijzing waarneemt. -/
@[artikel "77" 1, artikel "77" 2]
def art77_aangewezenLid {P : Type} : List (Art77_Raadslid P) → Option (Art77_Raadslid P)
  | [] => none
  | a :: l => match art77_aangewezenLid l with
    | none => some a
    | some b => some (if art77_gaatVoor a b then a else b)

/-- De regel wijst altijd iemand aan zolang er raadsleden zijn, en niemand zit langer dan die persoon. -/
theorem art77_langstzittend {P : Type} (l : List (Art77_Raadslid P)) (a : Art77_Raadslid P)
    (h : art77_aangewezenLid l = some a) : a ∈ l ∧ ∀ b ∈ l, art77_gaatVoor a b = true := by
  induction l generalizing a with
  | nil => simp [art77_aangewezenLid] at h
  | cons c l ih =>
    simp only [art77_aangewezenLid] at h
    cases hl : art77_aangewezenLid l with
    | none =>
      rw [hl] at h
      have hn : l = [] := by
        cases l with
        | nil => rfl
        | cons d l => simp only [art77_aangewezenLid] at hl; split at hl <;> simp at hl
      simp at h; subst h; subst hn
      simp [art77_gaatVoor]
    | some b =>
      rw [hl] at h
      obtain ⟨hb, hall⟩ := ih b hl
      simp only [Option.some.injEq] at h
      by_cases hc : art77_gaatVoor c b = true
      · simp only [hc, ite_true] at h; subst h
        refine ⟨List.mem_cons_self .., fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · simp [art77_gaatVoor]
        · have h1 := hall x hx
          simp only [art77_gaatVoor, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc h1 ⊢
          omega
      · rw [Bool.not_eq_true] at hc; simp only [hc, Bool.false_eq_true, ite_false] at h; subst h
        refine ⟨List.mem_cons_of_mem _ hb, fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · rw [← Bool.not_eq_true] at hc
          simp only [art77_gaatVoor, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc ⊢
          omega
        · exact hall x hx

/-- Wie het ambt van burgemeester waarneemt (art. 77 en 78). -/
@[artikel "77", artikel "78"]
inductive Waarnemer (P : Type) where
  | wethouder (w : P)
  | raadslid (r : P)
  /-- Art. 78: door de commissaris van de Koning aangewezen. -/
  | doorCommissaris (p : P)
  deriving DecidableEq, Repr

/-- De feiten bij verhindering of ontstentenis van de burgemeester. -/
structure Waarneming (P : Type) where
  /-- Art. 78: de commissaris voorziet, omdat hij het in het belang van de gemeente nodig vindt. -/
  commissaris : Option P := none
  /-- De wethouder die het college aanwijst; `none` als alle wethouders verhinderd zijn. -/
  aangewezenWethouder : Option P
  /-- Het lid dat de raad in plaats van het langstzittende lid aanwijst. -/
  aangewezenDoorRaad : Option P := none
  raad : List (Art77_Raadslid P)

/-- Het raadslid dat in aanmerking komt: het lid dat de raad aanwijst, anders het langstzittende. -/
@[artikel "77" 1, artikel "77" 2]
def Waarneming.lid {P : Type} (w : Waarneming P) : Option P :=
  w.aangewezenDoorRaad.or ((art77_aangewezenLid w.raad).map (·.persoon))

/-- Art. 77 en 78 lid 1: wie het ambt waarneemt. -/
@[artikel "77" 1, artikel "77" 2, artikel "78" 1]
def Waarneming.ambt {P : Type} (w : Waarneming P) : Option (Waarnemer P) :=
  match w.commissaris, w.aangewezenWethouder with
  | some p, _ => some (.doorCommissaris p)
  | none, some x => some (.wethouder x)
  | none, none => w.lid.map .raadslid

/-- Art. 77 lid 1: het voorzitterschap van de raad gaat niet mee naar de wethouder, maar naar een raadslid. Voorziet de commissaris, dan
neemt die persoon het hele ambt waar, en dus ook het voorzitterschap van art. 9. -/
@[artikel "77" 1, artikel "78" 1]
def Waarneming.voorzitterRaad {P : Type} (w : Waarneming P) : Option P := w.commissaris.or w.lid

/-- Neemt een wethouder waar, dan zit hij de raad niet voor. Dat past bij art. 36b, dat wethouder en raadslid scheidt. -/
example : let w : Waarneming String := { aangewezenWethouder := some "wethouder", raad := [⟨"A", 1000, 50⟩, ⟨"B", 3000, 90⟩, ⟨"C", 3000, 70⟩] }
    w.ambt = some (.wethouder "wethouder") ∧ w.voorzitterRaad = some "C" := by decide

/-- Art. 78 lid 1: de commissaris hoort eerst de raad, tenzij gewichtige redenen zich verzetten. -/
@[artikel "78" 1]
def art78_magVoorzien (belangGemeente raadGehoord gewichtigeRedenen : Bool) : Bool :=
  belangGemeente && (raadGehoord || gewichtigeRedenen)

/-- Art. 78 lid 2: alleen wie door de commissaris is aangewezen legt de eed af, in handen van de commissaris. -/
@[artikel "78" 2]
def Waarnemer.legtEedAf {P : Type} : Waarnemer P → Option Eedafnemer
  | .doorCommissaris _ => some .commissarisVanDeKoning
  | _ => none

/-- Art. 79: de vergoeding van de waarnemer komt ten laste van de gemeente, volgens regels bij of krachtens AMvB. -/
@[artikel "79"]
def art79_grondslag : Grondwet.Opdracht := ⟨.bijOfKrachtens, true⟩

/-- Art. 80: voor de waarnemer gelden art. 63 (Nederlanderschap), 67, 68 en 69. De woonplicht van art. 71 niet. -/
@[artikel "80"]
def art80_magWaarnemen (nederlander : Bool) (betrekkingen : List Betrekking) : Bool :=
  art63_benoembaar nederlander && betrekkingen.all (fun b => !onverenigbaar .burgemeester b)

/-- Art. 80 en 77 botsen naar de letter: een waarnemend wethouder of raadslid heeft precies een betrekking die art. 68 verbiedt.
Interpretatiekeuze: art. 77 gaat als bijzondere regel voor; art. 80 geldt dan voor zijn andere betrekkingen. -/
theorem art80_botstMetArt77 :
    art80_magWaarnemen true [.wethouder true] = false ∧ art80_magWaarnemen true [.raadslid true] = false := by decide

/-- Art. 81bis: de artikelen waarbij de commissaris volgens een ambtsinstructie van de regering werkt. -/
@[artikel "81bis"]
def art81bis_ambtsinstructie : List String := ["61", "61a", "61b", "65", "69", "71", "72", "78"]

end Wetgeving.Gemeentewet
