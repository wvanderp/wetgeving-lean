import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.CurateleEnGezag
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Verwantschap

/-!
# Burgerlijk Wetboek Boek 1, titel 5, afdeling 1: wie met wie mag trouwen (art. 1:30–1:42)

Bron: BWBR0002656, toestand 5 juli 2025 (`BWBR0002656_2025-07-05_0.xml`).
<https://wetten.overheid.nl/BWBR0002656/2025-07-05>

`Huwelijksvoornemen.beletselen` geeft alle beletselen die op een dag bestaan. Stuiting, voltrekking en nietigverklaring rekenen daarmee verder.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Een van beide aanstaande echtgenoten of partners. -/
inductive Huwelijkspartij where
  | een
  | ander
  deriving DecidableEq, Repr

/-- De band waardoor iemand al aan een ander is verbonden. -/
@[artikel "1:33", artikel "1:42", artikel "1:52", artikel "1:69" 2]
inductive Bandsoort where
  | huwelijk
  | partnerschap
  deriving DecidableEq, Repr

/-- Hoe twee mensen met elkaar zijn getrouwd. -/
@[artikel "1:30" 2]
inductive Huwelijksvorm where
  /-- Ten overstaan van de ambtenaar van de burgerlijke stand. -/
  | burgerlijk
  /-- Alleen voor een kerk of een andere levensbeschouwing. -/
  | alleenReligieus
  deriving DecidableEq, Repr

/-- Art. 1:30 lid 2: "De wet beschouwt het huwelijk alleen in zijn burgerlijke betrekkingen." Een huwelijk dat alleen religieus is, is voor de wet geen huwelijk. -/
@[artikel "1:30" 2]
def Huwelijksvorm.teltVoorDeWet : Huwelijksvorm → Bool
  | .burgerlijk => true
  | .alleenReligieus => false

/-- Een toestemming van de kantonrechter voor een huwelijk van iemand die onder curatele staat. -/
@[artikel "1:37" 2, artikel "1:38", artikel "1:39" 1, artikel "1:39" 2]
structure Rechterstoestemming where
  beschikking : Dag
  /-- Art. 1:37 lid 2: gegeven "op verzoek van de onder curatele gestelde". -/
  opVerzoekVanCurandus : Bool := true
  /-- Art. 1:39 lid 2: de dag waarop wie in beroep ging, dat bij deurwaardersexploot had laten aanzeggen aan alle ambtenaren die het huwelijk kunnen voltrekken. -/
  aangezegdOp : Option Dag := none
  /-- De dag waarop het gerechtshof de beschikking vernietigde. -/
  vernietigdOp : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 1:39 lid 1: de laatste dag van de beroepstermijn van veertien dagen. -/
@[artikel "1:39" 1]
def art1_39_beroepTot (beschikking : Dag) : Option Dag := AlgemeneTermijnenwet.einddag beschikking (.dagen 14)

/-- Art. 1:39 lid 1: kan de toestemming op deze dag worden gebruikt? Gedurende de beroepstermijn "kan [...] de beschikking niet worden ten uitvoer gelegd". Na een vernietiging is er geen
toestemming meer. -/
@[artikel "1:39" 1]
def Rechterstoestemming.werkt (t : Rechterstoestemming) (op : Dag) : Bool :=
  (art1_39_beroepTot t.beschikking).any (· < op) && t.vernietigdOp.all (op < ·)

/-- De verklaring van een aanstaande echtgenoot die in de derde of vierde graad verwant is aan de ander. -/
@[artikel "1:41a"]
structure Toestemmingsverklaring where
  beedigd : Bool := true
  bijAmbtenaarBurgerlijkeStand : Bool := true
  /-- Zij houdt in dat hij zijn "vrije toestemming tot het huwelijk" geeft. -/
  geeftVrijeToestemming : Bool := true
  deriving DecidableEq, Repr

/-- Art. 1:41a: voldoet de verklaring? -/
@[artikel "1:41a"]
def Toestemmingsverklaring.voldoet (v : Toestemmingsverklaring) : Bool := v.beedigd && v.bijAmbtenaarBurgerlijkeStand && v.geeftVrijeToestemming

/-- Een aanstaande echtgenoot. -/
@[artikel "1:31", artikel "1:32", artikel "1:33", artikel "1:37" 1, artikel "1:38", artikel "1:42"]
structure Aanstaande where
  geboren : Datum
  vrouw : Bool := true
  /-- Art. 1:32: door een stoornis niet in staat zijn wil te bepalen of de betekenis van zijn verklaring te begrijpen. -/
  stoornis : Bool := false
  /-- De huwelijken waarin hij nu met een ander is verbonden. -/
  huwelijken : List Huwelijksvorm := []
  /-- Art. 1:42: heeft een geregistreerd partnerschap. Een omzetting (art. 1:80g) is geen nieuw huwelijk naast het partnerschap. -/
  partnerschap : Bool := false
  /-- Onder curatele, met de grond. -/
  curatele : Option Art1_378_Grond := none
  toestemmingCurator : Bool := false
  toestemmingKantonrechter : Option Rechterstoestemming := none
  /-- Art. 1:41a: zijn eigen verklaring. -/
  verklaring41a : Option Toestemmingsverklaring := none
  deriving DecidableEq, Repr

/-- Art. 1:33 met 1:30 lid 2: al getrouwd, voor zover de wet het huwelijk kent. -/
@[artikel "1:33", artikel "1:30" 2]
def Aanstaande.gehuwd (a : Aanstaande) : Bool := a.huwelijken.any (·.teltVoorDeWet)

/-- De beletselen van art. 1:31–1:42. -/
inductive Huwelijksbeletsel where
  | leeftijd
  | stoornis
  | alGehuwd
  | toestemmingCurateleDrankOfDrugs
  | toestemmingCurateleToestand
  /-- Art. 1:41: rechte lijn, broer of zus. -/
  | naasteVerwant
  /-- Art. 1:41a: derde of vierde graad in de zijlijn, zonder beëdigde verklaringen. -/
  | verreVerwant
  | alGeregistreerd
  deriving DecidableEq, Repr

/-- Art. 1:31: achttien jaar. De tekst zegt "een man en een vrouw". `letterlijk` past de eis alleen toe op een paar van verschillend geslacht; dan zou er voor een
paar van gelijk geslacht, dat volgens art. 1:30 ook mag trouwen, geen leeftijd gelden. Het model leest de eis voor iedereen. -/
@[artikel "1:31"]
def art1_31_leeftijd (a b : Aanstaande) (op : Datum) (letterlijk : Bool := false) : Bool :=
  (a.geboren.leeftijdBereikt op 18 && b.geboren.leeftijdBereikt op 18) || (letterlijk && a.vrouw == b.vrouw)

/-- **Letterlijk gelezen stelt de wet geen leeftijd aan twee vrouwen of twee mannen.** Bij de openstelling van het huwelijk in 2001 is art. 1:31 niet
aangepast. -/
theorem art1_31_letterlijk (a b : Aanstaande) (h : a.vrouw = b.vrouw) (op : Datum) : art1_31_leeftijd a b op true = true := by
  simp [art1_31_leeftijd, h]

/-- **Zij kunnen trouwen vanaf de achttiende verjaardag van de jongste**, wie van beiden dat ook is. Ook voor twee vrouwen geldt dat, in de gekozen lezing. -/
theorem art1_31_jongsteAchttien :
    let mag (a b op : Datum) := art1_31_leeftijd { geboren := a } { geboren := b } op
    mag ⟨2006, 2, 9⟩ ⟨2006, 5, 1⟩ ⟨2024, 4, 30⟩ = false ∧ mag ⟨2006, 5, 1⟩ ⟨2006, 2, 9⟩ ⟨2024, 4, 30⟩ = false ∧
      mag ⟨2006, 2, 9⟩ ⟨2006, 5, 1⟩ ⟨2024, 5, 1⟩ = true ∧ mag ⟨2006, 5, 1⟩ ⟨2006, 2, 9⟩ ⟨2024, 5, 1⟩ = true := by decide +kernel

/-- Art. 1:37 en 1:38: het beletsel uit de curatele. Bij drank- of drugsmisbruik moet de curator instemmen; de kantonrechter kan dat "op verzoek van de onder curatele gestelde" vervangen (art.
1:37 lid 2). Bij een lichamelijke of geestelijke toestand kan alleen de kantonrechter toestemmen, en zegt de wet niet wie erom vraagt. -/
@[artikel "1:37" 1, artikel "1:37" 2, artikel "1:38"]
def Aanstaande.curatelebeletsel (a : Aanstaande) (op : Dag) : List Huwelijksbeletsel :=
  match a.curatele with
  | none => []
  | some .drankOfDrugs =>
      if a.toestemmingCurator || a.toestemmingKantonrechter.any (fun t => t.opVerzoekVanCurandus && t.werkt op) then [] else [.toestemmingCurateleDrankOfDrugs]
  | some .toestand => if a.toestemmingKantonrechter.any (·.werkt op) then [] else [.toestemmingCurateleToestand]

/-- **De kantonrechter vervangt de toestemming van de curator alleen als de onder curatele gestelde daar zelf om vroeg**, niet op verzoek van de ander. Bij art. 1:38 helpt de curator niet. -/
theorem art1_37_lid2_eigenVerzoek (a : Aanstaande) (t : Rechterstoestemming) (op : Dag) (hc : a.toestemmingCurator = false) (ht : a.toestemmingKantonrechter = some t)
    (h : t.opVerzoekVanCurandus = false) (w : t.werkt op = true) :
    { a with curatele := some .drankOfDrugs }.curatelebeletsel op = [.toestemmingCurateleDrankOfDrugs] ∧
      { a with curatele := some .toestand }.curatelebeletsel op = [] ∧
      { a with curatele := some .toestand, toestemmingCurator := true, toestemmingKantonrechter := none }.curatelebeletsel op = [.toestemmingCurateleToestand] := by
  simp [Aanstaande.curatelebeletsel, hc, ht, h, w]

/-- **Tijdens de beroepstermijn helpt de toestemming van de kantonrechter nog niet**: tot en met de laatste dag blijft het beletsel bestaan. -/
theorem art1_39_lid1_wachten (a : Aanstaande) (t : Rechterstoestemming) (laatste op : Dag) (hc : a.toestemmingCurator = false) (ht : a.toestemmingKantonrechter = some t)
    (hl : art1_39_beroepTot t.beschikking = some laatste) (h : op ≤ laatste) (g : Art1_378_Grond) :
    { a with curatele := some g }.curatelebeletsel op ≠ [] := by
  have w : t.werkt op = false := by simp [Rechterstoestemming.werkt, hl, Nat.not_lt.2 h]
  cases g <;> simp [Aanstaande.curatelebeletsel, hc, ht, w]

/-- **Toestemming van 1 maart 2024: trouwen kan vanaf 16 maart.** Vernietigt het gerechtshof haar op 20 maart, dan is dat vanaf die dag voorbij. -/
theorem art1_39_lid1_dagen :
    let t : Rechterstoestemming := { beschikking := Datum.nr ⟨2024, 3, 1⟩, vernietigdOp := some (Datum.nr ⟨2024, 3, 20⟩) }
    [5, 15, 16, 19, 20].map (fun d => t.werkt (Datum.nr ⟨2024, 3, d⟩)) = [false, false, true, true, false] := by decide +kernel

/-- Een bloedverwantschap tussen de aanstaande echtgenoten. Zij kunnen er meer dan een hebben: "hetzij van nature hetzij familierechtelijk". -/
@[artikel "1:41" 1, artikel "1:41" 2, artikel "1:41a"]
structure Huwelijksverwantschap where
  weg : Verwantschap
  /-- Art. 1:41 lid 2: deze band bestaat alleen door adoptie. -/
  doorAdoptie : Bool := false
  deriving DecidableEq, Repr

/-- De banden van nature: uit geboorte, of alleen biologisch. Is een erkenner ook de verwekker, neem dan beide banden op. -/
@[artikel "1:41" 1]
def Stamboom.vanNature (s : Stamboom) : Stamboom := s.filter fun b => b.grond == .geboorte || b.grond == .alleenBiologisch

/-- Art. 1:41 en 1:41a: de verwantschappen die uit een stamboom volgen: de naaste familierechtelijke, de naaste familierechtelijke zonder adoptie, en de naaste van nature. -/
@[artikel "1:41" 1, artikel "1:41a"]
def Stamboom.huwelijksverwantschappen (s : Stamboom) (a b : Nat) : List Huwelijksverwantschap :=
  let zonderAdoptie := Stamboom.verwantschap (s.filter (·.grond != .adoptie)) a b
  ((s.verwantschap a b).map fun w => { weg := w, doorAdoptie := zonderAdoptie != some w }).toList ++ (zonderAdoptie.map ({ weg := · })).toList ++
    ((s.vanNature.kortste a b).map ({ weg := · })).toList

/-- Twee mensen die op een dag willen trouwen. Art. 1:30 lid 1: het geslacht telt niet. -/
@[artikel "1:30" 1]
structure Huwelijksvoornemen where
  een : Aanstaande
  ander : Aanstaande
  op : Datum
  /-- Al hun verwantschappen (`Stamboom.huwelijksverwantschappen`). -/
  verwantschappen : List Huwelijksverwantschap := []
  /-- Art. 1:41 lid 2: ontheffing van de minister "om gewichtige redenen". -/
  ontheffing : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:41: verboden in de rechte lijn en tussen broers en zussen; alleen voor broers en zussen door adoptie kan ontheffing. -/
@[artikel "1:41" 1, artikel "1:41" 2]
def art1_41_verboden (v : Verwantschap) (alleenDoorAdoptie ontheffing : Bool) : Bool :=
  v.rechteLijn || (v.broerOfZus && !(alleenDoorAdoptie && ontheffing))

/-- Art. 1:41a: verwanten in de derde of vierde graad in de zijlijn, zoals oom en nicht (derde) en neef en nicht of oudoom en achternicht (vierde), alleen als ieder een beëdigde verklaring aflegde. -/
@[artikel "1:41a"]
def art1_41a_verboden (v : Verwantschap) (beedigdeVerklaringen : Bool) : Bool :=
  v.zijlijn && decide (3 ≤ v.graad) && decide (v.graad ≤ 4) && !beedigdeVerklaringen

/-- Zij zijn verwant in de derde of vierde graad in de zijlijn: dan is art. 1:41a van toepassing en verstrekken zij bij de melding een beëdigde verklaring (art. 1:44 lid 1 onder a). -/
@[artikel "1:41a", artikel "1:44" 1]
def Huwelijksvoornemen.verklaringNodig (h : Huwelijksvoornemen) : Bool := h.verwantschappen.any (art1_41a_verboden ·.weg false)

/-- Art. 1:41a: "ieder een beëdigde verklaring". -/
@[artikel "1:41a"]
def Huwelijksvoornemen.beidenVerklaard (h : Huwelijksvoornemen) : Bool := h.een.verklaring41a.any (·.voldoet) && h.ander.verklaring41a.any (·.voldoet)

/-- Alle beletselen tegen dit huwelijk. -/
@[artikel "1:31", artikel "1:32", artikel "1:33", artikel "1:37", artikel "1:38", artikel "1:41", artikel "1:41a", artikel "1:42"]
def Huwelijksvoornemen.beletselen (h : Huwelijksvoornemen) : List Huwelijksbeletsel :=
  (if art1_31_leeftijd h.een h.ander h.op then [] else [.leeftijd]) ++
  (if h.een.stoornis || h.ander.stoornis then [.stoornis] else []) ++
  (if h.een.gehuwd || h.ander.gehuwd then [.alGehuwd] else []) ++
  h.een.curatelebeletsel h.op.nr ++ h.ander.curatelebeletsel h.op.nr ++
  (if h.verwantschappen.any (fun b => art1_41_verboden b.weg b.doorAdoptie h.ontheffing) then [.naasteVerwant] else []) ++
  (if h.verwantschappen.any (art1_41a_verboden ·.weg h.beidenVerklaard) then [.verreVerwant] else []) ++
  (if h.een.partnerschap || h.ander.partnerschap then [.alGeregistreerd] else [])

/-- Zij mogen trouwen. -/
def Huwelijksvoornemen.magTrouwen (h : Huwelijksvoornemen) : Bool := h.beletselen.isEmpty

/-- **Een beletsel bij een van beiden is genoeg**: is een van hen gestoord (art. 1:32), al getrouwd (art. 1:33) of al geregistreerd (art. 1:42), dan mogen zij niet trouwen, ook al is er met de ander
niets aan de hand. -/
theorem art1_32_33_42_eenVanBeiden (h : Huwelijksvoornemen) (a : Aanstaande) (ha : a = h.een ∨ a = h.ander) (k : a.stoornis = true ∨ a.gehuwd = true ∨ a.partnerschap = true) :
    h.magTrouwen = false := by
  rcases ha with rfl | rfl <;> rcases k with k | k | k <;> simp [Huwelijksvoornemen.magTrouwen, Huwelijksvoornemen.beletselen, k]

/-- **Wie alleen voor de kerk is getrouwd, mag nog met een ander trouwen** (art. 1:30 lid 2); wie voor de wet is getrouwd niet. -/
theorem art1_30_lid2_alleenKerkelijk :
    let h (v : Huwelijksvorm) : Huwelijksvoornemen :=
      { een := { geboren := ⟨1990, 1, 1⟩, huwelijken := [v] }, ander := { geboren := ⟨1991, 1, 1⟩ }, op := ⟨2024, 2, 9⟩ }
    (h .alleenReligieus).magTrouwen = true ∧ (h .burgerlijk).beletselen = [.alGehuwd] := by decide +kernel

/-- **Voor één verwantschap gelden art. 1:41 en 1:41a nooit allebei**: zij valt onder het vaste verbod of onder de eis van een verklaring. Een paar met twee verwantschappen kan wel onder allebei
vallen (`art1_41_tweeWegen`). -/
theorem art1_41_41a_gescheiden (v : Verwantschap) (a o b : Bool) (h : art1_41_verboden v a o = true) : art1_41a_verboden v b = false := by
  obtain ⟨x, y⟩ := v
  rcases x with _ | _ | x <;> rcases y with _ | _ | y <;>
    simp_all [art1_41_verboden, art1_41a_verboden, Verwantschap.rechteLijn, Verwantschap.broerOfZus, Verwantschap.zijlijn, Verwantschap.graad]
  all_goals omega

/-- **Wie door zijn oom is geadopteerd en met diens dochter wil trouwen, heeft een ontheffing én twee beëdigde verklaringen nodig**: zij zijn zus en broer door adoptie en van nature neef en nicht.
Persoon 1 is de grootvader, 2 de oom, 3 de vader, 4 de geadopteerde en 5 de dochter van 2. -/
theorem art1_41_tweeWegen :
    let s : Stamboom := [⟨1, 2, .geboorte⟩, ⟨1, 3, .geboorte⟩, ⟨3, 4, .alleenBiologisch⟩, ⟨2, 4, .adoptie⟩, ⟨2, 5, .geboorte⟩]
    let h (ontheffing : Bool) (v : Option Toestemmingsverklaring) : Huwelijksvoornemen :=
      { een := { geboren := ⟨1990, 1, 1⟩, verklaring41a := v }, ander := { geboren := ⟨1991, 1, 1⟩, verklaring41a := v }, op := ⟨2024, 2, 9⟩,
        verwantschappen := s.huwelijksverwantschappen 4 5, ontheffing := ontheffing }
    (h false none).beletselen = [.naasteVerwant, .verreVerwant] ∧ (h true none).beletselen = [.verreVerwant] ∧ (h false (some {})).beletselen = [.naasteVerwant] ∧
      (h true (some {})).beletselen = [] := by decide +kernel

/-- **Een verklaring helpt nooit tussen broer en zus of ouder en kind**, en een ontheffing nooit in de rechte lijn en tussen broer en zus alleen als zij dat door adoptie zijn. -/
theorem art1_41_vast (h : Huwelijksvoornemen) (b : Huwelijksverwantschap) (hb : b ∈ h.verwantschappen)
    (hv : b.weg.rechteLijn = true ∨ b.weg.broerOfZus = true ∧ (b.doorAdoptie = false ∨ h.ontheffing = false)) : h.magTrouwen = false := by
  have hn : h.verwantschappen.any (fun b => art1_41_verboden b.weg b.doorAdoptie h.ontheffing) = true :=
    List.any_eq_true.2 ⟨b, hb, by rcases hv with hr | ⟨hz, ha | ho⟩ <;> simp [art1_41_verboden, *]⟩
  simp [Huwelijksvoornemen.magTrouwen, Huwelijksvoornemen.beletselen, hn]

/-- Vanaf de vijfde graad is er geen verbod meer, zoals tussen een neef en het kind van zijn nicht. -/
theorem art1_41_vijfde (v : Verwantschap) (z : v.zijlijn = true) (g : 5 ≤ v.graad) (b : Bool) :
    art1_41_verboden v false false = false ∧ art1_41a_verboden v b = false := by
  have hr := v.lijnen (by omega)
  have hb : v.broerOfZus = false := by
    cases h : v.broerOfZus with
    | false => rfl
    | true => have := (v.zijlijn_twee z).2 h; omega
  have h4 : ¬ v.graad ≤ 4 := by omega
  simp [art1_41_verboden, art1_41a_verboden, hr, hb, z, h4]

/-- **Een schoonvader mag met zijn schoondochter trouwen**: aanverwantschap is geen beletsel, want art. 1:41 en 1:41a noemen alleen bloedverwantschap. In
`voorbeeldfamilie` is 8 de gewezen partner van 3, een kind van 1. -/
theorem art1_41_aanverwant :
    voorbeeldfamilie.huwelijksverwantschappen 1 8 = [] ∧ aanverwantschap voorbeeldfamilie [{ een := 3, ander := 8, geeindigd := true }] 1 8 = some ⟨0, 1⟩ ∧
      ({ een := { geboren := ⟨1960, 1, 1⟩ }, ander := { geboren := ⟨1985, 1, 1⟩ }, op := ⟨2024, 2, 9⟩,
         verwantschappen := voorbeeldfamilie.huwelijksverwantschappen 1 8 } : Huwelijksvoornemen).magTrouwen = true := by decide +kernel

/-- **Neef en nicht (5 en 6) mogen pas als zij allebei een beëdigde verklaring hebben afgelegd.** Een van beide, of een zonder eed, is niet genoeg. -/
theorem art1_41a_neefEnNicht (v w : Option Toestemmingsverklaring) :
    ({ een := { geboren := ⟨1990, 1, 1⟩, verklaring41a := v }, ander := { geboren := ⟨1991, 1, 1⟩, verklaring41a := w }, op := ⟨2024, 2, 9⟩,
       verwantschappen := voorbeeldfamilie.huwelijksverwantschappen 5 6 } : Huwelijksvoornemen).magTrouwen = true ↔ v = some {} ∧ w = some {} := by
  have e : voorbeeldfamilie.huwelijksverwantschappen 5 6 = [{ weg := ⟨2, 2⟩ }, { weg := ⟨2, 2⟩ }] := by decide +kernel
  rw [e]
  rcases v with _ | ⟨a, b, c⟩ <;> rcases w with _ | ⟨x, y, z⟩
  · decide +kernel
  · revert x y z; decide +kernel
  · revert a b c; decide +kernel
  · revert a b c x y z; decide +kernel

/-- **Ook oom en nicht mogen pas na twee beëdigde verklaringen trouwen**, net als neef en nicht en een oudoom en zijn achternicht. Bij broer en zus helpt een verklaring niet, en vanaf de vijfde graad
is zij niet nodig. -/
theorem art1_41a_derdeEnVierde :
    let h (w : Verwantschap) (v : Option Toestemmingsverklaring) : Huwelijksvoornemen :=
      { een := { geboren := ⟨1980, 1, 1⟩, verklaring41a := v }, ander := { geboren := ⟨1991, 1, 1⟩, verklaring41a := v }, op := ⟨2024, 2, 9⟩, verwantschappen := [{ weg := w }] }
    let graden : List Verwantschap := [⟨1, 1⟩, ⟨1, 2⟩, ⟨2, 1⟩, ⟨2, 2⟩, ⟨1, 3⟩, ⟨2, 3⟩]
    graden.map (fun w => (h w none).beletselen) = [[.naasteVerwant], [.verreVerwant], [.verreVerwant], [.verreVerwant], [.verreVerwant], []] ∧
      graden.map (fun w => (h w (some {})).magTrouwen) = [false, true, true, true, true, true] := by decide +kernel

/-! ## Beroep tegen toestemming (art. 1:39) -/

/-- Art. 1:39 lid 2: wie in beroep gaat, laat dat "binnen de termijn van beroep" bij deurwaardersexploot aanzeggen aan de ambtenaren die het huwelijk kunnen voltrekken. Verzuimt hij dat, dan kan
hij het huwelijk niet meer nietig laten verklaren wegens zijn ontbrekende toestemming, als het gerechtshof de beschikking vernietigt nadat het huwelijk al is voltrokken. -/
@[artikel "1:39" 2]
def Rechterstoestemming.nietigverklaringVerloren (t : Rechterstoestemming) (voltrokken : Dag) : Bool :=
  !t.aangezegdOp.any (fun d => decide (t.beschikking ≤ d) && (art1_39_beroepTot t.beschikking).any (d ≤ ·)) && t.vernietigdOp.any (voltrokken < ·)

/-- **Alleen wie een huwelijk aantast dat met een werkende toestemming is gesloten, kan zijn recht door het verzuim verliezen**: de beschikking is vernietigd, en trouwden zij na de beroepstermijn,
dan gold de toestemming toen nog. Vernietigt het gerechtshof haar op of voor de trouwdag, of helemaal niet, dan doet het verzuim er niet toe. -/
theorem art1_39_lid2_alleenBijWerkendeToestemming (t : Rechterstoestemming) (voltrokken : Dag) (h : t.nietigverklaringVerloren voltrokken = true) :
    t.vernietigdOp.isSome = true ∧ ∀ laatste, art1_39_beroepTot t.beschikking = some laatste → laatste < voltrokken → t.werkt voltrokken = true := by
  cases v : t.vernietigdOp with
  | none => simp [Rechterstoestemming.nietigverklaringVerloren, v] at h
  | some d =>
    simp only [Rechterstoestemming.nietigverklaringVerloren, v, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨rfl, fun l hl k => by simp [Rechterstoestemming.werkt, hl, v, k, h.2]⟩

/-- **Aanzeggen kan van de dag van de beschikking tot en met de veertiende dag erna.** Beschikking van 1 maart 2024, getrouwd in april en vernietigd in mei: een aanzegging op 1 of 15 maart redt het
recht, een op 29 februari of 16 maart niet. -/
theorem art1_39_lid2_aanzegdagen :
    let t (aangezegd : Datum) : Rechterstoestemming := { beschikking := Datum.nr ⟨2024, 3, 1⟩, aangezegdOp := some aangezegd.nr, vernietigdOp := some (Datum.nr ⟨2024, 5, 1⟩) }
    [⟨2024, 2, 29⟩, ⟨2024, 3, 1⟩, ⟨2024, 3, 15⟩, ⟨2024, 3, 16⟩].map (fun d => (t d).nietigverklaringVerloren (Datum.nr ⟨2024, 4, 1⟩)) = [true, false, false, true] := by decide +kernel

end Wetgeving.BurgerlijkWetboek
