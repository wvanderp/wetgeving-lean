import Basis.Terugrekenen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.OntslagBegrippen

/-!
# Burgerlijk Wetboek Boek 7, titel 10, afdeling 9: einde van rechtswege, aanzeggen en stilzwijgend voortzetten (art. 7:667 en 7:668)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Bedragen in centen.

**Lezingen.**
1. *Opzegging die de keten doorbreekt (7:667 lid 4).* Alleen een opzegging in een geval van art. 7:671 lid 1 onder a tot en met h of op grond van art. 40 Faillissementswet. Een opzegging met schriftelijke instemming staat in de aanhef van dat lid en telt niet mee, en een opzegging door de werknemer buiten faillissement ook niet.
2. *Het tijdstip van totstandkoming (7:667 lid 4).* De dag waarop de overeenkomst is gesloten. Andere lezing: de dag waarop het dienstverband inging.
3. *Uiterlijk een maand voordat (7:668 lid 1).* Tussen de aanzegging en het einde moet een hele maand liggen. De overeenkomst eindigt aan het einde van haar laatste dag: bij een contract tot en met 30 juni is 31 mei de uiterste dag. Andere lezing: een maand terug vanaf de laatste dag zelf, dus 30 mei.
   De Algemene termijnenwet geldt niet voor terugrekenen.
4. *De dag waarop de verplichting is ontstaan (7:668 lid 3, ook voor art. 7:686a lid 4 onder e).* Die uiterste dag.
5. *Vanaf een maand na die dag (7:668 lid 3).* De eerste dag nadat de maand om is; dat is de dag na het einde van de overeenkomst.
6. *Naar rato (7:668 lid 3).* Het deel van de maand dat de aanzegging te laat was, in kalenderdagen: bij een contract tot en met 30 juni is elke dag een dertigste. Andere lezing: naar werkdagen.
7. *In het geheel niet en niet tijdig (7:668 lid 3 en 4).* Wie pas informeert als de overeenkomst al voorbij is, heeft het in het geheel niet gedaan. Wie te laat maar voor het einde informeert, is zijn verplichting niet tijdig nagekomen, maar wel nagekomen; lid 4 onder a geldt dan niet. Andere lezing: te laat is voor lid 4 ook niet nagekomen.
8. *Onderdeel a of b niet nagekomen (7:668 lid 4).* Eén van beide is genoeg. Wie aanzegt dat hij niet verdergaat en het contract dan toch laat doorlopen, heeft niets over de voorwaarden gezegd, en dan geldt lid 4 dus ook.
9. *Dezelfde tijd (7:668 lid 4).* Duurde de overeenkomst een heel aantal maanden, dan hetzelfde aantal maanden; anders hetzelfde aantal dagen.
10. *Lid 4 onder b geldt tevens (7:668 lid 5).* De twee voorwaarden van lid 5 komen in de plaats van "zonder tegenspraak". Andere lezing: ook dan moeten partijen zonder tegenspraak doorgaan.
11. *Niet langer verschuldigd (7:668 lid 3).* De hele vergoeding vervalt zodra de werkgever failliet is, ook als zij al eerder verschuldigd was.

**Invoer.** Wat volgens de wet of het gebruik over opzeggen geldt (7:667 lid 2 onder b). Het loon van 7:668 lid 3 en 6 volgt uit een algemene maatregel van bestuur die nog niet in Lean staat.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (maandenEerder)

/-! ## Is opzegging nodig? (art. 7:667 lid 1, 2 en 6) -/

/-- Waarom ook bij een overeenkomst voor bepaalde tijd "voorafgaande opzegging" nodig kan zijn (art. 7:667 lid 2). -/
@[artikel "7:667" 2]
structure Opzegvereiste where
  /-- a: "indien zulks bij schriftelijk aangegane overeenkomst is bepaald". -/
  schriftelijkBepaald : Bool := false
  /-- b: "volgens de wet of het gebruik" behoort opzegging plaats te vinden. -/
  wetOfGebruik : Bool := false
  /-- b: daarvan is "bij schriftelijk aangegane overeenkomst" afgeweken. -/
  schriftelijkAfgeweken : Bool := false
  /-- b: afwijken is hier "geoorloofd". -/
  afwijkenGeoorloofd : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:667 lid 2: is opzegging nodig, hoewel de tijd is verstreken? -/
@[artikel "7:667" 2]
def Opzegvereiste.nodig (v : Opzegvereiste) : Bool := v.schriftelijkBepaald || (v.wetOfGebruik && !(v.schriftelijkAfgeweken && v.afwijkenGeoorloofd))

/-- **Schrijft het gebruik opzegging voor, dan helpt alleen een geoorloofde afspraak op papier.** Staat in het contract zelf dat moet worden opgezegd, dan is dat altijd nodig. -/
theorem art7_667_lid2_gevallen (w a g : Bool) : Opzegvereiste.nodig {} = false ∧ Opzegvereiste.nodig ⟨true, w, a, g⟩ = true ∧ Opzegvereiste.nodig ⟨false, true, false, g⟩ = true ∧
    Opzegvereiste.nodig ⟨false, true, true, false⟩ = true ∧ Opzegvereiste.nodig ⟨false, true, true, true⟩ = false ∧ Opzegvereiste.nodig ⟨false, false, a, g⟩ = false := by
  cases w <;> cases a <;> cases g <;> decide

/-! ## Een beding dat de overeenkomst laat eindigen (art. 7:667 lid 7 en 8) -/

/-- Waarom de arbeidsovereenkomst volgens een beding van rechtswege eindigt. -/
@[artikel "7:667" 4, artikel "7:667" 7, artikel "7:667" 8]
inductive Eindigingsbeding where
  /-- Lid 7: "het in het huwelijk treden van de werknemer". -/
  | huwelijk
  /-- Lid 7: "het aangaan van een geregistreerd partnerschap door de werknemer". -/
  | geregistreerdPartnerschap
  /-- Lid 8. -/
  | zwangerschap
  /-- Lid 8. -/
  | bevalling
  /-- Lid 4: "het bereiken van de pensioengerechtigde leeftijd van de werknemer". -/
  | pensioenleeftijd
  /-- Iets waarover art. 7:667 zwijgt. -/
  | anders
  deriving DecidableEq, Repr

/-- Art. 7:667 lid 7 en 8: hoe dwingend het is. Elk zo'n beding "is nietig", waar het ook in staat. -/
@[artikel "7:667" 7, artikel "7:667" 8]
def Eindigingsbeding.dwang : Eindigingsbeding → Arbeidsdwang
  | .huwelijk | .geregistreerdPartnerschap | .zwangerschap | .bevalling => .dwingend (some .nietig)
  | .pensioenleeftijd | .anders => .regelend

/-- Art. 7:667 lid 7 en 8: eindigt de overeenkomst op dag `op`, nu gebeurt wat het beding noemt? Bij een ander beding zegt art. 7:667 niet dat het ongeldig is; of een andere regel dat wel doet, staat hier niet. -/
@[artikel "7:667" 7, artikel "7:667" 8]
def Eindigingsbeding.eindeOp (b : Eindigingsbeding) (bron : Afspraakbron) (op : Dag) : Option Dag := if b.dwang.beding bron true == .nietig then none else some op

/-- **Trouwen of een kind krijgen kost niemand zijn baan, ook niet als het in de cao staat.** Een pensioenbeding verbiedt art. 7:667 niet. -/
theorem art7_667_lid7_lid8 (bron : Afspraakbron) (op : Dag) : (∀ b ∈ [Eindigingsbeding.huwelijk, .geregistreerdPartnerschap, .zwangerschap, .bevalling], b.eindeOp bron op = none) ∧
    Eindigingsbeding.pensioenleeftijd.eindeOp bron op = some op := by
  cases bron <;> simp [Eindigingsbeding.eindeOp, Eindigingsbeding.dwang, Arbeidsdwang.beding]

/-! ## Bepaalde tijd na onbepaalde tijd (art. 7:667 lid 4 en 5) -/

/-- Hoe een overeenkomst voor onbepaalde tijd is geëindigd (art. 7:667 lid 4). -/
@[artikel "7:667" 4]
inductive OnbepaaldEinde where
  /-- Door de werkgever opgezegd in een geval van art. 7:671 lid 1 onder a tot en met h. -/
  | opgezegd (route : OpzegrouteZonderInstemming)
  /-- Door de werkgever opgezegd met schriftelijke instemming van de werknemer (art. 7:671 lid 1, aanhef). -/
  | opgezegdMetInstemming
  /-- Door de werknemer opgezegd, buiten art. 40 Faillissementswet. -/
  | opgezegdDoorWerknemer
  /-- Opgezegd op grond van art. 40 Faillissementswet, door de curator of door de werknemer. -/
  | opgezegdInFaillissement
  /-- "door ontbinding door de rechter" -/
  | ontbonden
  | wederzijdsGoedvinden
  /-- "op grond van een daartoe strekkend beding" -/
  | beding (b : Eindigingsbeding)
  deriving DecidableEq, Repr

vereist Faillissementswet art "40" voor OnbepaaldEinde omdat "art. 7:667 lid 4: opzegging in faillissement"

/-- Art. 7:667 lid 4, eerste en derde zin: laat deze manier van eindigen toe dat het volgende contract voor bepaalde tijd vanzelf afloopt? -/
@[artikel "7:667" 4]
def OnbepaaldEinde.bevrijdt : OnbepaaldEinde → Bool
  | .opgezegd _ | .opgezegdInFaillissement | .ontbonden | .beding .pensioenleeftijd => true
  | .opgezegdMetInstemming | .opgezegdDoorWerknemer | .wederzijdsGoedvinden | .beding _ => false

/-- Een overeenkomst, met wat ervoor kwam. -/
@[artikel "7:667" 1, artikel "7:667" 2, artikel "7:667" 4, artikel "7:667" 5]
structure Eindegeval where
  dienst : Dienstverband
  vereiste : Opzegvereiste := {}
  /-- De eerdere overeenkomsten voor onbepaalde tijd van dezelfde werknemer, en hoe zij eindigden. Ook een overeenkomst die volgens art. 7:668a als zodanig geldt, hoort hierbij. -/
  eerder : List (Dienstverband × OnbepaaldEinde) := []
  /-- Lid 5: werkgevers die elkaars opvolger zijn. -/
  opvolgers : List (Nat × Nat) := []
  deriving DecidableEq, Repr

/-- Art. 7:667 lid 4 en 5: de overeenkomst voor onbepaalde tijd die door dit contract voor bepaalde tijd is opgevolgd, als daarom opzegging nodig is. Bij meer dan één is dat de eerste in de lijst. -/
@[artikel "7:667" 4, artikel "7:667" 5]
def Eindegeval.onbepaaldeVoorganger (g : Eindegeval) : Option Dienstverband :=
  if g.dienst.bepaaldeTijd then (g.eerder.find? fun (d, e) => !d.bepaaldeTijd && !e.bevrijdt && Opvolgmaat.volgtOp { opvolgers := g.opvolgers } d g.dienst).map (·.1) else none

/-- Art. 7:667 lid 1, 2, 4 en 6: is voor het einde van deze overeenkomst opzegging nodig? -/
@[artikel "7:667" 1, artikel "7:667" 2, artikel "7:667" 4, artikel "7:667" 6]
def Eindegeval.opzeggingNodig (g : Eindegeval) : Bool := !g.dienst.bepaaldeTijd || g.vereiste.nodig || g.onbepaaldeVoorganger.isSome

/-- Art. 7:667 lid 1: de laatste dag van de overeenkomst, als zij van rechtswege eindigt. `none`: zij eindigt niet van rechtswege, zij was al eerder anders geëindigd, of de dag is nog niet bekend. -/
@[artikel "7:667" 1]
def Eindegeval.vanRechtswege (g : Eindegeval) : Option Dag :=
  if g.opzeggingNodig then none else g.dienst.duur.laatste.filter fun e => g.dienst.andersGeeindigd.all (e ≤ ·)

/-- Art. 7:667 lid 4, tweede zin: de dag vanaf wanneer de duur voor de opzegtermijn van art. 7:672 lid 2 telt. -/
@[artikel "7:667" 4]
def Eindegeval.opzegtermijnVanaf (g : Eindegeval) : Dag := (g.onbepaaldeVoorganger.map (·.aangegaan)).getD g.dienst.aangegaan

/-- **Onbepaalde tijd eindigt nooit vanzelf**, wat er ook is afgesproken over opzeggen; een tijdelijk contract wel, tenzij een van de regels opzegging vraagt of het al eerder is geëindigd. -/
theorem art7_667_lid1_lid6 (i e : Dag) (h : i < e) (v : Opzegvereiste) (l : List (Dienstverband × OnbepaaldEinde)) : let d : Dienstverband := { ingang := i, duur := .totEnMet e }
    ({ dienst := { ingang := i }, vereiste := v, eerder := l } : Eindegeval).opzeggingNodig = true ∧ ({ dienst := { ingang := i }, vereiste := v, eerder := l } : Eindegeval).vanRechtswege = none ∧
    ({ dienst := d } : Eindegeval).vanRechtswege = some e ∧ ({ dienst := d, vereiste := { schriftelijkBepaald := true } } : Eindegeval).vanRechtswege = none ∧
    ({ dienst := { d with andersGeeindigd := some i } } : Eindegeval).vanRechtswege = none := by
  simp [Eindegeval.opzeggingNodig, Eindegeval.vanRechtswege, Eindegeval.onbepaaldeVoorganger, Dienstverband.bepaaldeTijd, Opzegvereiste.nodig, Dienstduur.laatste, Option.filter]
  omega

/-- Een vast contract van 2016 tot en met 31 januari 2026, gevolgd door een tijdelijk contract dat ingaat op `ingang` bij werkgever `w`. -/
def voorbeeldVastDanTijdelijk (e : OnbepaaldEinde) (ingang : Datum) (w : Nat) (opvolgers : List (Nat × Nat)) : Eindegeval :=
  { dienst := { ingang := ingang.nr, duur := .totEnMet (Datum.nr ⟨2026, 12, 31⟩), werkgever := w }, opvolgers := opvolgers,
    eerder := [({ ingang := Datum.nr ⟨2016, 3, 1⟩, aangegaan := Datum.nr ⟨2016, 2, 10⟩, andersGeeindigd := some (Datum.nr ⟨2026, 1, 31⟩) }, e)] }

/-- **Een vast contract inruilen voor een tijdelijk contract kost de werknemer zijn bescherming niet.** Spraken zij samen het einde af, zegde hij zelf op of stemde hij met de opzegging in, dan loopt het tijdelijke contract niet vanzelf af, en de opzegtermijn rekent vanaf het sluiten van het vaste contract. Ontbond de rechter, was er toestemming of stopte hij met pensioen volgens een beding, dan loopt het wel vanzelf af. -/
theorem art7_667_lid4_einde (r : OpzegrouteZonderInstemming) : let g (e : OnbepaaldEinde) := voorbeeldVastDanTijdelijk e ⟨2026, 2, 1⟩ 0 []
    (∀ e ∈ [OnbepaaldEinde.opgezegdMetInstemming, .opgezegdDoorWerknemer, .wederzijdsGoedvinden, .beding .anders], (g e).opzeggingNodig = true ∧ (g e).vanRechtswege = none ∧ (g e).opzegtermijnVanaf = Datum.nr ⟨2016, 2, 10⟩) ∧
    (∀ e ∈ [OnbepaaldEinde.opgezegd r, .opgezegdInFaillissement, .ontbonden, .beding .pensioenleeftijd], (g e).opzeggingNodig = false ∧ (g e).vanRechtswege = some (Datum.nr ⟨2026, 12, 31⟩) ∧ (g e).opzegtermijnVanaf = Datum.nr ⟨2026, 2, 1⟩) := by
  cases r <;> decide +kernel

/-- **Ruim een half jaar ertussen verbreekt de band**, en een nieuwe werkgever telt alleen mee als hij de opvolger is. Was het eerste contract ook tijdelijk, dan geldt lid 4 niet. -/
theorem art7_667_lid4_lid5_grenzen : let n (d : Datum) (w : Nat) (o : List (Nat × Nat)) := (voorbeeldVastDanTijdelijk .wederzijdsGoedvinden d w o).opzeggingNodig
    n ⟨2026, 8, 1⟩ 0 [] = true ∧ n ⟨2026, 8, 2⟩ 0 [] = false ∧ n ⟨2026, 2, 1⟩ 1 [] = false ∧ n ⟨2026, 2, 1⟩ 1 [(0, 1)] = true ∧ n ⟨2026, 8, 2⟩ 1 [(0, 1)] = false ∧
    ({ dienst := { ingang := Datum.nr ⟨2026, 2, 1⟩, duur := .totEnMet (Datum.nr ⟨2026, 12, 31⟩) },
       eerder := [({ ingang := Datum.nr ⟨2025, 2, 1⟩, duur := .totEnMet (Datum.nr ⟨2026, 1, 31⟩) }, .wederzijdsGoedvinden)] } : Eindegeval).opzeggingNodig = false := by decide +kernel

/-! ## Tussentijds opzeggen (art. 7:667 lid 3) -/

/-- Art. 7:667 lid 3: kan de overeenkomst worden opgezegd tegen dag `tegen`? Een overeenkomst voor bepaalde tijd "slechts tussentijds … indien voor ieder der partijen dat recht schriftelijk is overeengekomen". Of de opzegging verder rechtsgeldig is, zeggen andere artikelen. -/
@[artikel "7:667" 3]
def Dienstverband.opzegbaarTegen (d : Dienstverband) (tegen : Dag) : Bool :=
  !d.bepaaldeTijd || (d.tussentijds.contains .werkgever && d.tussentijds.contains .werknemer) || d.duur.laatste.any (· ≤ tegen)

/-- **Een recht om eerder op te zeggen dat alleen de werkgever heeft, heeft niemand.** Tegen de laatste dag van het contract is opzeggen niet tussentijds. Een vast contract is altijd opzegbaar. -/
theorem art7_667_lid3_beiden (i e t : Dag) (h : t < e) : let d (wie : List Arbeidspartij) : Dienstverband := { ingang := i, duur := .totEnMet e, tussentijds := wie }
    (d []).opzegbaarTegen t = false ∧ (d [.werkgever]).opzegbaarTegen t = false ∧ (d [.werknemer]).opzegbaarTegen t = false ∧ (d [.werknemer, .werkgever]).opzegbaarTegen t = true ∧
    (d []).opzegbaarTegen e = true ∧ ({ ingang := i } : Dienstverband).opzegbaarTegen t = true := by
  simp [Dienstverband.opzegbaarTegen, Dienstverband.bepaaldeTijd, Dienstduur.laatste]
  omega

/-- **Loopt een contract tot het einde van een project en is dat nog niet in zicht, dan is elke opzegging tussentijds.** -/
theorem art7_667_lid3_project (i t : Dag) (s : Bool) : ({ ingang := i, duur := .nietKalender s none } : Dienstverband).opzegbaarTegen t = false := by
  simp [Dienstverband.opzegbaarTegen, Dienstverband.bepaaldeTijd, Dienstduur.laatste]

/-! ## Aanzeggen (art. 7:668 lid 1 en 2) -/

/-- Art. 7:668 lid 2: is lid 1 niet van toepassing? a: bij het aangaan is schriftelijk een einde zonder kalenderdatum overeengekomen; b: "een periode korter dan zes maanden". -/
@[artikel "7:668" 2]
def art7_668_lid2_uitgezonderd (d : Dienstverband) : Bool := d.voorKorterDan 6 || match d.duur with
  | .nietKalender schriftelijk _ => schriftelijk
  | _ => false

/-- "uiterlijk een maand voordat" een overeenkomst met laatste dag `laatste` eindigt: de laatste dag waarop nog een hele maand resteert. -/
@[artikel "7:668" 1]
def uiterlijkeAanzegdag (laatste : Dag) : Dag := maandenEerder (laatste + 1) 1 - 1

/-- Art. 7:668 lid 1 en 2: de uiterste dag om te informeren, en daarmee de dag waarop de verplichting is ontstaan (lid 3 en art. 7:686a lid 4 onder e). `none`: er is geen verplichting. -/
@[artikel "7:668" 1, artikel "7:668" 2, artikel "7:668" 3]
def Eindegeval.aanzegplichtOp (g : Eindegeval) : Option Dag := if art7_668_lid2_uitgezonderd g.dienst then none else g.vanRechtswege.map uiterlijkeAanzegdag

/-- **Loopt een contract tot en met 30 juni, dan moet de werknemer het uiterlijk op 31 mei weten.** Bij 31 maart is dat 28 februari, in een schrikkeljaar 29 februari, en bij 28 februari is het 31 januari. -/
theorem art7_668_lid1_uiterlijk : let u (d : Datum) := uiterlijkeAanzegdag d.nr
    u ⟨2026, 6, 30⟩ = Datum.nr ⟨2026, 5, 31⟩ ∧ u ⟨2026, 3, 31⟩ = Datum.nr ⟨2026, 2, 28⟩ ∧ u ⟨2028, 3, 31⟩ = Datum.nr ⟨2028, 2, 29⟩ ∧ u ⟨2026, 2, 28⟩ = Datum.nr ⟨2026, 1, 31⟩ ∧
    u ⟨2026, 9, 14⟩ = Datum.nr ⟨2026, 8, 14⟩ ∧ u ⟨2026, 12, 31⟩ = Datum.nr ⟨2026, 11, 30⟩ := by decide +kernel

/-- **Bij een contract van zes maanden moet de werkgever aanzeggen, een dag korter niet.** Is op papier afgesproken dat het tot het einde van een project duurt, dan hoeft het ook niet; was dat mondeling, dan wel. Waar opzegging nodig is, eindigt niets van rechtswege en is er geen aanzegplicht. -/
theorem art7_668_lid2_uitzonderingen : let g (d : Dienstduur) (v : Opzegvereiste) : Eindegeval := { dienst := { ingang := Datum.nr ⟨2026, 1, 1⟩, duur := d }, vereiste := v }
    let eind := Datum.nr ⟨2026, 6, 30⟩; let dag := some (Datum.nr ⟨2026, 5, 31⟩)
    (g (.totEnMet eind) {}).aanzegplichtOp = dag ∧ (g (.totEnMet (eind - 1)) {}).aanzegplichtOp = none ∧ (g (.nietKalender true (some eind)) {}).aanzegplichtOp = none ∧
    (g (.nietKalender false (some eind)) {}).aanzegplichtOp = dag ∧ (g (.totEnMet eind) { schriftelijkBepaald := true }).aanzegplichtOp = none ∧ (g .onbepaald {}).aanzegplichtOp = none := by decide +kernel

/-- Een bericht van de werkgever over het vervolg (art. 7:668 lid 1). -/
@[artikel "7:668" 1]
structure Aanzegging where
  op : Dag
  schriftelijk : Bool := true
  /-- a: of hij de overeenkomst voortzet. `none`: daarover zegt het bericht niets. -/
  voortzetten : Option Bool
  /-- b: het noemt "de voorwaarden waaronder hij de arbeidsovereenkomst wil voortzetten". -/
  voorwaarden : Bool := false
  deriving DecidableEq, Repr

/-- De onderdelen van art. 7:668 lid 1. -/
@[artikel "7:668" 1]
inductive Aanzegonderdeel where
  /-- a: "over het al dan niet voortzetten". -/
  | alDanNiet
  /-- b: "bij voortzetting, over de voorwaarden". -/
  | voorwaarden
  deriving DecidableEq, Repr

/-- Gaat dit bericht schriftelijk over het onderdeel? -/
@[artikel "7:668" 1]
def Aanzegging.over (a : Aanzegging) : Aanzegonderdeel → Bool
  | .alDanNiet => a.schriftelijk && a.voortzetten.isSome
  | .voorwaarden => a.schriftelijk && a.voorwaarden

/-- De eerste dag, tot en met dag `tot`, waarop de werkgever schriftelijk over dit onderdeel informeerde. -/
@[artikel "7:668" 1]
def eersteAanzegging (berichten : List Aanzegging) (o : Aanzegonderdeel) (tot : Dag) : Option Dag := ((berichten.filter fun a => a.over o && decide (a.op ≤ tot)).map (·.op)).min?

/-- Art. 7:668 lid 1: kwam de werkgever zijn verplichting op tijd na? Onderdeel b telt alleen "bij voortzetting". Zonder verplichting is hij niets tekortgeschoten. -/
@[artikel "7:668" 1]
def Eindegeval.tijdigAangezegd (g : Eindegeval) (berichten : List Aanzegging) (wilVoortzetten : Bool) : Bool := match g.aanzegplichtOp with
  | none => true
  | some u => (eersteAanzegging berichten .alDanNiet u).isSome && (!wilVoortzetten || (eersteAanzegging berichten .voorwaarden u).isSome)

/-- Een jaarcontract over 2026. -/
def voorbeeldJaarcontract : Eindegeval := { dienst := { ingang := Datum.nr ⟨2026, 1, 1⟩, duur := .totEnMet (Datum.nr ⟨2026, 12, 31⟩) } }

/-- **Alleen zeggen dat je doorgaat, is niet genoeg: de voorwaarden moeten erbij**, al mag dat in een aparte brief. Mondeling telt niet, en een dag te laat is te laat. -/
theorem art7_668_lid1_inhoud : let u := Datum.nr ⟨2026, 11, 30⟩; let t := voorbeeldJaarcontract.tijdigAangezegd
    t [{ op := u, voortzetten := some false }] false = true ∧ t [{ op := u + 1, voortzetten := some false }] false = false ∧ t [{ op := u, schriftelijk := false, voortzetten := some false }] false = false ∧
    t [{ op := u, voortzetten := some true }] true = false ∧ t [{ op := u, voortzetten := some true, voorwaarden := true }] true = true ∧
    t [{ op := u, voortzetten := some true }, { op := u, voortzetten := none, voorwaarden := true }] true = true ∧ t [{ op := u, voortzetten := none, voorwaarden := true }] true = false ∧
    t [{ op := u, voortzetten := some true }, { op := u, schriftelijk := false, voortzetten := none, voorwaarden := true }] true = false ∧ t [] false = false := by decide +kernel

/-! ## De vergoeding (art. 7:668 lid 3 en 6) -/

/-- Waardoor de vergoeding "niet langer verschuldigd" is (art. 7:668 lid 3, slot). -/
@[artikel "7:668" 3]
inductive Aanzeginsolventie where
  | faillissement | surseance
  /-- "de schuldsaneringsregeling natuurlijke personen" -/
  | schuldsanering
  deriving DecidableEq, Repr

/-- Art. 7:668 lid 3, eerste en tweede zin: de vergoeding als breuk (teller, noemer) in centen. Bij niets doen één maand loon, bij te laat informeren het deel van de maand dat het te laat was. Alleen onderdeel a telt. -/
@[artikel "7:668" 3]
def Eindegeval.aanzegvergoeding (g : Eindegeval) (berichten : List Aanzegging) (maandloon : Nat) : Nat × Nat := match g.aanzegplichtOp, g.vanRechtswege with
  | some u, some e => match eersteAanzegging berichten .alDanNiet e with
    | none => (maandloon, 1)
    | some d => (maandloon * (d - u), e - u)
  | _, _ => (0, 1)

/-- Art. 7:668 lid 3, derde zin: de eerste dag waarop de vergoeding verschuldigd is: "vanaf een maand na de dag waarop de verplichting … is ontstaan". -/
@[artikel "7:668" 3]
def Eindegeval.aanzegvergoedingVanaf (g : Eindegeval) : Option Dag := g.aanzegplichtOp.map fun u => termijnEindeMaanden u 1 + 1

/-- Art. 7:668 lid 3: wat op dag `op` verschuldigd is, als breuk. `insolventie`: wat de werkgever overkwam, met de dag van de uitspraak. -/
@[artikel "7:668" 3]
def Eindegeval.aanzegvergoedingOp (g : Eindegeval) (berichten : List Aanzegging) (maandloon : Nat) (insolventie : List (Aanzeginsolventie × Dag)) (op : Dag) : Nat × Nat :=
  if g.aanzegvergoedingVanaf.any (· ≤ op) && !insolventie.any (·.2 ≤ op) then g.aanzegvergoeding berichten maandloon else (0, 1)

/-- **Wie helemaal niets laat weten, betaalt een maandloon; wie tien dagen te laat is, tien eenendertigste daarvan.** Op tijd informeren kost niets, ook als de voorwaarden ontbreken. Mondeling informeren en informeren na afloop tellen als niets. -/
theorem art7_668_lid3_vergoeding (m : Nat) : let u := Datum.nr ⟨2026, 11, 30⟩; let v (l : List Aanzegging) := voorbeeldJaarcontract.aanzegvergoeding l m; let brief (d : Dag) : Aanzegging := { op := d, voortzetten := some true }
    v [] = (m, 1) ∧ v [brief (u + 10)] = (m * 10, 31) ∧ v [brief (u + 31)] = (m * 31, 31) ∧ v [brief (u + 32)] = (m, 1) ∧ v [brief u] = (m * 0, 31) ∧ v [brief (u + 10), brief u] = (m * 0, 31) ∧
    v [{ brief u with schriftelijk := false }] = (m, 1) := by
  have h : voorbeeldJaarcontract.aanzegplichtOp = some 739949 := by decide +kernel
  have h' : voorbeeldJaarcontract.vanRechtswege = some 739980 := by decide +kernel
  have hu : Datum.nr ⟨2026, 11, 30⟩ = 739949 := by decide +kernel
  simp [Eindegeval.aanzegvergoeding, h, h', hu, eersteAanzegging, Aanzegging.over]

/-- **Wie geen aanzegplicht heeft, betaalt niets**, en wie op tijd aanzegt evenmin. -/
theorem art7_668_lid3_nietVerschuldigd (g : Eindegeval) (l : List Aanzegging) (m : Nat) (h : g.aanzegplichtOp = none) : g.aanzegvergoeding l m = (0, 1) ∧ g.tijdigAangezegd l true = true := by
  simp [Eindegeval.aanzegvergoeding, Eindegeval.tijdigAangezegd, h]

/-- **De vergoeding is verschuldigd vanaf de dag na het contract en vervalt als de werkgever failliet gaat**, ook bij surseance en schuldsanering en ook als hij eerst nog had moeten betalen. -/
theorem art7_668_lid3_failliet (s : Aanzeginsolventie) : let nieuwjaar := Datum.nr ⟨2027, 1, 1⟩; let v := voorbeeldJaarcontract.aanzegvergoedingOp [] 300000
    voorbeeldJaarcontract.aanzegvergoedingVanaf = some nieuwjaar ∧ v [] (nieuwjaar - 1) = (0, 1) ∧ v [] nieuwjaar = (300000, 1) ∧ v [(s, nieuwjaar + 30)] (nieuwjaar + 29) = (300000, 1) ∧ v [(s, nieuwjaar + 30)] (nieuwjaar + 30) = (0, 1) := by
  cases s <;> decide +kernel

/-! ## Voortzetten zonder nieuwe afspraken (art. 7:668 lid 4 en 5) -/

/-- Art. 7:668 lid 4: de laatste dag van de voortzetting van een overeenkomst die liep van `ingang` tot en met `laatste`: "voor dezelfde tijd, maar ten hoogste voor een jaar". -/
@[artikel "7:668" 4]
def einddagVoortzetting (ingang laatste : Dag) : Dag :=
  let start := laatste + 1
  let zelfde := match (List.range 12).find? fun n => maandenVanaf ingang (n + 1) == laatste with
    | some n => maandenVanaf start (n + 1)
    | none => laatste + (start - ingang)
  min zelfde (maandenVanaf start 12)

/-- **Een halfjaarcontract loopt een half jaar door, een contract van twee jaar maar één jaar.** Een contract van tien dagen loopt tien dagen door. -/
theorem art7_668_lid4_duur : let v (a b : Datum) := einddagVoortzetting a.nr b.nr
    v ⟨2026, 1, 1⟩ ⟨2026, 6, 30⟩ = Datum.nr ⟨2026, 12, 31⟩ ∧ v ⟨2025, 1, 1⟩ ⟨2026, 12, 31⟩ = Datum.nr ⟨2027, 12, 31⟩ ∧ v ⟨2026, 1, 1⟩ ⟨2026, 12, 31⟩ = Datum.nr ⟨2027, 12, 31⟩ ∧
    v ⟨2026, 1, 1⟩ ⟨2027, 1, 31⟩ = Datum.nr ⟨2028, 1, 31⟩ ∧ v ⟨2026, 3, 1⟩ ⟨2026, 3, 10⟩ = Datum.nr ⟨2026, 3, 20⟩ ∧ v ⟨2026, 2, 1⟩ ⟨2026, 2, 28⟩ = Datum.nr ⟨2026, 3, 31⟩ := by decide +kernel

/-- Wat er gebeurt nadat de tijd is verstreken (art. 7:668 lid 4 en 5). -/
@[artikel "7:668" 4, artikel "7:668" 5]
structure Verstrekentijd where
  /-- De arbeidsovereenkomst "wordt voortgezet". -/
  voortgezet : Bool := true
  /-- Lid 4 onder b: "door partijen zonder tegenspraak". -/
  zonderTegenspraak : Bool := true
  /-- Lid 5: er is tijdig opgezegd. -/
  tijdigOpgezegd : Bool := false
  /-- Lid 5: "de gevolgen van de voortzetting" zijn "uitdrukkelijk … geregeld". -/
  gevolgenGeregeld : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:668 lid 4 en 5: wordt de overeenkomst "geacht … te zijn voortgezet"? Wat eindigt zonder opzegging valt onder lid 4: onder a als de werkgever moest aanzeggen en a of b in het geheel niet deed, onder b als lid 1 niet gold. Waar opzegging nodig is, geldt lid 5. -/
@[artikel "7:668" 4, artikel "7:668" 5]
def Eindegeval.geachtVoortgezet (g : Eindegeval) (berichten : List Aanzegging) (v : Verstrekentijd) : Bool :=
  g.dienst.bepaaldeTijd && v.voortgezet &&
    if g.opzeggingNodig then !v.tijdigOpgezegd && !v.gevolgenGeregeld
    else match g.vanRechtswege with
      | none => false
      | some e => if art7_668_lid2_uitgezonderd g.dienst then v.zonderTegenspraak
        else (eersteAanzegging berichten .alDanNiet e).isNone || (eersteAanzegging berichten .voorwaarden e).isNone

/-- Art. 7:668 lid 4 en 5: de overeenkomst waarmee partijen dan verdergaan. Zij is "op de vroegere voorwaarden": alles behalve de tijd blijft zoals het was. `none`: dit lid geldt niet, en partijen zijn aangewezen op wat zij afspraken. -/
@[artikel "7:668" 4, artikel "7:668" 5]
def Eindegeval.voortzetting (g : Eindegeval) (berichten : List Aanzegging) (v : Verstrekentijd) : Option Dienstverband :=
  if g.geachtVoortgezet berichten v then g.dienst.duur.laatste.map fun e =>
    { g.dienst with ingang := e + 1, aangegaan := e + 1, duur := .totEnMet (einddagVoortzetting g.dienst.ingang e), andersGeeindigd := none }
  else none

/-- Art. 7:668 lid 4: welke voorwaarden gelden na de voortzetting, bijvoorbeeld het loon? -/
@[artikel "7:668" 4]
def Eindegeval.geldendeVoorwaarden {α : Type} (g : Eindegeval) (berichten : List Aanzegging) (v : Verstrekentijd) (vroeger aangezegd : α) : α := if g.geachtVoortgezet berichten v then vroeger else aangezegd

/-- **Laat de werkgever de werknemer gewoon doorwerken zonder iets te schrijven, dan zit hij een jaar vast aan de oude voorwaarden.** Hij kan dat voorkomen door voor het einde te schrijven dat hij doorgaat en hoe; alleen dat hij doorgaat, of alleen dat hij stopt, is niet genoeg. Te laat informeren kost geld (lid 3), maar geen verlenging. Tegenspraak helpt hier niet. -/
theorem art7_668_lid4_onderA : let g := voorbeeldJaarcontract; let eind := Datum.nr ⟨2026, 12, 31⟩; let vol (d : Dag) : Aanzegging := { op := d, voortzetten := some true, voorwaarden := true }
    g.voortzetting [] {} = some { ingang := Datum.nr ⟨2027, 1, 1⟩, duur := .totEnMet (Datum.nr ⟨2027, 12, 31⟩) } ∧ g.voortzetting [] { zonderTegenspraak := false } = g.voortzetting [] {} ∧
    (g.voortzetting [{ vol eind with voorwaarden := false }] {}).isSome = true ∧ (g.voortzetting [{ vol eind with voortzetten := some false, voorwaarden := false }] {}).isSome = true ∧
    (g.voortzetting [{ vol eind with voortzetten := none }] {}).isSome = true ∧ g.voortzetting [vol eind] {} = none ∧ (g.voortzetting [vol (eind + 1)] {}).isSome = true ∧ g.voortzetting [] { voortgezet := false } = none ∧
    g.geldendeVoorwaarden [] {} 3000 3200 = 3000 ∧ g.geldendeVoorwaarden [vol eind] {} 3000 3200 = 3200 := by decide +kernel

/-- **Bij een kort contract telt of iemand bezwaar maakte, niet of er een brief kwam.** -/
theorem art7_668_lid4_onderB (l : List Aanzegging) (o r : Bool) : let g : Eindegeval := { dienst := { ingang := Datum.nr ⟨2026, 1, 1⟩, duur := .totEnMet (Datum.nr ⟨2026, 3, 31⟩), tussentijds := [.werkgever, .werknemer] } }
    g.voortzetting l { tijdigOpgezegd := o, gevolgenGeregeld := r } = some { ingang := Datum.nr ⟨2026, 4, 1⟩, duur := .totEnMet (Datum.nr ⟨2026, 6, 30⟩), tussentijds := [.werkgever, .werknemer] } ∧
    g.voortzetting l { zonderTegenspraak := false, tijdigOpgezegd := o, gevolgenGeregeld := r } = none := by
  intro g
  have h (v : Verstrekentijd) : g.geachtVoortgezet l v = (v.voortgezet && v.zonderTegenspraak) := by simp [Eindegeval.geachtVoortgezet, show g.dienst.bepaaldeTijd = true from by decide +kernel, show g.opzeggingNodig = false from by decide +kernel, show g.vanRechtswege = some (Datum.nr ⟨2026, 3, 31⟩) from by decide +kernel, show art7_668_lid2_uitgezonderd g.dienst = true from by decide +kernel]
  simp only [Eindegeval.voortzetting, h]
  decide +kernel

/-- **Wat al eerder met wederzijds goedvinden eindigde, wordt niet geacht te zijn voortgezet**: de afgesproken tijd is dan niet verstreken. -/
theorem art7_668_lid4_eerderGeeindigd (l : List Aanzegging) (v : Verstrekentijd) : ({ dienst := { voorbeeldJaarcontract.dienst with andersGeeindigd := some (Datum.nr ⟨2026, 10, 31⟩) } } : Eindegeval).geachtVoortgezet l v = false := by
  simp [Eindegeval.geachtVoortgezet, show ({ dienst := { voorbeeldJaarcontract.dienst with andersGeeindigd := some (Datum.nr ⟨2026, 10, 31⟩) } } : Eindegeval).opzeggingNodig = false from by decide +kernel,
    show ({ dienst := { voorbeeldJaarcontract.dienst with andersGeeindigd := some (Datum.nr ⟨2026, 10, 31⟩) } } : Eindegeval).vanRechtswege = none from by decide +kernel]

/-- **Moet een tijdelijk contract worden opgezegd en gebeurt dat niet op tijd, dan loopt het door**, tenzij partijen hebben geregeld wat er dan gebeurt. Een vast contract hoeft niemand voort te zetten. -/
theorem art7_668_lid5 (l : List Aanzegging) (t : Bool) : let g : Eindegeval := { voorbeeldJaarcontract with vereiste := { schriftelijkBepaald := true } }
    (g.geachtVoortgezet l { zonderTegenspraak := t }) = true ∧ g.geachtVoortgezet l { zonderTegenspraak := t, tijdigOpgezegd := true } = false ∧ g.geachtVoortgezet l { zonderTegenspraak := t, gevolgenGeregeld := true } = false ∧
    ({ dienst := { ingang := 0 } } : Eindegeval).geachtVoortgezet l { zonderTegenspraak := t } = false := by
  cases t <;> exact ⟨rfl, rfl, rfl, rfl⟩

end Wetgeving.BurgerlijkWetboek
