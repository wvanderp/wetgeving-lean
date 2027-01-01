import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Goederen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verjaring
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Vruchtgebruik
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Nakoming
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Ontbinding

/-!
# Burgerlijk Wetboek Boek 7, titel 18: lijfrente (art. 7:990–7:992)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

De titel stelt geen vorm voor het vestigen van een lijfrente, zegt niet of van haar regels mag worden afgeweken en kent geen recht om af te lossen.

**Lezingen.**
1. *Meer personen (7:990).* De titel zegt niet of de rente eindigt bij het eerste of bij het laatste overlijden. Dat is een afspraak, en dus invoer.
2. *De aanmaning (7:991 lid 1).* Zij telt als zij na de vervaldag aankomt: op de vervaldag zelf kan de schuldenaar nog betalen. Andere lezing: eerder aanmanen mag. De maand loopt tot en met dezelfde datum een maand later en schuift door naar een werkdag (Algemene termijnenwet art. 1).
3. *Voor zover nog verschuldigd (7:991 lid 1).* De omzetting ziet op de termijnen die nog komen. Wat al was vervallen, blijft daarnaast verschuldigd, want met de koopprijs van een gelijke lijfrente is dat niet betaald. Leeft niemand meer van wie de rente afhangt, dan valt er niets om te zetten.
4. *Opschorten (7:991 lid 2).* Mocht de schuldenaar op een dag van de aanmaning tot en met het einde van de maand opschorten, dan telt het uitblijven van betaling niet voor lid 1 en is na de twijfel een nieuwe aanmaning nodig. Andere lezing: na de twijfel loopt de oude maand door. Ontstond de twijfel pas na die maand, dan was aan lid 1 al voldaan en kan
   de gerechtigde nog omzetten; de schuldenaar kan de betaling van de vergoeding dan wel opschorten. Andere lezing: "Nochtans" staat ook dan, zolang de twijfel duurt, aan omzetten in de weg.
5. *Dagen geleefd (7:992).* De sterfdag telt mee, en naar beneden wordt afgerond op hele centen.
6. *Te laat betaald (7:991 lid 1).* Betaalt de schuldenaar pas na de maand, dan kan de gerechtigde nog steeds omzetten: de tekst vraagt alleen dat binnen de maand niet is voldaan. Andere lezing: met de betaling vervalt het recht.

**Invoer.** Of er redelijke gronden voor twijfel zijn, en wat het kopen van een gelijke lijfrente kost. Bedragen in centen.
-/

namespace Wetgeving.BurgerlijkWetboek

open AlgemeneTermijnenwet (verschuif)

/-! ## Wat een lijfrente is (art. 7:990) -/

/-- Een recht op uitkeringen (art. 7:990). -/
@[artikel "7:990"]
structure Lijfrente where
  /-- Van elke persoon van wiens leven het recht afhangt ("het lijf"): de dag van overlijden; `none`: hij leeft. -/
  lijven : List (Option Dag) := [none]
  /-- Het recht duurt tot de laatste van hen is overleden, en anders tot de eerste (lezing 1). -/
  totDeLaatste : Bool := false
  /-- De uitkering is periodiek. -/
  periodiek : Bool := true
  /-- De uitkering is "in geld". -/
  inGeld : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:990: is dit recht een lijfrente? Het hangt af van het in leven zijn van één of meer personen, en geeft een periodieke uitkering in geld. -/
@[artikel "7:990"]
def Lijfrente.isLijfrente (l : Lijfrente) : Bool := !l.lijven.isEmpty && l.periodiek && l.inGeld

/-- Art. 7:990: de dag van het overlijden waardoor het recht eindigt; `none`: het loopt nog. -/
@[artikel "7:990"]
def Lijfrente.eindigtOp (l : Lijfrente) : Option Dag :=
  if l.totDeLaatste then (if l.lijven.all (·.isSome) then (l.lijven.filterMap id).max? else none) else (l.lijven.filterMap id).min?

/-- **Een uitkering zolang oma leeft is een lijfrente; een vaste looptijd, één bedrag ineens of elke maand een mand boodschappen niet.** -/
theorem art7_990_onderdelen : ({} : Lijfrente).isLijfrente = true ∧ ({ lijven := [none, none] } : Lijfrente).isLijfrente = true ∧ ({ lijven := [] } : Lijfrente).isLijfrente = false ∧ ({ periodiek := false } : Lijfrente).isLijfrente = false ∧ ({ inGeld := false } : Lijfrente).isLijfrente = false := by decide

/-- **Hangt de rente aan twee levens, dan maakt het uit wat is afgesproken**: zij stopt bij het eerste overlijden, of loopt door tot het tweede. -/
theorem art7_990_tweeLevens : ({ lijven := [some 50, none] } : Lijfrente).eindigtOp = some 50 ∧ ({ lijven := [some 50, none], totDeLaatste := true } : Lijfrente).eindigtOp = none ∧ ({ lijven := [some 50, some 80], totDeLaatste := true } : Lijfrente).eindigtOp = some 80 ∧
    ({ lijven := [some 80, some 50] } : Lijfrente).eindigtOp = some 50 ∧ ({} : Lijfrente).eindigtOp = none := by decide

/-- **Elke termijn van een lijfrente is een vrucht van het recht erop (3:9 lid 3), wordt zelfstandig als zij opeisbaar is en verjaart na vijf jaar (3:308).** Wie vruchtgebruik van de lijfrente heeft, krijgt dus de termijnen die tijdens het vruchtgebruik opeisbaar worden (3:216), en die van ervoor of erna niet. -/
theorem art7_990_en_3_9_3_308 (v : Vorderingsvorm) (b : Bool) : let soort := art3_9_vrucht (.vordering .opNaam) (.vordering v) b ({} : Lijfrente).isLijfrente
    soort = some .lijfrentetermijn ∧ [99, 100, 200, 201].map (fun d => soort.map fun s => (Ontvangst.vrucht s none (some d)).toekomt 100 (some 200)) = [some .nietGeregeld, some .vruchtgebruiker, some .vruchtgebruiker, some .nietGeregeld] ∧
    (Vordering.periodiek (Datum.nr ⟨2026, 3, 10⟩)).laatsteDag = some (Datum.nr ⟨2031, 3, 10⟩) := ⟨rfl, rfl, by decide +kernel⟩

/-! ## Niet betaald (art. 7:991) -/

/-- Een schriftelijke verklaring aan de schuldenaar: een aanmaning of de mededeling dat de lijfrente wordt omgezet (art. 7:991 lid 1). -/
@[artikel "7:991" 1]
structure Lijfrentebrief where
  vorm : Verklaringsvorm := .schriftelijk
  bezorging : Bezorging
  deriving DecidableEq, Repr

/-- De dag waarop de brief werkt: schriftelijk, en aangekomen (3:37 lid 2 en 3). -/
@[artikel "7:991" 1, artikel "3:37" 2, artikel "3:37" 3]
def Lijfrentebrief.werktOp (b : Lijfrentebrief) : Option Dag := if b.vorm.voldoet true then b.bezorging.werktOp else none

/-- Een brief die op dag `d` aankomt: het uitgangspunt voor de voorbeelden. -/
def Lijfrentebrief.op (d : Dag) : Lijfrentebrief := { bezorging := { bereikt := some d, zouBereikt := d } }

/-- Twijfel of het lijf nog in leven is (art. 7:991 lid 2). -/
@[artikel "7:991" 2]
structure Leventwijfel where
  /-- De schuldenaar twijfelt "op redelijke gronden". -/
  redelijkeGronden : Bool := true
  van : Dag
  /-- De laatste dag van de twijfel; `none`: zij duurt nog. -/
  totEnMet : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 7:991 lid 2: mag de schuldenaar op een dag van `a` tot en met `b` opschorten? -/
@[artikel "7:991" 2]
def Leventwijfel.opschortingTussen (t : Leventwijfel) (a b : Dag) : Bool := t.redelijkeGronden && decide (t.van ≤ b) && t.totEnMet.all (a ≤ ·)

/-- Art. 7:991 lid 1: de laatste dag van de maand na de aanmaning; `none`: de aanmaning telt niet (lezing 2). -/
@[artikel "7:991" 1]
def art7_991_laatsteDag (vervaldag : Dag) (aanmaning : Lijfrentebrief) : Option Dag := (aanmaning.werktOp.filter (vervaldag < ·)).map fun d => verschuif (termijnEindeMaanden d 1)

/-- Art. 7:991 lid 1 en 2: de dag waarop de lijfrente is omgezet in een vordering tot vergoeding; `none`: niet. De maand na de aanmaning is voorbij zonder dat de uitkering `t` is voldaan, het recht loopt nog en de schuldenaar mocht van de aanmaning tot en met het einde van die maand niet opschorten (lezing 3, 4 en 6). -/
@[artikel "7:991" 1, artikel "7:991" 2]
def Lijfrente.omgezetOp (l : Lijfrente) (t : Tekortkoming) (aanmaning mededeling : Lijfrentebrief) (twijfel : List Leventwijfel := []) : Option Dag :=
  mededeling.werktOp.filter fun d => l.isLijfrente && l.eindigtOp.all (d < ·) && (art7_991_laatsteDag t.opeisbaar aanmaning).any (fun e => decide (e < d) && t.openstaand e) && !twijfel.any fun w => aanmaning.werktOp.any fun a => (art7_991_laatsteDag t.opeisbaar aanmaning).any fun e => w.opschortingTussen a e

/-- Art. 7:991 lid 1: wat de gerechtigde na de omzetting kan vorderen: (vervallen termijnen, vergoeding). De vergoeding is "het bedrag dat is vereist voor het kopen van een gelijke lijfrente" en komt in de plaats van de termijnen die nog moesten komen. -/
@[artikel "7:991" 1]
def Lijfrente.teVorderen (l : Lijfrente) (t : Tekortkoming) (aanmaning mededeling : Lijfrentebrief) (twijfel : List Leventwijfel) (achterstand koopprijs : Nat) : Nat × Nat := (achterstand, if (l.omgezetOp t aanmaning mededeling twijfel).isSome then koopprijs else 0)

/-- **Betaalt de schuldenaar ook een maand na een brief niet, dan kan de gerechtigde in één keer het geld vragen om elders dezelfde lijfrente te kopen.** De termijn verviel op 1 juni 2026 en de aanmaning kwam op 8 juni: omzetten kan vanaf 9 juli. Kwam zij op vrijdag 12 juni, dan kan de schuldenaar nog tot en met maandag 13 juli betalen. Een
telefoontje, een brief op de vervaldag zelf of betaling binnen de maand houdt het tegen, en na het overlijden valt er niets meer om te zetten. -/
theorem art7_991_lid1_maand : let j (m n : Nat) := Datum.nr ⟨2026, m, n⟩; let t : Tekortkoming := { opeisbaar := j 6 1 }; let om (a m : Lijfrentebrief) := ({} : Lijfrente).omgezetOp t a m; let b := Lijfrentebrief.op
    om (b (j 6 8)) (b (j 7 8)) = none ∧ om (b (j 6 8)) (b (j 7 9)) = some (j 7 9) ∧ om (b (j 6 12)) (b (j 7 13)) = none ∧ om (b (j 6 12)) (b (j 7 14)) = some (j 7 14) ∧ om (b (j 6 1)) (b (j 12 1)) = none ∧ om (b (j 6 2)) (b (j 12 1)) = some (j 12 1) ∧
    om { b (j 6 8) with vorm := .mondeling } (b (j 12 1)) = none ∧ om (b (j 6 8)) { b (j 12 1) with vorm := .mondeling } = none ∧ ({} : Lijfrente).omgezetOp { t with nagekomen := some (j 7 8) } (b (j 6 8)) (b (j 12 1)) = none ∧ ({} : Lijfrente).omgezetOp { t with nagekomen := some (j 7 9) } (b (j 6 8)) (b (j 12 1)) = some (j 12 1) ∧
    ({ lijven := [some (j 7 9)] } : Lijfrente).omgezetOp t (b (j 6 8)) (b (j 7 9)) = none ∧ ({ lijven := [some (j 7 10)] } : Lijfrente).omgezetOp t (b (j 6 8)) (b (j 7 9)) = some (j 7 9) ∧ ({ periodiek := false } : Lijfrente).omgezetOp t (b (j 6 8)) (b (j 7 9)) = none := by decide +kernel

/-- **De achterstand blijft verschuldigd, en de koopprijs van een nieuwe lijfrente komt erbij**, maar alleen na een geldige omzetting. -/
theorem art7_991_lid1_bedrag : let t : Tekortkoming := { opeisbaar := 100 }; let v (d : Dag) := ({} : Lijfrente).teVorderen t (.op 110) (.op d) [] 1000 250000
    v 200 = (1000, 250000) ∧ v 120 = (1000, 0) := by decide +kernel

/-- **Twijfelt de schuldenaar met goede reden of oma nog leeft, dan mag hij wachten met betalen**, en kan de lijfrente niet worden omgezet. Zonder goede reden helpt twijfel hem niet, en twijfel die pas na de maand opkomt, houdt de omzetting ook niet meer tegen (lezing 4). Is de twijfel weg, dan is een nieuwe aanmaning nodig. Voor betalen in het algemeen kent Boek 6 zo'n recht alleen bij twijfel aan wie moet worden betaald (6:37). -/
theorem art7_991_lid2_twijfel : let t : Tekortkoming := { opeisbaar := 100 }; let om (a : Dag) (w : List Leventwijfel) := ({} : Lijfrente).omgezetOp t (.op a) (.op 250) w
    om 110 [] = some 250 ∧ om 110 [{ van := 120 }] = none ∧ om 110 [{ van := 120, redelijkeGronden := false }] = some 250 ∧ om 110 [{ van := 120, totEnMet := some 130 }] = none ∧ om 131 [{ van := 120, totEnMet := some 130 }] = some 250 ∧ om 130 [{ van := 120, totEnMet := some 130 }] = none ∧
    (art7_991_laatsteDag 100 (.op 110)).map (fun e => [e, e + 1, 250].map fun v => om 110 [{ van := v }]) = some [none, some 250, some 250] ∧ art6_37_magOpschorten false = false := by decide +kernel

/-- **Verzuim is voor de omzetting niet genoeg, en ook niet nodig.** Is de vervaldag voorbij, dan is de schuldenaar in verzuim (6:83 onder a) en vraagt ontbinden volgens 6:265 geen brief vooraf; omzetten kan pas een maand na de aanmaning. Kan de niet-betaling hem niet worden toegerekend, dan is er geen verzuim en kan omzetten toch. -/
theorem art7_991_en_6_265 : let t : Tekortkoming := { opeisbaar := 100, oorzaak := { schuld := true }, gronden := [.termijn 100] }; let om (t : Tekortkoming) (d : Dag) := ({} : Lijfrente).omgezetOp t (.op 110) (.op d)
    t.inVerzuim 120 = true ∧ t.magOntbinden 120 true = true ∧ om t 120 = none ∧ om t 200 = some 200 ∧ { t with oorzaak := {} }.inVerzuim 200 = false ∧ om { t with oorzaak := {} } 200 = some 200 := by decide +kernel

/-! ## De periode van het overlijden (art. 7:992) -/

/-- Een periode waarover rente wordt betaald (art. 7:992). -/
@[artikel "7:992"]
structure Lijfrenteperiode where
  begin_ : Dag
  /-- De laatste dag. -/
  einde : Dag
  bedrag : Nat
  /-- De rente "vooruit moest worden betaald". -/
  vooruit : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:992 met 7:990: de rente over een periode, als het lijf op dag `overleden` stierf. Alleen over een periode "waarin het lijf overlijdt" gaat het naar het aantal dagen dat hij heeft geleefd (lezing 5), tenzij de rente vooruit moest worden betaald: dan blijft zij geheel verschuldigd. Over een latere periode is niets verschuldigd. -/
@[artikel "7:992", artikel "7:990"]
def Lijfrenteperiode.verschuldigd (r : Lijfrenteperiode) (overleden : Option Dag) : Nat := match overleden with
  | none => r.bedrag
  | some d => if d < r.begin_ then 0 else if r.einde ≤ d || r.vooruit then r.bedrag else r.bedrag * (d + 1 - r.begin_) / (r.einde + 1 - r.begin_)

/-- **Sterft oma op 10 juni, dan is over juni een derde van de maandrente verschuldigd, maar de hele maand als de rente vooruit moest worden betaald.** Over juli is er dan niets meer, ook niet vooruit, en over mei alles. Sterft zij op de eerste dag, dan telt die dag mee. -/
theorem art7_992_juni : let j (m n : Nat) := Datum.nr ⟨2026, m, n⟩; let r (v : Bool) (m n : Nat) : Lijfrenteperiode := ⟨j m 1, j m n, 90000, v⟩; let d := some (j 6 10)
    (r false 6 30).verschuldigd d = 30000 ∧ (r true 6 30).verschuldigd d = 90000 ∧ (r false 7 31).verschuldigd d = 0 ∧ (r true 7 31).verschuldigd d = 0 ∧ (r false 5 31).verschuldigd d = 90000 ∧ (r false 6 30).verschuldigd none = 90000 ∧
    (r false 6 30).verschuldigd (some (j 6 1)) = 3000 ∧ (r true 6 30).verschuldigd (some (j 6 1)) = 90000 ∧ (r false 6 30).verschuldigd (some (j 6 29)) = 87000 ∧ (r false 6 30).verschuldigd (some (j 6 30)) = 90000 ∧ (r true 6 30).verschuldigd (some (j 5 31)) = 0 := by decide +kernel

/-- **Meer dan de afgesproken rente over een periode is het nooit.** Bij twee levens beslist het overlijden waarmee de lijfrente eindigt (7:990). -/
theorem art7_992_nooitMeer (r : Lijfrenteperiode) (o : Option Dag) : r.verschuldigd o ≤ r.bedrag ∧
    (let juni : Lijfrenteperiode := ⟨101, 130, 90000, false⟩; let twee (laatste : Bool) : Lijfrente := { lijven := [some 110, none], totDeLaatste := laatste }; juni.verschuldigd (twee false).eindigtOp = 30000 ∧ juni.verschuldigd (twee true).eindigtOp = 90000) := by
  refine ⟨?_, by decide, by decide⟩
  simp only [Lijfrenteperiode.verschuldigd]
  cases o with
  | none => exact Nat.le_refl _
  | some d =>
    simp only
    repeat' split
    · exact Nat.zero_le _
    · exact Nat.le_refl _
    · rename_i h1 h2
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h2
      refine Nat.div_le_of_le_mul ?_
      rw [Nat.mul_comm]
      exact Nat.mul_le_mul (by have := h2.1; simp only [Dag] at *; omega) (Nat.le_refl _)

end Wetgeving.BurgerlijkWetboek
