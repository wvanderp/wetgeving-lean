import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.WettelijkeRente
import Basis.Verwijzing
import Basis.Tijd

/-!
# Burgerlijk Wetboek Boek 6: incassokosten (art. 6:96 lid 2 onder c en lid 4–7)

Bron: BWBR0005289, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005289/2026-12-09>

De hoogte van de vergoeding staat in het Besluit vergoeding voor buitengerechtelijke incassokosten (lid 5) en is hier invoer. Bedragen in centen.
Lid 1, 2 onder a en b, en 3 staan in `Schadevergoeding.lean`. Van lid 8, over termijnbetalingen, staat hier welke eerdere aanmaningen tellen; de bedragen staan in het besluit.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Een aanmaning van een consument (art. 6:96 lid 6). -/
@[artikel "6:96" 6]
structure Aanmaning where
  /-- De dag van de aanmaning; wij nemen de dag waarop zij de schuldenaar bereikt. -/
  op : Dag
  /-- "na het intreden van het verzuim" -/
  naVerzuim : Bool
  /-- "onder vermelding van de gevolgen van het uitblijven van betaling, waaronder de vergoeding" -/
  gevolgenEnVergoedingVermeld : Bool
  /-- De termijn in dagen, te rekenen vanaf de dag na de aanmaning. -/
  termijn : Nat
  deriving DecidableEq, Repr

/-- Art. 6:96 lid 6: een goede aanmaning. Een langere termijn dan veertien dagen benadeelt de schuldenaar niet. -/
@[artikel "6:96" 6]
def Aanmaning.voldoet (a : Aanmaning) : Bool := a.naVerzuim && a.gevolgenEnVergoedingVermeld && decide (14 ≤ a.termijn)

/-- Art. 6:96 lid 2 onder c, 5 en 6: is op dag `d` een vergoeding voor incassokosten verschuldigd? Een consument krijgt eerst een aanmaning met
veertien dagen de tijd; wie op tijd betaalt, betaalt geen kosten. Voor een ander zijn het "redelijke kosten" vanaf het verzuim. -/
@[artikel "6:96" 2, artikel "6:96" 6]
def art6_96_kostenVerschuldigd (consument inVerzuim redelijk : Bool) (aanmaning : Option Aanmaning) (betaaldOp : Option Dag) (d : Dag) : Bool :=
  inVerzuim && redelijk &&
    (!consument || aanmaning.any fun a => a.voldoet && decide (a.op + a.termijn < d) && betaaldOp.all (a.op + a.termijn < ·))

/-- **Wie op de veertiende dag betaalt, is op tijd.** Een dag later niet meer. -/
theorem art6_96_lid6_veertienDagen (op d : Nat) (h : op + 15 ≤ d) : let a : Aanmaning := ⟨op, true, true, 14⟩
    art6_96_kostenVerschuldigd true true true (some a) (some (op + 14)) d = false ∧
    art6_96_kostenVerschuldigd true true true (some a) (some (op + 15)) d = true := by
  have h1 : op + 14 < d := by omega
  simp [art6_96_kostenVerschuldigd, Aanmaning.voldoet, h1]

/-- **Een termijn van dertien dagen levert niets op**, hoe lang de consument daarna ook wacht. Voor een bedrijf is geen aanmaning nodig. -/
theorem art6_96_lid6_tekort (op d : Dag) (b : Option Dag) :
    art6_96_kostenVerschuldigd true true true (some ⟨op, true, true, 13⟩) b d = false ∧ art6_96_kostenVerschuldigd true true true none b d = false ∧
    art6_96_kostenVerschuldigd false true true none b d = true := by simp [art6_96_kostenVerschuldigd, Aanmaning.voldoet]

/-- Art. 6:96 lid 4 en 5: de hoogte. `volgensBesluit` is de vergoeding van de algemene maatregel van bestuur. Bij een handelsovereenkomst is het ten
minste € 40. Van een consument kan niet meer worden bedongen dan het besluit toelaat; een ander kan iets anders afspreken. -/
@[artikel "6:96" 4, artikel "6:96" 5]
def art6_96_hoogte (consument handelsovereenkomst : Bool) (volgensBesluit : Nat) (bedongen : Option Nat) : Nat :=
  let bedrag := bedongen.getD volgensBesluit
  if consument then min bedrag volgensBesluit else if handelsovereenkomst then max bedrag 4000 else bedrag

/-- **Een consument betaalt nooit meer dan het besluit zegt, een zakelijke koper nooit minder dan € 40.** -/
theorem art6_96_grenzen (h : Bool) (v : Nat) (b : Option Nat) : art6_96_hoogte true h v b ≤ v ∧ 4000 ≤ art6_96_hoogte false true v b := by
  simp only [art6_96_hoogte, ite_true, Bool.false_eq_true, ite_false]
  exact ⟨Nat.min_le_right _ _, Nat.le_max_right _ _⟩

/-! ## Handelsovereenkomst en meer vorderingen (art. 6:96 lid 4 en 7) -/

/-- Art. 6:96 lid 4: de € 40 bij een handelsovereenkomst, zonder aanmaning, vanaf de dag na de uiterste dag van betaling. Een afwijking ten nadele van de schuldeiser telt niet, dus is zij hier geen invoer. -/
@[artikel "6:96" 4]
def art6_96_lid4_veertigEuro (handelsovereenkomst : Bool) (uiterstedag d : Dag) : Nat := if handelsovereenkomst && decide (uiterstedag < d) then 4000 else 0

/-- **De € 40 en de handelsrente beginnen op dezelfde dag**: de dag na de uiterste dag van betaling (art. 6:119a lid 1). -/
theorem art6_96_lid4_metRente (u d : Dag) : art6_96_lid4_veertigEuro true u d = 4000 ↔ art6_119a_renteVanaf (some u) none u none ≤ d := by
  simp [art6_96_lid4_veertigEuro, art6_119a_renteVanaf, Nat.succ_le_iff]

/-- Art. 6:96 lid 7: kan een schuldeiser één schuldenaar voor meer vorderingen aanmanen, dan gebeurt dat in één aanmaning en tellen de hoofdsommen samen. Uitkomst: de hoofdsommen waarover de vergoeding wordt berekend, elk een keer. -/
@[artikel "6:96" 7]
def art6_96_lid7_grondslagen (aanmaningVanConsument : Bool) (hoofdsommen : List Nat) : List Nat := if aanmaningVanConsument then [hoofdsommen.sum] else hoofdsommen

/-- **Vier rekeningen, één keer kosten.** Zonder lid 7 zou de schuldeiser voor elk apart het minimum kunnen rekenen. -/
theorem art6_96_lid7_eenKeer (l : List Nat) (tarief : Nat → Nat) : ((art6_96_lid7_grondslagen true l).map tarief) = [tarief l.sum] ∧
    ((art6_96_lid7_grondslagen false [5000, 5000, 5000, 5000]).map fun _ => 4000).sum = 16000 := ⟨rfl, rfl⟩

/-! ## Termijnbetalingen (art. 6:96 lid 8) -/

/-- Een eerdere aanmaning voor een termijnbetaling uit dezelfde rechtsverhouding. -/
@[artikel "6:96" 8]
structure Termijnaanmaning where
  op : Dag
  /-- De termijn is geheel of gedeeltelijk onbetaald gebleven. -/
  onbetaald : Bool
  deriving DecidableEq, Repr

/-- Art. 6:96 lid 8: het aantal eerdere aanmaningen dat meetelt voor de vergoeding bij een nieuwe aanmaning op dag `op`: voor termijnen die onbetaald bleven, in de zes maanden voor die dag. Afwijken ten nadele van een consument kan niet. -/
@[artikel "6:96" 8]
def art6_96_lid8_eerdere (eerdere : List Termijnaanmaning) (op : Dag) : Nat := eerdere.countP fun a => a.onbetaald && decide (a.op < op) && decide (op ≤ Kalender.maandenLater a.op 6)

/-- **Een aanmaning van zeven maanden geleden telt niet meer mee, en een termijn die alsnog is betaald ook niet.** -/
theorem art6_96_lid8_zesMaanden : let op := Datum.nr ⟨2026, 9, 1⟩
    art6_96_lid8_eerdere [⟨Datum.nr ⟨2026, 3, 1⟩, true⟩, ⟨Datum.nr ⟨2026, 2, 28⟩, true⟩, ⟨Datum.nr ⟨2026, 7, 1⟩, false⟩, ⟨op, true⟩] op = 1 := by decide +kernel

/-- **Op de uiterste dag van betaling is nog niets verschuldigd, een dag later precies € 40.** Zonder handelsovereenkomst nooit. -/
theorem art6_96_lid4_dag (u d : Dag) : art6_96_lid4_veertigEuro true u u = 0 ∧ art6_96_lid4_veertigEuro true u (u + 1) = 4000 ∧ art6_96_lid4_veertigEuro false u d = 0 := by simp [art6_96_lid4_veertigEuro]

end Wetgeving.BurgerlijkWetboek
