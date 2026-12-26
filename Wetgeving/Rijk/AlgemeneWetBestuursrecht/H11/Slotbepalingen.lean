import Basis.Verwijzing
import Basis.Tijd

/-!
# Awb, hoofdstuk 11: slotbepalingen

Bron: BWBR0005537, toestand 2026-12-17. Art. 11:2–11:4; art. 11:1 is vervallen.
<https://wetten.overheid.nl/BWBR0005537/2026-12-17>
-/

namespace Wetgeving.Awb

/-- De bedragen die met de consumentenprijsindex meegaan (art. 11:2). -/
@[artikel "11:2"]
inductive Indexbedrag where
  /-- Lid 2: de vergoeding voor een aanmaning (art. 4:113 lid 1). -/
  | aanmaning
  /-- Lid 2: het griffierecht (art. 8:41 lid 2 en 8:109 lid 1). -/
  | griffierecht
  /-- Lid 1: de kosten van bezwaar, administratief beroep en beroep (krachtens art. 7:15, 7:28 en 8:75). -/
  | proceskosten
  /-- Lid 2: andere bedragen, zoals de dwangsom van art. 4:17 en de grens van € 340 in art. 5:53. -/
  | overig
  deriving DecidableEq, Repr

/-- Art. 11:2 lid 1 en 2: wordt het bedrag elk jaar op 1 januari aangepast? Voor de overige bedragen kan de minister het
doen, maar hoeft het niet. -/
@[artikel "11:2" 1, artikel "11:2" 2]
def Indexbedrag.jaarlijksVerplicht : Indexbedrag → Bool
  | .proceskosten => true
  | .aanmaning | .griffierecht | .overig => false

/-- Alleen de vergoeding van proceskosten stijgt verplicht met de prijzen mee. Het griffierecht en de aanmaningsvergoeding
noemt lid 1 niet meer: die kan de minister aanpassen, maar het hoeft niet. -/
theorem Indexbedrag.alleenProceskosten (b : Indexbedrag) : b.jaarlijksVerplicht = true ↔ b = .proceskosten := by
  cases b <;> decide

/-- Art. 11:2 lid 1: het nieuwe bedrag in hele euro's, rekenkundig afgerond. De prijsindex staat in indexpunten; `oud`
en `nieuw` moeten dezelfde eenheid hebben. Er staat niet of men met het afgeronde of het niet afgeronde oude bedrag
rekent; dat is hier de invoer `bedrag`. -/
@[artikel "11:2" 1]
def art11_2_geindexeerd (bedrag oud nieuw : Nat) : Nat := (2 * bedrag * nieuw + oud) / (2 * oud)

/-- € 100 bij een stijging van 0,5 procent wordt € 101, bij 0,4 procent blijft het € 100. -/
example : art11_2_geindexeerd 100 1000 1005 = 101 ∧ art11_2_geindexeerd 100 1000 1004 = 100 := by decide

/-- Een gelijke index verandert het bedrag niet. -/
theorem art11_2_gelijkeIndex (bedrag i : Nat) (h : 0 < i) : art11_2_geindexeerd bedrag i i = bedrag := by
  unfold art11_2_geindexeerd
  rw [show 2 * bedrag * i = bedrag * (2 * i) by rw [Nat.mul_comm 2 bedrag, Nat.mul_assoc], Nat.add_comm,
    Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]

/-- Art. 11:3: welke bijlage geldt na een wijziging: de oude, als het besluit of de uitspraak vóór de inwerkingtreding
daarvan bekend was gemaakt. Wanneer het beroep is ingesteld, doet er niet toe. -/
@[artikel "11:3"]
def art11_3_bijlage {B : Type} (oud nieuw : B) (inwerkingtreding bekendgemaakt : Dag) : B :=
  if bekendgemaakt < inwerkingtreding then oud else nieuw

/-- Art. 11:4: de citeertitel. -/
@[artikel "11:4"]
def art11_4_citeertitel : String := "Algemene wet bestuursrecht"

end Wetgeving.Awb
