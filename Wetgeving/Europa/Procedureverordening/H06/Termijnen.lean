import Basis.Verwijzing
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender

/-!
# Procedureverordening, art. 73: hoe termijnen lopen

Bron: Verordening (EU) 2024/1348, geconsolideerde tekst van 27 februari 2026 (CELEX 02024R1348-20260227).

De feestdagen zijn die van "de betrokken lidstaat". Hier is dat Nederland, met de feestdagen van art. 3 lid 1 Algemene termijnenwet.
Interpretatiekeuze: dagen die daarmee alleen zijn *gelijkgesteld*, zoals Goede Vrijdag, zijn geen "wettelijk erkende feestdagen".
-/

namespace Wetgeving.Procedureverordening

/-- Hoe lang iets duurt. "Werkdagen" komt voor in art. 35 lid 1 en 38 lid 1 onder e. -/
@[artikel "73"]
inductive Termijn where
  | dagen (n : Nat)
  | werkdagen (n : Nat)
  | weken (n : Nat)
  | maanden (n : Nat)
  deriving DecidableEq, Repr

/-- Art. 73 onder c: geen zaterdag, zondag of feestdag in Nederland. -/
@[artikel "73"]
def art73_werkdag (d : Dag) : Bool := !(Kalender.weekdag d).isWeekend && !AlgemeneTermijnenwet.isFeestdag d

/-- Art. 73 onder c: "indien een termijn afloopt op een zaterdag, zondag of officiële feestdag, wordt de volgende werkdag als de laatste
dag van die termijn beschouwd". -/
@[artikel "73"]
def art73_c_einde (nominaal : Dag) : Dag :=
  AlgemeneTermijnenwet.eersteVanaf art73_werkdag AlgemeneTermijnenwet.zoekruimte nominaal

/-- De `n`-de werkdag na dag `d`. -/
def werkdagNa : Nat → Dag → Dag
  | 0, d => d
  | n + 1, d => art73_c_einde (werkdagNa n d + 1)

/-- Art. 73: de laatste dag van een termijn. De dag van de gebeurtenis telt zelf niet mee (a) en een termijn in maanden eindigt op
dezelfde dag van de maand, of anders op de laatste (b). -/
@[artikel "73"]
def Termijn.laatsteDag (gebeurtenis : Dag) : Termijn → Dag
  | .dagen n => art73_c_einde (gebeurtenis + n)
  | .werkdagen n => werkdagNa n gebeurtenis
  | .weken n => art73_c_einde (gebeurtenis + Wetgeving.weken n)
  | .maanden n => art73_c_einde (Kalender.maandenLater gebeurtenis n)

/-- Een termijn wordt door het weekend of een feestdag nooit korter. -/
theorem art73_nietVroeger (d : Dag) (n : Nat) : Kalender.maandenLater d n ≤ (Termijn.maanden n).laatsteDag d :=
  (AlgemeneTermijnenwet.eersteVanaf_grens art73_werkdag AlgemeneTermijnenwet.zoekruimte _).1

set_option maxRecDepth 8000 in
/-- **Anders dan in de Algemene termijnenwet schuift hier ook een lange termijn op.** Zes maanden na vrijdag 26 juni 2026 is Tweede
Kerstdag, een zaterdag. De verordening geeft tot maandag 28 december; de Algemene termijnenwet laat termijnen van meer dan drie maanden staan
(art. 4 onder a). -/
theorem art73_langeTermijnSchuiftOp :
    Kalender.datumVan ((Termijn.maanden 6).laatsteDag (Datum.nr ⟨2026, 6, 26⟩)) = ⟨2026, 12, 28⟩ ∧
    (AlgemeneTermijnenwet.einddag (Datum.nr ⟨2026, 6, 26⟩) (.maanden 6)).map Kalender.datumVan = some ⟨2026, 12, 26⟩ := by
  decide

end Wetgeving.Procedureverordening
