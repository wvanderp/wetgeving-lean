import Basis.Verwijzing
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H04.BeschikkingVanRechtswege
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender

/-!
# Awb § 4.1.3.2: dwangsom bij niet tijdig beslissen

Bron: BWBR0005537, toestand 2024-01-01_0, geldend op 9 februari 2024. Art. 4:17, 4:18 en 4:20. De paragraaf geldt niet
als § 4.1.3.3 (beschikking van rechtswege) van toepassing is (art. 4:20a lid 2). Onderaan staan de
Awb-termijnen op de echte kalender, met de correctie van de Algemene termijnenwet.
-/

namespace Wetgeving.Awb

/-- Art. 4:17 lid 6: de uitzonderingen. -/
@[artikel "4:17" 6]
structure Art4_17_Uitzondering where
  onredelijkLaat : Bool := false
  aanvragerIsBelanghebbende : Bool := true
  kennelijkNietOntvankelijkOfOngegrond : Bool := false
  deriving DecidableEq, Repr

def Art4_17_Uitzondering.geldt (u : Art4_17_Uitzondering) : Bool :=
  u.onredelijkLaat || !u.aanvragerIsBelanghebbende || u.kennelijkNietOntvankelijkOfOngegrond

/-- Art. 4:17 lid 3 en 6: de eerste dwangsomdag, twee weken na een ingebrekestelling die is
ontvangen nadat de beslistermijn is verstreken. Zelfde telling als `art4_20d_eersteDwangsomdag`. -/
@[artikel "4:17"]
def art4_17_eersteDwangsomdag (fictieVanToepassing : Bool) (uitersteBeslisdatum : Dag)
    (ingebrekestelling : Dag) (u : Art4_17_Uitzondering)
    (corrigeerEinddag : Dag → Dag := id) : Option Dag :=
  if !art4_20a_sluitGewoneDwangsomUit fictieVanToepassing &&
      decide (uitersteBeslisdatum < ingebrekestelling) && !u.geldt then
    some (corrigeerEinddag (ingebrekestelling + weken 2))
  else none

/-- Art. 4:17 leden 1–2: de dwangsom in euro als op dag `beslist` alsnog is beslist (die dag telt
niet mee), over ten hoogste 42 dagen. -/
@[artikel "4:17"]
def art4_17_dwangsom (eerste beslist : Dag) : Nat :=
  art4_20d_dwangsom (min (beslist - eerste) 42)

/-- Art. 4:18: vaststelling binnen twee weken na de laatste dwangsomdag. -/
@[artikel "4:18"]
def art4_18_uitersteVaststelling (laatsteDwangsomdag : Dag)
    (corrigeerEinddag : Dag → Dag := id) : Dag :=
  corrigeerEinddag (laatsteDwangsomdag + weken 2)

/-- Art. 4:20: terugvorderen kan zolang nog geen vijf jaren zijn verstreken na de vaststelling. -/
@[artikel "4:20"]
def art4_20_kanTerugvorderen (vastgesteld nu : Dag) : Bool :=
  decide (nu ≤ Kalender.jarenLater vastgesteld 5)

/-- De tariefschijven stoppen vanzelf bij 42 dagen; het maximum is € 1.442. -/
theorem art4_17_maximum (n : Nat) : art4_20d_dwangsom n ≤ 1442 := by
  unfold art4_20d_dwangsom; omega

/-- Waar de lex silencio positivo geldt, is er geen gewone dwangsom (art. 4:20a lid 2). -/
theorem art4_17_nietBijFictie (d i : Dag) (u : Art4_17_Uitzondering) (c : Dag → Dag) :
    art4_17_eersteDwangsomdag true d i u c = none := rfl

/-! ## Op de kalender -/

set_option maxRecDepth 8000 in
/-- Art. 4:20c lid 1 met art. 1 Algemene termijnenwet: valt de laatste dag voor bekendmaking van
een beschikking van rechtswege op Hemelvaartsdag 2024, dan schuift zij door naar maandag 13 mei. -/
example : Kalender.datumVan (art4_20c_uitersteBekendmaking
      ⟨(Datum.nr ⟨2024, 4, 24⟩)⟩ AlgemeneTermijnenwet.verschuif) = ⟨2024, 5, 13⟩ := by decide

end Wetgeving.Awb
