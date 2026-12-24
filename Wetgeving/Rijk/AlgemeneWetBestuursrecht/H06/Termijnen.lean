import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender

/-!
# Awb, art. 6:7–6:11 en 6:15: de termijn voor bezwaar en beroep

Bron: BWBR0005537, toestand 2024-01-01_0, geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0005537/2024-02-09>

Art. 6:15 lid 1 en 2 (doorzending) staat in `Behandeling.lean`.
-/

namespace Wetgeving.Awb

/-- Art. 6:7: zes weken. -/
@[artikel "6:7"]
def art6_7_termijn : AlgemeneTermijnenwet.Termijnduur := .weken 6

/-- Art. 6:7 en 6:8 lid 1: de laatste dag. De termijn begint op de dag na `beginpunt`, in de regel de dag van de
bekendmaking. -/
@[artikel "6:7", artikel "6:8" 1]
def art6_8_laatsteDag (beginpunt : Dag) : Option Dag :=
  AlgemeneTermijnenwet.einddag beginpunt art6_7_termijn

/-- Art. 6:8 lid 1 en 4: het beginpunt voor `art6_8_laatsteDag` bij beroep. Dat is de bekendmaking, maar de
terinzagelegging als het besluit tot belanghebbenden is gericht en met afdeling 3.4 is voorbereid. -/
@[artikel "6:8" 1, artikel "6:8" 4]
def art6_8_beginpuntBeroep (gerichtTotBelanghebbenden afdeling3_4 : Bool) (bekendgemaakt terInzage : Dag) : Dag :=
  if gerichtTotBelanghebbenden && afdeling3_4 then terInzage else bekendgemaakt

/-- Bijzondere beginpunten van de termijn (art. 6:8 lid 2 en 3). -/
@[artikel "6:8" 2, artikel "6:8" 3]
inductive Art6_8_Bijzonder where
  /-- Lid 2: bezwaar tegen een besluit waartegen alleen bepaalde belanghebbenden administratief beroep konden instellen.
  `eindeAdministratiefBeroep`: de laatste dag van die beroepstermijn, die ongebruikt is verstreken. -/
  | naAdministratiefBeroep (eindeAdministratiefBeroep : Dag)
  /-- Lid 3: beroep tegen een besluit dat goedkeuring nodig heeft; de bekendmaking van het goedkeuringsbesluit. -/
  | naGoedkeuring (goedkeuringBekendgemaakt : Dag)
  deriving DecidableEq, Repr

/-- Art. 6:8 lid 2 en 3: het beginpunt voor `art6_8_laatsteDag` in deze gevallen. -/
@[artikel "6:8" 2, artikel "6:8" 3]
def Art6_8_Bijzonder.beginpunt : Art6_8_Bijzonder → Dag
  | .naAdministratiefBeroep d | .naGoedkeuring d => d

/-- Hoe en wanneer een bezwaar- of beroepschrift is ingediend. -/
@[artikel "6:9"]
structure Indiening where
  ontvangen : Dag
  /-- De dag waarop het stuk ter post is bezorgd; `none` als het niet per post is verzonden. -/
  terPost : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 6:9: op tijd is een stuk dat vóór het einde van de termijn is ontvangen (lid 1), of dat vóór dat einde ter
post is bezorgd en niet later dan een week na afloop is ontvangen (lid 2). -/
@[artikel "6:9"]
def art6_9_tijdig (laatsteDag : Dag) (i : Indiening) : Bool :=
  decide (i.ontvangen ≤ laatsteDag) ||
    i.terPost.any fun p => decide (p ≤ laatsteDag) && decide (i.ontvangen ≤ laatsteDag + weken 1)

/-- Art. 6:10 lid 1: een stuk van vóór het begin van de termijn is niet om die reden niet-ontvankelijk als het besluit
al tot stand was gekomen, of de indiener dat redelijkerwijs kon menen. -/
@[artikel "6:10" 1]
def art6_10_nietTeVroeg (eersteDag : Dag) (i : Indiening) (totStandGekomen konDatMenen : Bool) : Bool :=
  decide (eersteDag ≤ i.ontvangen) || totStandGekomen || konDatMenen

/-- Art. 6:10 lid 2: de behandeling van een te vroeg ingediend stuk kan wachten tot de termijn begint. -/
@[artikel "6:10" 2]
def art6_10_lid2_magAanhouden (eersteDag nu : Dag) (i : Indiening) : Bool :=
  decide (i.ontvangen < eersteDag) && decide (nu < eersteDag)

/-- Art. 6:15 lid 3: de dag die telt als een stuk eerst bij een onbevoegd orgaan is ingediend: de dag van die indiening,
behalve bij kennelijk onredelijk gebruik van procesrecht. -/
@[artikel "6:15" 3]
def art6_15_lid3_dagVanIndiening (bijOnbevoegd : Option Dag) (kennelijkOnredelijk : Bool) (bijBevoegd : Dag) : Dag :=
  if kennelijkOnredelijk then bijBevoegd else bijOnbevoegd.getD bijBevoegd

/-- Art. 6:9 en 6:11: de termijn staat niet in de weg, omdat het stuk op tijd is of omdat de indiener
redelijkerwijs niet in verzuim is geweest. -/
@[artikel "6:11"]
def art6_11_termijnGeenBeletsel (laatsteDag : Dag) (i : Indiening) (nietInVerzuim : Bool) : Bool :=
  art6_9_tijdig laatsteDag i || nietInVerzuim

end Wetgeving.Awb
