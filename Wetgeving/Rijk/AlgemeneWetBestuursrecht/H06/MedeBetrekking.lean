import Basis.Verwijzing

/-!
# Awb: een procedure die ook over een ander besluit gaat

Bron: BWBR0005537, toestand 2024-01-01_0, geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0005537/2024-02-09>

Vijf artikelen gebruiken dezelfde constructie: art. 4:19 (dwangsom bij niet tijdig beslissen), 4:125 (bijkomende
beschikkingen over een geldschuld), 5:31c (toepassing en kosten van bestuursdwang), 5:39 (invordering van een dwangsom)
en 6:19 (het nieuwe besluit). De eerste vier eisen dat de belanghebbende het andere besluit betwist; art. 6:19 werkt van
rechtswege. De gedeelde regel staat hier, de artikelen zelf staan bij hun onderwerp.
-/

namespace Wetgeving.Awb

/-- De procedure die al loopt. -/
inductive Procedure where
  | bezwaar
  | beroep
  | hogerBeroep
  /-- Een verzoek om voorlopige voorziening: de regels gelden dan overeenkomstig. -/
  | voorlopigeVoorziening
  deriving DecidableEq, Repr

/-- Wat er met het andere besluit gebeurt. -/
inductive Meelot where
  /-- De lopende procedure gaat er niet over. -/
  | valtErbuiten
  /-- Het wordt in de lopende procedure behandeld. -/
  | wordtMeegenomen
  /-- De bestuursrechter verwijst de beslissing erover naar een ander orgaan. -/
  | verwezen
  deriving DecidableEq, Repr

/-- Lid 1 en 2 van art. 4:19, 5:31c en 5:39, en lid 1–3 van art. 4:125: een betwist besluit wordt meegenomen. Alleen de
bestuursrechter kan verwijzen, als behandeling door een ander orgaan gewenst is; in bezwaar kan dat niet. -/
def medeBetrekking (p : Procedure) (betwist behandelingElders : Bool) : Meelot :=
  if !betwist then .valtErbuiten
  else if behandelingElders && p != .bezwaar then .verwezen
  else .wordtMeegenomen

/-- Wat niet wordt betwist, valt buiten de procedure; daarvoor moet de belanghebbende zelf opkomen. -/
theorem medeBetrekking_nietBetwist (p : Procedure) (e : Bool) : medeBetrekking p false e = .valtErbuiten := rfl

/-- In bezwaar blijft een betwist besluit altijd bij het bestuursorgaan. -/
theorem medeBetrekking_bezwaar (e : Bool) : medeBetrekking .bezwaar true e = .wordtMeegenomen := by
  cases e <;> rfl

/-- Lid 3 van art. 4:19, 5:31c en 5:39, en lid 4 van art. 4:125: buiten bezwaar legt de belanghebbende zo mogelijk een
afschrift over. -/
def medeBetrekking_afschriftInOrde (p : Procedure) (mogelijk overgelegd : Bool) : Bool :=
  p == .bezwaar || !mogelijk || overgelegd

end Wetgeving.Awb
