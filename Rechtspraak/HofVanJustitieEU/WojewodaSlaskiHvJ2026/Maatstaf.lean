import Basis.Motivering
import Basis.Verwijzing

/-!
# HvJ EU 12 november 2026, Wojewoda Śląski: overmacht bij te laat beslissen

Bron: ECLI:EU:C:2026:979 (C-254/25), voorlopige editie, punten 24–47. Een overweging is hier een punt van het arrest. Het gaat om
studentenvergunningen (art. 34 Richtlijn 2016/801, 90 dagen). Polen had de termijnen stilgelegd en beroepen wegens te laat
beslissen uitgesloten.
-/

namespace Rechtspraak.WojewodaSlaskiHvJ2026

open Wetgeving

/-- Punt 34: is er overmacht, dan kan de lidstaat het niet halen van de termijn "niet worden verweten" en mag een beroep
daarover ongegrond zijn. -/
@[overweging "34"]
def verwijtbaar (termijnOverschreden overmacht : Bool) : Bool := termijnOverschreden && !overmacht

/-- Punt 35, eerste zin: beroept de lidstaat zich op overmacht, dan moet een rechter dat kunnen nagaan. -/
@[overweging "35"]
def punt35_toetsingVereist (beroepOpOvermacht : Bool) : Bool := beroepOpOvermacht

/-- Hoe ver reikt de tweede zin van punt 35: "Indien dit het geval is, dan legt artikel 47 van het Handvest deze
rechterlijke instantie echter geen verplichting op om die instantie te veroordelen tot een sanctie of tot betaling van een
schadevergoeding wegens het niet naleven van die termijn"? -/
inductive Lezing35 where
  /-- "Dit" slaat op de zin ervoor: aan de voorwaarden voor overmacht is voldaan. Punt 34 zegt hetzelfde. -/
  | bijOvermacht
  /-- Een algemene regel, ook zonder overmacht. Zo leest Rb. Den Haag, zittingsplaats Haarlem, het punt (r.o. 6.2). -/
  | altijd
  deriving DecidableEq, Repr

/-- Punt 35, tweede zin: is de rechter niet verplicht een sanctie op te leggen? `none`: het punt zegt er niets over. -/
@[overweging "35"]
def punt35_geenSanctieplicht (l : Lezing35) (overmachtVastgesteld : Bool) : Vaststelling :=
  if overmachtVastgesteld || l == .altijd then some true else none

/-- Naar de letter gelezen zwijgt het punt als er geen overmacht is vastgesteld. -/
theorem punt35_zonderOvermacht : punt35_geenSanctieplicht .bijOvermacht false = none := rfl

/-- Punt 47 en het dictum: het Unierecht verzet zich tegen een regeling die zonder overmacht de termijn uitstelt of opschort
én daarmee een vordering wegens te laat beslissen uitsluit. -/
@[overweging "47"]
def dictum_verzetZich (schortTermijnOp sluitVorderingUit overmacht : Bool) : Bool :=
  schortTermijnOp && sluitVorderingUit && !overmacht

/-- Een regeling die de termijn en het beroep intact laat, valt niet onder het dictum. Het arrest verbiedt haar dus niet,
maar keurt haar ook niet goed. -/
theorem dictum_nietBijOpenBeroep (o : Bool) : dictum_verzetZich false false o = false := rfl

end Rechtspraak.WojewodaSlaskiHvJ2026
