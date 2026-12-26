import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.Beperkingengebied
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H5.Gemeenschappelijk
import Wetgeving.Gemeente.Nissewaard.OmgevingsplanNissewaard.H22.Plan

/-!
# Hoofdstuk 5 — gedeelde afbakening met de Omgevingswet (5:20, 5:24, 5:25 en 5:30)

De feiten staan in `Wetgeving.APVNissewaard2020.Beperkingengebiedactiviteit` (H2). Hoofdstuk 5 noemt niet overal dezelfde
werken en regelingen:

* 5:24 lid 4 en 5:25 lid 3: alleen bij een *waterstaatswerk*; Omgevingswet, provincie en waterschap;
* 5:20 lid 1 (weg of waterstaatswerk) en 5:30 lid 2: Omgevingswet en provincie, geen waterschap.

Het omgevingsplan telt mee bij 5:25 en 5:30 (`planVoorzietOpWater`), niet bij 5:20 en de eerste
route van 5:24. Die twee vragen om een *beperkingengebiedactiviteit*, dus om een aangewezen
beperkingengebied bij het werk. Het Rijk, de provincie en het waterschap wijzen die aan.
Hoofdstuk 22 van het omgevingsplan (tekst van Stb. 2020, 400) noemt geen beperkingengebied; de
lokale plandelen zijn daarop niet nagezocht. 5:25 en 5:30 gaan ook over andere situaties waarin
krachtens de Omgevingswet is voorzien.
-/

namespace Wetgeving.APVNissewaard2020

namespace Beperkingengebiedactiviteit

/-- APV 5:24 lid 4 en 5:25 lid 3: regels voor een beperkingengebiedactiviteit bij een
waterstaatswerk. De drie velden over een weg tellen niet mee. **Interpretatie:** een zorgplicht of
vangnetbepaling telt als "regels gesteld", zodat het soort activiteit niet uitmaakt. Engere lezing:
alleen als er voor de activiteit een inhoudelijke regel is
(`WaterschapsverordeningHollandseDelta.art2_128_inhoudelijkeRegels`). -/
def regelsWaterstaatswerk (a : Beperkingengebiedactiviteit) : Bool :=
  regelsGesteld { a with rijksweg := none, provincialeWeg := none, waterschapsweg := none }

/-- APV 5:20 lid 1 en 5:30 lid 2: regels bij of krachtens de Omgevingswet of in de provinciale
omgevingsverordening. **Interpretatie:** de waterschapsverordening telt niet mee. Zij berust wel op
art. 2.5 Omgevingswet, maar deze leden noemen de provinciale verordening (art. 2.6) apart en het
waterschap niet, terwijl 5:24 en 5:25 beide noemen. Ruimere lezing: `regelsGesteld`. -/
def regelsRijkOfProvincie (a : Beperkingengebiedactiviteit) : Bool :=
  a.rijksregels || a.provincialeRegels

/-- De ruimere lezing verschilt precies door de waterschapsverordening. -/
theorem regelsGesteld_iff (a : Beperkingengebiedactiviteit) :
    a.regelsGesteld = (a.regelsRijkOfProvincie || a.waterschapsregels) := rfl

/-- Een activiteit die alleen in het beperkingengebied van een weg ligt, zoals op een brug, wordt
door 5:24 en 5:25 niet uitgezonderd. -/
example : voorbeeldProvincialeBerm.regelsWaterstaatswerk = false ∧
    voorbeeldProvincialeBerm.regelsRijkOfProvincie = true := by decide

/-- De zorgplichtkeuze maakt uit: een beroepsvaartuig afmeren in het beperkingengebied van het
waterschap valt alleen onder de zorgplicht en het vangnet, niet onder een eigen regel. -/
theorem regelsWaterstaatswerk_zorgplicht :
    let f : Wetgeving.WaterschapsverordeningHollandseDelta.Art1_3_Feiten :=
      { binnenBeperkingengebied := true, activiteit := .andere }
    regelsWaterstaatswerk { waterschapswater := some f } = true ∧
      Wetgeving.WaterschapsverordeningHollandseDelta.art2_128_inhoudelijkeRegels f = false := by
  decide

end Beperkingengebiedactiviteit

namespace H5

open Wetgeving.OmgevingsplanNissewaard (LokaalDeel plan)

/-- Een regel van het omgevingsplan (een voorschrift krachtens de Omgevingswet, art. 2.4) stelt op
deze plaats een specifieke eis aan de activiteit op het water. Een bestemming alleen telt
niet mee. -/
def planVoorzietOpWater (d : LokaalDeel Locatie) (dag : Dag) (l : Locatie) : Bool :=
  Wetgeving.Omgevingswet.art4_1_planVoorziet (plan d dag) l
    { gebruik := .ander, feiten := { plaats := .water } }

/-- Zonder lokaal plan voorziet het omgevingsplan op het water nergens in: de rijksregels in het
plan gaan daar niet over. -/
theorem planVoorzietOpWater_leeg (dag : Dag) (l : Locatie) :
    planVoorzietOpWater {} dag l = false := by
  simp only [planVoorzietOpWater]
  rfl

end H5

end Wetgeving.APVNissewaard2020
