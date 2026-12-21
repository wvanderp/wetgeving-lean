/-! Omgevingswet art. 1.1 en bijlage, onderdeel A, op de APV-peildatum 9 februari 2024. -/

namespace Wetgeving.Omgevingswet

/-- Bijlage A, bij art. 1.1: feiten over de constructie op de plaats van bestemming.
De beoordeling van onder meer de omvang en de bestemming is invoer. -/
structure Constructie where
  constructieVanEnigeOmvang : Bool := false
  verbondenMetGrond : Bool := false
  vindtSteunInOfOpGrond : Bool := false
  bedoeldOmTerPlaatseTeFunctioneren : Bool := false
  schipGebruiktVoorVerblijf : Bool := false
  bestemdVoorVaart : Bool := false
  gebruiktVoorVaart : Bool := false

/-- Art. 1.1 en bijlage A, bouwwerk: de grondverbinding of steun mag direct of indirect
zijn. Bouwwerkgebonden installaties gelden als deel van de constructie. -/
def art1_1_bouwwerk (c : Constructie) : Bool :=
  c.constructieVanEnigeOmvang && (c.verbondenMetGrond || c.vindtSteunInOfOpGrond) &&
    c.bedoeldOmTerPlaatseTeFunctioneren &&
    !(c.schipGebruiktVoorVerblijf && c.bestemdVoorVaart && c.gebruiktVoorVaart)

/-- Art. 1.1 en bijlage A, beperkingengebied: aanwijzing bij of krachtens de wet en regels
vanwege mogelijke gevolgen van activiteiten voor een aanwezig werk of object. -/
def art1_1_beperkingengebied (wettelijkAangewezen regelsTerBeschermingVanWerkOfObject : Prop) : Prop :=
  wettelijkAangewezen ∧ regelsTerBeschermingVanWerkOfObject

/-- Art. 1.1 en bijlage A, beperkingengebiedactiviteit: een activiteit binnen een
beperkingengebied. De gebiedsaanwijzing en de ligging van de activiteit zijn invoer. -/
def art1_1_beperkingengebiedactiviteit {Activiteit Gebied : Type}
    (isBeperkingengebied : Gebied → Prop) (binnen : Activiteit → Gebied → Prop)
    (a : Activiteit) : Prop :=
  ∃ g, isBeperkingengebied g ∧ binnen a g

/-- Art. 1.1 en bijlage A, omgevingsplanactiviteit: een activiteit met een vergunningplicht
uit het plan of een activiteit in strijd met het plan. -/
def art1_1_omgevingsplanactiviteit (vergunningplichtVolgensPlan strijdigMetPlan : Prop) : Prop :=
  vergunningplichtVolgensPlan ∨ strijdigMetPlan

end Wetgeving.Omgevingswet
