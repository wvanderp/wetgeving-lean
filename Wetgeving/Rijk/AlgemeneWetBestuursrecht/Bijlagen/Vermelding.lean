import Basis.Verwijzing

/-!
# Awb, bijlagen: een besluit opzoeken in een lijst van regelingen

Bron: BWBR0005537, toestand 2026-12-17.
<https://wetten.overheid.nl/BWBR0005537/2026-12-17>

De drie bijlagen zijn lijsten van besluiten, geordend naar de regeling waarop zij berusten. Bij veel regelingen staan
voorwaarden in gewone taal ("voor zover het betreft …"). Die zijn hier letterlijk opgenomen maar niet uitgerekend: of
een besluit eraan voldoet, is invoer.
-/

namespace Wetgeving.Awb

/-- Eén vermelding in een bijlage. -/
structure Bijlagevermelding where
  /-- De regeling, met de naam zoals de bijlage haar schrijft. Leeg als de bijlage het besluit zelf omschrijft. -/
  regeling : String
  /-- De artikelen of voorwaarden. Leeg als de hele regeling is genoemd. -/
  omschrijving : String := ""
  onderdelen : List String := []
  /-- De vermelding zegt uitdrukkelijk dat zij ook geldt voor een besluit dat een algemeen verbindend voorschrift is. -/
  ookVoorschriften : Bool := false
  deriving DecidableEq, Repr

/-- De regeling is zonder beperking genoemd. -/
def Bijlagevermelding.geheel (v : Bijlagevermelding) : Bool :=
  v.regeling != "" && v.omschrijving == "" && v.onderdelen.isEmpty

/-- Een besluit, met de regeling waarop het berust. -/
structure Besluitgrondslag where
  /-- De naam zoals de bijlage haar schrijft. -/
  regeling : String
  /-- Valt het besluit onder de omschrijving van deze vermelding? Alleen nodig bij vermeldingen met een omschrijving. -/
  past : Bijlagevermelding → Bool := fun _ => false

/-- Het besluit valt onder deze vermelding. -/
def Bijlagevermelding.omvat (v : Bijlagevermelding) (g : Besluitgrondslag) : Bool :=
  if v.geheel then v.regeling == g.regeling else (v.regeling == "" || v.regeling == g.regeling) && g.past v

/-- Het besluit staat in de lijst. -/
def Besluitgrondslag.staatIn (g : Besluitgrondslag) (lijst : List Bijlagevermelding) : Bool := lijst.any (·.omvat g)

end Wetgeving.Awb
