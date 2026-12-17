/-!
# Basis: regelingsgegevens

Elke regeling onder `wetgeving/` heeft een rootmodule `wetgeving/<Map>.lean` met een
`Wetgeving.<Map>.regeling : Regelingsgegevens`. `tools/wetgeving.py sync` houdt die
rootmodules bij.
-/

namespace Wetgeving

structure Regelingsgegevens where
  /-- Naam van de map onder `wetgeving/`. -/
  map : String
  /-- Officiële of gangbare naam. -/
  naam : String
  /-- Identificatie, zoals BWBR…, CVDR… of CELEX, als die bekend is. -/
  id : Option String := none
  /-- Brondocument in de versie van de peildatum. -/
  bron : Option String := none
  deriving Repr

end Wetgeving
