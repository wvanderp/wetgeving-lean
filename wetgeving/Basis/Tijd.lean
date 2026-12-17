/-! Dagnummers en weken voor termijnen in verschillende regelingen. -/

namespace Wetgeving

/-- Een kalenderdag als dagnummer. Termijnen worden in dagen geteld. -/
abbrev Dag := Nat

/-- Een termijn in weken, omgerekend naar dagen. -/
def weken (n : Nat) : Nat := 7 * n

end Wetgeving
