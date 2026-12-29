import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Hypotheek
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Pand
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Tekortkoming

/-!
# Verzuim (Boek 6) en verkoop door de pand- of hypotheekhouder (Boek 3)

Art. 3:248 en 3:268 laten de schuldeiser het onderpand verkopen als de schuldenaar in verzuim is. Wat verzuim is, staat in art. 6:81–6:83.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- **Een betalingsachterstand is nog geen verzuim.** Is er geen termijn verstreken en geen ingebrekestelling, dan mag de bank het huis en de pandhouder de zaak niet verkopen, ook al is de schuld opeisbaar. Na een verstreken termijn mag het wel. -/
theorem verkoopNaVerzuim (u : Dag) : let t (g : List Verzuimgrond) : Tekortkoming := { opeisbaar := u, oorzaak := { schuld := true }, gronden := g }
    art3_248_magVerkopen ((t []).inVerzuim (u + 1)) false false = false ∧ (Hypotheekverhaal.openbaar true).toegestaan ((t []).inVerzuim (u + 1)) true = false ∧
    art3_248_magVerkopen ((t [.termijn u]).inVerzuim (u + 1)) false false = true ∧ (Hypotheekverhaal.openbaar true).toegestaan ((t [.termijn u]).inVerzuim (u + 1)) true = true := by
  have h0 := Tekortkoming.art6_81_alleenOpeisbaar { opeisbaar := u, oorzaak := { schuld := true } } (u + 1) rfl
  have h1 := (Tekortkoming.art6_83_a_grens u).2.1
  simp only [h0, h1]
  decide

/-- **Een schuldeiser die zelf in verzuim is, kan niet uitwinnen**, met pand noch hypotheek (art. 6:61 en 6:62). -/
theorem verkoopBijSchuldeisersverzuim (t : Tekortkoming) (s : Schuldeisersverzuim) (d : Dag) (h : Hypotheekverhaal) (hs : t.schuldeiser = some s) (ho : s.op d = true) (a b f : Bool) :
    art3_248_magVerkopen (t.inVerzuim d) a b = false ∧ h.toegestaan (t.inVerzuim d) f = false ∧
      s.laatExecutieToe d true = false := by
  simp [t.art6_61_geenVerzuim s d hs ho, art3_248_magVerkopen, Hypotheekverhaal.toegestaan,
    Schuldeisersverzuim.laatExecutieToe, ho]

end Wetgeving.BurgerlijkWetboek
