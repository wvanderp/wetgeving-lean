import Wetgeving.Rijk.RijkswetNederlanderschap.H07.Rechtsbescherming
import Wetgeving.Rijk.Vreemdelingenwet2000.H03.Verblijf

/-!
# Rijkswet op het Nederlanderschap en Vreemdelingenwet 2000: na de intrekking

Wie het Nederlanderschap verliest door aansluiting bij een organisatie op de lijst (art. 14 lid 4), kan daarna ook ongewenst worden verklaard
(art. 67 van de Vreemdelingenwet 2000). Eén beroep gaat dan over beide besluiten (art. 22a lid 7).
-/

namespace Wetgeving.RijkswetNederlanderschap

open Vreemdelingenwet2000 (Verblijf Grond art67_lid3_blijft)

/-- **Bij het beroep tegen de intrekking staat ook het verblijf op het spel.** De ongewenstverklaring die het beroep omvat, laat van het rechtmatig verblijf
hooguit het wachten op een asielaanvraag over. -/
theorem art22a_lid7_verblijf (v : Verblijf) (r : Grond) (h : art22a_lid7_omvatOngewenstverklaring v.ongewenstVerklaard = true)
    (hr : v.blijftOver r = true) : art67_lid3_blijft v r = true := by
  have h : v.ongewenstVerklaard = true := h
  simp [Verblijf.blijftOver, h] at hr
  exact hr.2

end Wetgeving.RijkswetNederlanderschap
