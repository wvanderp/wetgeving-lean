import Wetgeving.Rijk.WetMilieubeheer.H10.Afvalstoffen

/-!
# APV 5:5 en 5:34 en de afvalregels van de Wet milieubeheer

Wanneer de Wet milieubeheer in de situatie voorziet en de APV dus wijkt.
-/

namespace Wetgeving.APVNissewaard2020.Samenloop

open Wetgeving.WetMilieubeheer

/-- APV 5:5: een wrak waarvan de houder zich wil ontdoen, lekt olie. De wet voorziet erin, en het
APV-verbod wijkt. -/
example : voorziet .december2023
    { voorwerp := { voornemensTeOntdoen := true }, handeling := .nalaten,
      nadeligeGevolgen := true, wistOfKonWeten := true } = true := by decide

/-- APV 5:5: een verwaarloosde auto die de eigenaar wil houden en opknappen, is geen afvalstof. -/
example : voorziet .december2023
    { voorwerp := {}, handeling := .nalaten, nadeligeGevolgen := true, wistOfKonWeten := true } =
      false := by decide

/-- APV 5:34: tuinafval verbranden buiten een inrichting is in beide teksten verboden. -/
example (t : Tekst) : art10_2_verboden t
    { voorwerp := { ontdoet := true, uitHuishouden := true }, handeling := .verbranden } = true := by
  cases t <;> decide

end Wetgeving.APVNissewaard2020.Samenloop
