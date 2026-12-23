import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender

/-!
# Invorderingswet 1990, art. 9 en 11: wanneer betaald moet zijn en de aanmaning

Bron: BWBR0004770, toestand 2024-01-01, geldend op 9 februari 2024. Art. 9 lid 1 en 10 en art. 11.
<https://wetten.overheid.nl/BWBR0004770/2024-02-09>
-/

namespace Wetgeving.Invorderingswet1990

/-- Art. 9 lid 1 en 10: een belastingaanslag is invorderbaar zes weken na de dagtekening van het aanslagbiljet. De
Algemene termijnenwet geldt niet. De afwijkingen van lid 2 tot en met 9 staan er niet in. -/
@[artikel "9" 1, artikel "9" 10]
def art9_lid1_invorderbaar (dagtekening : Dag) : Dag := dagtekening + weken 6

/-- Art. 11: is niet binnen de termijn betaald, dan maant de ontvanger schriftelijk aan. -/
@[artikel "11"]
def art11_aanmaning (betaaltermijnVerstreken betaald : Bool) : Bool :=
  betaaltermijnVerstreken && !betaald

/-- Art. 11: alsnog betalen kan "binnen twee weken na de dagtekening van de aanmaning". -/
@[artikel "11"]
def art11_uitersteBetaling (dagtekening : Dag) : Option Dag :=
  AlgemeneTermijnenwet.einddag dagtekening (.weken 2)

end Wetgeving.Invorderingswet1990
