import Basis.Kalender

/-!
# Basis: terugrekenen in maanden

`Kalender.maandenLater` telt vooruit; hier de andere kant op, voor termijnen vóór een dag.
-/

namespace Wetgeving

/-- De dag die `n` maanden vóór dagnummer `d` ligt, geklemd op de laatste dag van die maand: 31 augustus min 18 maanden is
28 februari. Zo wordt teruggerekend waar de tekst een termijn vóór een dag stelt: "ten vroegste vijf maanden voor de oprichting"
(art. 2:93a lid 1 BW), "niet eerder dan zes maanden voor" (art. 2:94a, 2:94b, 2:204a en 2:204b BW), "achttien maanden voor" (art. 2:359b lid 4 BW)
en "ten hoogste zes maanden voor de datum van de aangifte" (art. 1:28a lid 1 BW).
Andere lezing: vooruitrekenen vanaf de vroegere dag; dan is 28 februari te vroeg voor 31 augustus min zes maanden. -/
def Kalender.maandenEerder (d : Dag) (n : Nat) : Dag :=
  let dat := Kalender.datumVan d
  let totaal := dat.jaar * 12 + (dat.maand - 1) - n
  let j := totaal / 12
  let m := totaal % 12 + 1
  (⟨j, m, min dat.dag (Kalender.maandLengte j m)⟩ : Datum).nr

end Wetgeving
