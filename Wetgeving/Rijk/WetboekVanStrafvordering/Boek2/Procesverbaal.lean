import Basis.Verwijzing

/-!
# Wetboek van Strafvordering, art. 152 en 153: het proces-verbaal

Bron: BWBR0001903, toestand 2024-01-01_0, geldend op 9 februari 2024.

Deze module heeft geen andere wetten nodig, omdat onder meer de Algemene wet bestuursrecht (art. 5:48) op het proces-verbaal rust.
-/

namespace Wetgeving.WetboekVanStrafvordering

/-- Een proces-verbaal van een opsporingsambtenaar (art. 152 en 153). -/
@[artikel "152", artikel "153"]
structure Procesverbaal where
  /-- Art. 152 lid 1: opgemaakt door een ambtenaar die met de opsporing is belast. -/
  doorOpsporingsambtenaar : Bool
  /-- Art. 153 lid 1: op ambtseed. -/
  opAmbtseed : Bool
  /-- Art. 153 lid 1: zonder ambtseed: na hoeveel uur beëdigd voor een hulpofficier van justitie. -/
  beedigdNaUren : Option Nat := none
  /-- Art. 153 lid 2: persoonlijk opgemaakt. -/
  persoonlijk : Bool
  gedagtekend : Bool
  ondertekend : Bool
  deriving DecidableEq, Repr

/-- Art. 153: is het proces-verbaal in orde? Op ambtseed, of binnen twee keer vierentwintig uur beëdigd. De redenen van wetenschap staan er zo
veel mogelijk in; dat is geen voorwaarde. -/
@[artikel "152" 1, artikel "153" 1, artikel "153" 2]
def Procesverbaal.inOrde (p : Procesverbaal) : Bool :=
  p.doorOpsporingsambtenaar && (p.opAmbtseed || p.beedigdNaUren.any (fun u => decide (u ≤ 48))) && p.persoonlijk && p.gedagtekend &&
    p.ondertekend

/-- Art. 152 lid 1 en 2: moet er een proces-verbaal komen? Van elk opgespoord feit en alles wat tot opsporing is verricht, ten spoedigste, tenzij
het openbaar ministerie ervan laat afzien. -/
@[artikel "152" 1, artikel "152" 2]
def art152_opmaken (feitOfVerrichting openbaarMinisterieZietAf : Bool) : Bool := feitOfVerrichting && !openbaarMinisterieZietAf

end Wetgeving.WetboekVanStrafvordering
