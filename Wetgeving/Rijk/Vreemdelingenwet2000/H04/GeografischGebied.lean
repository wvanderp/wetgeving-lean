import Basis.Verwijzing

/-!
# Vreemdelingenwet 2000, art. 55.0a: een asielzoeker toewijzen aan een gebied

Bron: BWBR0011823, toestand 17 december 2026 (Stb. 2026, 127). <https://wetten.overheid.nl/BWBR0011823/2026-12-17>

De voorwaarden staan in art. 4.51a en 4.51b van het Vreemdelingenbesluit 2000.
-/

namespace Wetgeving.Vreemdelingenwet2000

/-- Een toewijzing aan een gebied. -/
@[artikel "55.0a" 1, artikel "55.0a" 2]
structure Gebiedstoewijzing where
  /-- Lid 1: de asielprocedure loopt nog. -/
  asielprocedureLoopt : Bool
  /-- Lid 1: het zorgt voor een snelle, efficiënte en effectieve verwerking van de aanvraag (oordeel). -/
  voorVerwerking : Bool := false
  /-- Lid 1: het dient de spreiding, met oog voor de capaciteit van de gebieden (oordeel). -/
  voorSpreiding : Bool := false
  /-- Lid 2: de vreemdeling kreeg schriftelijk bericht van de toewijzing en de grenzen. -/
  schriftelijkGemeld : Bool := true
  deriving DecidableEq, Repr

/-- Art. 55.0a lid 1: de minister kan toewijzen. -/
@[artikel "55.0a" 1]
def Gebiedstoewijzing.mogelijk (t : Gebiedstoewijzing) : Bool := t.asielprocedureLoopt && (t.voorVerwerking || t.voorSpreiding)

/-- Art. 55.0a lid 1 en 2: de toewijzing bindt de vreemdeling. Interpretatiekeuze: zonder schriftelijk bericht kan hij de grenzen niet kennen en bindt zij hem niet. -/
@[artikel "55.0a" 1, artikel "55.0a" 2]
def Gebiedstoewijzing.bindt (t : Gebiedstoewijzing) : Bool := t.mogelijk && t.schriftelijkGemeld

/-- Spreiding alleen is genoeg; de vreemdeling hoeft geen aanleiding te geven. -/
theorem art55_0a_spreidingGenoeg : ({ asielprocedureLoopt := true, voorSpreiding := true } : Gebiedstoewijzing).bindt = true := rfl

/-- Na de asielprocedure houdt elke toewijzing op. -/
theorem art55_0a_naProcedure (t : Gebiedstoewijzing) (h : t.asielprocedureLoopt = false) : t.bindt = false := by
  simp [Gebiedstoewijzing.bindt, Gebiedstoewijzing.mogelijk, h]

end Wetgeving.Vreemdelingenwet2000
