import Basis.Verwijzing
import Wetgeving.Rijk.Politiewet2012.H01.Politie

/-!
# Politiewet 2012: gezag en driehoeksoverleg

Bron: BWBR0031788, toestand 2023-02-18_0. Art. 11, 12 en 13 lid 1.
-/

namespace Wetgeving.Politiewet2012

/-- Waarvoor de politie in een gemeente optreedt. -/
inductive Optreden where
  | openbareOrde | hulpverlening | strafrechtelijkeHandhaving | dienstVanJustitie
  deriving DecidableEq, Repr

inductive Gezag where
  | burgemeester | officierVanJustitie
  deriving DecidableEq, Repr

/-- Art. 11 lid 1 en 12 lid 1: onder wiens gezag de politie staat (als geen wet afwijkt). Dit
gezag kan ook de nodige aanwijzingen geven (lid 2). -/
@[artikel "11", artikel "12"]
def art11_12_gezag : Optreden → Gezag
  | .openbareOrde | .hulpverlening => .burgemeester
  | .strafrechtelijkeHandhaving | .dienstVanJustitie => .officierVanJustitie

/-- De deelnemers aan het driehoeksoverleg die art. 13 lid 1 altijd vraagt. -/
@[artikel "13"]
inductive Art13_Deelnemer where
  | burgemeester | officierVanJustitie | hoofdTerritoriaalOnderdeel
  deriving DecidableEq, Repr

/-- Art. 13 lid 1: overleg als bedoeld in art. 151b lid 2, 151c lid 3 en 154b lid 5
Gemeentewet, als alle drie deelnemen. -/
@[artikel "13" 1]
def art13_driehoeksoverleg (aanwezig : List Art13_Deelnemer) : Bool :=
  [Art13_Deelnemer.burgemeester, .officierVanJustitie, .hoofdTerritoriaalOnderdeel].all
    aanwezig.contains

example : art13_driehoeksoverleg [.burgemeester, .officierVanJustitie] = false := by decide

/-- **Dezelfde agent heeft twee bazen.** Voor de openbare orde en hulp is dat de burgemeester, voor het strafrecht de officier van justitie. Daarom zitten zij allebei in de driehoek van art. 13: ontbreekt een van hen,
dan is er geen overleg. -/
theorem art11_12_tweeBazen (o : Optreden) : (art11_12_gezag o = .burgemeester ↔ o = .openbareOrde ∨ o = .hulpverlening) ∧ (art11_12_gezag o = .officierVanJustitie ↔ o = .strafrechtelijkeHandhaving ∨ o = .dienstVanJustitie) ∧
    art13_driehoeksoverleg [.burgemeester, .officierVanJustitie, .hoofdTerritoriaalOnderdeel] = true ∧ art13_driehoeksoverleg [.burgemeester, .hoofdTerritoriaalOnderdeel] = false ∧
    art13_driehoeksoverleg [.officierVanJustitie, .hoofdTerritoriaalOnderdeel] = false := by cases o <;> decide

end Wetgeving.Politiewet2012
