import Wetgeving.Rijk.WetKwaliteitIncassodienstverlening.H03.Handhaving

/-!
# Wet kwaliteit incassodienstverlening, hoofdstuk 5: samenwerking tussen toezichthouders (art. 19)

Bron: BWBR0046685, toestand 1 oktober 2026. <https://wetten.overheid.nl/BWBR0046685/2026-10-01>
-/

namespace Wetgeving.WetKwaliteitIncassodienstverlening

/-- Van welke wet een overtreding is ontdekt. -/
@[artikel "19" 1, artikel "19" 2]
inductive OvertredenWet where
  | consumentenbescherming
  | financieelToezicht
  /-- Deze wet, door iemand met dit beroep. -/
  | incasso (b : Beroep)
  deriving DecidableEq, Repr

/-- Wie een melding ontvangt. -/
@[artikel "19" 1, artikel "19" 2]
inductive Ontvanger where
  | autoriteitConsumentEnMarkt
  | autoriteitFinancieleMarkten
  | incassotoezicht (t : Toezichthouder)
  deriving DecidableEq, Repr

/-- Art. 19 lid 1 en 2: aan wie de overtreding "onverwijld" wordt gemeld. -/
@[artikel "19" 1, artikel "19" 2]
def art19_meldenAan : OvertredenWet → Ontvanger
  | .consumentenbescherming => .autoriteitConsumentEnMarkt
  | .financieelToezicht => .autoriteitFinancieleMarkten
  | .incasso .incassobureau => .incassotoezicht .aangewezenAmbtenaar
  | .incasso .gerechtsdeurwaarder => .incassotoezicht .persoonBFT
  | .incasso .advocaat => .incassotoezicht .deken

vereist WetHandhavingConsumentenbescherming voor art19_meldenAan omdat "art. 19 lid 1: overtredingen van die wet"
vereist WetOpHetFinancieelToezicht voor art19_meldenAan omdat "art. 19 lid 1: overtredingen van die wet"

/-- **De melding komt altijd bij degene die er toezicht op houdt**: de verdeling van art. 19 lid 2 is die van art. 14. -/
theorem art19_lid2_alsArt14 (b : Beroep) : art19_meldenAan (.incasso b) = .incassotoezicht (art14_toezichthouder b) := by cases b <;> rfl

/-- Art. 19 lid 5 en 6: gegevens delen mag, als de geheimhouding is gewaarborgd, het doel hetzelfde blijft en het eigen geheimhoudingsregime in acht wordt genomen. -/
@[artikel "19" 5, artikel "19" 6]
def art19_magDelen (voorGoedeTaakvervulling geheimhoudingGewaarborgd doelGewaarborgd regimeInAcht : Bool) : Bool :=
  voorGoedeTaakvervulling && (geheimhoudingGewaarborgd && doelGewaarborgd && regimeInAcht)

/-- Alle drie de waarborgen zijn nodig. -/
theorem art19_lid6_alleDrie (t g d r : Bool) : art19_magDelen t g d r = true ↔ t = true ∧ g = true ∧ d = true ∧ r = true := by
  cases t <;> cases g <;> cases d <;> cases r <;> decide

end Wetgeving.WetKwaliteitIncassodienstverlening
