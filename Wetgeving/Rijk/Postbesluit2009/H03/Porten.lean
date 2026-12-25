import Basis.Verwijzing

/-!
# Postbesluit 2009, art. 6 en 7: betalen en aanbieden

Bron: BWBR0025577, toestand 1 juli 2026. <https://wetten.overheid.nl/BWBR0025577/2026-07-01>
-/

namespace Wetgeving.Postbesluit2009

/-- Hoe je porto kunt betalen. Art. 6 noemt alleen de eerste twee. -/
@[artikel "6" 1]
inductive Betaalwijze where
  | postzegel
  | postzegelafdruk
  /-- Een code die je op de envelop schrijft. -/
  | code
  | onlineLabel
  | aanDeBalie
  deriving DecidableEq, Repr

/-- Art. 6 lid 1: porto kan "op verschillende manieren" worden betaald, "maar in elk geval door middel van postzegels of
postzegelafdrukken". -/
@[artikel "6" 1]
def art6_lid1_voldoet (wijzen : List Betaalwijze) : Bool :=
  decide (2 ≤ wijzen.eraseDups.length) && (wijzen.contains .postzegel || wijzen.contains .postzegelafdruk)

/-- **De postzegel kan niet zomaar verdwijnen.** Alleen codes, labels en de balie is te weinig, en alleen postzegels ook. Het besluit zegt
niet dat elke ooit verkochte postzegel geldig blijft. -/
theorem art6_postzegelBlijft : art6_lid1_voldoet [.code, .onlineLabel, .aanDeBalie] = false ∧
    art6_lid1_voldoet [.postzegel] = false ∧ art6_lid1_voldoet [.postzegel, .code] = true := by decide

/-- Waar iemand een poststuk achterlaat. -/
@[artikel "7" 1]
inductive Aanbieding where
  | brievenbusVanVerlener
  | dienstverleningspunt
  /-- Bijvoorbeeld in de brievenbus van een ander postbedrijf. -/
  | elders
  deriving DecidableEq, Repr

/-- Art. 7 lid 1: is het poststuk op de juiste plek aangeboden? -/
@[artikel "7" 1]
def art7_lid1_aangeboden (a : Aanbieding) : Bool := a != .elders

end Wetgeving.Postbesluit2009
