import Basis.Motivering
import Basis.Verwijzing

/-!
# HvJ EU 29 juli 2019, Torubarov: een vonnis zonder middel om het te doen naleven

Bron: ECLI:EU:C:2019:626 (C-556/17, Grote kamer), punten 72–78. Een overweging is hier een punt van het arrest.
-/

namespace Rechtspraak.TorubarovHvJ2019

open Wetgeving

/-- Voor welke uitspraken gelden punt 72 en 73? -/
inductive Reikwijdte where
  /-- Alleen als de rechter na een volledig onderzoek heeft beslist dat de verzoeker recht op bescherming heeft. Zo
  beschrijven punt 72 en het dictum het geval zelf ("in omstandigheden als in het hoofdgeding"). -/
  | naInhoudelijkOordeel
  /-- Voor elke uitspraak: strijd met art. 47 Handvest kan bestaan als de rechter "niet beschikt over enig middel om zijn
  uitspraak te doen naleven". Zo leest de Afdeling het arrest in 2022 (r.o. 5.5). -/
  | elkeUitspraak
  deriving DecidableEq, Repr

/-- Punt 72 en 73: is er strijd met art. 47 Handvest? `none`: het arrest zegt er bij deze lezing niets over. -/
@[overweging "72", overweging "73"]
def strijdMetArt47 (r : Reikwijdte) (inhoudelijkOordeel enigMiddelTotNaleving : Bool) : Vaststelling :=
  if enigMiddelTotNaleving then none
  else if inhoudelijkOordeel || r == .elkeUitspraak then some true
  else none

/-- De twee lezingen verschillen alleen bij een uitspraak zonder inhoudelijk oordeel, zoals een opdracht om alsnog te
beslissen. Ook dan zegt de smalle lezing niet dat het wél mag: het arrest zwijgt. -/
theorem lezingen_verschillen (inh middel : Bool) :
    strijdMetArt47 .naInhoudelijkOordeel inh middel ≠ strijdMetArt47 .elkeUitspraak inh middel ↔
      inh = false ∧ middel = false := by
  cases inh <;> cases middel <;> decide

/-- Bij geen enkele lezing zegt het arrest dat art. 47 in acht is genomen. -/
theorem nooit_vrijbrief (r : Reikwijdte) (inh middel : Bool) : strijdMetArt47 r inh middel ≠ some false := by
  cases r <;> cases inh <;> cases middel <;> decide

end Rechtspraak.TorubarovHvJ2019
