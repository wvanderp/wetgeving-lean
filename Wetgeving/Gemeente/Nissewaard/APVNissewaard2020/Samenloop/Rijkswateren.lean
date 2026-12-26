import Wetgeving.Rijk.Binnenvaartpolitiereglement.H09.Rijksvaarwegen
import Wetgeving.Rijk.Binnenvaartpolitiereglement.H10.Zeehavens

/-!
# De rijkswateren langs Nissewaard

In welke bijlagen van het Binnenvaartpolitiereglement de Oude Maas, het Spui en het Hartelkanaal staan.
-/

namespace Wetgeving.APVNissewaard2020.Samenloop

open Wetgeving.Binnenvaartpolitiereglement

/-- De rijkswateren langs Nissewaard. -/
inductive NissewaardWater where
  | oudeMaas | spui | hartelkanaal
  deriving DecidableEq, Repr

/-- De bijlagen van hoofdstuk 9 waarin het water staat. -/
def NissewaardWater.bijlagen : NissewaardWater → List String
  | .oudeMaas => ["9", "14a", "15a", "15b", "16", "17a", "11"]
  | .spui => ["14a", "14b"]
  | .hartelkanaal => ["9", "10", "15b", "17a", "11"]

/-- De vermeldingen kloppen met de lijsten. Op de Oude Maas en het Spui is ligplaats nemen
verboden (art. 9.03 lid 1; op het Spui sinds 2025 met een uitzondering voor kleine schepen), op het Hartelkanaal niet op grond van bijlage 14; op de Oude Maas
varen kleine schepen alleen met motor (art. 9.04 lid 1) en zeilplanken niet op de doorgaande
vaart (art. 9.05 lid 1). -/
theorem nissewaard_bijlagen :
    bijlage14a.contains "de Oude Maas" = true ∧ bijlage14a.contains "het Spui en de Beningen" = true ∧
      bijlage14b.contains "Het Spui en de Beningen" = true ∧
      bijlage15a.contains "de Oude Maas" = true ∧ bijlage16.contains "de Oude Maas" = true ∧
      bijlage17a.contains "de Oude Maas" = true ∧ bijlage17a.contains "het Hartelkanaal" = true ∧
      bijlage9.contains "de Oude Maas, alsmede de havens aan deze vaarweg" = true ∧
      bijlage9.contains "het Hartelkanaal, alsmede de havens aan deze vaarweg" = true ∧
      bijlage10.contains "het Hartelkanaal, alsmede de havens aan deze vaarweg" = true := by
  decide

/-- Het Spui staat in bijlage 14 (ligplaatsverbod) maar niet in bijlage 15 (kleine schepen alleen met motor) of 16 (zeilplanken). Een kleine zeilboot
zonder motor mag het Spui op en er buiten het vaarwater ook liggen; op de Oude Maas mag hij niet eens varen. -/
theorem nissewaard_spui :
    bijlage15a.contains "het Spui" = false ∧ bijlage16.contains "het Spui" = false := by decide

/-- Het onderdeel van bijlage 11 waaronder een water langs Nissewaard valt: de Oude Maas onder 3,
het Hartelkanaal onder 2. Het Spui staat niet in bijlage 11; daar geldt hoofdstuk 10 niet. -/
def NissewaardWater.bijlage11 : NissewaardWater → Option Nat
  | .oudeMaas => some 3
  | .hartelkanaal => some 2
  | .spui => none

end Wetgeving.APVNissewaard2020.Samenloop
