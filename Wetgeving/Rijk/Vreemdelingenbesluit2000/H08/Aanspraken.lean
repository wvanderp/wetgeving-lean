import Basis.Verwijzing
import Wetgeving.Rijk.Vreemdelingenwet2000.H03.Verblijf

/-!
# Vreemdelingenbesluit 2000, art. 8.3: geen vergunning zonder rechtmatig verblijf

Bron: BWBR0011825, toestand 1 januari 2024, geldend op 9 februari 2024.

Art. 8.3 berust op art. 10 lid 1, tweede volzin, Vw. De APV noemt het alleen in de toelichting bij 1:8,
maar het werkt rechtstreeks op vergunningen van de APV: het is een weigeringsgrond naast de APV.
-/

namespace Wetgeving.Vreemdelingenbesluit2000

/-- Lid 1: de beschikkingen van andere wetten. -/
inductive Wetsbeschikking where
  /-- a. -/
  | kansspelen30b | kansspelen30h
  /-- b. -/
  | alcoholwet3
  /-- c. -/
  | particuliereBeveiliging2 | particuliereBeveiliging7
  /-- d. -/
  | personenvervoer76
  | andere
  deriving DecidableEq, Repr

@[artikel "8.3" 1]
def art8_3_lid1_genoemd (b : Wetsbeschikking) : Bool := b != .andere

/-- Lid 2: waarop een vergunning of ontheffing van een gemeente, provincie, waterschap of
gemeenschappelijke regeling betrekking heeft. -/
inductive Onderwerp where
  | standplaats | markt | venten | collecteren | evenement
  /-- Beroepsmatige of bedrijfsmatige activiteiten. -/
  | beroepOfBedrijf
  | ander
  deriving DecidableEq, Repr

@[artikel "8.3" 2]
def art8_3_lid2_genoemd (o : Onderwerp) : Bool := o != .ander

/-- **Aanvulling op APV 1:8**: de aanvrager kan op de dag van de beslissing geen aanspraak maken op de
vergunning of ontheffing. Bruikbaar bij APV 2:25 (evenement), 2:28 (openbare inrichting), 3:3
(seksbedrijf), 5:13 (collecteren), 5:15 (venten), 5:18 (standplaats) en 5:23 (snuffelmarkt). -/
@[artikel "8.3" 2]
def art8_3_lid2_geenAanspraak (aanvrager : Vreemdelingenwet2000.Verblijf) (dag : Dag)
    (o : Onderwerp) : Bool :=
  Vreemdelingenwet2000.verblijftInStrijd aanvrager dag && art8_3_lid2_genoemd o

/-- Wie zonder verblijfsrecht een standplaats aanvraagt, heeft er geen aanspraak op; een vergunning
voor bijvoorbeeld een uitweg valt buiten lid 2. -/
example :
    art8_3_lid2_geenAanspraak { status := .andere } 0 .standplaats = true ∧
    art8_3_lid2_geenAanspraak { status := .andere } 0 .ander = false ∧
    art8_3_lid2_geenAanspraak { status := .nederlander } 0 .standplaats = false := by decide

end Wetgeving.Vreemdelingenbesluit2000
