import Basis.Verwijzing
import Wetgeving.Rijk.Wegenverkeerswet1994.H01.Begrippen

/-!
# Wegenverkeerswet 1994, hoofdstuk II: verkeersgedrag (art. 5, 10 en 18)

Bron: BWBR0006622, toestand 1 september 2026. <https://wetten.overheid.nl/BWBR0006622/2026-09-01>

* Art. 5 is het algemene gevaar- en hinderverbod. APV 2:11 lid 3, 2:19 lid 3, 2:47 lid 2 en
  5:15 lid 3 onder a wijken voor situaties "waarin wordt voorzien door artikel 5".
* Art. 10 (wedstrijden op de weg) noemt de toelichting bij APV 2:24.
* Art. 18 lid 1 wijst het orgaan aan dat verkeersbesluiten neemt; de toelichting bij APV 5:33
  verwijst ernaar.

Of gevaar of hinder "kan worden veroorzaakt" is een oordeel over de concrete situatie en dus
een invoergegeven.
-/

namespace Wetgeving.Wegenverkeerswet1994

/-! ## Art. 5: gevaar en hinder op de weg -/

/-- In welke mate een gevolg intreedt. Art. 5 noemt beide graden: "wordt veroorzaakt of kan
worden veroorzaakt", "wordt gehinderd of kan worden gehinderd". -/
@[artikel "5"]
inductive Art5_Mate where
  | geen
  | mogelijk
  | feitelijk
  deriving DecidableEq, Repr

/-- Treedt het gevolg op of kan het optreden? -/
def Art5_Mate.minstensMogelijk : Art5_Mate → Bool
  | .geen => false
  | _ => true

/-- Een gedraging, met de plaats waar het gevaar of de hinder zich voordoet. De gedraging zelf
hoeft niet op de weg plaats te vinden en de dader hoeft geen weggebruiker te zijn: art. 5
richt zich tot "een ieder" (bijv. prikkeldraad boven een fietspad, APV 2:19). -/
@[artikel "5"]
structure Art5_Gedraging where
  /-- Waar het gevaar ontstaat of het verkeer wordt gehinderd. -/
  plaats : Wegvak
  gevaar : Art5_Mate := .geen
  hinderVoorHetVerkeer : Art5_Mate := .geen
  deriving DecidableEq, Repr

/-- Art. 5: "Het is een ieder verboden zich zodanig te gedragen dat gevaar op de weg wordt
veroorzaakt of kan worden veroorzaakt of dat het verkeer op de weg wordt gehinderd of kan
worden gehinderd." -/
@[artikel "5"]
def art5_verboden (g : Art5_Gedraging) : Bool :=
  art1_lid1_b_weg g.plaats && (g.gevaar.minstensMogelijk || g.hinderVoorHetVerkeer.minstensMogelijk)

/-- Art. 5 is een gevaarzettingsdelict: dreigend gevaar volstaat. -/
theorem art5_mogelijkGevaar_volstaat (w : Wegvak) (h : art1_lid1_b_weg w = true) :
    art5_verboden { plaats := w, gevaar := .mogelijk } = true := by
  simp [art5_verboden, h, Art5_Mate.minstensMogelijk]

/-- Buiten de weg (art. 1 lid 1 onder b) verbiedt art. 5 niets. -/
theorem art5_alleenOpDeWeg (g : Art5_Gedraging) (h : art1_lid1_b_weg g.plaats = false) :
    art5_verboden g = false := by
  simp [art5_verboden, h]

/-! ## Art. 10: wedstrijden op de weg -/

/-- Een rit met voertuigen. -/
@[artikel "10"]
structure Art10_Rit where
  plaats : Wegvak
  metVoertuigen : Bool := true
  /-- Ter vaststelling of vergelijking van prestaties van deelnemers, voertuigen, onderdelen of
  bedrijfsstoffen. -/
  prestatievergelijking : Bool
  deriving DecidableEq, Repr

/-- Art. 10 lid 2: wedstrijd is "elk rijden met voertuigen ter vaststelling of vergelijking van
prestaties hetzij van de deelnemers, hetzij van de voertuigen, hetzij van onderdelen daarvan,
hetzij van bedrijfsstoffen". -/
@[artikel "10" 2]
def art10_lid2_wedstrijd (r : Art10_Rit) : Bool :=
  r.metVoertuigen && r.prestatievergelijking

/-- De rol van een persoon bij een rit. -/
@[artikel "10"]
inductive Art10_Rol where
  /-- Houdt (organiseert) de wedstrijd. -/
  | houder
  /-- Lid 3: bestuurder van een voertuig waarmee wordt deelgenomen. -/
  | bestuurder
  /-- Lid 3: eigenaar of houder van een voertuig die daarmee doet of laat deelnemen. -/
  | eigenaarDieLaatDeelnemen
  /-- Bijv. een toeschouwer. -/
  | overig
  deriving DecidableEq, Repr

/-- Art. 10 lid 3: wie als deelnemer wordt beschouwd. -/
@[artikel "10" 3]
def art10_lid3_deelnemer : Art10_Rol → Bool
  | .bestuurder | .eigenaarDieLaatDeelnemen => true
  | _ => false

/-- Art. 10 lid 1: "Het is verboden op de weg een wedstrijd met voertuigen te houden of daaraan
deel te nemen." -/
@[artikel "10" 1]
def art10_lid1_verboden (r : Art10_Rit) (rol : Art10_Rol) : Bool :=
  art1_lid1_b_weg r.plaats && art10_lid2_wedstrijd r &&
    (rol == .houder || art10_lid3_deelnemer rol)

/-- Een toeschouwer overtreedt art. 10 niet. -/
theorem art10_toeschouwer (r : Art10_Rit) : art10_lid1_verboden r .overig = false := by
  simp [art10_lid1_verboden, art10_lid3_deelnemer]

/-! ## Art. 18: bevoegdheid tot verkeersbesluiten -/

/-- De beheerder van de weg waarop het verkeersbesluit betrekking heeft. -/
@[artikel "18"]
inductive Art18_Wegbeheerder where
  | rijk
  | provincie
  | waterschap
  /-- Lid 1 onder d: "andere wegen", in de praktijk de gemeentelijke wegen. -/
  | ander
  deriving DecidableEq, Repr

/-- De organen die art. 18 lid 1 aanwijst. -/
@[artikel "18"]
inductive Art18_Orgaan where
  | minister
  | gedeputeerdeStaten
  | algemeenBestuurWaterschap
  | dagelijksBestuurWaterschap
  | burgemeesterEnWethouders
  | bestuurscommissie
  deriving DecidableEq, Repr

/-- Art. 18 lid 1: wie het verkeersbesluit neemt. `doorgegeven`: het algemeen bestuur van het
waterschap (onder c) of burgemeester en wethouders (onder d) hebben de bevoegdheid bij besluit
aan het dagelijks bestuur of een door hen ingestelde bestuurscommissie gegeven. Bij het Rijk
en de provincie heeft `doorgegeven` geen betekenis. -/
@[artikel "18" 1]
def art18_lid1_bevoegd : Art18_Wegbeheerder → (doorgegeven : Bool) → Art18_Orgaan
  | .rijk, _ => .minister
  | .provincie, _ => .gedeputeerdeStaten
  | .waterschap, false => .algemeenBestuurWaterschap
  | .waterschap, true => .dagelijksBestuurWaterschap
  | .ander, false => .burgemeesterEnWethouders
  | .ander, true => .bestuurscommissie

/-- Op gemeentelijke wegen neemt het college de verkeersbesluiten, tenzij het een
bestuurscommissie heeft ingesteld. -/
theorem art18_gemeentelijkeWeg :
    art18_lid1_bevoegd .ander false = .burgemeesterEnWethouders := rfl

/-- Art. 18 lid 2: na overdracht van het beheer blijven de verkeersbesluiten van de
oorspronkelijke beheerder van kracht totdat zij zijn vervangen. -/
@[artikel "18" 2]
def art18_lid2_vanKracht (besluitOorspronkelijkeBeheerder vervangen : Bool) : Bool :=
  besluitOorspronkelijkeBeheerder && !vervangen

/-- Gaat een rijksweg over naar de gemeente, dan blijft een verkeersbesluit van de minister gelden tot burgemeester en wethouders,
die dan bevoegd zijn, het vervangen. Een besluit dat er niet was, ontstaat niet door de overdracht. -/
theorem art18_lid2_rijkswegNaarGemeente (was vervangen : Bool) :
    art18_lid1_bevoegd .rijk false = .minister ∧ art18_lid1_bevoegd .ander false = .burgemeesterEnWethouders ∧
      (art18_lid2_vanKracht was vervangen = true ↔ was = true ∧ vervangen = false) := by
  cases was <;> cases vervangen <;> decide

end Wetgeving.Wegenverkeerswet1994
