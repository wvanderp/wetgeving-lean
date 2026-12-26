import Basis.Verwijzing
import Wetgeving.Rijk.BesluitActiviteitenLeefomgeving.H02.Zorgplicht

/-!
# Bruidsschat, art. 22.41: op welke activiteiten afdeling 22.3 van toepassing is

Art. 7.1 Invoeringsbesluit Omgevingswet (BWBR0044923, toestand van 1 oktober 2026; art. 7.1 is sinds 1 januari 2024 niet gewijzigd) zet deze regels in het
tijdelijke deel van ieder omgevingsplan (Omgevingswet art. 22.1 onder c). De wettenbank geeft de
tekst niet; die staat in Stb. 2020, 400, gewijzigd bij Stb. 2020, 557, Stb. 2021, 98, Stb. 2022, 172
en Stb. 2022, 181. De artikelnummers 22.x zijn die van het omgevingsplan zelf.
-/

namespace Wetgeving.InvoeringsbesluitOmgevingswet

open Wetgeving.BesluitActiviteitenLeefomgeving (MbaFeiten Oogmerk)

/-- Waar de activiteit in hoofdzaak plaatsvindt. -/
inductive Plaats where
  /-- In, op of aan een bouwwerk (art. 22.18). -/
  | bouwwerk
  /-- Op een open erf of terrein (art. 22.20). -/
  | openErfOfTerrein
  /-- In de openbare buitenruimte: straat, plein, park (art. 22.41 lid 2 onder c). -/
  | openbareBuitenruimte
  /-- Op het water, buiten een bouwwerk. -/
  | water
  deriving DecidableEq, Repr

/-- Art. 22.41 lid 2 onder e: een evenement. -/
@[artikel "22.41" 2]
structure Evenement where
  opEvenementenlocatie : Bool := false
  /-- Festiviteit als bedoeld in art. 5.68 Besluit kwaliteit leefomgeving. -/
  festiviteitArt5_68Bkl : Bool := false
  /-- Bij of krachtens een gemeentelijke verordening zijn geluidregels gesteld. -/
  geluidregelsInVerordening : Bool := false
  deriving DecidableEq, Repr

/-- De aard van de activiteit, voor zover art. 22.41 lid 2 er onderscheid naar maakt. -/
inductive Aard where
  /-- Onder a. -/
  | wonen
  /-- Onder b: bouw-, sloop- of onderhoudswerk aan een bouwwerk of terrein. -/
  | bouwSloopOfOnderhoud
  /-- Onder d: doorgaand verkeer op wegen, vaarwegen en spoorwegen. -/
  | doorgaandVerkeer
  /-- Onder e. -/
  | evenement (e : Evenement)
  /-- Onder f: mobiele installatie op weiland, akker of bos (geen verplaatsbaar mijnbouwwerk). -/
  | mobieleInstallatieOpLand
  /-- Onder g: brug, viaduct, tunnel of beweegbare waterkering. -/
  | infrastructuur
  /-- Een andere activiteit, zoals een bedrijf, horeca, winkel of sportclub. -/
  | andere
  deriving DecidableEq, Repr

/-- Overlast die de activiteit veroorzaakt of kan veroorzaken, voor zover de zorgplichten van
art. 22.18 lid 2 en 22.20 lid 3 haar noemen. -/
inductive Overlast where
  /-- Onder a: rook, roet, walm, stof, stank, vocht of irriterend materiaal. -/
  | rookOfStank
  /-- Onder b. -/
  | geluid | trilling | dieren | verontreiniging
  /-- Onder c: niet in zindelijke staat door nalaten van normaal onderhoud. -/
  | onzindelijk
  /-- Niet genoemd: licht. "In elk geval" laat andere overlast wel toe. -/
  | licht
  /-- Het uiterlijk aanzien: geen overlast of hinder. -/
  | uiterlijkAanzien
  deriving DecidableEq, Repr

/-- Art. 22.54 lid 4: installaties bij detailhandel. -/
@[artikel "22.54" 4]
structure Detailhandel where
  /-- Onder a: gezamenlijk vermogen van de elektromotoren in watt, zonder motoren van 0,25 kW of
  minder. -/
  elektromotorenWatt : Nat := 0
  /-- Onder b: nominaal thermisch ingangsvermogen van de grootste stookinstallatie in kW. -/
  stookinstallatieKw : Nat := 0
  deriving DecidableEq, Repr

/-- Feiten over een activiteit. -/
structure Activiteitfeiten where
  aard : Aard := .andere
  plaats : Plaats
  /-- Bijlage A Omgevingswet, milieubelastende activiteit: kan nadelige gevolgen voor het milieu
  veroorzaken (en is geen lozingsactiviteit of wateronttrekking). -/
  milieubelastend : Bool := false
  /-- Feiten waarmee hoofdstuk 3 Bal de activiteit wel of niet aanwijst. -/
  mba : MbaFeiten := {}
  /-- Art. 22.54 lid 4: `some` als het om activiteiten bij detailhandel gaat. -/
  detailhandel : Option Detailhandel := none

/-- Art. 22.41 lid 2 onder e. De drie onderdelen zijn met "of" verbonden: één is genoeg. -/
@[artikel "22.41" 2]
def art22_41_evenementUitgezonderd (e : Evenement) : Bool :=
  !e.opEvenementenlocatie || !e.festiviteitArt5_68Bkl || e.geluidregelsInVerordening

/-- Art. 22.41 lid 2 (tekst na Stb. 2022, 172): de uitzonderingen. -/
@[artikel "22.41" 2]
def art22_41_lid2_uitgezonderd (a : Activiteitfeiten) : Bool :=
  a.plaats == .openbareBuitenruimte ||
  match a.aard with
  | .wonen | .bouwSloopOfOnderhoud | .doorgaandVerkeer | .mobieleInstallatieOpLand
  | .infrastructuur => true
  | .evenement e => art22_41_evenementUitgezonderd e
  | .andere => false

/-- Art. 22.41 leden 1 en 2: afdeling 22.3 (milieubelastende activiteiten) is van toepassing. De
uitzonderingen van lid 3 (lozingen) en lid 4 (§ 22.3.7) spelen voor de APV geen rol. -/
@[artikel "22.41"]
def art22_41_vanToepassing (a : Activiteitfeiten) : Bool :=
  a.milieubelastend && !art22_41_lid2_uitgezonderd a

/-- Wat iemand op straat doet, valt nooit onder afdeling 22.3. De geluid- en zorgplichtregels voor
bedrijven raken APV 4:6 in de openbare buitenruimte dus niet. -/
theorem art22_41_openbare_ruimte_niet (a : Activiteitfeiten)
    (h : a.plaats = .openbareBuitenruimte) : art22_41_vanToepassing a = false := by
  simp [art22_41_vanToepassing, art22_41_lid2_uitgezonderd, h]

/-- Een evenement met geluidregels in de APV valt erbuiten, ook op een evenementenlocatie. -/
theorem art22_41_evenement_met_eigen_regels (a : Activiteitfeiten) (e : Evenement)
    (ha : a.aard = .evenement e) (h : e.geluidregelsInVerordening = true) :
    art22_41_vanToepassing a = false := by
  simp [art22_41_vanToepassing, art22_41_lid2_uitgezonderd, ha, art22_41_evenementUitgezonderd, h]

/-! ## De zorgplichten -/

/-- Art. 22.42: de oogmerken van afdeling 22.3 (veiligheid, gezondheid, milieu). -/
@[artikel "22.42"]
def art22_42_oogmerk : Overlast → Bool
  | .uiterlijkAanzien => false
  | _ => true

/-- Art. 22.44 leden 1 en 4: de specifieke zorgplicht regelt deze overlast. Voor activiteiten die
hoofdstuk 3 Bal aanwijst, geldt in plaats daarvan art. 2.11 Bal. -/
@[artikel "22.44"]
def art22_44_regelt (a : Activiteitfeiten) (o : Overlast) : Bool :=
  art22_41_vanToepassing a && art22_42_oogmerk o &&
    !BesluitActiviteitenLeefomgeving.art2_1_aangewezen a.mba

/-- Art. 22.18 lid 2: zorgplicht voor wie in, op of aan een bouwwerk overlast veroorzaakt of kan
veroorzaken. Ook bewoners vallen eronder. -/
@[artikel "22.18" 2]
def art22_18_regelt (a : Activiteitfeiten) (o : Overlast) : Bool :=
  a.plaats == .bouwwerk && o != .uiterlijkAanzien

/-- Art. 22.20 lid 3: dezelfde zorgplicht op een open erf of terrein. -/
@[artikel "22.20" 3]
def art22_20_regelt (a : Activiteitfeiten) (o : Overlast) : Bool :=
  a.plaats == .openErfOfTerrein && o != .uiterlijkAanzien

/-- De hond in de tuin: art. 22.20 noemt overlast door dieren, dus het omgevingsplan regelt haar.
Dezelfde hond op straat valt buiten alle drie de zorgplichten. -/
theorem art22_20_hond_in_tuin_en_op_straat :
    let tuin : Activiteitfeiten := { aard := .wonen, plaats := .openErfOfTerrein }
    let straat : Activiteitfeiten := { aard := .wonen, plaats := .openbareBuitenruimte }
    art22_20_regelt tuin .dieren = true ∧ art22_44_regelt tuin .dieren = false ∧
    art22_20_regelt straat .dieren = false ∧ art22_18_regelt straat .dieren = false ∧
    art22_44_regelt straat .dieren = false := by decide

end Wetgeving.InvoeringsbesluitOmgevingswet
