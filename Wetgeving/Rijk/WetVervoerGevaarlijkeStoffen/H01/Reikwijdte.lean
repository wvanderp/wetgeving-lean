import Basis.Verwijzing
/-!
# Wet vervoer gevaarlijke stoffen, art. 1–5: begrippen, reikwijdte en verboden

Bron: BWBR0007606, toestand 1 januari 2024 (`BWBR0007606_2024-01-01_0.xml`), geldend op de
peildatum 9 februari 2024. <https://wetten.overheid.nl/BWBR0007606/2024-02-09>
"Vervoermiddel" verwijst naar Richtlijn 2008/68/EG art. 2 (CELEX 32008L0068, tekst van het
Publicatieblad L 260 van 30 september 2008).

APV 2:73b wijkt voor deze wet bij het vervoeren of bij zich hebben van carbid. De kernvraag is
dus of een handeling met carbid onder art. 2 valt. Dat vraagt een **vervoermiddel**; wie carbid te
voet of op de fiets bij zich heeft, valt buiten de wet.

Aanwijzing van stoffen (art. 3) gebeurt via het Besluit en de Regeling vervoer over land van
gevaarlijke stoffen, die de tabellen van het ADR volgt. Of een stof daarin staat, is een feit.
-/

namespace Wetgeving.WetVervoerGevaarlijkeStoffen

/-! ## Begrippen (art. 1) -/

/-- Art. 1 lid 1, "gevaarlijke stoffen", onder a–l. -/
@[artikel "1" 1]
inductive Gevaarssoort where
  | ontplofbaar                  -- a
  | gasOnderDruk                 -- b
  | brandbareVloeistof           -- c
  | brandbareVasteStof           -- d
  | zelfontbrandend              -- e
  /-- f: stoffen die bij aanraking met water brandbare gassen ontwikkelen. -/
  | brandbaarGasMetWater
  | verbrandingbevorderend       -- g
  | organischPeroxide            -- h
  | giftig                       -- i
  | infectueus                   -- j
  | bijtend                      -- k
  /-- l: andere stoffen, alleen als zij krachtens art. 3 zijn aangewezen. -/
  | anders
  deriving DecidableEq, Repr

structure Stof where
  soorten : List Gevaarssoort := []
  /-- Art. 3 met het besluit en de regeling: aangewezen (onder a of b). -/
  aangewezen : Bool := false
  /-- Art. 2 lid 3: splijtstof, erts of radioactieve stof (Kernenergiewet). -/
  nucleair : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1 lid 1 en 2: een gevaarlijke stof, of een voorwerp dat haar bevat met behoud van de
gevaarlijke eigenschappen. -/
@[artikel "1"]
def art1_gevaarlijkeStof (s : Stof) : Bool :=
  s.soorten.any fun g => g != .anders || s.aangewezen

/-- Waarmee iemand de stof verplaatst. -/
inductive Middel where
  | teVoet
  /-- Fiets, bromfiets, motorfiets of een ander voertuig op minder dan vier wielen. -/
  | minderDanVierWielen
  /-- Motorvoertuig op ten minste vier wielen, met zijn maximumsnelheid in km/h. -/
  | motorvoertuigVierWielen (maximumsnelheid : Nat)
  | aanhangwagen
  /-- Mobiele machine of landbouw- of bosbouwtrekker, met de snelheid tijdens het vervoer. -/
  | landbouwtrekkerOfMobieleMachine (snelheid : Nat)
  | spoorwagen
  | schip
  deriving DecidableEq, Repr

/-- Art. 1 lid 1, "vervoermiddel": voertuig, vaartuig of wagen als bedoeld in Richtlijn
2008/68/EG. Een voertuig is een motorvoertuig op ten minste vier wielen met een maximumsnelheid
van meer dan 25 km/h, of een aanhangwagen; niet: trekkers en mobiele machines die tijdens het
vervoer niet harder dan 40 km/h rijden. -/
@[artikel "1" 1]
def art1_vervoermiddel : Middel → Bool
  | .motorvoertuigVierWielen v => decide (25 < v)
  | .landbouwtrekkerOfMobieleMachine v => decide (40 < v)
  | .aanhangwagen | .spoorwagen | .schip => true
  | .teVoet | .minderDanVierWielen => false

/-! ## Reikwijdte (art. 2) -/

/-- Art. 2 lid 1 onder a–j: de handelingen. -/
@[artikel "2" 1]
inductive Handeling where
  | vervoeren
  | aanbiedenOfAannemen
  | latenStaanOfLiggen
  | beladenOfLossen
  | nederleggen
  | verpakken
  | vullen
  | exploiteren
  | ontvangen
  /-- j: andere samenhangende handelingen waarvoor bij AMvB regels zijn gesteld. -/
  | overigeGeregeld
  /-- Bij zich hebben of opslaan zonder verband met vervoer. -/
  | geen
  deriving DecidableEq, Repr

structure Vervoer where
  stof : Stof
  handeling : Handeling
  middel : Middel
  /-- Lid 2: internationaal vervoer door of onder verantwoordelijkheid van een krijgsmacht. -/
  internationaalMilitair : Bool := false
  /-- Lid 4: het vervoer blijft binnen een afgesloten gebied en gaat niet over de openbare weg. -/
  binnenAfgeslotenGebied : Bool := false
  deriving DecidableEq, Repr

/-- **Art. 2**: de wet is van toepassing. Koppelpunt voor APV 2:73b lid 3. -/
@[artikel "2"]
def art2_vanToepassing (v : Vervoer) : Bool :=
  v.handeling != .geen && art1_gevaarlijkeStof v.stof && art1_vervoermiddel v.middel &&
    !v.internationaalMilitair && !v.stof.nucleair && !v.binnenAfgeslotenGebied

/-! ## Verboden (art. 3–5) -/

/-- Art. 3: hoe de stof met dit vervoermiddel is aangewezen. -/
@[artikel "3"]
inductive Aanwijzing where
  /-- Onder a: niet toegestaan. -/
  | nietToegestaan
  /-- Onder b: toegestaan mits de regels in acht zijn genomen. -/
  | voorwaardelijk
  | geen
  deriving DecidableEq, Repr

/-- Art. 4 en 5: verboden handelingen met aangewezen stoffen. -/
@[artikel "4"]
def art4_art5_verboden (v : Vervoer) (a : Aanwijzing) (regelsNageleefd : Bool) : Bool :=
  art2_vanToepassing v &&
    match a with
    | .nietToegestaan => true
    | .voorwaardelijk => !regelsNageleefd
    | .geen => false

/-! ## Carbid (APV 2:73b) -/

/-- Carbid (calciumacetylide) vormt met water acetyleengas; dat staat in APV 2:73a lid 1 zelf. Het
is dus een stof van art. 1 lid 1 onder f, ook zonder aanwijzing. -/
def carbid : Stof := { soorten := [.brandbaarGasMetWater] }

theorem carbid_gevaarlijk : art1_gevaarlijkeStof carbid = true := by decide

/-- Carbid vervoeren in een auto valt onder de wet; te voet, op de fiets of op een bromfiets
niet. -/
theorem carbid_vervoermiddel (m : Middel) :
    art2_vanToepassing { stof := carbid, handeling := .vervoeren, middel := m } =
      art1_vervoermiddel m := by
  have h : carbid.nucleair = false := rfl
  simp [art2_vanToepassing, carbid_gevaarlijk, h]

/-- Op een openbare plaats bij zich hebben zonder vervoer valt buiten de wet. -/
theorem bijZichHebben_buitenWet (v : Vervoer) (h : v.handeling = .geen) :
    art2_vanToepassing v = false := by simp [art2_vanToepassing, h]

end Wetgeving.WetVervoerGevaarlijkeStoffen
