import Basis.Verwijzing
import Basis.Tijd

/-!
# Vaststellingsbesluit Binnenvaartpolitiereglement: toepassingsgebied en bevoegde autoriteit

Bron: BWBR0003627, toestand 1 december 2016 (`BWBR0003627_2016-12-01_0.xml` uit de
BWB-repository), geldend tot 1 januari 2025 en dus op de peildatum 9 februari 2024.
<https://wetten.overheid.nl/BWBR0003627/2024-02-09>

APV 5:24, 5:25, 5:28 en 5:30 wijken voor het Binnenvaartpolitiereglement (BPR). Dat kan alleen als
het BPR op het water geldt; dat bepaalt art. 2 van dit besluit. De koppelpunten staan in
`Samenloop/Binnenvaartpolitiereglement.lean` van de APV.
-/

namespace Wetgeving.VaststellingsbesluitBinnenvaartpolitiereglement

/-- Art. 2 lid 1 onder a–g: de wateren waar het BPR niet (geheel) geldt. -/
@[artikel "2" 1]
inductive Uitgezonderd where
  /-- a: Boven-Rijn, Waal, Pannerdensch Kanaal, Neder-Rijn en Lek (Rijnvaartpolitiereglement). -/
  | rijntakken
  /-- b: havens, laad- en losplaatsen en recreatieplassen aan die vaarwegen, behalve de voorhavens
  van sluizen. -/
  | aanRijntakken
  /-- c. -/
  | westerschelde
  /-- d. -/
  | kanaalVanTerneuzen
  /-- e. -/
  | eemsmonding
  /-- f: de Nederlandse gedeelten van de gemeenschappelijke Maas. -/
  | gemeenschappelijkeMaas
  /-- g: zeewaarts van de lijn van lid 2. -/
  | zeewaarts
  deriving DecidableEq, Repr

/-- Water, voor art. 2 en 5. -/
structure Water where
  openbaar : Bool
  openVoorScheepvaart : Bool
  uitgezonderd : Option Uitgezonderd := none
  deriving DecidableEq, Repr

/-- Art. 2 lid 1: het hele BPR geldt op het water. -/
@[artikel "2" 1]
def art2_lid1_geldt (w : Water) : Bool :=
  w.openbaar && w.openVoorScheepvaart && w.uitgezonderd.isNone

/-- Een bepaling van het BPR, als hoofdstuk en nummer (8.08 is `⟨8, 8⟩`). -/
structure BprArtikel where
  hoofdstuk : Nat
  nummer : Nat
  deriving DecidableEq, Repr

/-- Art. 2 lid 3: de artikelen die ook op de Rijntakken en de daaraan gelegen havens en plassen
gelden: 8.01–8.08, 9.04 en 9.05. (Ook 1.01 onder A, 16°–18°, en 1.09 lid 1 onder a, maar dat zijn
onderdelen van een artikel; zij staan hier niet in.) -/
@[artikel "2" 3]
def art2_lid3_artikel (a : BprArtikel) : Bool :=
  (a.hoofdstuk == 8 && decide (1 ≤ a.nummer ∧ a.nummer ≤ 8)) ||
    (a.hoofdstuk == 9 && (a.nummer == 4 || a.nummer == 5))

/-- Art. 2: geldt de bepaling op dit water? -/
@[artikel "2"]
def art2_geldt (w : Water) (a : BprArtikel) : Bool :=
  w.openbaar && w.openVoorScheepvaart &&
    (match w.uitgezonderd with
      | none => true
      | some .rijntakken | some .aanRijntakken => art2_lid3_artikel a
      | some _ => false)

/-- Op water waarvoor het hele BPR geldt, geldt elke bepaling. -/
theorem art2_lid1_alles (w : Water) (a : BprArtikel) (h : art2_lid1_geldt w = true) :
    art2_geldt w a = true := by
  simp only [art2_lid1_geldt, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  simp [art2_geldt, h.1.1, h.1.2, h.2]

/-- Een afgesloten sloot of stadsvijver zonder scheepvaart valt niet onder het BPR. -/
theorem art2_geenScheepvaart (w : Water) (a : BprArtikel) (h : w.openVoorScheepvaart = false) :
    art2_geldt w a = false := by
  simp [art2_geldt, h]

/-- Art. 5 lid 1: wie de bevoegde autoriteit aanwijst. -/
@[artikel "5" 1]
inductive Aanwijzer where
  | minister
  | bestuurOpenbaarLichaam
  | burgemeesterEnWethouders
  deriving DecidableEq, Repr

/-- Beheer van de vaarweg (art. 5 lid 1 onder a–c). -/
inductive Beheer where
  | rijk
  | anderOpenbaarLichaam
  | geen
  deriving DecidableEq, Repr

/-- Art. 5 lid 1. -/
@[artikel "5" 1]
def art5_lid1_aanwijzer : Beheer → Aanwijzer
  | .rijk => .minister
  | .anderOpenbaarLichaam => .bestuurOpenbaarLichaam
  | .geen => .burgemeesterEnWethouders

/-- Art. 5 lid 2: bepalingen waarvoor ook de politie bevoegde autoriteit is. De lijst
noemt de leden; leeg betekent het hele artikel (1.14 en 1.20). -/
@[artikel "5" 2]
def art5_lid2_politie : List (BprArtikel × List Nat) :=
  [(⟨1, 10⟩, [4]), (⟨1, 12⟩, [3, 4]), (⟨1, 13⟩, [2, 3]), (⟨1, 14⟩, []), (⟨1, 15⟩, [2]),
   (⟨1, 17⟩, [1]), (⟨1, 20⟩, []), (⟨6, 19⟩, [6]), (⟨7, 2⟩, [3])]

/-- Art. 7a: overtreding van het BPR, of van voorwaarden bij een aanwijzing, vergunning,
vrijstelling of ontheffing, is een strafbaar feit. -/
@[artikel "7a"]
def art7a_strafbaar (overtredingBpr overtredingVoorwaarde : Bool) : Bool :=
  overtredingBpr || overtredingVoorwaarde

end Wetgeving.VaststellingsbesluitBinnenvaartpolitiereglement
