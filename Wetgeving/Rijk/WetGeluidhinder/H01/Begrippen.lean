import Basis.Verwijzing
/-!
# Wet geluidhinder, art. 1: woning en geluidsgevoelige ruimte

Bron: BWBR0003227, toestand 1 mei 2017 (`BWBR0003227_2017-05-01_0.xml`), geldend op 31 december
2023. <https://wetten.overheid.nl/BWBR0003227/2023-12-31>

APV 4:5 lid 1 onder c beperkt de binnenwaarden voor onversterkte muziek in woningen tot
"geluidsgevoelige ruimten" uit deze wet en "verblijfsruimten" uit het Besluit geluidhinder.
-/

namespace Wetgeving.WetGeluidhinder

/-- Waarvoor een ruimte kennelijk wordt gebruikt of is bestemd. -/
inductive Ruimtefunctie where
  | slaapkamer | woonkamer | eetkamer
  /-- Keuken, met de oppervlakte in dm² (11 m² = 1100). -/
  | keuken (oppervlakte : Nat)
  /-- Badkamer, gang, berging, garage enz. -/
  | overig
  deriving DecidableEq, Repr

/-- Een ruimte. Bij gemengd gebruik telt iedere functie. -/
structure Ruimte where
  binnenWoning : Bool
  /-- "kennelijk als … wordt gebruikt". -/
  gebruik : List Ruimtefunctie
  /-- "of voor een zodanig gebruik is bestemd". -/
  bestemming : List Ruimtefunctie := []
  deriving DecidableEq, Repr

/-- Functies die een ruimte geluidsgevoelig maken; een keuken vanaf 11 m². -/
def Ruimtefunctie.gevoelig : Ruimtefunctie → Bool
  | .slaapkamer | .woonkamer | .eetkamer => true
  | .keuken m => decide (1100 ≤ m)
  | .overig => false

/-- Art. 1, "geluidsgevoelige ruimte": "ruimte binnen een woning voor zover die kennelijk als
slaap-, woon-, of eetkamer wordt gebruikt of voor een zodanig gebruik is bestemd, alsmede een keuken
van ten minste 11 m²". -/
@[artikel "1"]
def art1_geluidsgevoeligeRuimte (r : Ruimte) : Bool :=
  r.binnenWoning && (r.gebruik ++ r.bestemming).any (·.gevoelig)

/-- Op grond waarvan bewoning is toegestaan (art. 1, "woning"). -/
structure Bewoning where
  bestemmingsplan : Bool := false
  beheersverordening : Bool := false
  /-- Omgevingsvergunning in afwijking van plan of verordening (Wabo art. 2.12 lid 1). -/
  omgevingsvergunning : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1, "woning": "gebouw of gedeelte van een gebouw waar bewoning is toegestaan". Feitelijke
bewoning is niet genoeg en niet nodig. Art. 1.3 van het Besluit geluidhinder maakt uitzonderingen. -/
@[artikel "1"]
def art1_woning (gebouwOfDeel : Bool) (b : Bewoning) : Bool :=
  gebouwOfDeel && (b.bestemmingsplan || b.beheersverordening || b.omgevingsvergunning)

/-! ## Gevolgen -/

/-- Een keuken van 11 m² is geluidsgevoelig, een iets kleinere niet. -/
example : art1_geluidsgevoeligeRuimte ⟨true, [.keuken 1100], []⟩ = true ∧
    art1_geluidsgevoeligeRuimte ⟨true, [.keuken 1099], []⟩ = false := by decide

/-- Een woonkeuken van 9 m² waarin gegeten wordt, telt als eetkamer. -/
example : art1_geluidsgevoeligeRuimte ⟨true, [.keuken 900, .eetkamer], []⟩ = true := by decide

/-- Buiten een woning bestaat het begrip niet; daarvoor zijn er de verblijfsruimten van het
Besluit geluidhinder. -/
theorem buitenWoning (g b : List Ruimtefunctie) :
    art1_geluidsgevoeligeRuimte ⟨false, g, b⟩ = false := rfl

/-- Illegale bewoning maakt een gebouw geen woning. -/
example : art1_woning true {} = false := rfl

end Wetgeving.WetGeluidhinder
