import Basis.Verwijzing
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.Bijlage1.BebouwdeKommen

/-!
# Aanwijzingsbesluit hondenlosloopgebieden en -uitlaatstroken (CVDR397849/1)

Besluit van het college van 16 februari 2016 (Gemeenteblad 2016, 26098), op grond van art. 2:57
en 2:58 APV Nissewaard 2015 I. Geldt op 9 februari 2024. De plaatsen zijn gekleurd op vijf
themakaarten; de kleur van een plaats is een feit dat van de kaart wordt afgelezen.
-/

namespace Wetgeving.HondenlosloopgebiedenNissewaard

open Wetgeving.APVNissewaard2020.Bijlage1

/-- De markering van een plaats op de themakaart van de dorpskern. -/
inductive Kleur where
  | geel | groen
  deriving DecidableEq, Repr

/-- Een plaats op een van de themakaarten. -/
structure Kaartplaats where
  kern : Kern
  kleur : Option Kleur := none
  deriving DecidableEq, Repr

/-- De bijlage (nummer en themakaart) bij een kern, als het besluit die heeft. -/
def bijlage : Kern → Option (Nat × String)
  | .abbenbroek => some (1, "99-59-2049")
  | .geervliet => some (2, "99-59-2051")
  | .heenvliet => some (3, "99-59-2050")
  | .simonshaven => some (4, "99-59-2069")
  | .zuidland => some (5, "99-59-2068")
  | _ => none

/-- Art. 3: de dag na bekendmaking (3 maart 2016), zonder einddatum. -/
@[artikel "3"]
def art3_looptijd : Looptijd := ⟨⟨2016, 3, 4⟩, none⟩

/-- Art. 1: de aanlijnplicht (APV 2:57 lid 1 onder b) geldt niet op de gele plaatsen in
Abbenbroek en Heenvliet (bijlagen 1 en 3). Koppelpunt voor `uitloopplaats` in APV 2:57. -/
@[artikel "1"]
def art1_losloopgebied (p : Kaartplaats) (op : Datum) : Bool :=
  art3_looptijd.geldtOp op && (p.kern == .abbenbroek || p.kern == .heenvliet) &&
    p.kleur == some .geel

/-- Art. 2: de opruimplicht (APV 2:58 lid 1) geldt niet op de groene plaatsen in Abbenbroek,
Geervliet, Heenvliet, Simonshaven en Zuidland (bijlagen 1–5). Koppelpunt voor
`aangewezenPlaats` in APV 2:58. -/
@[artikel "2"]
def art2_uitlaatstrook (p : Kaartplaats) (op : Datum) : Bool :=
  art3_looptijd.geldtOp op && (bijlage p.kern).isSome && p.kleur == some .groen

/-- Een losloopgebied is geen uitlaatstrook: op een gele plaats mag de hond los, maar moet de
eigenaar opruimen; op een groene plaats is het andersom. -/
theorem art1_art2_sluitenElkaarUit (p : Kaartplaats) (d : Datum) :
    ¬ (art1_losloopgebied p d = true ∧ art2_uitlaatstrook p d = true) := by
  obtain ⟨k, c⟩ := p
  rcases c with _ | _ | _ <;> simp [art1_losloopgebied, art2_uitlaatstrook]

/-- **Bevinding.** Voor Spijkenisse, Hekelingen en Oudenhoorn wijst dit besluit niets aan. -/
theorem art1_art2_geenAanwijzing (k : Kern) (c : Option Kleur) (d : Datum)
    (h : k = .spijkenisse ∨ k = .hekelingen ∨ k = .oudenhoorn) :
    art1_losloopgebied ⟨k, c⟩ d = false ∧ art2_uitlaatstrook ⟨k, c⟩ d = false := by
  rcases h with rfl | rfl | rfl <;> simp [art1_losloopgebied, art2_uitlaatstrook, bijlage]

/-- Op de peildatum: een gele plaats in Heenvliet is een losloopgebied, in Zuidland niet. -/
example : art1_losloopgebied ⟨.heenvliet, some .geel⟩ peildatum = true ∧
    art1_losloopgebied ⟨.zuidland, some .geel⟩ peildatum = false ∧
    art2_uitlaatstrook ⟨.zuidland, some .groen⟩ peildatum = true := by decide

end Wetgeving.HondenlosloopgebiedenNissewaard
