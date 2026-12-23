import Basis.Verwijzing
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H01.Begrippen
import Wetgeving.Rijk.Bekendmakingswet.H01.Bekendmaking

/-!
# Awb afdeling 3.6: bekendmaking en inwerkingtreding van besluiten

Bron: BWBR0005537, toestand 2024-01-01_0, geldend op 9 februari 2024. Art. 3:40–3:42.
-/

namespace Wetgeving.Awb

open Wetgeving.Bekendmakingswet (Lichaam Besluitsoort Plaatsing)

/-- Tot wie een besluit zich richt (art. 3:41 en 3:42). -/
inductive Adressering where
  /-- Gericht tot een of meer belanghebbenden, onder wie de aanvrager. -/
  | belanghebbenden
  /-- Niet tot belanghebbenden gericht: algemene strekking, zoals een gebiedsaanwijzing. -/
  | nietGericht (soort : Besluitsoort)
  deriving DecidableEq, Repr

/-- Wat er met een besluit is gebeurd om het bekend te maken. -/
inductive Bekendmaking where
  | toezending (dag : Dag)
  | uitreiking (dag : Dag)
  /-- Art. 3:41 lid 2; `gewoneWijzeOnmogelijk`: toezending en uitreiking konden niet. -/
  | andereGeschikteWijze (dag : Dag) (gewoneWijzeOnmogelijk : Bool)
  | plaatsing (p : Plaatsing)
  deriving DecidableEq, Repr

def Bekendmaking.dag : Bekendmaking → Dag
  | .toezending d | .uitreiking d | .andereGeschikteWijze d _ => d
  | .plaatsing p => p.datum

/-- Art. 3:41 en 3:42 (met art. 5 en 6 Bekendmakingswet): is het besluit van een orgaan van dit
lichaam op de voorgeschreven wijze bekendgemaakt? -/
@[artikel "3:41", artikel "3:42"]
def art3_41_42_voorgeschrevenWijze (lichaam : Lichaam) : Adressering → Bekendmaking → Bool
  | .belanghebbenden, .toezending _ | .belanghebbenden, .uitreiking _ => true
  | .belanghebbenden, .andereGeschikteWijze _ onmogelijk => onmogelijk
  | .belanghebbenden, .plaatsing _ => false
  | .nietGericht soort, .plaatsing p => Bekendmakingswet.art6_bekendgemaakt lichaam soort p
  | .nietGericht _, _ => false

/-- Art. 3:40: de dag waarop een besluit in werking treedt. `tijdstip` is de dag die het
besluit of de wet zelf aanwijst; zonder aanwijzing is dat de dag van bekendmaking. Nooit eerder
dan de bekendmaking; `none` als die niet op de voorgeschreven wijze heeft plaatsgevonden. Voor
algemeen verbindende voorschriften geldt art. 10 Bekendmakingswet. -/
@[artikel "3:40"]
def art3_40_inwerkingtreding (lichaam : Lichaam) (a : Adressering) (b : Option Bekendmaking)
    (tijdstip : Option Dag := none) : Option Dag :=
  match b with
  | none => none
  | some b => if art3_41_42_voorgeschrevenWijze lichaam a b then
      some (max (tijdstip.getD b.dag) b.dag) else none

/-- Werkt het besluit op dag `d`? (Intrekking en looptijd blijven buiten beschouwing.) -/
@[artikel "3:40"]
def art3_40_werktOp (lichaam : Lichaam) (a : Adressering) (b : Option Bekendmaking)
    (tijdstip : Option Dag) (d : Dag) : Bool :=
  (art3_40_inwerkingtreding lichaam a b tijdstip).any (fun begin_ => decide (begin_ ≤ d))

/-- Zonder bekendmaking werkt een besluit niet. -/
theorem art3_40_zonderBekendmaking (l : Lichaam) (a : Adressering) (t : Option Dag) (d : Dag) :
    art3_40_werktOp l a none t d = false := rfl

/-- Vóór de bekendmaking werkt een besluit niet, ook als het zelf een eerdere dag noemt. -/
theorem art3_40_nietEerder (l : Lichaam) (a : Adressering) (b : Bekendmaking) (t : Option Dag)
    (d : Dag) (h : d < b.dag) : art3_40_werktOp l a (some b) t d = false := by
  unfold art3_40_werktOp art3_40_inwerkingtreding
  simp only
  split
  · exact decide_eq_false fun h' =>
      absurd (Nat.le_trans (Nat.le_max_right (t.getD b.dag) b.dag) h') (Nat.not_le.2 h)
  · rfl

/-- Een aanwijzingsbesluit van het college (bijvoorbeeld een gebied) dat alleen in de Staatscourant
of per brief is bekendgemaakt, werkt niet; het hoort in het gemeenteblad. -/
example : art3_40_inwerkingtreding .gemeente (.nietGericht .anderNietGericht)
      (some (.plaatsing ⟨.gemeenteblad, 100⟩)) = some 100 ∧
    art3_40_inwerkingtreding .gemeente (.nietGericht .anderNietGericht)
      (some (.toezending 100)) = none := by decide

end Wetgeving.Awb
