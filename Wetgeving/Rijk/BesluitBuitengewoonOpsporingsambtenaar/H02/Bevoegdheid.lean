import Basis.Verwijzing
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Opsporingsambtenaren

/-!
# Besluit buitengewoon opsporingsambtenaar: titel, bekwaamheid, betrouwbaarheid en beëdiging

Bron: BWBR0007013, toestand 2022-01-01_0, geldend op 9 februari 2024. Art. 2, 3, 4, 16 lid 1, 17
en 19 lid 2. Art. 1 lid 4: de "toezichthouder" van dit besluit is de hoofdofficier van justitie,
niet de toezichthouder van art. 5:11 Awb of APV 6:2.
-/

namespace Wetgeving.BesluitBuitengewoonOpsporingsambtenaar

open Wetgeving.WetboekVanStrafvordering (Boa art142_opsporingsbevoegd)

/-- Art. 2 onder c en 19 lid 2: de akte van beëdiging vermeldt de feiten en het grondgebied.
`F`: strafbare feiten; `G`: gemeenten of andere gebieden. -/
@[artikel "2"]
structure AkteVanBeediging (F G : Type) where
  uitgereiktOp : Dag
  feiten : F → Bool
  grondgebied : G → Bool

/-- Een persoon met een titel van opsporingsbevoegdheid (art. 3). -/
structure Persoon (F G : Type) where
  boa : Boa F
  /-- Art. 4 leden 2–3: begin en duur in jaren van de titel; bij een titel uit een bijzondere wet
  of verordening is er geen termijn. -/
  titelLooptijd : Option (Dag × Nat) := none
  /-- Art. 16 lid 1: examen gehaald, of ontheffing (lid 3). -/
  bekwaam : Bool
  /-- Art. 17: van onbesproken gedrag, naar het oordeel van de minister. -/
  betrouwbaar : Bool
  akte : Option (AkteVanBeediging F G)

/-- Art. 4 leden 2–3: ten hoogste vijf jaren (telkens te verlengen). -/
@[artikel "4"]
def art4_titelGeldtOp (looptijd : Option (Dag × Nat)) (d : Dag) : Bool :=
  looptijd.all fun (begin_, jaren) =>
    decide (jaren ≤ 5) && decide (begin_ ≤ d) && decide (d < Kalender.jarenLater begin_ jaren)

/-- Art. 2: bevoegd om op dag `d` in gebied `g` feit `f` op te sporen. De feiten moeten zowel in
de titel (art. 142 Sv) als in de akte van beëdiging staan. -/
@[artikel "2"]
def art2_opsporingsbevoegd {F G : Type} (p : Persoon F G) (f : F) (g : G) (d : Dag) : Bool :=
  art142_opsporingsbevoegd p.boa f && art4_titelGeldtOp p.titelLooptijd d &&
    p.bekwaam && p.betrouwbaar &&
    p.akte.any (fun a => decide (a.uitgereiktOp ≤ d) && a.feiten f && a.grondgebied g)

/-- Zonder akte van beëdiging is er geen bevoegdheid. -/
theorem art2_akteNodig {F G : Type} (p : Persoon F G) (h : p.akte = none) (f : F) (g : G) (d : Dag) :
    art2_opsporingsbevoegd p f g d = false := by simp [art2_opsporingsbevoegd, h]

/-- Functie en dienstverband alleen (de maatstaf van APV 6:2 lid 1) zeggen niets over opsporing:
een persoon zonder titel is nooit opsporingsbevoegd. -/
theorem art2_titelNodig {F G : Type} (p : Persoon F G) (h : p.boa.titel = none) (f : F) (g : G)
    (d : Dag) : art2_opsporingsbevoegd p f g d = false := by
  simp [art2_opsporingsbevoegd, art142_opsporingsbevoegd, h]

end Wetgeving.BesluitBuitengewoonOpsporingsambtenaar
