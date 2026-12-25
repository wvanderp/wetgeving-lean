import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H10.Goedkeuring
import Wetgeving.Rijk.Gemeentewet.H16.Goedkeuring
import Wetgeving.Rijk.WetAlgemeneRegelsHerindeling.H01.Begrippen

/-!
# Wet algemene regels herindeling, art. 21: financieel toezicht vóór de herindeling

Bron: BWBR0003718, toestand 1 januari 2024.
<https://wetten.overheid.nl/BWBR0003718/2024-01-01>
-/

namespace Wetgeving.WetAlgemeneRegelsHerindeling

/-- De gevolgen waarop een aangewezen categorie besluiten moet kunnen uitlopen (art. 21 lid 2). -/
@[artikel "21" 2]
inductive FinancieelGevolg where
  | nieuweUitgaven | hogereUitgaven | lagereInkomsten | minderVermogen
  /-- Elk ander gevolg, zoals hogere inkomsten. -/
  | ander
  deriving DecidableEq, Repr

/-- Art. 21 lid 2: mogen gedeputeerde staten deze categorie aanwijzen? -/
@[artikel "21" 2]
def FinancieelGevolg.aanwijsbaar (g : FinancieelGevolg) : Bool := g != .ander

/-- Het toezicht op een gemeente die waarschijnlijk wordt opgeheven (art. 21 lid 1 en 4). -/
@[artikel "21" 1, artikel "21" 4]
structure Toezicht where
  /-- De dag waarop uit een ontwerp, advies of voorstel van wet blijkt dat een gemeente voor opheffing in aanmerking komt. -/
  vanaf : Dag
  /-- De datum van herindeling, als die er komt. -/
  herindeling : Option Dag := none
  /-- De dag waarop het toezicht volgens de minister is vervallen. -/
  vervallenVerklaard : Option Dag := none
  /-- De categorieën die gedeputeerde staten hebben aangewezen. -/
  aangewezen : List FinancieelGevolg
  deriving DecidableEq, Repr

/-- Art. 21 lid 1, 2 en 4: heeft een besluit met dit gevolg op deze dag goedkeuring nodig? -/
@[artikel "21" 1, artikel "21" 2, artikel "21" 4]
def Toezicht.goedkeuringNodig (t : Toezicht) (dag : Dag) (g : FinancieelGevolg) : Bool :=
  decide (t.vanaf ≤ dag) && t.herindeling.all (fun h => decide (dag < h)) && t.vervallenVerklaard.all (fun v => decide (dag < v)) &&
    t.aangewezen.contains g && g.aanwijsbaar

/-- Art. 21 lid 3: de goedkeuring kan worden onthouden wegens strijd met het financieel belang van de gemeente die het gebied krijgt. Dat is een
wettelijke grond in de zin van art. 10:27 Awb, naast strijd met het recht. -/
@[artikel "21" 3]
def art21_lid3_onthouding (strijdMetRecht strijdMetBelangOpvolger : Bool) : Awb.Onthouding where
  strijdMetRecht := strijdMetRecht
  wettelijkeGrond := strijdMetBelangOpvolger

/-- **De provincie waakt voor de opvolger, niet voor de gemeente zelf.** Is een besluit rechtmatig en schaadt het de opvolger niet, dan moet het worden
goedgekeurd, hoe onverstandig het ook is. -/
theorem art21_lid3_gronden (r o : Bool) : (art21_lid3_onthouding r o).toegestaan = (r || o) := by
  cases r <;> cases o <;> decide

/-- **Een gemeente die gaat verdwijnen, kan niet meer op eigen gezag geld uitgeven dat haar opvolger moet betalen.** Zonder goedkeuring werkt een
aangewezen besluit niet (art. 10:25 Awb), en de wet mag die eis aan een gemeente stellen (art. 259 Gemeentewet). -/
theorem Toezicht.zonderGoedkeuringGeenWerking (t : Toezicht) (dag : Dag) (g : FinancieelGevolg) (h : t.goedkeuringNodig dag g = true) :
    Awb.art10_25_kanInWerkingTreden (t.goedkeuringNodig dag g) false = false ∧ Gemeentewet.Goedkeuringsgrondslag.wet.geldig = true := by
  simp [h, Awb.art10_25_kanInWerkingTreden, Gemeentewet.Goedkeuringsgrondslag.geldig]

/-- **Gaat de herindeling niet door, dan houdt het toezicht niet vanzelf op.** Zonder datum van herindeling stopt het pas als de minister dat bepaalt. -/
theorem Toezicht.blijftDoorlopen (t : Toezicht) (dag later : Dag) (g : FinancieelGevolg) (h : t.herindeling = none)
    (hv : t.vervallenVerklaard = none) (hl : dag ≤ later) (hd : t.goedkeuringNodig dag g = true) : t.goedkeuringNodig later g = true := by
  simp only [goedkeuringNodig, h, hv, Option.all_none, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hd ⊢
  exact ⟨⟨Nat.le_trans hd.1.1 hl, hd.1.2⟩, hd.2⟩

/-- Alleen besluiten die geld kosten: een aanwijzing van iets anders heeft geen gevolg. -/
theorem Toezicht.alleenGeld (t : Toezicht) (dag : Dag) : t.goedkeuringNodig dag .ander = false := by
  simp [goedkeuringNodig, FinancieelGevolg.aanwijsbaar]

end Wetgeving.WetAlgemeneRegelsHerindeling
