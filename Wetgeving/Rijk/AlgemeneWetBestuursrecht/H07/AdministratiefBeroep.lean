import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H07.BeslissingOpBezwaar

/-!
# Awb, afdeling 7.3 (art. 7:16–7:28): administratief beroep

Bron: BWBR0005537, toestand 2024-01-01_0, geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0005537/2024-02-09>

Horen (art. 7:16–7:23) staat in `Horen.lean`, de uitgesloten bepalingen (art. 7:27 en 7:27a) in
`BeslissingOpBezwaar.lean`.
-/

namespace Wetgeving.Awb

/-- Het beroepsorgaan, voor zover de beslistermijn ervan afhangt (art. 7:24 lid 1 en 2). -/
@[artikel "7:24" 1, artikel "7:24" 2]
inductive Beroepsorgaan where
  /-- Een andere rechtspersoon dan het bestuursorgaan, bijvoorbeeld de provincie bij een gemeentelijk besluit. -/
  | andereRechtspersoon
  /-- Dezelfde rechtspersoon. `commissie`: een adviescommissie als bedoeld in art. 7:19 lid 2 is ingesteld. -/
  | zelfdeRechtspersoon (commissie : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:24 lid 1–6: de beslistermijn: zestien weken, met ten hoogste tien weken verdaging (lid 4). Binnen dezelfde
rechtspersoon zes of twaalf weken, met ten hoogste zes weken (lid 5). Opschorting en verder uitstel werken als in
bezwaar. -/
@[artikel "7:24" 1, artikel "7:24" 2, artikel "7:24" 4, artikel "7:24" 5]
def beslistermijnBeroep (eindeBeroepstermijn : Dag) (o : Beroepsorgaan) (verdaagd : Nat := 0) : Beslistermijn :=
  match o with
  | .andereRechtspersoon =>
    { eindeIndientermijn := eindeBeroepstermijn, weken_ := 16, verdaagd, maximumVerdaging := 10 }
  | .zelfdeRechtspersoon commissie =>
    { eindeIndientermijn := eindeBeroepstermijn, weken_ := if commissie then 12 else 6,
      verdaagd, maximumVerdaging := 6 }

/-- De langste gewone termijn is zesentwintig weken. -/
theorem art7_24_nietLanger (e : Dag) (o : Beroepsorgaan) (v : Nat) :
    let b := beslistermijnBeroep e o v
    b.weken_ + min b.verdaagd b.maximumVerdaging ≤ 26 := by
  cases o with
  | andereRechtspersoon => simp only [beslistermijnBeroep]; omega
  | zelfdeRechtspersoon c => cases c <;> simp [beslistermijnBeroep] <;> omega

/-- De beslissing op administratief beroep (art. 7:25). -/
@[artikel "7:25"]
inductive BeslissingOpBeroep where
  | nietOntvankelijk
  | ongegrond
  /-- Het besluit wordt vernietigd. `nieuwBesluit`: het beroepsorgaan neemt zelf een besluit in de plaats. -/
  | vernietigd (nieuwBesluit : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:25: is het beroep ontvankelijk en gegrond, dan vernietigt het beroepsorgaan het besluit en voorziet het voor
zover nodig zelf. -/
@[artikel "7:25"]
def art7_25_beslissing (ontvankelijk gegrond nieuwBesluitNodig : Bool) : BeslissingOpBeroep :=
  if !ontvankelijk then .nietOntvankelijk else if gegrond then .vernietigd nieuwBesluitNodig else .ongegrond

/-- Art. 7:26 lid 3: de beslissing over een niet-gericht besluit wordt op dezelfde wijze bekendgemaakt als dat besluit.
De uitzondering van art. 7:12 lid 2 voor een besluit dat in stand blijft, ontbreekt hier. -/
@[artikel "7:26" 3]
def art7_26_lid3_bekendgemaakt (b : Beslissingsbericht) : Bool := b.toegezonden && (!b.nietGericht || b.opZelfdeWijze)

/-- Een afgewezen bezwaar tegen een algemeen besluit hoeft niet opnieuw algemeen te worden bekendgemaakt; een ongegrond
administratief beroep wel. -/
theorem art7_26_lid3_strenger (b : Beslissingsbericht) (h1 : b.toegezonden = true) (h2 : b.nietGericht = true)
    (h3 : b.inStandGelaten = true) (h4 : b.opZelfdeWijze = false) :
    art7_12_lid2_bekendgemaakt b = true ∧ art7_26_lid3_bekendgemaakt b = false := by
  simp [art7_12_lid2_bekendgemaakt, art7_26_lid3_bekendgemaakt, h1, h2, h3, h4]

/-- Wie een mededeling van de beslissing krijgt (art. 7:26 lid 4). -/
@[artikel "7:26" 4]
inductive Art7_26_Ontvanger where
  | bestuursorgaan
  /-- Degene tot wie het bestreden besluit was gericht. -/
  | geadresseerde
  /-- Een belanghebbende die in beroep een zienswijze gaf. -/
  | gafZienswijzeInBeroep
  | ander
  deriving DecidableEq, Repr

@[artikel "7:26" 4]
def art7_26_lid4_mededelingAan (o : Art7_26_Ontvanger) : Bool := o != .ander

/-- Hoe het woord "herroepen" in art. 7:28 lid 2 wordt gelezen. In administratief beroep wordt een besluit niet
herroepen maar vernietigd (art. 7:25). -/
@[artikel "7:28" 2]
inductive Art7_28_Lezing where
  /-- "Herroepen" omvat vernietigen; dit is de lezing die het artikel zin geeft. -/
  | ookVernietigd
  /-- Letterlijk: alleen herroepen telt. -/
  | letterlijk
  deriving DecidableEq, Repr

/-- Is het besluit "herroepen" in de zin van art. 7:28 lid 2? -/
def BeslissingOpBeroep.herroepen (l : Art7_28_Lezing) : BeslissingOpBeroep → Bool
  | .vernietigd _ => l == .ookVernietigd
  | .nietOntvankelijk | .ongegrond => false

/-- Art. 7:28 lid 2 en 4: kosten worden vergoed volgens dezelfde maatstaf als in bezwaar. Het beroepsorgaan stelt de
vergoeding vast, het bestuursorgaan betaalt. -/
@[artikel "7:28" 2, artikel "7:28" 4]
def art7_28_vergoeden (verzoekVoorBeslissing redelijkerwijs teWijten : Bool) (b : BeslissingOpBeroep)
    (l : Art7_28_Lezing := .ookVernietigd) : Bool :=
  art7_15_vergoeden verzoekVoorBeslissing redelijkerwijs (b.herroepen l) teWijten

vereist BesluitProceskostenBestuursrecht voor art7_28_vergoeden omdat "art. 7:28 lid 5: welke kosten en hoeveel"

/-- Letterlijk gelezen geeft art. 7:28 lid 2 nooit recht op vergoeding: geen enkele beslissing van art. 7:25 is een
herroeping. -/
theorem art7_28_letterlijkNooit (v r t : Bool) (b : BeslissingOpBeroep) :
    art7_28_vergoeden v r t b .letterlijk = false := by
  cases b <;> cases v <;> cases r <;> cases t <;> rfl

end Wetgeving.Awb
