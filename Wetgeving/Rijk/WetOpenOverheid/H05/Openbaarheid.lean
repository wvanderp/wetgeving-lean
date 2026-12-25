import Wetgeving.Rijk.WetOpenOverheid.H05.Uitzonderingen

/-!
# Wet open overheid, art. 3.4, 5.2, 5.4, 5.4a en 8.8: is een passage openbaar?

Bron: BWBR0045754, toestand 2026-08-15.
<https://wetten.overheid.nl/BWBR0045754/2026-08-15>

`Passage.moetOpenbaar` is de uitkomst waar andere wetten naar vragen: zou een verzoek om deze informatie moeten worden ingewilligd?
Openbaarheid wordt per passage beoordeeld, want art. 5.1 geldt "voor zover".
-/

namespace Wetgeving.WetOpenOverheid

/-! ## Persoonlijke beleidsopvattingen (art. 5.2) -/

/-- Hoeveel er over een beleidsopvatting naar buiten gaat. -/
@[artikel "5.2"]
inductive Openheid where
  | niets
  /-- "in niet tot personen herleidbare vorm" -/
  | zonderNamen
  | metNamen
  deriving DecidableEq, Repr

/-- Van gesloten naar open. -/
def Openheid.rang : Openheid → Nat
  | .niets => 0
  | .zonderNamen => 1
  | .metNamen => 2

/-- Een advies, visie, standpunt of overweging in een document voor intern beraad (art. 5.2). -/
@[artikel "5.2" 1]
structure Opvatting where
  /-- Lid 1: het document is opgesteld ten behoeve van intern beraad. -/
  internBeraad : Bool
  /-- Lid 1: feiten, prognoses, beleidsalternatieven, gevolgen daarvan en andere overwegend objectieve onderdelen zijn geen persoonlijke
  beleidsopvatting. -/
  objectief : Bool
  /-- Lid 2: verstrekking dient een goede en democratische bestuursvoering (oordeel). -/
  bestuursvoering : Bool := false
  /-- Lid 2 en 4: wie de opvatting uitte of zich erachter stelde, stemt in met herleidbare verstrekking. -/
  instemming : Bool := false
  /-- Lid 3: het document is voor formele besluitvorming door een van de genoemde bestuurders of colleges. -/
  formeleBesluitvorming : Bool := false
  /-- Lid 3: het intern beraad zou onevenredig worden geschaad (oordeel). -/
  beraadOnevenredigGeschaad : Bool := false
  /-- Lid 4: bij milieu-informatie weegt het belang van openbaarmaking op tegen de bescherming van de opvatting (oordeel). -/
  openbaarheidWeegtOp : Bool := false
  /-- Art. 5.4a lid 2: de informatie is aan een individueel Kamerlid verstrekt. -/
  aanKamerlid : Bool := false
  deriving DecidableEq, Repr

/-- Art. 5.2 lid 1 en 5.4a lid 2: valt dit onder de persoonlijke beleidsopvattingen? De omschrijving voor Kamerleden mist de uitzondering
voor feiten en andere objectieve onderdelen. Die vallen er naar de letter dus ook onder, zodra zij in een advies of overweging staan. -/
@[artikel "5.2" 1, artikel "5.4a" 2]
def Opvatting.persoonlijk (o : Opvatting) : Bool := o.internBeraad && (o.aanKamerlid || !o.objectief)

/-- Art. 5.2 lid 1, 3 en 4: wat het bestuursorgaan op verzoek ten minste moet geven. Bij milieu-informatie vervangt een afweging het verbod
van lid 1. Interpretatiekeuze: valt die uit voor openbaarheid, dan moet de opvatting zonder namen worden gegeven, hoewel lid 4 "kan" zegt. -/
@[artikel "5.2" 1, artikel "5.2" 3, artikel "5.2" 4]
def Opvatting.tenMinste (o : Opvatting) (s : Informatiesoort) : Openheid :=
  if !o.persoonlijk then .metNamen
  else if (o.formeleBesluitvorming && !o.beraadOnevenredigGeschaad) || (s != .gewoon && o.openbaarheidWeegtOp) then .zonderNamen
  else .niets

/-- Art. 5.2 lid 2 tot en met 4: wat het ten hoogste mag geven. -/
@[artikel "5.2" 2, artikel "5.2" 3, artikel "5.2" 4]
def Opvatting.tenHoogste (o : Opvatting) (s : Informatiesoort) : Openheid :=
  if !o.persoonlijk then .metNamen
  else if o.bestuursvoering || (s != .gewoon && o.openbaarheidWeegtOp) then (if o.instemming then .metNamen else .zonderNamen)
  else o.tenMinste s

/-- De plicht gaat nooit verder dan de bevoegdheid. -/
theorem art5_2_plichtBinnenBevoegdheid (o : Opvatting) (s : Informatiesoort) :
    (o.tenMinste s).rang ≤ (o.tenHoogste s).rang := by
  unfold Opvatting.tenHoogste Opvatting.tenMinste
  repeat' split
  all_goals simp_all [Openheid.rang]

/-- **Een ambtenaar komt nooit zonder instemming met naam en mening naar buiten.** Ook niet bij milieu-informatie of een besluit van een
minister. -/
theorem art5_2_naamAlleenMetInstemming (o : Opvatting) (s : Informatiesoort) (hp : o.persoonlijk = true)
    (h : o.tenHoogste s = .metNamen) : o.instemming = true := by
  unfold Opvatting.tenHoogste Opvatting.tenMinste at h
  simp only [hp] at h
  repeat' split at h
  all_goals simp_all

/-- **Bij een formeel besluit draait de regel om:** het advies aan de minister of wethouder gaat zonder namen naar buiten, tenzij het intern
beraad daar onevenredig onder lijdt. In een andere nota mag het geheim blijven. -/
theorem art5_2_lid3_omkering (o : Opvatting) (hp : o.persoonlijk = true) (hg : o.beraadOnevenredigGeschaad = false) :
    o.tenMinste .gewoon = if o.formeleBesluitvorming then .zonderNamen else .niets := by
  cases h : o.formeleBesluitvorming <;> simp [Opvatting.tenMinste, hp, hg, h]

/-- Lijdt het intern beraad er onevenredig onder, dan hoeft ook een advies voor een formeel besluit niet naar buiten. -/
theorem art5_2_lid3_beraad (o : Opvatting) (hp : o.persoonlijk = true) (hg : o.beraadOnevenredigGeschaad = true) :
    o.tenMinste .gewoon = .niets := by simp [Opvatting.tenMinste, hp, hg]

/-- **Feiten zijn geen mening, behalve in een stuk voor een Kamerlid.** -/
theorem art5_4a_lid2_feiten (o : Opvatting) (hi : o.internBeraad = true) (hf : o.objectief = true) :
    o.persoonlijk = o.aanKamerlid := by simp [Opvatting.persoonlijk, hi, hf]

/-! ## Eén passage -/

/-- Een stuk informatie met alles wat de openbaarheid ervan bepaalt. -/
@[artikel "5.1", artikel "5.2", artikel "5.4", artikel "5.4a", artikel "8.8"]
structure Passage where
  soort : Informatiesoort := .gewoon
  /-- De belangen van art. 5.1 die in geding zijn. -/
  belangen : List Belang := []
  opvatting : Option Opvatting := none
  /-- Art. 5.4: berust bij of is gezonden aan de (in)formateur, en de formatie is niet afgerond. -/
  lopendeFormatie : Bool := false
  /-- Art. 5.4a lid 1: gaat over de ambtelijke ondersteuning van een individueel Kamer-, staten- of raadslid. -/
  ondersteuningLid : Bool := false
  /-- Art. 8.8: er geldt een bepaling uit de bijlage. -/
  bijlagebepaling : Bool := false
  deriving DecidableEq, Repr

/-- Art. 5.4 en 5.4a lid 1: niet openbaar "in afwijking van de artikelen 5.1 en 5.2", zonder afweging en ook bij milieu-informatie. -/
@[artikel "5.4", artikel "5.4a" 1]
def Passage.gesloten (p : Passage) : Bool := p.lopendeFormatie || p.ondersteuningLid

/-- Moet deze informatie op verzoek openbaar worden, ten minste zonder namen? Geldt een bepaling uit de bijlage, dan verplicht deze wet
nergens toe (art. 8.8). -/
@[artikel "4.1" 7, artikel "5.1", artikel "5.2", artikel "5.4", artikel "5.4a" 1, artikel "8.8"]
def Passage.moetOpenbaar (p : Passage) : Bool :=
  !p.bijlagebepaling && !p.gesloten && !art5_1_achterwege p.soort p.belangen && p.opvatting.all (·.tenMinste p.soort != .niets)

/-- **Openbaar is de regel.** Zonder een uitzondering uit de wet moet de informatie worden gegeven. -/
theorem openbaarTenzij : ({} : Passage).moetOpenbaar = true := by decide

/-- **Voor elke weigering wijst de wet een reden aan.** -/
theorem weigering_heeftReden (p : Passage) (h : p.moetOpenbaar = false) :
    p.bijlagebepaling = true ∨ p.lopendeFormatie = true ∨ p.ondersteuningLid = true ∨
      (∃ b ∈ p.belangen, b.grond.magWeigeren p.soort b.openbaarheidWeegtOp = true) ∨
      (∃ o, p.opvatting = some o ∧ o.tenMinste p.soort = .niets) := by
  obtain ⟨s, l, o, f, k, b⟩ := p
  cases b <;> cases f <;> cases k <;> cases o <;>
    simp_all [Passage.moetOpenbaar, Passage.gesloten, art5_1_achterwege]
  case false.false.false.some v =>
    by_cases hb : ∃ x ∈ l, x.grond.magWeigeren s x.openbaarheidWeegtOp = true
    · exact .inl hb
    · refine .inr (h fun x hx => ?_)
      cases hw : x.grond.magWeigeren s x.openbaarheidWeegtOp with
      | false => rfl
      | true => exact absurd ⟨x, hx, hw⟩ hb

/-- **Uitstootgegevens zijn openbaar, welk belang het bestuursorgaan ook noemt**, tenzij een bijzondere regel buiten art. 5.1 en 5.2 geldt. -/
theorem emissies_openbaar (l : List Belang) : ({ soort := .emissies, belangen := l } : Passage).moetOpenbaar = true := by
  simp [Passage.moetOpenbaar, Passage.gesloten, art5_1_emissies]

/-- Toch zijn er twee gaten: tijdens de formatie en bij hulp aan een Kamer-, staten- of raadslid zijn ook uitstootgegevens gesloten. -/
theorem emissies_gesloten (l : List Belang) :
    ({ soort := .emissies, belangen := l, lopendeFormatie := true } : Passage).moetOpenbaar = false ∧
      ({ soort := .emissies, belangen := l, ondersteuningLid := true } : Passage).moetOpenbaar = false := by
  simp [Passage.moetOpenbaar, Passage.gesloten]

/-- Art. 5.1 lid 4: de dag waarop een passage openbaar wordt. Moet de geadresseerde haar kennelijk als eerste zien, dan noemt het bestuursorgaan een
latere dag. `none`: niet openbaar, of nog geen dag genoemd. -/
@[artikel "5.1" 4]
def Passage.openbaarOp (p : Passage) (geadresseerdeEerst : Bool) (beslissing : Dag) (meegedeeldeDag : Option Dag) : Option Dag :=
  if !p.moetOpenbaar then none else if geadresseerdeEerst then meegedeeldeDag.map (max beslissing) else some beslissing

/-- **Uitstel is geen afstel.** Is de dag eenmaal genoemd, dan komt de informatie er; wie geen dag noemt, houdt zich niet aan lid 4. -/
theorem art5_1_lid4_geenAfstel (p : Passage) (h : p.moetOpenbaar = true) (e : Bool) (b : Dag) (m : Option Dag) :
    p.openbaarOp e b m = none ↔ e = true ∧ m = none := by cases e <;> cases m <;> simp [Passage.openbaarOp, h]

/-! ## Toch openbaar maken (art. 3.4) -/

/-- Art. 3.4: mag het bestuursorgaan de informatie uit eigen beweging openbaar maken, bijvoorbeeld voor de volksgezondheid? Het artikel wijkt
alleen af van art. 5.1 en 5.2, dus niet van 5.4 en 5.4a. Bij een bepaling uit de bijlage beslist die bepaling; dat blijft hier dicht. -/
@[artikel "3.4"]
def Passage.magUitEigenBeweging (p : Passage) (zwaarwegendAlgemeenBelang : Bool) : Bool :=
  p.moetOpenbaar || (zwaarwegendAlgemeenBelang && !p.gesloten && !p.bijlagebepaling)

/-- **Wat op verzoek absoluut geheim is, mag de overheid zelf wel openbaar maken.** Een verzoeker kan zich niet op een zwaarwegend belang
beroepen, het bestuursorgaan wel. -/
theorem art3_4_doorbreektAbsoluut (g : Uitzonderingsgrond) (h : g.magWeigeren .gewoon true = true) :
    let p : Passage := { belangen := [⟨g, true⟩] }
    p.moetOpenbaar = false ∧ p.magUitEigenBeweging true = true := by
  simp [Passage.moetOpenbaar, Passage.magUitEigenBeweging, Passage.gesloten, art5_1_achterwege, h]

end Wetgeving.WetOpenOverheid
