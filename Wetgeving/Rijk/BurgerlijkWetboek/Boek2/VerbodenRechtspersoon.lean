import Basis.Verwijzing
import Basis.Tijd

/-!
# Burgerlijk Wetboek Boek 2: de verboden rechtspersoon (art. 2:20)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Het doel of de werkzaamheid van een organisatie, zoals art. 2:20 die beoordeelt. "Leiden tot" is ook: klaarblijkelijk dreigen te leiden tot. -/
@[artikel "2:20" 1, artikel "2:20" 2, artikel "2:20" 3]
structure Werkzaamheid where
  /-- Lid 1: om een andere reden in strijd met de openbare orde (open norm). -/
  anderszinsInStrijd : Bool := false
  /-- Lid 2: bedreiging van de nationale veiligheid of internationale rechtsorde, of ontwrichting van de democratische rechtsstaat of het openbaar gezag. -/
  bedreigtRechtsstaat : Bool := false
  /-- Lid 3: aantasting van de menselijke waardigheid, geweld, of aanzetten tot haat of discriminatie. -/
  geweldOfHaat : Bool := false
  /-- De organisatie heeft het vermoeden van lid 3 weerlegd. -/
  vermoedenWeerlegd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:20 lid 1–3: in strijd met de openbare orde. Bij lid 2 staat dat vast, bij lid 3 wordt het vermoed. -/
@[artikel "2:20" 1, artikel "2:20" 2, artikel "2:20" 3]
def Werkzaamheid.inStrijdMetOpenbareOrde (w : Werkzaamheid) : Bool := w.anderszinsInStrijd || w.bedreigtRechtsstaat || (w.geweldOfHaat && !w.vermoedenWeerlegd)

/-- **Tegen een bedreiging van de rechtsstaat helpt geen tegenbewijs, tegen het vermoeden van haat wel.** -/
theorem art2_20_vermoeden (w : Werkzaamheid) (h : w.bedreigtRechtsstaat = true) : w.inStrijdMetOpenbareOrde = true ∧
    ({ geweldOfHaat := true, vermoedenWeerlegd := true } : Werkzaamheid).inStrijdMetOpenbareOrde = false := by
  simp [Werkzaamheid.inStrijdMetOpenbareOrde, h]

/-- Art. 2:20 lid 1: de rechtbank verklaart de rechtspersoon verboden en ontbindt hem, op verzoek van het openbaar ministerie. -/
@[artikel "2:20" 1]
def art2_20_lid1_verbieden (verzoekOM : Bool) (w : Werkzaamheid) : Bool := verzoekOM && w.inStrijdMetOpenbareOrde

/-- Aan wie de rechter een bevel geeft. -/
@[artikel "2:20" 5]
inductive Bevolene where
  | rechtspersoon
  /-- "degenen die krachtens de wet en de statuten bij zijn organisatie zijn betrokken" -/
  | betrokkeneKrachtensWetEnStatuten
  | ander
  deriving DecidableEq, Repr

/-- Een bevel bij de verbodenverklaring, om iets te doen of te laten. -/
@[artikel "2:20" 5, artikel "2:20" 6]
structure Verbodsbevel where
  verboden : Bool
  gegevenAan : Bevolene
  belangOpenbareOrde : Bool
  gegevenOp : Dag
  /-- De dag waarop onherroepelijk over het verbod is beslist. -/
  onherroepelijkOp : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 2:20 lid 5 en 6: het bevel geldt op dag `op`. Het werkt meteen, ook tijdens een hoger beroep, "uiterlijk totdat over de verboden verklaring
onherroepelijk is beslist". -/
@[artikel "2:20" 5, artikel "2:20" 6]
def Verbodsbevel.geldt (b : Verbodsbevel) (op : Dag) : Bool :=
  b.verboden && b.gegevenAan != .ander && b.belangOpenbareOrde && decide (b.gegevenOp ≤ op) && b.onherroepelijkOp.all (op < ·)

/-- **Een sympathisant zonder functie kan geen bevel krijgen**, en zodra het verbod vaststaat, is elk bevel uitgewerkt. -/
theorem art2_20_lid5_grenzen (b : Verbodsbevel) (op : Dag) : (b.gegevenAan = .ander → b.geldt op = false) ∧
    (∀ d, b.onherroepelijkOp = some d → d ≤ op → b.geldt op = false) := by
  constructor
  · intro h; simp [Verbodsbevel.geldt, h]
  · intro d h hd; simp [Verbodsbevel.geldt, h, Nat.not_lt.2 hd]

/-- Art. 2:20 lid 6: werkt de verbodenverklaring op deze dag? Zij is "uitvoerbaar bij voorraad", en "Het instellen van een
rechtsmiddel schorst de werking niet". Zij eindigt pas als een hogere rechter haar vernietigt. -/
@[artikel "2:20" 6]
def art2_20_lid6_verklaringWerkt (uitgesproken : Dag) (_rechtsmiddelIngesteld : Bool) (vernietigd : Option Dag) (op : Dag) : Bool :=
  decide (uitgesproken ≤ op) && vernietigd.all (op < ·)

/-- **In hoger beroep gaan houdt het verbod niet tegen, het beroep winnen wel.** -/
theorem art2_20_lid6_hogerBeroep (d : Dag) (r : Bool) : art2_20_lid6_verklaringWerkt d r none (d + 100) = true ∧
    art2_20_lid6_verklaringWerkt d r (some (d + 50)) (d + 49) = true ∧ art2_20_lid6_verklaringWerkt d r (some (d + 50)) (d + 50) = false ∧
    art2_20_lid6_verklaringWerkt (d + 1) r none d = false := by
  simp [art2_20_lid6_verklaringWerkt]

/-- Waar een rechtspersoon op een sanctielijst staat (art. 2:20 lid 4). -/
@[artikel "2:20" 4]
inductive Sanctielijst where
  /-- De lijst van art. 2 lid 3 van Verordening (EG) 2580/2001. -/
  | verordening2580
  /-- Bijlage I bij Verordening (EG) 881/2002. -/
  | verordening881
  /-- De bijlage bij Gemeenschappelijk Standpunt 2001/931. `metSter`: met een ster aangemerkt. -/
  | standpunt931 (metSter : Bool)
  deriving DecidableEq, Repr

/-- Art. 2:20 lid 4: wie zo vermeld is, "is van rechtswege verboden en niet bevoegd tot het verrichten van rechtshandelingen". -/
@[artikel "2:20" 4]
def Sanctielijst.verbodenVanRechtswege : Sanctielijst → Bool
  | .verordening2580 | .verordening881 => true
  | .standpunt931 ster => ster

/-- **Wie op een Europese terreurlijst staat, is verboden zonder dat er een rechter aan te pas komt.** Op de lijst van het gemeenschappelijk standpunt staan ook
organisaties zonder ster; voor hen blijft een uitspraak nodig. -/
theorem art2_20_lid4_lijst (w : Werkzaamheid) : art2_20_lid1_verbieden false w = false ∧ Sanctielijst.verordening881.verbodenVanRechtswege = true ∧ Sanctielijst.verordening2580.verbodenVanRechtswege = true ∧
    (Sanctielijst.standpunt931 true).verbodenVanRechtswege = true ∧ (Sanctielijst.standpunt931 false).verbodenVanRechtswege = false := by
  simp [art2_20_lid1_verbieden, Sanctielijst.verbodenVanRechtswege]

/-- **Verbod en bevel werken al op de dag zelf**, en een dag eerder niet. -/
theorem art2_20_zelfdeDag (d : Dag) (r : Bool) (b : Verbodsbevel) (h : b.verboden = true ∧ b.belangOpenbareOrde = true ∧ b.gegevenAan ≠ .ander ∧ b.onherroepelijkOp = none) :
    b.geldt b.gegevenOp = true ∧ b.geldt (b.gegevenOp + 1) = true ∧ art2_20_lid6_verklaringWerkt d r none d = true ∧ art2_20_lid6_verklaringWerkt (d + 1) r none d = false := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  simp [Verbodsbevel.geldt, art2_20_lid6_verklaringWerkt, h1, h2, h3, h4]

end Wetgeving.BurgerlijkWetboek
