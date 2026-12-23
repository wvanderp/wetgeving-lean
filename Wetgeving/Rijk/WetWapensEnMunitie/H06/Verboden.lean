import Basis.Verwijzing
import Wetgeving.Rijk.WetWapensEnMunitie.H01.Wapens

/-!
# Wet wapens en munitie, § 3, 5 en 6: art. 13, 22, 26 en 27

Bron: BWBR0008804, toestand 1 januari 2024 (`BWBR0008804_2024-01-01_0.xml`), geldend op de
peildatum 9 februari 2024. <https://wetten.overheid.nl/BWBR0008804/2024-02-09>

Deze module gaat over wapens die iemand voorhanden heeft of bij zich heeft. Dat is wat APV 2:50a,
2:73a en 2:73b raken. Handel, in- en uitvoer en overdracht (art. 9, 14 en 31) vallen erbuiten.

"Voorzien" lezen we als: het voorwerp is een wapen in de zin van art. 2. De wet regelt dan het
voorhanden hebben, dragen en vervoeren, ook waar zij het vrij laat (vervoer van een wapen van
categorie IV) of onder een verlof toestaat. Zie de README.
-/

namespace Wetgeving.WetWapensEnMunitie

open Wetgeving.RegelingWapensEnMunitie (Draagvrijstelling)

/-- Bevoegdheden van degene die het wapen heeft. -/
structure Bevoegdheid where
  /-- Art. 13 lid 2: ontheffing van de Minister voor categorie I, of een vrijstelling van die
  verboden (airsoft: art. 17a–17h van de regeling). -/
  ontheffingI : Bool := false
  /-- Art. 26 lid 2 onder a: verlof tot het voorhanden hebben (categorie III). -/
  verlofVoorhanden : Bool := false
  /-- Art. 26 lid 2 onder b: omgevingsvergunning voor een jachtgeweeractiviteit. -/
  jachtgeweervergunning : Bool := false
  /-- Art. 27 lid 2 onder b: op het terrein waar hij tot de jacht is gerechtigd. -/
  opJachtterrein : Bool := false
  /-- Art. 29: verlof tot het dragen (lid 1 voor III, lid 3 voor IV). -/
  verlofDragen : Bool := false
  /-- Art. 9 lid 4, 22 en 24: vergunning, verlof of vrijstelling tot vervoer. -/
  vervoerToegestaan : Bool := false
  /-- Art. 27 lid 3 en 4 met de regeling: een vrijstelling waarvan de voorwaarden zijn vervuld. -/
  draagvrijstelling : Option Draagvrijstelling := none
  deriving DecidableEq, Repr

/-- Iemand heeft een voorwerp bij zich of voorhanden. -/
structure Situatie where
  voorwerp : Voorwerp
  /-- Op de openbare weg of een andere voor het publiek toegankelijke plaats. -/
  publiekToegankelijk : Bool
  /-- Zodanig verpakt dat het niet voor onmiddellijk gebruik kan worden aangewend. -/
  verpakt : Bool := false
  leeftijd : Nat
  bevoegdheid : Bevoegdheid := {}
  deriving DecidableEq, Repr

/-- Art. 1 onder 9°: vervoer van een wapen. -/
@[artikel "1"]
def art1_9_vervoer (s : Situatie) : Bool :=
  art2_wapen s.voorwerp && s.publiekToegankelijk && s.verpakt

/-- Art. 1 onder 10°: dragen van een wapen. -/
@[artikel "1"]
def art1_10_dragen (s : Situatie) : Bool :=
  art2_wapen s.voorwerp && s.publiekToegankelijk && !s.verpakt

private def cat (s : Situatie) (c : Categorie) : Bool := art2_inCategorie s.voorwerp c

/-- Art. 13 lid 1: een wapen van categorie I voorhanden hebben, dragen of vervoeren. -/
@[artikel "13" 1]
def art13_lid1_verboden (s : Situatie) : Bool := cat s .i && !s.bevoegdheid.ontheffingI

/-- Art. 26 lid 1 en 2: een wapen van categorie II of III voorhanden hebben. Verlof (art. 28 lid 1)
en jachtgeweervergunning gelden alleen voor categorie III. -/
@[artikel "26" 1]
def art26_lid1_verboden (s : Situatie) : Bool :=
  cat s .ii || (cat s .iii && !s.bevoegdheid.verlofVoorhanden && !s.bevoegdheid.jachtgeweervergunning)

/-- Art. 26 lid 5: een wapen van categorie IV voorhanden hebben onder de achttien jaar. (De
vrijstelling voor verenigingssport, art. 26 van de regeling, volgt `art28_sport`.) -/
@[artikel "26" 5]
def art26_lid5_verboden (s : Situatie) : Bool :=
  cat s .iv && decide (s.leeftijd < 18) && s.bevoegdheid.draagvrijstelling != some .art28_sport

/-- Regeling wapens en munitie art. 28–32: de categorieën waarvoor een draagvrijstelling geldt. -/
def draagvrijstelling_geldt (d : Draagvrijstelling) (v : Voorwerp) : Bool :=
  let iv := art2_lid1_categorieIV v
  match d with
  | .art28_sport => (v.aard == .degenZwaardSabelBajonet && iv.contains 2) || iv.contains 4 ||
      iv.contains 5
  | .art29_schietgelegenheid => iv.contains 4
  | .art29_duiksport => iv.contains 1
  | .art30_ceremonieel => art2_inCategorie v .iv
  | .art31_optocht => art2_inCategorie v .iii || art2_inCategorie v .iv
  | .art32_studentenweerbaarheid => art2_inCategorie v .iii || iv.contains 2

/-- Art. 27: een wapen van categorie II, III of IV dragen. -/
@[artikel "27" 1]
def art27_lid1_verboden (s : Situatie) : Bool :=
  art1_10_dragen s && (cat s .ii || cat s .iii || cat s .iv) &&
    !(s.bevoegdheid.verlofDragen && !cat s .ii) &&
    !(s.bevoegdheid.jachtgeweervergunning && s.bevoegdheid.opJachtterrein && cat s .iii) &&
    !(s.bevoegdheid.draagvrijstelling.any (draagvrijstelling_geldt · s.voorwerp) && !cat s .ii)

/-- Art. 22 lid 1: een wapen van categorie II of III vervoeren zonder vergunning of verlof. -/
@[artikel "22" 1]
def art22_lid1_verboden (s : Situatie) : Bool :=
  art1_9_vervoer s && (cat s .ii || cat s .iii) && !s.bevoegdheid.vervoerToegestaan

/-- Overtreding van een van de verboden op het voorhanden hebben, dragen of vervoeren. -/
def bijZichHebben_verboden (s : Situatie) : Bool :=
  art13_lid1_verboden s || art22_lid1_verboden s || art26_lid1_verboden s ||
    art26_lid5_verboden s || art27_lid1_verboden s

/-- **Koppelpunt voor APV 2:50a lid 3, 2:73a lid 5 en 2:73b lid 3.** De wet voorziet in het
onderwerp als het voorwerp een wapen in de zin van art. 2 is. -/
def voorwerp_voorziet (v : Voorwerp) : Bool := art2_wapen v

/-! ## Eigenschappen -/

theorem art2_wapen_van_categorie (v : Voorwerp) (c : Categorie) (h : art2_inCategorie v c = true) :
    art2_wapen v = true := by
  unfold art2_wapen
  cases c <;> simp [h]

/-- Wat de wet verbiedt, is een wapen: verbod en voorrang vallen nooit uiteen. -/
theorem bijZichHebben_verboden_voorziet (s : Situatie) (h : bijZichHebben_verboden s = true) :
    voorwerp_voorziet s.voorwerp = true := by
  simp only [bijZichHebben_verboden, art13_lid1_verboden, art22_lid1_verboden, art26_lid1_verboden,
    art26_lid5_verboden, art27_lid1_verboden, art1_9_vervoer, art1_10_dragen, cat, Bool.or_eq_true,
    Bool.and_eq_true] at h
  unfold voorwerp_voorziet
  rcases h with (((h | h) | h) | h) | h
  · exact art2_wapen_van_categorie _ _ h.1
  · exact h.1.1.1.1
  · rcases h with h | h
    · exact art2_wapen_van_categorie _ _ h
    · exact art2_wapen_van_categorie _ _ h.1.1
  · exact art2_wapen_van_categorie _ _ h.1.1
  · exact h.1.1.1.1.1.1

/-- Wat de wet dragen noemt is precies wat APV 2:50a lid 2 niet uitzondert: het voorwerp is niet
zo verpakt dat het niet dadelijk te gebruiken is. -/
theorem art1_dragenOfVervoer (s : Situatie) (h : art2_wapen s.voorwerp = true)
    (hp : s.publiekToegankelijk = true) : (art1_10_dragen s != art1_9_vervoer s) = true := by
  cases hv : s.verpakt <;> simp [art1_10_dragen, art1_9_vervoer, h, hp, hv]

/-- Een volwassene met een ingepakt zwaard overtreedt niets; draagt hij het open, dan geldt
art. 27. -/
example :
    let s (p : Bool) : Situatie :=
      { voorwerp := { aard := .degenZwaardSabelBajonet }, publiekToegankelijk := true,
        verpakt := p, leeftijd := 30 }
    bijZichHebben_verboden (s true) = false ∧ bijZichHebben_verboden (s false) = true := by decide

/-- Carbidschieten met een melkbus: geen wapen, tenzij de bus bestemd is om personen of zaken door
ontploffing te treffen (categorie II onder 7°). -/
example : voorwerp_voorziet { aard := .ander } = false ∧
    voorwerp_voorziet { aard := .brandOfOntploffing false } = true := by decide

end Wetgeving.WetWapensEnMunitie
