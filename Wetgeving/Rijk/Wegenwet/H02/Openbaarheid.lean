import Basis.Verwijzing
import Wetgeving.Rijk.Wegenverkeerswet1994.H01.Begrippen

/-!
# Wegenwet, hoofdstukken I, II en V § 5: de openbare weg (art. 1, 3–9 en 49)

Bron: BWBR0001948, toestand 1 januari 2024 (`BWBR0001948_2024-01-01_0.xml` uit de
BWB-repository), geldend op de peildatum 9 februari 2024.
<https://wetten.overheid.nl/BWBR0001948/2024-02-09>

De Wegenwet geldt alleen voor **openbare** wegen (art. 1 lid 1). Openbaarheid is een
juridische status die ontstaat door tijdsverloop of bestemming (art. 4) en eindigt door
tijdsverloop of onttrekking (art. 7). Dat is een ander begrip dan de weg van art. 1 lid 1
onder b Wvw 1994 (en dus APV 1:1), die alleen feitelijk voor het openbaar verkeer hoeft open
te staan. `wvwWeg_nietOpenbaar` en `openbaar_geenWvwWeg` laten zien dat geen van beide het
andere omvat.

Termijnen zijn hele jaren. De wet trad op 1 oktober 1932 in werking.
-/

namespace Wetgeving.Wegenwet

/-- De openbare lichamen die de wet noemt. "Waterschap" omvat veenschappen en veenpolders
(art. 2). -/
inductive Lichaam where
  | rijk
  | provincie
  | gemeente
  | waterschap
  deriving DecidableEq, Repr

/-- Art. 1 lid 2: soorten verkeersbanen. Wat een "weg" is, definieert de wet verder niet. -/
@[artikel "1" 2]
inductive Baan where
  /-- Een gewone weg. -/
  | weg
  /-- Lid 2 onder I: voetpad, rijwielpad, jaagpad, dreef, molenweg, kerkweg of andere
  verkeersbaan voor beperkt gebruik. -/
  | beperktGebruik
  /-- Lid 2 onder II. -/
  | brug
  /-- Iets anders dan een verkeersbaan (bijv. een plantsoen). -/
  | geen
  deriving DecidableEq, Repr

/-- Art. 1 lid 2: onder wegen worden mede verstaan paden voor beperkt gebruik en bruggen. -/
@[artikel "1" 2]
def art1_lid2_weg : Baan → Bool
  | .geen => false
  | _ => true

/-! ## Art. 4 en 5: ontstaan van openbaarheid -/

/-- Art. 4 lid 1 onder III en art. 5: de rechthebbende krachtens burgerlijk recht (art. 3)
heeft de weg tot openbare weg bestemd. -/
@[artikel "4" 1]
structure Bestemming where
  /-- `none`: een particulier; anders het openbare lichaam dat de bestemming geeft. -/
  door : Option Lichaam
  /-- Gegeven na de inwerkingtreding van de wet. -/
  naInwerkingtreding : Bool := true
  medewerkingRaad : Bool := false
  deriving DecidableEq, Repr

/-- Art. 5 lid 1 en 2: na de inwerkingtreding is medewerking van de gemeenteraad nodig, tenzij
Rijk, provincie of waterschap de bestemming geeft. -/
@[artikel "5"]
def art5_geldig (b : Bestemming) : Bool :=
  !b.naInwerkingtreding || b.medewerkingRaad ||
    (match b.door with
      | some .rijk | some .provincie | some .waterschap => true
      | _ => false)

/-- Ook de gemeente zelf heeft de raad nodig: art. 5 lid 2 noemt haar niet. -/
theorem art5_gemeente (h : Bool) :
    art5_geldig { door := some .gemeente, medewerkingRaad := h } = h := by
  cases h <;> rfl

/-- De feiten over een weg waarop art. 4, 7 en 49 steunen. Termijnen in hele jaren. -/
structure Weg where
  baan : Baan := .weg
  /-- Art. 4 lid 1 onder I: aantal achtereenvolgende jaren dat de weg voor een ieder
  toegankelijk was, geteld vanaf ten vroegste dertig jaar vóór de inwerkingtreding. -/
  jarenToegankelijk : Nat := 0
  /-- Onder II: aantal achtereenvolgende jaren dat de weg voor een ieder toegankelijk was én
  door Rijk, provincie, gemeente of waterschap werd onderhouden, geteld vanaf ten vroegste
  tien jaar vóór de inwerkingtreding. -/
  jarenToegankelijkEnOnderhouden : Nat := 0
  /-- Lid 2: aantal jaren waarin tijdens de termijn duidelijk ter plaatse kenbaar was dat de
  weg slechts ter bede toegankelijk is (lid 3: opschrift "eigen weg" of ander kenteken). -/
  jarenTerBedeKenbaar : Nat := 0
  bestemming : Option Bestemming := none
  /-- Art. 7 onder I: aantal achtereenvolgende jaren niet voor een ieder toegankelijk. -/
  jarenNietToegankelijk : Nat := 0
  /-- Art. 7 onder II: door het bevoegd gezag (art. 8 en 9) aan het verkeer onttrokken. -/
  onttrokken : Bool := false
  /-- Art. 49: de weg staat op de legger (art. 27). -/
  opLegger : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4 lid 2: de uitzondering voor toegankelijkheid ter bede. -/
@[artikel "4" 2]
def art4_lid2_terBede (w : Weg) : Bool := decide (1 ≤ w.jarenTerBedeKenbaar)

/-- Art. 4 lid 1 en 2: de weg is openbaar geworden. De uitzondering van lid 2 geldt voor I en
II, niet voor de bestemming van III. -/
@[artikel "4"]
def art4_ontstaan (w : Weg) : Bool :=
  ((decide (30 ≤ w.jarenToegankelijk) || decide (10 ≤ w.jarenToegankelijkEnOnderhouden)) &&
      !art4_lid2_terBede w) ||
    w.bestemming.any art5_geldig

/-- Art. 7: de weg heeft opgehouden openbaar te zijn. -/
@[artikel "7"]
def art7_opgehouden (w : Weg) : Bool :=
  decide (30 ≤ w.jarenNietToegankelijk) || w.onttrokken

/-- Openbare weg in de zin van deze wet: een weg (art. 1 lid 2) die op de legger staat (art. 49)
of openbaar is geworden (art. 4), en niet heeft opgehouden openbaar te zijn (art. 7). De
feiten van art. 7 gelden na het ontstaan of na de vaststelling van de legger. -/
def openbareWeg (w : Weg) : Bool :=
  art1_lid2_weg w.baan && (w.opLegger || art4_ontstaan w) && !art7_opgehouden w

/-- Art. 49: wie de openbaarheid van een weg op de legger betwist, moet bewijzen dat hij heeft
opgehouden openbaar te zijn. -/
theorem art49_legger (w : Weg) (hb : art1_lid2_weg w.baan = true) (hl : w.opLegger = true) :
    openbareWeg w = !art7_opgehouden w := by
  simp [openbareWeg, hb, hl]

/-- Na onttrekking is de weg niet meer openbaar, ook als hij nog op de legger staat. -/
theorem art7_onttrokken (w : Weg) (h : w.onttrokken = true) : openbareWeg w = false := by
  simp [openbareWeg, art7_opgehouden, h]

/-- Het bordje "eigen weg" gedurende een jaar voorkomt openbaarheid door tijdsverloop. -/
example : art4_ontstaan { jarenToegankelijk := 40, jarenTerBedeKenbaar := 1 } = false := by decide

/-- ABRvS 16 maart 1999 (toelichting APV 1:1): een strandovergang die tien jaar voor een ieder
toegankelijk was en door de gemeente is onderhouden, is een openbare weg (art. 4 lid 1 onder II). -/
example : openbareWeg
    { baan := .beperktGebruik, jarenToegankelijkEnOnderhouden := 10 } = true := by decide

/-! ## Art. 8 en 9: wie een weg aan het verkeer onttrekt -/

inductive Onttrekker where
  | kroon
  | provincialeStaten
  | gemeenteraad
  deriving DecidableEq, Repr

/-- Art. 8 lid 1 en 2 en art. 9 lid 1: het orgaan hangt af van wie de weg onderhoudt.
`toezichtWaterschap`: het waterschap heeft krachtens inrichting of reglement op de weg toe te
zien. Art. 8 lid 3: een projectbesluit (Omgevingswet art. 5.52) kan in plaats komen van het
besluit van de Kroon of provinciale staten. -/
@[artikel "8"]
def art8_art9_onttrekker (onderhouder : Option Lichaam) (toezichtWaterschap : Bool) : Onttrekker :=
  match onderhouder with
  | some .rijk => .kroon
  | some .provincie | some .waterschap => .provincialeStaten
  | _ => if toezichtWaterschap then .provincialeStaten else .gemeenteraad

/-! ## Verhouding tot de weg van de Wvw 1994 en APV 1:1 -/

/-- Een weg die vijf jaar feitelijk openstaat is een weg in de zin van de Wvw 1994 (en APV 1:1),
maar nog geen openbare weg. -/
theorem wvwWeg_nietOpenbaar :
    Wegenverkeerswet1994.art1_lid1_b_weg
        { onderdeel := some .wegOfPad, openVoorOpenbaarVerkeer := true } = true ∧
      openbareWeg { jarenToegankelijk := 5 } = false := by decide

/-- Omgekeerd blijft een openbare weg die korter dan dertig jaar feitelijk is afgesloten
openbaar, terwijl hij geen weg in de zin van de Wvw 1994 meer is. -/
theorem openbaar_geenWvwWeg :
    Wegenverkeerswet1994.art1_lid1_b_weg
        { onderdeel := some .wegOfPad, openVoorOpenbaarVerkeer := false } = false ∧
      openbareWeg { opLegger := true, jarenNietToegankelijk := 5 } = true := by decide

end Wetgeving.Wegenwet
