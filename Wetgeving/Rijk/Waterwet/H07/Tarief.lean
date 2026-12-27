import Wetgeving.Rijk.Grondwet.H01.Grondslag
import Wetgeving.Rijk.Waterwet.H07.Verontreinigingsheffing

/-!
# Waterwet, art. 7.6 en 7.8: tarief en vrijstellingen

Bron: BWBR0025458, toestand van 1 januari 2026.
<https://wetten.overheid.nl/BWBR0025458/2026-01-01>

**Wie is "de beheerder"?** Art. 7.6 lid 4 en 7.8 lid 1 onder b en c geven een vrijstelling die ervan afhangt of "de beheerder" loost, maar de wet omschrijft hem niet meer. Gekozen is: het Rijk of het waterschap dat het zuiveringtechnisch werk beheert. De vrijstelling "anders dan door de
beheerder" is dan voor een bedrijf dat gezuiverd rioolwater hergebruikt, bijvoorbeeld als koelwater; zo legt ook het Informatiepunt Leefomgeving art. 7.8 uit. In de andere lezing is het de beheerder van het water; zie `Lozing.vrijAndereLezing`.
-/

namespace Wetgeving.Waterwet

/-- Waar het geloosde water vandaan komt (art. 7.6 lid 2 en 4 en 7.8 lid 1). -/
@[artikel "7.6" 2, artikel "7.6" 4, artikel "7.8" 1]
inductive Herkomst where
  /-- Een huis, bedrijf, schip of iets anders. -/
  | rechtstreeks
  /-- Een openbaar vuilwaterriool, zoals bij een overstort na zware regen. -/
  | openbaarVuilwaterriool
  /-- Een zuiveringtechnisch werk van `beheerder`. `huishoudelijkBiologisch`: het zuivert huishoudelijk afvalwater biologisch. -/
  | zuiveringswerk (beheerder : Beheerder) (huishoudelijkBiologisch : Bool)
  /-- Een ander loost water uit zo'n werk, bijvoorbeeld na gebruik als koelwater. `toegenomen`: er zitten meer schadelijke stoffen in. -/
  | hergebruik (beheerder : Beheerder) (huishoudelijkBiologisch toegenomen : Bool)
  deriving DecidableEq, Repr

/-- Een lozing op een oppervlaktewaterlichaam. -/
@[artikel "7.6", artikel "7.8" 1]
structure Lozing where
  /-- Wie het water beheert waarop wordt geloosd. -/
  water : Beheerder
  herkomst : Herkomst
  deriving DecidableEq, Repr

/-- Art. 7.6 lid 4 en 7.8 lid 1: is de lozing vrijgesteld? -/
@[artikel "7.6" 4, artikel "7.8" 1]
def Lozing.vrij (l : Lozing) : Bool :=
  match l.herkomst with
  | .rechtstreeks => false
  | .openbaarVuilwaterriool => true
  | .zuiveringswerk b _ => b == l.water
  | .hergebruik b huishoudelijk toegenomen => !toegenomen && (b == l.water || (l.water == .rijk && huishoudelijk))

/-- De andere lezing van art. 7.6 lid 4: "de beheerder" is die van het water, dus het Rijk. Dan is ook een waterschap dat op rijkswater loost "een ander dan de beheerder". -/
@[artikel "7.6" 4]
def Lozing.vrijAndereLezing (l : Lozing) (toegenomen : Bool) : Bool :=
  match l.herkomst with
  | .zuiveringswerk (.waterschap _) true => l.vrij || (l.water == .rijk && !toegenomen)
  | _ => l.vrij

/-- Art. 7.6 lid 1: het tarief van het Rijk per vervuilingseenheid, in centen: € 37,28. -/
@[artikel "7.6" 1]
def rijkstarief : Nat := 3728

/-- Art. 7.6 en 7.8 lid 1: het tarief per vervuilingseenheid in centen. `zuiveringstarief`: het tarief van de zuiveringsheffing dat het waterschap voor dat jaar vaststelde. -/
@[artikel "7.6" 1, artikel "7.6" 2, artikel "7.6" 3, artikel "7.6" 4, artikel "7.8" 1]
def Lozing.tarief (l : Lozing) (zuiveringstarief : Nat → Nat) : Nat :=
  if l.vrij then 0 else
    match l.water, l.herkomst with
    | .waterschap w, _ => zuiveringstarief w
    | .rijk, .zuiveringswerk _ true => rijkstarief * 50 / 100
    | .rijk, _ => rijkstarief

/-- **De zuivering van een waterschap betaalt niets op eigen water, de helft op een rivier van het Rijk en het volle tarief op het water van een buurwaterschap.** Een zuivering van het Rijk op rijkswater is vrij, en het halve tarief geldt niet voor een zuivering van fabriekswater. -/
theorem tarief_zuivering (z : Nat → Nat) (a b : Nat) (h : a ≠ b) (k : Bool) : (Lozing.mk (.waterschap a) (.zuiveringswerk (.waterschap a) k)).tarief z = 0 ∧ (Lozing.mk .rijk (.zuiveringswerk (.waterschap a) true)).tarief z = 1864 ∧ (Lozing.mk .rijk (.zuiveringswerk (.waterschap a) false)).tarief z = 3728 ∧
    (Lozing.mk (.waterschap b) (.zuiveringswerk (.waterschap a) k)).tarief z = z b ∧ (Lozing.mk .rijk (.zuiveringswerk .rijk k)).tarief z = 0 := by
  refine ⟨by simp [Lozing.tarief, Lozing.vrij], by simp [Lozing.tarief, Lozing.vrij, rijkstarief], by simp [Lozing.tarief, Lozing.vrij, rijkstarief], by simp [Lozing.tarief, Lozing.vrij, h], by simp [Lozing.tarief, Lozing.vrij]⟩

/-- **Een fabriek die gezuiverd rioolwater hergebruikt, loost het daarna gratis, als het niet vuiler is geworden.** Dat geldt op water van hetzelfde waterschap en op rijkswater, maar niet op het water van een buurwaterschap: daar ontbreekt de vrijstelling. Neemt de vervuiling toe, dan is de
hele lozing belast, niet alleen wat erbij kwam, en op rijkswater voor het volle tarief. -/
theorem tarief_hergebruik (z : Nat → Nat) (a b : Nat) (h : a ≠ b) (k : Bool) : (Lozing.mk (.waterschap a) (.hergebruik (.waterschap a) k false)).tarief z = 0 ∧ (Lozing.mk .rijk (.hergebruik (.waterschap a) true false)).tarief z = 0 ∧ (Lozing.mk (.waterschap b) (.hergebruik (.waterschap a) k false)).tarief z = z b ∧
    (Lozing.mk .rijk (.hergebruik (.waterschap a) true true)).tarief z = 3728 ∧ (Lozing.mk .rijk (.hergebruik (.waterschap a) false false)).tarief z = 3728 ∧ (Lozing.mk (.waterschap a) (.hergebruik (.waterschap a) k true)).tarief z = z a := by
  refine ⟨by simp [Lozing.tarief, Lozing.vrij], by simp [Lozing.tarief, Lozing.vrij], ?_, by simp [Lozing.tarief, Lozing.vrij, rijkstarief], by simp [Lozing.tarief, Lozing.vrij, rijkstarief], by simp [Lozing.tarief, Lozing.vrij]⟩
  simp [Lozing.tarief, Lozing.vrij, h]

/-- **In de andere lezing zou het halve tarief van art. 7.6 lid 2 bijna nooit gelden**: elk waterschap zou op rijkswater vrij zijn zolang het niet meer loost dan eerst. Daarom is die lezing niet gekozen. -/
theorem lezing_beheerder (w : Nat) : (Lozing.mk .rijk (.zuiveringswerk (.waterschap w) true)).vrijAndereLezing false = true ∧ (Lozing.mk .rijk (.zuiveringswerk (.waterschap w) true)).vrijAndereLezing true = false ∧ (Lozing.mk .rijk (.zuiveringswerk (.waterschap w) true)).vrij = false := by
  simp [Lozing.vrijAndereLezing, Lozing.vrij]

/-- **Op een sloot van het waterschap kost een vervuilingseenheid evenveel als in het riool.** Rechtstreeks lozen levert dus geen voordeel op. Op een rivier van het Rijk geldt één vast tarief; de gemeentelijke overstort is overal vrij. -/
theorem tarief_rechtstreeks (z : Nat → Nat) (w : Nat) (b : Beheerder) : (Lozing.mk (.waterschap w) .rechtstreeks).tarief z = z w ∧ (Lozing.mk .rijk .rechtstreeks).tarief z = 3728 ∧ (Lozing.mk b .openbaarVuilwaterriool).tarief z = 0 := by simp [Lozing.tarief, Lozing.vrij, rijkstarief]

/-- Art. 7.3 lid 1 en 7.6: de heffing in centen, naar beneden afgerond; `eenheden` in duizendsten. -/
@[artikel "7.3" 1, artikel "7.6"]
def Lozing.heffing (l : Lozing) (eenheden : Nat) (zuiveringstarief : Nat → Nat) : Nat := eenheden * l.tarief zuiveringstarief / 1000

/-- Een woonboot met een gezin betaalt op een rivier € 111,84 per jaar, wie er alleen woont € 37,28. -/
theorem heffing_woonboot (z : Nat → Nat) : (Lozing.mk .rijk .rechtstreeks).heffing ((Bepaling.woonruimte 3 365).eenheden 2026) z = 11184 ∧ (Lozing.mk .rijk .rechtstreeks).heffing ((Bepaling.woonruimte 1 365).eenheden 2026) z = 3728 := by
  have h3 : (Bepaling.woonruimte 3 365).eenheden 2026 = 3000 := by decide
  have h1 : (Bepaling.woonruimte 1 365).eenheden 2026 = 1000 := by decide
  rw [h3, h1]
  simp [Lozing.heffing, (tarief_rechtstreeks z 0 .rijk).2.1]

/-- Art. 7.8 lid 2: nadere regels over de heffing kunnen er komen: voor het Rijk bij of krachtens algemene maatregel van bestuur, voor een waterschap bij belastingverordening. -/
@[artikel "7.8" 2]
def art7_8_lid2_nadereRegels : Grondwet.Opdracht := ⟨.bijOfKrachtens, false⟩

/-- Er hoeven geen nadere regels te zijn, en de minister kan ze ook bij regeling geven. -/
theorem nadereRegels_facultatief : art7_8_lid2_nadereRegels.nageleefd none = true ∧ art7_8_lid2_nadereRegels.nageleefd (some .krachtensWet) = true ∧ art7_8_lid2_nadereRegels.nageleefd (some .geen) = false := by decide

end Wetgeving.Waterwet
