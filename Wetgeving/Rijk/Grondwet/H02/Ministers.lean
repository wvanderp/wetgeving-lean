import Basis.Ministerie
import Wetgeving.Rijk.Grondwet.H02.KoninklijkGezag

/-!
# Grondwet, art. 42–49: Koning en ministers

Bron: BWBR0001840, toestand 22 februari 2023 (`BWBR0001840_2023-02-22_0.xml`), geldend op
9 februari 2024. <https://wetten.overheid.nl/BWBR0001840/2024-02-09>

De eed van art. 49 staat bij de andere eden in `KoninklijkGezag.lean` (`eed`, `eedplaats`).
-/

namespace Wetgeving.Grondwet

/-! ## Art. 42 en 45: regering en ministerraad -/

/-- De personen rond de regering. `nr` onderscheidt ministers en staatssecretarissen. -/
@[artikel "42", artikel "45", artikel "46"]
inductive Persoon where
  | koning
  | ministerPresident
  | minister (nr : Nat)
  | staatssecretaris (nr : Nat)
  deriving DecidableEq, Repr

/-- Ook de minister-president is minister ("De minister-president en de overige ministers", art. 43). -/
@[artikel "43"]
def Persoon.isMinister : Persoon → Bool
  | .ministerPresident | .minister _ => true
  | _ => false

/-- Een minister of staatssecretaris. -/
def Persoon.isBewindspersoon : Persoon → Bool
  | .koning => false
  | _ => true

/-- Art. 42 lid 1: "De regering wordt gevormd door de Koning en de ministers." -/
@[artikel "42" 1]
def art42_lid1_inRegering (p : Persoon) : Bool := p == .koning || p.isMinister

/-- Art. 45 lid 1: "De ministers vormen te zamen de ministerraad." -/
@[artikel "45" 1]
def art45_lid1_inMinisterraad (p : Persoon) : Bool := p.isMinister

/-- Art. 45 lid 2: de minister-president zit de ministerraad voor. -/
@[artikel "45" 2]
def art45_lid2_voorzitter : Persoon := .ministerPresident

/-- Regering en ministerraad verschillen in één persoon: de Koning. Staatssecretarissen horen bij geen van beide. -/
theorem art42_45_verschil (p : Persoon) :
    (art42_lid1_inRegering p = true ∧ art45_lid1_inMinisterraad p = false) ↔ p = .koning := by
  cases p <;> simp [art42_lid1_inRegering, art45_lid1_inMinisterraad, Persoon.isMinister]

/-- Art. 45 lid 3: waarover de ministerraad beslist. Over de portefeuille van één minister zegt de Grondwet niets, behalve voor
zover dat het algemene beleid of de eenheid daarvan raakt. -/
@[artikel "45" 3]
def art45_lid3_bevoegd (algemeenRegeringsbeleid eenheidVanBeleid : Bool) : Bool :=
  algemeenRegeringsbeleid || eenheidVanBeleid

/-- Art. 42 lid 2 en 46 lid 2: wie verantwoordelijk is voor een handeling. "De Koning is onschendbaar; de ministers zijn
verantwoordelijk." Een staatssecretaris is verantwoordelijk "onverminderd de verantwoordelijkheid van de minister".
`minister` is de minister die het aangaat. -/
@[artikel "42" 2, artikel "46" 2]
def verantwoordelijken (handelend minister : Persoon) : List Persoon :=
  match handelend with
  | .koning => [minister]
  | .staatssecretaris n => [.staatssecretaris n, minister]
  | p => [p]

/-- De Koning is nooit verantwoordelijk, en er is altijd een minister die dat wel is. -/
theorem art42_lid2_altijdMinister (h m : Persoon) (hm : m.isMinister = true) :
    .koning ∉ verantwoordelijken h m ∧ ∃ p ∈ verantwoordelijken h m, p.isMinister = true := by
  cases m <;> cases h <;> simp_all [verantwoordelijken, Persoon.isMinister]

/-! ## Art. 44 en 46: ministeries en staatssecretarissen -/

/-- Art. 44 lid 1: "Bij koninklijk besluit worden ministeries ingesteld." Een besluit over ministeries rust op dit artikel als het dat zelf zegt.
Welke besluiten dat zijn, staat in `Bronnen/Ministeries`; vóór 1983 had het artikel een ander nummer. -/
@[artikel "44" 1]
def art44_lid1_grondslag (b : Ministeries.Organisatiebesluit) : Bool := b.grondslag == .grondwet 44

/-- Art. 44 lid 1: "Zij staan onder leiding van een minister." `leiding` geeft per ministerie de leider. Een minister zonder ministerie mag ook
(lid 2). -/
@[artikel "44" 1, artikel "44" 2]
def art44_leidingGeldig (ministeries : List Ministeries.Ministerie) (leiding : Ministeries.Ministerie → Persoon) : Bool :=
  ministeries.all fun m => (leiding m).isMinister

/-- Een staatssecretaris kan geen ministerie leiden, een minister kan er meer dan een leiden. -/
example : art44_leidingGeldig [.defensie] (fun _ => .staatssecretaris 1) = false ∧
    art44_leidingGeldig [.asielMigratie, .buitenlandseZaken] (fun _ => .minister 3) = true := by decide

/-- Eén ministerie zonder minister maakt de leiding ongeldig, hoeveel andere er ook goed geleid worden. -/
theorem art44_elkMinisterieEenMinister (ms : List Ministeries.Ministerie) (leiding : Ministeries.Ministerie → Persoon) (m : Ministeries.Ministerie) (hm : m ∈ ms)
    (h : (leiding m).isMinister = false) : art44_leidingGeldig ms leiding = false := by
  simp only [art44_leidingGeldig, List.all_eq_false]
  exact ⟨m, hm, by simp [h]⟩

/-- Art. 46 lid 2: een staatssecretaris treedt als minister op "in de gevallen waarin de minister het nodig acht en met
inachtneming van diens aanwijzingen". -/
@[artikel "46" 2]
def art46_lid2_treedtOpAlsMinister (ministerAchtNodig volgtAanwijzingen : Bool) : Bool :=
  ministerAchtNodig && volgtAanwijzingen

/-! ## Art. 43 en 46–48: benoeming en ondertekening -/

/-- Een stuk dat de regering ondertekent. -/
@[artikel "43", artikel "46" 1, artikel "47", artikel "48"]
inductive Regeringsstuk where
  | wetOfGewoonBesluit
  /-- `p` is de betrokkene. -/
  | benoeming (p : Persoon)
  | ontslag (p : Persoon)
  deriving DecidableEq, Repr

/-- Art. 47: "Alle wetten en koninklijke besluiten worden door de Koning en door een of meer ministers of staatssecretarissen
ondertekend." -/
@[artikel "47"]
def art47_ondertekend (namen : List Persoon) : Bool := namen.contains .koning && namen.any (·.isBewindspersoon)

/-- Art. 48: wie in elk geval moet meetekenen. De benoeming van de minister-president tekent hij zelf mee; benoeming en ontslag
van "de overige ministers en de staatssecretarissen" tekent de minister-president mee. -/
@[artikel "48"]
def art48_verplicht : Regeringsstuk → Option Persoon
  | .benoeming .koning | .ontslag .koning => none
  | .benoeming _ => some .ministerPresident
  | .ontslag (.minister _) | .ontslag (.staatssecretaris _) => some .ministerPresident
  | .ontslag .ministerPresident => none
  | .wetOfGewoonBesluit => none

/-- Art. 43, 46 lid 1, 47 en 48: het stuk is goed ondertekend. -/
@[artikel "43", artikel "46" 1, artikel "47", artikel "48"]
def art48_goedOndertekend (s : Regeringsstuk) (namen : List Persoon) : Bool :=
  art47_ondertekend namen && (art48_verplicht s).all (namen.contains ·)

/-- Zonder handtekening van de Koning, of met alleen die van de Koning, komt geen wet of besluit tot stand. -/
theorem art47_samen (s : Regeringsstuk) : art48_goedOndertekend s [.koning] = false ∧
    art48_goedOndertekend s [.ministerPresident] = false := by
  constructor <;> simp [art48_goedOndertekend, art47_ondertekend, Persoon.isBewindspersoon]

/-- Een nieuwe minister-president tekent zijn eigen benoeming; de handtekening van zijn voorganger volstaat niet. Hier is
`.ministerPresident` de benoemde en `.minister 1` de vertrekkende. -/
example : art48_goedOndertekend (.benoeming .ministerPresident) [.koning, .minister 1] = false ∧
    art48_goedOndertekend (.benoeming .ministerPresident) [.koning, .ministerPresident] = true := by decide

/-- Art. 48 zwijgt over het ontslag van de minister-president: daarvoor geldt alleen art. 47, en kan dus elke minister of
staatssecretaris meetekenen (zie `BEVINDINGEN.md`). -/
theorem art48_ontslagMinisterPresident (p : Persoon) (h : p.isBewindspersoon = true) :
    art48_goedOndertekend (.ontslag .ministerPresident) [.koning, p] = true := by
  simp [art48_goedOndertekend, art47_ondertekend, art48_verplicht, h]

end Wetgeving.Grondwet
