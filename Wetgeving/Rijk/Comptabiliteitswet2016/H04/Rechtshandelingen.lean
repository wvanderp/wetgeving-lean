import Wetgeving.Rijk.Comptabiliteitswet2016.H02.Samenstelling
import Wetgeving.Rijk.Comptabiliteitswet2016.H04.Voorhang

/-!
# Comptabiliteitswet 2016: privaatrechtelijke rechtshandelingen van de Staat (art. 4.6–4.9 en 4.18 onder b)

Bron: BWBR0039429, toestand van 4 juni 2026.
<https://wetten.overheid.nl/BWBR0039429/2026-06-04>
-/

namespace Wetgeving.Comptabiliteitswet2016

/-! ## Wie de Staat bindt (art. 4.6) -/

/-- Wie namens de Staat een contract sluit. -/
@[artikel "4.6" 1, artikel "4.6" 2]
inductive Handelaar where
  /-- De minister die verantwoordelijk is voor de begroting. -/
  | minister
  /-- Een andere minister, bij of krachtens de wet aangewezen. -/
  | andereMinister
  | college (c : College)
  deriving DecidableEq, Repr

/-- Art. 4.6 lid 1 en 2: wie handelt? Een college doet het zelf voor de taak waarvoor het verantwoordelijk is. -/
@[artikel "4.6" 1, artikel "4.6" 2]
def handeltNamensStaat (onderdeel : Rijksonderdeel) (andereMinisterBijWet : Bool) : Handelaar :=
  if andereMinisterBijWet then .andereMinister else match onderdeel with
    | .college c => .college c
    | .ministerie | .rechtspraak => .minister

/-- **De Tweede Kamer koopt haar eigen stoelen, de rechtbank niet.** Een college bindt de Staat zelf; voor wie geen college is, tekent de minister, tenzij een andere wet dat anders regelt. -/
theorem handelaar_college (o : Rijksonderdeel) (c : College) : (handeltNamensStaat o false = .college c ↔ o = .college c) ∧ handeltNamensStaat .rechtspraak false = .minister ∧ handeltNamensStaat .ministerie false = .minister ∧ handeltNamensStaat o true = .andereMinister := by
  cases o <;> simp [handeltNamensStaat]

/-- Een lening die de Staat aangaat (art. 4.6 lid 3 en 4.18 onder b). -/
@[artikel "4.6" 3, artikel "4.18"]
structure Staatslening where
  doorFinancien : Bool
  /-- Lid 3: Financiën verricht de rechtshandeling mede. -/
  financienVerrichtMede : Bool
  deriving DecidableEq, Repr

/-- Art. 4.6 lid 3 en 4.18 onder b: geld lenen kan alleen met Financiën. -/
@[artikel "4.6" 3, artikel "4.18"]
def Staatslening.bevoegd (l : Staatslening) : Bool := l.doorFinancien || l.financienVerrichtMede

/-! ## Geldigheid (art. 4.9) -/

/-- Welke regels van deze wet bij een rechtshandeling zijn nageleefd. -/
@[artikel "4.9"]
structure Naleving where
  /-- Wie handelde, was bevoegd volgens art. 4.6 en 4.18 onder b. -/
  bevoegd : Bool
  /-- De voorhang van art. 4.7 is gevolgd of was niet nodig. -/
  voorhang : Bool
  /-- De andere regels bij of krachtens deze wet. -/
  andereRegels : Bool
  deriving DecidableEq, Repr

/-- Art. 4.9: blijft het contract geldig? Alleen een gebrek in de bevoegdheid tast het aan. -/
@[artikel "4.9"]
def Naleving.geldig (n : Naleving) : Bool := n.bevoegd

/-- **Koopt de minister een bank zonder de Kamer in te lichten, dan is de koop geldig.** De Kamer kan de minister aanspreken, niet de verkoper. Leent een minister geld zonder Financiën, dan kan dat het contract wel aantasten. -/
theorem geldig_zonderKamer (v a : Bool) : (Naleving.mk true v a).geldig = true ∧ (Naleving.mk (Staatslening.mk false false).bevoegd v a).geldig = false ∧ (Naleving.mk (Staatslening.mk false true).bevoegd v a).geldig = true ∧ (Naleving.mk (Staatslening.mk true false).bevoegd v a).geldig = true := ⟨rfl, rfl, rfl, rfl⟩

/-! ## Voorhang (art. 4.7) -/

/-- De rechtshandelingen van art. 4.7 lid 1. -/
@[artikel "4.7" 1]
inductive Deelneming where
  /-- a: een privaatrechtelijke rechtspersoon (mede) oprichten of doen oprichten. -/
  | oprichten
  /-- b: eigen vermogen, een lening die daarop lijkt, of een garantie daarvoor. -/
  | eigenVermogen
  /-- c: aandelen of schuldtitels van een ander overnemen. -/
  | overnemen
  /-- d: risico's overnemen om de solvabiliteit te versterken. -/
  | risico
  deriving DecidableEq, Repr

/-- De uitzonderingen op de voorhang (art. 4.7 lid 3). -/
@[artikel "4.7" 3]
inductive Voorhanguitzondering where
  /-- a: een wettelijke regeling geeft de rechtsgrond. -/
  | wettelijkeGrond
  /-- b: eigen vermogen op grond van een eerdere garantie. -/
  | eerdereGarantie
  /-- c: aandelen kopen zonder dat het relatieve belang van de Staat hoeft te groeien. -/
  | belangGroeitNiet
  /-- d: de voorhang zou in strijd zijn met een wettelijke regeling. -/
  | strijdMetWet
  /-- e: minder geld dan het drempelbedrag van Financiën. -/
  | onderDrempel
  deriving DecidableEq, Repr

/-- Art. 4.7 lid 3: past de uitzondering bij de rechtshandeling? Onder b gaat alleen over het verstrekken van eigen vermogen. Onder c, deelnemen in aandelenkapitaal, past bij storten en bij overnemen. -/
@[artikel "4.7" 3]
def Voorhanguitzondering.past (d : Deelneming) : Voorhanguitzondering → Bool
  | .eerdereGarantie => d == .eigenVermogen
  | .belangGroeitNiet => d == .eigenVermogen || d == .overnemen
  | _ => true

/-- Art. 4.7 lid 1 en 3: is voorhang bij beide Kamers nodig? -/
@[artikel "4.7" 1, artikel "4.7" 3]
def Deelneming.voorhangNodig (d : Deelneming) (uitzonderingen : List Voorhanguitzondering) : Bool := !uitzonderingen.any (·.past d)

/-- Art. 4.7 lid 4: is overleg met de Rekenkamer nodig, en daarna een besluit van de ministerraad? Alleen bij oprichten. Lid 3 zet alleen "de procedure, bedoeld in het eerste lid" opzij, dus dit niet. -/
@[artikel "4.7" 4]
def Deelneming.overlegRekenkamer (d : Deelneming) : Bool := d == .oprichten

/-- Alles bij elkaar: mag de Staat de rechtshandeling op deze dag verrichten? -/
@[artikel "4.7" 1, artikel "4.7" 2, artikel "4.7" 3, artikel "4.7" 4]
structure Deelnemingsvoornemen where
  handeling : Deelneming
  uitzonderingen : List Voorhanguitzondering
  voorhang : Option Voorhang
  /-- Lid 4: er is met de Rekenkamer overlegd, binnen een redelijke termijn, en daarna besloot de ministerraad. -/
  rekenkamerEnMinisterraad : Bool
  deriving DecidableEq, Repr

@[inherit_doc Deelnemingsvoornemen, artikel "4.7" 1, artikel "4.7" 2, artikel "4.7" 3, artikel "4.7" 4]
def Deelnemingsvoornemen.magOp (d : Deelnemingsvoornemen) (dag : Dag) : Bool :=
  (!d.handeling.voorhangNodig d.uitzonderingen || d.voorhang.any fun v => v.soort == .privaatrechtelijk && v.magOp dag) && (!d.handeling.overlegRekenkamer || d.rekenkamerEnMinisterraad)

/-- **Een kleine stichting oprichten hoeft niet langs de Kamer, maar wel langs de Rekenkamer.** De drempel van lid 3 geldt alleen voor de voorhang. Aandelen kopen hoeft juist nooit langs de Rekenkamer. -/
theorem oprichten_langsRekenkamer (u : List Voorhanguitzondering) (v : Option Voorhang) (dag : Dag) (d : Deelneming) (h : d ≠ .oprichten) : (Deelnemingsvoornemen.mk .oprichten u v false).magOp dag = false ∧ (Deelnemingsvoornemen.mk .oprichten [.onderDrempel] none true).magOp dag = true ∧
    (Deelnemingsvoornemen.mk d [.onderDrempel] none false).magOp dag = true ∧ (Deelnemingsvoornemen.mk d [] none true).magOp dag = false := by
  refine ⟨by simp [Deelnemingsvoornemen.magOp, Deelneming.overlegRekenkamer], rfl, ?_, ?_⟩ <;> cases d <;> first | exact absurd rfl h | rfl

/-- **Een eerdere garantie is geen vrijbrief om aandelen over te nemen**, en een nieuwe bv oprichten kan niet met het argument dat het belang niet groeit. -/
theorem uitzondering_past (d : Deelneming) : (d.voorhangNodig [.eerdereGarantie] = false ↔ d = .eigenVermogen) ∧ (d.voorhangNodig [.belangGroeitNiet] = false ↔ d = .eigenVermogen ∨ d = .overnemen) ∧ d.voorhangNodig [] = true ∧ d.voorhangNodig [.wettelijkeGrond] = false ∧ d.voorhangNodig [.strijdMetWet] = false ∧ d.voorhangNodig [.onderDrempel] = false := by
  cases d <;> decide

/-! ## Jaarlijkse informatie (art. 4.8) -/

/-- Wat Financiën elk jaar aan de Kamers meldt over belangen in bedrijven (art. 4.8). -/
@[artikel "4.8" 1, artikel "4.8" 2, artikel "4.8" 3]
structure Deelnemingeninformatie where
  /-- Lid 1 onder a en b: beleid en uitvoering over vermogen en over risico's. -/
  vermogen : Bool
  risicos : Bool
  /-- Lid 2: de uitgangspunten bij verkoop. -/
  uitgangspuntenVerkoop : Bool
  /-- Lid 3: wat is afgestoten, in het departementale jaarverslag van Financiën. -/
  afstotingInJaarverslag : Bool
  deriving DecidableEq, Repr

@[inherit_doc Deelnemingeninformatie, artikel "4.8" 1, artikel "4.8" 2, artikel "4.8" 3]
def Deelnemingeninformatie.voldoet (i : Deelnemingeninformatie) (ietsAfgestoten : Bool) : Bool := i.vermogen && i.risicos && i.uitgangspuntenVerkoop && (i.afstotingInJaarverslag || !ietsAfgestoten)

/-- Verkoopt de Staat aandelen, dan staat dat in het jaarverslag van Financiën, ook als een andere minister ze beheerde. -/
theorem deelnemingen_verkoop (a b c d : Bool) : (Deelnemingeninformatie.mk a b c d).voldoet true = (a && b && c && d) ∧ (Deelnemingeninformatie.mk a b c d).voldoet false = (a && b && c) := by cases a <;> cases b <;> cases c <;> cases d <;> decide

end Wetgeving.Comptabiliteitswet2016
