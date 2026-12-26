import Basis.Verwijzing
import Basis.Tijd

/-!
# Vreemdelingenwet 2000, art. 94, 96 en 96a: de rechter over vrijheidsontneming

Bron: BWBR0011823, toestand 17 december 2026 (Stb. 2026, 127). <https://wetten.overheid.nl/BWBR0011823/2026-12-17>

**De tekst van art. 94 geeft niet het hele recht.** Volgens het overgangsrecht (Stb. 2026, 127, art. IX lid 4) blijven voor een maatregel op grond van art. 6 lid 1, 2 of
6 en art. 59 de termijnen van het oude lid 4 en 5 gelden, en dat zonder einddatum. Wie alleen de wet leest, ziet dat niet.
-/

namespace Wetgeving.Vreemdelingenwet2000

/-- De vrijheidsontnemende maatregelen van art. 94 lid 1. -/
@[artikel "94" 1]
inductive Vrijheidsmaatregel where
  /-- Art. 6 lid 1, 2 en 6: ophouden aan de grens na weigering van de toegang. -/
  | grens
  /-- Art. 6 lid 3: ophouden tijdens de asielgrensprocedure. -/
  | grensAsiel
  /-- Art. 6a: aan de grens, voor overdracht aan een andere lidstaat. -/
  | grensOverdracht
  /-- Art. 58. -/
  | plaats
  /-- Art. 59: bewaring met het oog op uitzetting. -/
  | uitzetting
  /-- Art. 59a: bewaring voor overdracht aan een andere lidstaat. -/
  | overdracht
  /-- Art. 59b: bewaring van een asielzoeker. -/
  | asielzoeker
  deriving DecidableEq, Repr

/-- Stb. 2026, 127, art. IX lid 4: hiervoor blijven de termijnen van art. 94 lid 4 en 5 (oud) gelden, ook voor een maatregel van na 12 juni 2026. -/
def Vrijheidsmaatregel.oudeTermijnen (m : Vrijheidsmaatregel) : Bool := m == .grens || m == .uitzetting

/-- Art. 94 lid 5, slot: beslist de rechtbank niet op tijd, dan wordt de maatregel meteen opgeheven. -/
@[artikel "94" 5]
def Vrijheidsmaatregel.vervaltBijUitblijven (m : Vrijheidsmaatregel) : Bool :=
  m == .grensAsiel || m == .grensOverdracht || m == .overdracht || m == .asielzoeker

/-- Art. 94 lid 5: de laatste dag voor de uitspraak: vijftien dagen, of eenentwintig in uitzonderlijke omstandigheden. De termijn "vangt aan op de dag van de oplegging", dus die
dag telt mee. -/
@[artikel "94" 5]
def art94_lid5_uitspraakUiterlijk (oplegging : Dag) (uitzonderlijk : Bool) : Dag := oplegging + (if uitzonderlijk then 21 else 15) - 1

/-- Art. 94 lid 5, slot: zonder uitspraak "binnen eenentwintig dagen na de dag van de oplegging" is de maatregel vanaf deze dag opgeheven. -/
@[artikel "94" 5]
def art94_lid5_opgehevenVanaf (oplegging : Dag) : Dag := oplegging + 21 + 1

/-- **De termijn voor de rechter en die voor de vrijlating lopen een dag uit elkaar.** De ene telt vanaf de dag van oplegging, de andere vanaf de dag erna. Op de dag ertussen is
de rechtbank te laat, maar zit de vreemdeling nog vast. -/
theorem art94_lid5_dagVerschil (d : Dag) : art94_lid5_opgehevenVanaf d = art94_lid5_uitspraakUiterlijk d true + 2 := by
  simp [art94_lid5_opgehevenVanaf, art94_lid5_uitspraakUiterlijk]

/-- De laatste dag waarop de rechtbank de vreemdeling hoort. Oude termijnen: uiterlijk de veertiende dag na ontvangst van de kennisgeving (art. 94 lid 4 oud). Nieuwe: de wet
noemt geen dag, maar het gehoor gaat aan de uitspraak vooraf. -/
@[artikel "94" 4]
def art94_zittingUiterlijk (m : Vrijheidsmaatregel) (oplegging kennisgeving : Dag) (uitzonderlijk : Bool) : Dag :=
  if m.oudeTermijnen then kennisgeving + 14 else art94_lid5_uitspraakUiterlijk oplegging uitzonderlijk

/-- **Wie op uitzetting wacht, wordt niet vrijgelaten als de rechter te laat is.** Een asielzoeker in bewaring wel. Geen enkele maatregel met de oude termijnen valt onder het slot
van lid 5. -/
theorem art94_teLaat (m : Vrijheidsmaatregel) (h : m.oudeTermijnen = true) : m.vervaltBijUitblijven = false := by
  cases m <;> first | rfl | exact absurd h (by decide)

/-- Voor de verplichting om op een bepaalde plaats te blijven (art. 58) geldt geen van beide: de nieuwe termijn, zonder gevolg als die wordt overschreden. -/
theorem art94_art58 : Vrijheidsmaatregel.plaats.oudeTermijnen = false ∧ Vrijheidsmaatregel.plaats.vervaltBijUitblijven = false := ⟨rfl, rfl⟩

/-! ## Als het langer duurt (art. 96 en 96a) -/

/-- Art. 96a lid 1 en 3: de minister moet de rechtbank uiterlijk op deze dag melden dat de maatregel voortduurt. Dat hoeft niet als de vreemdeling binnen die tijd zelf beroep instelde
en dat niet introk. -/
@[artikel "96a" 1, artikel "96a" 3]
def art96a_kennisgevingUiterlijk (uitspraak : Dag) (eigenBeroep : Option Dag) (ingetrokken : Bool) : Option Dag :=
  if eigenBeroep.any (· ≤ uitspraak + 68) && !ingetrokken then none else some (uitspraak + 68)

/-- Art. 96a lid 5 en 6 en art. 96 lid 2: vanaf de kennisgeving een week tot het einde van het vooronderzoek, een week tot de zitting en zeven dagen tot de schriftelijke uitspraak. -/
@[artikel "96" 2, artikel "96a" 5, artikel "96a" 6, artikel "96a" 7]
def art96a_uitspraakUiterlijk (kennisgeving : Dag) (metZitting : Bool) : Dag :=
  kennisgeving + weken 1 + (if metZitting then weken 1 else 0) + 7

/-- **Er zitten nooit meer dan negenentachtig dagen tussen twee uitspraken van de rechter**, ook als de vreemdeling zelf niets doet. -/
theorem art96a_hoogstens89Dagen (uitspraak : Dag) (z : Bool) (k : Dag) (h : art96a_kennisgevingUiterlijk uitspraak none false = some k) :
    art96a_uitspraakUiterlijk k z ≤ uitspraak + 89 := by
  simp only [art96a_kennisgevingUiterlijk, Option.any_none, Bool.false_and, Bool.false_eq_true, ite_false, Option.some.injEq] at h
  subst h
  cases z
  · exact Nat.add_le_add_left (by decide : 68 + 7 + 0 + 7 ≤ 89) uitspraak
  · exact Nat.le_refl _

/-- Een vreemdeling die zijn eigen beroep intrekt, raakt de controle niet kwijt. -/
theorem art96a_naIntrekking (u : Dag) (b : Option Dag) : art96a_kennisgevingUiterlijk u b true = some (u + 68) := by
  simp [art96a_kennisgevingUiterlijk]

end Wetgeving.Vreemdelingenwet2000
