import Basis.Verwijzing
import Wetgeving.Rijk.Vreemdelingenwet2000.H03.Verblijf

/-!
# Vreemdelingenbesluit 2000, art. 3.1 en 3.3

Bron: BWBR0011825, toestand 17 december 2026. <https://wetten.overheid.nl/BWBR0011825/2026-12-17>

Art. 3.1 vult art. 8 onder f en g Vw in (blijft uitzetting achterwege?), art. 3.3 de vrije termijn van art. 12 Vw. Art. 3.1 gaat sinds 12 juni 2026 alleen nog over reguliere
aanvragen (Stb. 2026, 128); voor asiel geldt art. 10 van de Procedureverordening. Het oude lid 2–5 staat in `UitzettingAsielTot2026.lean`. De beperkingen van art. 3.4 lid 1 staan als `Vreemdelingenwet2000.Beperking`.
-/

namespace Wetgeving.Vreemdelingenbesluit2000

/-- Art. 3.1: een aanvraag voor een reguliere vergunning, of om die te verlengen of te wijzigen, houdt de uitzetting tegen. Dat geldt niet als het naar het voorlopig oordeel van de
minister een herhaalde aanvraag is (a), of de vreemdeling een gevaar is voor de openbare orde of nationale veiligheid (b). -/
@[artikel "3.1"]
def art3_1_achterwege (herhaaldeAanvraag gevaar : Bool) : Bool := !(herhaaldeAanvraag || gevaar)

/-- **Wie voor het eerst een reguliere vergunning vraagt, verblijft hier intussen rechtmatig** (art. 8 onder f 1° van de wet). Bij een herhaalde aanvraag niet. -/
theorem art3_1_rechtmatig (herhaald gevaar : Bool) (d : Dag) :
    Vreemdelingenwet2000.verblijftInStrijd
      { status := .andere, procedure := some (.eersteAanvraag (art3_1_achterwege herhaald gevaar)) } d = (herhaald || gevaar) := by
  cases herhaald <;> cases gevaar <;> rfl

/-- Art. 3.3 lid 1: de groepen. Waar het besluit de duur aan het visum of de reis overlaat, is die
invoer. -/
@[artikel "3.3" 1]
inductive Groep where
  /-- a: doorreis, met de noodzakelijke reistijd in dagen. -/
  | doorreis (noodzakelijkeDagen : Nat)
  /-- b: reisvisum, met de duur daarvan. -/
  | reisvisum (dagen : Nat)
  /-- c: verblijf van ten hoogste 90 dagen; `verlengd`: door de minister wegens bijzondere
  omstandigheden. -/
  | kortVerblijf (verlengd : Bool)
  /-- d: visum voor langere duur of verblijfstitel van een andere Schengenstaat. -/
  | schengentitel (verlengd : Bool)
  /-- e: machtiging tot voorlopig verblijf, met de geldigheidsduur daarvan; de termijn eindigt eerder
  zodra de vreemdeling verblijf onder art. 8 a Vw verkrijgt. -/
  | mvv (geldigheidsduur : Nat)
  /-- f: EU-langdurig ingezetene uit een andere lidstaat, en gezin. -/
  | langdurigIngezeteneElders
  /-- Lid 4: onderzoeker van een andere lidstaat en gezin (binnen een periode van 360 dagen). -/
  | onderzoekerMobiliteit
  /-- Lid 5: student van een andere lidstaat. -/
  | studentMobiliteit
  /-- g: houder van een Europese blauwe kaart van een andere lidstaat, na twaalf maanden daar (of zes in een tweede lidstaat), en gezin. Sinds 12 juni 2024. -/
  | blauweKaartElders
  /-- h. -/
  | andere
  deriving DecidableEq, Repr

/-- Art. 3.3 lid 1, 4 en 5: de vrije termijn in dagen; voor lid 4 en 5 is dat het maximum ("ten hoogste"). -/
@[artikel "3.3"]
def art3_3_dagen : Groep → Nat
  | .doorreis n | .reisvisum n | .mvv n => n
  | .kortVerblijf verlengd | .schengentitel verlengd => if verlengd then 180 else 90
  | .langdurigIngezeteneElders => 90
  | .blauweKaartElders => 30
  | .onderzoekerMobiliteit => 180
  | .studentMobiliteit => 360
  | .andere => 8

/-- De duur die het besluit aan een visum of reis overlaat. -/
def Groep.invoer : Groep → Nat
  | .doorreis n | .reisvisum n | .mvv n => n
  | _ => 0

/-- **Het besluit blijft nu binnen de wet.** Art. 12 lid 2 van de wet staat sinds 1 juli 2025 360 dagen toe. Tot die dag was dat 180, en gaf art. 3.3 lid 5 mobiele studenten twee keer
zo veel als de wet toeliet. -/
theorem art3_3_binnenWet (g : Groep) (h : g.invoer ≤ Vreemdelingenwet2000.art12_lid2_maximum) :
    art3_3_dagen g ≤ Vreemdelingenwet2000.art12_lid2_maximum ∧ 180 < art3_3_dagen .studentMobiliteit := by
  refine ⟨?_, by decide⟩
  cases g with
  | doorreis | reisvisum | mvv => exact h
  | kortVerblijf v | schengentitel v => cases v <;> decide
  | _ => decide

/-- Art. 3.3 lid 6: bij onderzoekers en studenten eindigt de termijn meteen als de minister ernstige redenen heeft om te denken dat het verblijf een ander doel dient. `vastgesteld`: de dagen
sinds inreis tot die vaststelling. -/
@[artikel "3.3" 6]
def art3_3_lid6_dagen (g : Groep) (vastgesteld : Option Nat) : Nat :=
  match g, vastgesteld with
  | .onderzoekerMobiliteit, some n | .studentMobiliteit, some n => min (art3_3_dagen g) n
  | _, _ => art3_3_dagen g

/-- Een student die hier na honderd dagen alleen blijkt te werken, verliest de rest van zijn termijn. Een toerist houdt de zijne: voor hem geldt lid 6 niet. -/
theorem art3_3_lid6_student : art3_3_lid6_dagen .studentMobiliteit (some 100) = 100 ∧ art3_3_lid6_dagen (.kortVerblijf false) (some 50) = 90 := by decide

/-- Art. 3.3 lid 2 en 3: bij een reisvisum en bij kort verblijf eindigt de termijn uiterlijk op de
achtste dag nadat blijkt dat de vreemdeling langer wil blijven. `voornemen` telt de dagen sinds
inreis tot die omstandigheden (0 op de dag van inreis). De achtste dag daarna hoort nog bij de
termijn en is, met de dag van inreis als eerste dag, dag `n + 9`. -/
@[artikel "3.3" 2]
def art3_3_lid2_3_dagen (g : Groep) (voornemen : Option Nat) : Nat :=
  match g, voornemen with
  | .reisvisum _, some n | .kortVerblijf _, some n => min (art3_3_dagen g) (n + 9)
  | _, _ => art3_3_dagen g

/-- Blijkt het voornemen op de dag van inreis (dag 100), dan is dag 108 de laatste dag. -/
example :
    let t : Vreemdelingenwet2000.VrijeTermijn :=
      { inreis := 100, dagen := art3_3_lid2_3_dagen (.kortVerblijf false) (some 0) }
    Vreemdelingenwet2000.art12_toegestaan t 108 = true ∧
      Vreemdelingenwet2000.art12_toegestaan t 109 = false := by decide

/-- De vrije termijn voor art. 8 onder i Vw. -/
def vrijeTermijn (inreis : Dag) (g : Groep) (voornemen : Option Nat := none) :
    Vreemdelingenwet2000.VrijeTermijn :=
  { inreis := inreis, dagen := art3_3_lid2_3_dagen g voornemen }

end Wetgeving.Vreemdelingenbesluit2000
