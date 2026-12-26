import Basis.Verwijzing
import Basis.Looptijd
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H03.Bekendmaking
import Wetgeving.Rijk.Gemeentewet.H09.Raad

/-!
# Aanwijzingsbesluiten veiligheidsrisicogebieden Nissewaard 2023–2027

Besluiten van de burgemeester op grond van art. 151b Gemeentewet en APV 2:76. In een veiligheidsrisicogebied mag de officier van justitie
de politie laten fouilleren zonder verdenking.

* 16 maart 2023 tot en met 15 maart 2024: CVDR693516/1 (Gemeenteblad 2023, 112438, 15 maart 2023);
* 16 maart 2024 tot en met 15 maart 2025: Gemeenteblad 2024, 119329 (15 maart 2024);
* 16 maart 2025 tot en met 15 maart 2026: Gemeenteblad 2025, 109665 (14 maart 2025);
* 17 juli 2026 tot en met 16 juli 2027: CVDR765041/1 (Gemeenteblad 2026, 356436, 28 juli 2026).
-/

namespace Wetgeving.VeiligheidsrisicogebiedenNissewaard

/-- De gebieden van art. 1, omsloten door en met inbegrip van de genoemde straten en wateren. Het besluit van 2026 gebruikt de letters B en
C voor andere, volgens de evaluatie kleinere gebieden. -/
inductive Gebied where
  /-- Centrum: Schenkelweg, watergang ten zuiden van de Fietsenmaker en ten zuiden van de Hekelingseweg,
  Hekelingseweg, Vierambachtenboezem, Beneden Molendijk (noordzijde speelplaats). -/
  | a
  /-- Tot 2026: Saturnusstraat, De Olmen, Abelenstraat, Beukenlaan, De Waarsman, Kikkerveen, watergang nabij de
  apotheek, De Schouw, Gaard, watergang ten westen van de Bessengaard, de Kalmoesdreef en de
  Roggedreef, fietspad naar het westen, Gaffelvoorde, Ploegvoorde, Heemraadlaan, Galileïlaan. -/
  | b
  /-- Tot 2026: Verdilaan, Oberonweg, Akkersweg, Akkerdonk, watergang ten noordwesten van de Majoraandonk,
  Meeldijk, watergang ten noorden van het Parelgras, A. van de Horstpad, J. Wagenaarstraat, Jan
  Damenweg, Bachbaan, Componistenpad. -/
  | c
  /-- Tot 2026: Vlinderveen, De Dijkgraaf, De Schouw (winkelcentrum Waterland). -/
  | d
  /-- Vanaf 2026 (B): watergang achterzijde Kiwigaard, watergang Beverveen, watergang achterzijde Hulstrand, groenstrook Hekelingseweg
  met fietspad ter hoogte van de Saturnusstraat, Aspergedreef, fietspad Rammenasdreef. -/
  | b2026
  /-- Vanaf 2026 (C): watergang Akkerdonk, Saffraandonk, Majoraandonk, Meeldijk, Akkersweg. -/
  | c2026
  deriving DecidableEq, Repr

/-- Een aanwijzingsbesluit. -/
structure Aanwijzing where
  gebieden : List Gebied
  /-- De eerste en de laatste dag volgens de tekst van het besluit. -/
  van : Datum
  totEnMet : Datum
  /-- De dag van uitgifte van het gemeenteblad. -/
  bekendgemaakt : Datum
  deriving DecidableEq, Repr

/-- Het besluit voor 2023–2024; de looptijd staat in art. 3. -/
@[artikel "1", artikel "3"]
def art1_besluit2023 : Aanwijzing := ⟨[.a, .b, .c, .d], ⟨2023, 3, 16⟩, ⟨2024, 3, 15⟩, ⟨2023, 3, 15⟩⟩

/-- Het besluit voor 2024–2025: dezelfde gebieden. -/
@[artikel "1", artikel "3"]
def art1_besluit2024 : Aanwijzing := ⟨[.a, .b, .c, .d], ⟨2024, 3, 16⟩, ⟨2025, 3, 15⟩, ⟨2024, 3, 15⟩⟩

/-- Het besluit voor 2025–2026: dezelfde gebieden. -/
@[artikel "1", artikel "3"]
def art1_besluit2025 : Aanwijzing := ⟨[.a, .b, .c, .d], ⟨2025, 3, 16⟩, ⟨2026, 3, 15⟩, ⟨2025, 3, 14⟩⟩

/-- Het besluit voor 2026–2027: het centrum, twee nieuwe gebieden rond de andere metrostations, en geen gebied D meer. De looptijd staat
in art. 2. -/
@[artikel "1", artikel "2"]
def art1_besluit2026 : Aanwijzing := ⟨[.a, .b2026, .c2026], ⟨2026, 7, 17⟩, ⟨2027, 7, 16⟩, ⟨2026, 7, 28⟩⟩

/-- Alle uitgewerkte besluiten, op volgorde. -/
def besluiten : List Aanwijzing := [art1_besluit2023, art1_besluit2024, art1_besluit2025, art1_besluit2026]

/-- De eerste dag waarop het besluit werkt: de dag die het zelf noemt, maar nooit voor de bekendmaking in het gemeenteblad (art. 3:40
Awb). CVDR telt vanaf de dag erna. -/
def Aanwijzing.werktVanaf (a : Aanwijzing) : Option Dag :=
  Awb.art3_40_inwerkingtreding .gemeente (.nietGericht .anderNietGericht)
    (some (.plaatsing ⟨.gemeenteblad, a.bekendgemaakt.nr⟩)) (some a.van.nr)

/-- Het besluit werkt op dag `d`; de laatste dag telt mee. -/
def Aanwijzing.werktOp (a : Aanwijzing) (d : Dag) : Bool :=
  a.werktVanaf.any (fun v => decide (v ≤ d)) && decide (d ≤ a.totEnMet.nr)

/-- Koppelpunt voor APV 2:76: een plek die in de gebieden `plek` ligt (`[]`: in geen gebied) is op dag `d` aangewezen als
veiligheidsrisicogebied. -/
@[artikel "1"]
def art1_aangewezen (plek : List Gebied) (d : Dag) : Bool :=
  besluiten.any fun a => a.werktOp d && plek.any a.gebieden.contains

/-- Het besluit in de vorm van art. 151b Gemeentewet. Volgens de overwegingen zijn er wapens
aangetroffen en zijn er geweldsincidenten met messen geweest, en is het driehoeksoverleg gevoerd. Of duur
en gebied strikt noodzakelijk zijn, blijft een oordeel. -/
def besluit151b (a : Aanwijzing) (striktNoodzakelijk : Bool) : Gemeentewet.Art151b_Aanwijzing where
  verleendBijVerordening := true
  verstoringDoorWapens := true
  ernstigeVrees := true
  overleg := [.burgemeester, .officierVanJustitie, .hoofdTerritoriaalOnderdeel]
  striktNoodzakelijk := striktNoodzakelijk
  opSchriftMetGebiedEnDuur := true
  van := a.werktVanaf.getD (a.totEnMet.nr + 1)
  tot := a.totEnMet.nr + 1

/-- Elk van de besluiten is rechtmatig als duur en gebied strikt noodzakelijk zijn. -/
theorem besluit151b_rechtmatig (n : Bool) : ∀ a ∈ besluiten, (besluit151b a n).rechtmatig = n := by
  cases n <;> decide +kernel

/-- Elk besluit noemt een duur van een jaar. Art. 151b lid 3 Gemeentewet kent geen vast maximum: de duur mag niet langer zijn dan strikt
noodzakelijk. -/
theorem besluiten_duur :
    besluiten.map (fun a => a.totEnMet.nr + 1 - a.van.nr) = [366, 365, 365, 365] := by decide +kernel

/-- **Bevinding.** Tussen het besluit van 2025 en dat van 2026 zit een gat. Van 16 maart tot en met 27 juli 2026 was er geen enkel
veiligheidsrisicogebied. -/
theorem art1_gat2026 (plek : List Gebied) (d : Dag) (h1 : (⟨2026, 3, 16⟩ : Datum).nr ≤ d)
    (h2 : d ≤ (⟨2026, 7, 27⟩ : Datum).nr) : art1_aangewezen plek d = false := by
  have e1 : (⟨2026, 3, 16⟩ : Datum).nr = 739690 := by decide
  have e2 : (⟨2026, 7, 27⟩ : Datum).nr = 739823 := by decide
  rw [e1] at h1
  rw [e2] at h2
  have w : ∀ a ∈ besluiten, a.werktOp d = false := by
    have hv : besluiten.all (fun a => decide (a.totEnMet.nr < 739690) || a.werktVanaf.all fun v => decide (739823 < v)) = true := by
      decide +kernel
    intro a ha
    have := List.all_eq_true.1 hv a ha
    simp only [Aanwijzing.werktOp]
    cases hw : a.werktVanaf with
    | none => rfl
    | some v =>
      simp only [hw, Option.all_some, Option.any_some, Bool.or_eq_true, decide_eq_true_eq] at this ⊢
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      exact this.elim (fun h => .inr fun hd => Nat.not_lt.2 h1 (Nat.lt_of_le_of_lt hd h))
        (fun h => .inl fun hv => Nat.not_lt.2 h2 (Nat.lt_of_lt_of_le h hv))
  simp only [art1_aangewezen, List.any_eq_false, Bool.and_eq_true, not_and]
  intro a ha hx
  simp [w a ha] at hx

/-- **Bevinding.** Het besluit van 2026 zegt dat het op 17 juli in werking treedt, maar stond pas op 28 juli in het gemeenteblad. Door
art. 3:40 Awb werkt het in de elf dagen daarvoor niet. Bij de andere besluiten was de bekendmaking op tijd. -/
theorem art2_terugwerkend2026 :
    besluiten.map (fun a => a.werktVanaf == some a.van.nr) = [true, true, true, false] ∧
    art1_besluit2026.werktVanaf = some (⟨2026, 7, 28⟩ : Datum).nr ∧
    (⟨2026, 7, 28⟩ : Datum).nr - art1_besluit2026.van.nr = 11 := by decide +kernel

/-- Op 9 februari 2024 waren de vier oude gebieden aangewezen. -/
theorem art1_februari2024 (g : Gebied) :
    art1_aangewezen [g] (⟨2024, 2, 9⟩ : Datum).nr = [Gebied.a, .b, .c, .d].contains g := by
  cases g <;> decide +kernel

/-- **Op de peildatum** is het centrum aangewezen, met de nieuwe gebieden B en C. Wie alleen in een van de oude gebieden is, zoals
winkelcentrum Waterland (D), valt er niet meer onder. Na 16 juli 2027 is er zonder nieuw besluit niets meer aangewezen. -/
theorem art1_peildatum (g : Gebied) :
    art1_aangewezen [g] peildatum.nr = [Gebied.a, .b2026, .c2026].contains g ∧
      art1_aangewezen [g] (⟨2027, 7, 17⟩ : Datum).nr = false := by
  cases g <;> decide +kernel

/-- De laatste dag telt mee, en het volgende besluit sluit daarop aan. -/
example : art1_aangewezen [.d] (⟨2024, 3, 15⟩ : Datum).nr = true ∧
    art1_aangewezen [.d] (⟨2024, 3, 16⟩ : Datum).nr = true ∧
    art1_aangewezen [.d] (⟨2026, 3, 16⟩ : Datum).nr = false := by decide +kernel

end Wetgeving.VeiligheidsrisicogebiedenNissewaard
