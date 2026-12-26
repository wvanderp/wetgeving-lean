import Basis.Looptijd
import Basis.Verwijzing

/-!
# eIDAS-verordening, art. 5 bis: de Europese portemonnee voor digitale identiteit

Bron: geconsolideerde tekst van 18 oktober 2024 (CELEX 02014R0910-20241018). Art. 5 bis is van 20 mei 2024 (Verordening (EU) 2024/1183).
<https://eur-lex.europa.eu/legal-content/NL/TXT/?uri=CELEX:02014R0910-20241018>

De plicht van lid 1 loopt vanaf de uitvoeringshandelingen van lid 23 en art. 5 quater lid 6. Dat zijn Uitvoeringsverordeningen (EU)
2024/2977, 2979, 2980, 2981 en 2982; zij zijn alle vijf op 24 december 2024 in werking getreden.
-/

namespace Wetgeving.VerordeningEIDAS

/-- De dag waarop de uitvoeringshandelingen van lid 23 en art. 5 quater lid 6 in werking traden. -/
def ingangUitvoeringshandelingen : Datum := ⟨2024, 12, 24⟩

/-- Art. 5 bis lid 1: elke lidstaat verstrekt ten minste één portemonnee "binnen 24 maanden na de datum van inwerkingtreding". -/
@[artikel "5 bis" 1]
def art5bis_lid1_uiterlijk : Datum := ingangUitvoeringshandelingen.plusMaanden 24

/-- Hoe een lidstaat de portemonnee verstrekt (art. 5 bis lid 2). -/
@[artikel "5 bis" 2]
inductive Verstrekking where
  /-- a. -/
  | doorLidstaat
  /-- b. -/
  | inMandaat
  /-- c: onafhankelijk van een lidstaat, maar door die lidstaat erkend. -/
  | erkend
  deriving DecidableEq, Repr

/-- Art. 5 bis lid 1 en 2: heeft de lidstaat op die dag aan zijn plicht voldaan? Tot de laatste dag hoeft er nog niets te zijn. -/
@[artikel "5 bis" 1, artikel "5 bis" 2]
def art5bis_lid1_voldaan (verstrekt : List Verstrekking) (op : Datum) : Bool :=
  decide (op.nr ≤ art5bis_lid1_uiterlijk.nr) || !verstrekt.isEmpty

/-- **Sinds 25 december 2026 moet elke lidstaat een digitale portemonnee aanbieden.** Of Nederland dat doet, is hier niet nagegaan. -/
theorem portemonnee_termijnVoorbij :
    art5bis_lid1_uiterlijk = ⟨2026, 12, 24⟩ ∧ art5bis_lid1_voldaan [] ⟨2026, 12, 24⟩ = true ∧
    art5bis_lid1_voldaan [] peildatum = false ∧ ∀ v, art5bis_lid1_voldaan [v] peildatum = true := by
  refine ⟨by decide, by decide, by decide, fun v => by simp [art5bis_lid1_voldaan]⟩

/-- Art. 5 bis lid 5 onder g en tweede alinea: ondertekenen met een gekwalificeerde handtekening is gratis voor natuurlijke personen. Een
lidstaat mag dat beperken tot niet-professioneel gebruik. -/
@[artikel "5 bis" 5]
def art5bis_lid5_gratis (natuurlijkPersoon professioneel lidstaatBeperkt : Bool) : Bool :=
  natuurlijkPersoon && !(professioneel && lidstaatBeperkt)

/-- Voor privégebruik kan een lidstaat nooit geld vragen. -/
theorem art5bis_prive_gratis (b : Bool) : art5bis_lid5_gratis true false b = true := by cases b <;> rfl

end Wetgeving.VerordeningEIDAS
