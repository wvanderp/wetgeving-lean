import Wetgeving.Rijk.Comptabiliteitswet2016.H02.Verantwoording

/-!
# Comptabiliteitswet 2016, hoofdstuk 3: de normen, en wat de Rekenkamer daarvan toetst (art. 3.1–3.10, 7.12 en 7.13)

Bron: BWBR0039429, toestand van 4 juni 2026.
<https://wetten.overheid.nl/BWBR0039429/2026-06-04>
-/

namespace Wetgeving.Comptabiliteitswet2016

/-- Waaraan geld en informatie moeten voldoen. -/
@[artikel "3.2", artikel "3.3", artikel "3.4", artikel "3.5" 1, artikel "3.6", artikel "3.7", artikel "3.8" 1, artikel "3.9"]
inductive Norm where
  | doelmatig | rechtmatig | ordelijk | controleerbaar | betrouwbaar
  /-- Alleen de manier waarop de informatie tot stand kwam moet betrouwbaar zijn. -/
  | betrouwbaarTotStandGekomen
  /-- Niet strijdig met de financiële informatie in hetzelfde stuk. -/
  | nietStrijdig
  /-- Volgens de regels van de minister van Financiën (art. 4.20 lid 1 onder a). -/
  | inrichtingsregels
  deriving DecidableEq, Repr

/-- Waarop de normen slaan. -/
@[artikel "3.2", artikel "3.3", artikel "3.4", artikel "3.5" 1, artikel "3.6", artikel "3.7", artikel "3.8" 1, artikel "3.9"]
inductive Normobject where
  | begrotingsbeheer | financieelBeheer | materieleBedrijfsvoering | financieleAdministratie
  /-- Informatie in de begroting (`verantwoording = false`) of in het jaarverslag. -/
  | informatie (financieel verantwoording : Bool)
  deriving DecidableEq, Repr

/-- Art. 3.2–3.9: welke normen gelden. -/
@[artikel "3.2", artikel "3.3", artikel "3.4", artikel "3.5" 1, artikel "3.6", artikel "3.7", artikel "3.8" 1, artikel "3.9"]
def Normobject.normen : Normobject → List Norm
  | .begrotingsbeheer => [.ordelijk, .controleerbaar]
  | .financieelBeheer | .materieleBedrijfsvoering => [.doelmatig, .rechtmatig, .ordelijk, .controleerbaar]
  | .financieleAdministratie => [.betrouwbaar, .controleerbaar]
  | .informatie true false => [.betrouwbaar, .ordelijk, .inrichtingsregels]
  | .informatie true true => [.betrouwbaar, .ordelijk, .rechtmatig, .inrichtingsregels]
  | .informatie false _ => [.betrouwbaarTotStandGekomen, .nietStrijdig]

/-- Art. 3.5 lid 2: levert de administratie alles wat begroting en jaarverslag nodig hebben? -/
@[artikel "3.5" 2]
def administratieToereikend (nodig teOntlenen : List String) : Bool := nodig.all teOntlenen.contains

/-- Art. 7.12: wat de Rekenkamer onderzoekt. Informatie in de begroting staat er niet bij. -/
@[artikel "7.12" 1, artikel "7.12" 2]
def Normobject.onderzochtDoorRekenkamer : Normobject → Bool
  | .informatie _ verantwoording => verantwoording
  | _ => true

/-- Art. 7.12: moet dat elk jaar? Bij lid 2 ontbreekt het woord "jaarlijks". -/
@[artikel "7.12" 1, artikel "7.12" 2]
def Normobject.jaarlijks : Normobject → Bool
  | .informatie _ verantwoording => verantwoording
  | _ => false

/-- Art. 7.12 en 7.13: de normen waaraan de Rekenkamer toetst. Voor niet-financiële informatie onderzoekt zij alleen "de totstandkoming" (art. 7.12 lid 1 onder b). -/
@[artikel "7.12" 1, artikel "7.13" 1, artikel "7.13" 2]
def Normobject.getoetst (o : Normobject) : List Norm :=
  if !o.onderzochtDoorRekenkamer then [] else match o with
    | .informatie false _ => o.normen.filter (· == .betrouwbaarTotStandGekomen)
    | _ => o.normen

/-- **Of de resultaten van beleid kloppen, onderzoekt de Rekenkamer niet bij het jaarverslag; alleen of ze netjes zijn verzameld.** Cijfers in de begroting toetst zij helemaal niet. -/
theorem rekenkamer_toetst (o : Normobject) : (o.getoetst = [] ↔ ∃ f, o = .informatie f false) ∧ (Normobject.informatie false true).getoetst = [.betrouwbaarTotStandGekomen] ∧ (o.jaarlijks = true ↔ ∃ f, o = .informatie f true) ∧ (∀ n ∈ o.getoetst, n ∈ o.normen) := by
  refine ⟨?_, by decide, ?_, ?_⟩
  · rcases o with _ | _ | _ | _ | ⟨f, v⟩
    all_goals first | (cases f <;> cases v <;> simp [Normobject.getoetst, Normobject.onderzochtDoorRekenkamer, Normobject.normen]) | simp [Normobject.getoetst, Normobject.onderzochtDoorRekenkamer, Normobject.normen]
  · rcases o with _ | _ | _ | _ | ⟨f, v⟩ <;> simp [Normobject.jaarlijks]
  · rcases o with _ | _ | _ | _ | ⟨f, v⟩ <;> (try cases f) <;> (try cases v) <;> decide

/-- **Alleen achteraf telt of geld volgens de regels is uitgegeven.** Rechtmatigheid is een eis aan het beheer en aan het jaarverslag, niet aan de begroting; doelmatigheid is nooit een eis aan informatie. -/
theorem rechtmatig_doelmatig (o : Normobject) : (.rechtmatig ∈ o.normen ↔ o = .financieelBeheer ∨ o = .materieleBedrijfsvoering ∨ o = .informatie true true) ∧ (.doelmatig ∈ o.normen ↔ o = .financieelBeheer ∨ o = .materieleBedrijfsvoering) ∧ (.controleerbaar ∈ o.normen ↔ ∀ f v, o ≠ .informatie f v) ∧
    (.ordelijk ∈ o.normen ↔ o ≠ .financieleAdministratie ∧ ∀ v, o ≠ .informatie false v) ∧ (.betrouwbaar ∈ o.normen ↔ o = .financieleAdministratie ∨ ∃ v, o = .informatie true v) ∧ (.nietStrijdig ∈ o.normen ↔ ∃ v, o = .informatie false v) ∧ (.inrichtingsregels ∈ o.normen ↔ ∃ v, o = .informatie true v) := by
  rcases o with _ | _ | _ | _ | ⟨f, v⟩ <;> (try cases f) <;> (try cases v) <;> simp [Normobject.normen]

/-- Een administratie waar één cijfer niet uit te halen is, voldoet niet. -/
theorem administratie_allesNodig (n : String) (l m : List String) (h : n ∉ m) : administratieToereikend (n :: l) m = false := by simp [administratieToereikend, h]

/-! ## Toelichting bij voorstellen (art. 3.1) -/

/-- De toelichting bij een voorstel, voornemen of toezegging (art. 3.1). -/
@[artikel "3.1"]
structure Beleidstoelichting where
  /-- a: doelen, doeltreffendheid en doelmatigheid. -/
  doelen : Bool
  /-- b. -/
  instrumenten : Bool
  /-- c: financiële gevolgen voor het Rijk. -/
  gevolgenRijk : Bool
  /-- c: en voor maatschappelijke sectoren, "waar mogelijk". -/
  gevolgenSectoren : Bool
  sectorenMogelijk : Bool
  deriving DecidableEq, Repr

/-- Art. 3.1: is de toelichting compleet? -/
@[artikel "3.1"]
def Beleidstoelichting.compleet (t : Beleidstoelichting) : Bool := t.doelen && t.instrumenten && t.gevolgenRijk && (t.gevolgenSectoren || !t.sectorenMogelijk)

/-- **Wat het de staat kost, moet er altijd bij; wat het anderen kost, alleen als dat te zeggen valt.** -/
theorem toelichting_kosten (a b c d e : Bool) : ((Beleidstoelichting.mk a b c d e).compleet = true ↔ a = true ∧ b = true ∧ c = true ∧ (e = true → d = true)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

end Wetgeving.Comptabiliteitswet2016
