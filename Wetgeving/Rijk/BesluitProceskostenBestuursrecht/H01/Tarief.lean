import Basis.Verwijzing

/-!
# Besluit proceskosten bestuursrecht: de forfaitaire vergoeding voor rechtsbijstand

Bron: BWBR0006358, toestand 2026-01-01. Art. 1 onder a, c en e, art. 2 lid 1 onder a, c en e en lid 3 en de bijlage, voor zover het
gaat om het beroep- en verweerschrift, de zitting en het bezwaar.
<https://wetten.overheid.nl/BWBR0006358/2026-01-01>

De bedragen veranderen elk jaar (art. 11:2 Awb). De rechter rekent met de waarde op de dag van zijn uitspraak; `puntwaarde` geeft haar per
jaar. Het Basiswettenbestand laat in de tekst van 2026 nog bedragen van eerdere jaren staan (€ 907, € 647, € 49 en € 98) en zet het nieuwe
bedrag ernaast. Het ministeriële besluit is duidelijk: art. II van Stcrt. 2025, 39855 vervangt ze. Zie BEVINDINGEN.md.
-/

namespace Wetgeving.BesluitProceskostenBestuursrecht

/-- Bijlage, onderdeel A: proceshandelingen (een keuze). -/
@[artikel "2" 1]
inductive Proceshandeling where
  /-- A1 onder 1: beroepschrift of verweerschrift, ook in hoger beroep. -/
  | beroepschrift
  /-- A1 onder 13: verschijnen ter zitting. -/
  | zitting
  /-- A1 onder 15: nadere zitting, anders dan na een tussenuitspraak. -/
  | nadereZitting
  /-- A5 onder 1. -/
  | bezwaarschrift
  /-- A5 onder 2. -/
  | hoorzitting
  /-- A5 onder 3: nadere hoorzitting (art. 7:9 en 7:23 Awb). -/
  | nadereHoorzitting
  deriving DecidableEq, Repr

/-- Bijlage, onderdeel A: de punten, in tienden. -/
@[artikel "2" 1]
def tiendePunten : Proceshandeling → Nat
  | .nadereZitting | .nadereHoorzitting => 5
  | _ => 10

/-- Bijlage, onderdeel C1: het gewicht van de zaak. -/
@[artikel "2" 1]
inductive Gewicht where
  | zeerLicht | licht | gemiddeld | zwaar | zeerZwaar
  deriving DecidableEq, Repr

/-- Bijlage, onderdeel C1: de wegingsfactor, in honderdsten. -/
@[artikel "2" 1]
def Gewicht.factor : Gewicht → Nat
  | .zeerLicht => 25 | .licht => 50 | .gemiddeld => 100 | .zwaar => 150 | .zeerZwaar => 200

/-- Bijlage, onderdeel B: de waarde per punt in euro. Sinds 1 januari 2025 noemen B1 en B2 elk één bedrag (Stb. 2024, 441). Daarvoor stond
er bij belastingzaken een lager bedrag; volgens de toelichting bij die wijziging liet de Hoge Raad het onderscheid al eerder los (B1 op 27
mei 2022, ECLI:NL:HR:2022:752; B2 op 12 juli 2024, ECLI:NL:HR:2024:1060). Hier staat wat de tekst van elk jaar zegt. -/
@[artikel "2" 1]
structure Puntwaarde where
  /-- B1: beroep en hoger beroep; tot 2025 "in de overige gevallen" (niet WOZ of bpm). -/
  beroep : Nat
  /-- B2: bezwaar tegen een besluit op grond van een belastingvoorschrift. -/
  bezwaarBelasting : Nat
  /-- B1, tot 2025 onder 1: beroep over de WOZ of de bpm. -/
  beroepWozBpm : Nat
  /-- B2: bezwaar in de overige gevallen. -/
  bezwaarOverig : Nat
  deriving DecidableEq, Repr

@[artikel "2" 1] def waarde2022 : Puntwaarde := ⟨759, 269, 541, 541⟩
@[artikel "2" 1] def waarde2023 : Puntwaarde := ⟨837, 296, 597, 597⟩
@[artikel "2" 1] def waarde2024 : Puntwaarde := ⟨875, 310, 624, 624⟩
@[artikel "2" 1] def waarde2025 : Puntwaarde := ⟨907, 647, 907, 647⟩
@[artikel "2" 1] def waarde2026 : Puntwaarde := ⟨934, 666, 934, 666⟩

/-- De puntwaarde in een kalenderjaar; `none`: niet nagegaan. -/
@[artikel "2" 1]
def puntwaarde : Nat → Option Puntwaarde
  | 2022 => some waarde2022
  | 2023 => some waarde2023
  | 2024 => some waarde2024
  | 2025 => some waarde2025
  | 2026 => some waarde2026
  | _ => none

/-- **Sinds 2025 maakt het onderwerp van de zaak niet meer uit.** Daarvoor was een punt in belastingzaken altijd minder waard. -/
theorem puntwaarde_onderscheid :
    (∀ j ∈ [2025, 2026], ∀ w ∈ puntwaarde j, w.beroepWozBpm = w.beroep ∧ w.bezwaarBelasting = w.bezwaarOverig) ∧
    (∀ j ∈ [2022, 2023, 2024], ∀ w ∈ puntwaarde j, w.beroepWozBpm < w.beroep ∧ w.bezwaarBelasting < w.bezwaarOverig) := by decide

/-- Een punt in bezwaar tegen een belastingaanslag werd in 2025 meer dan twee keer zoveel waard. Alle bedragen stijgen elk jaar. -/
theorem puntwaarde_stijgt :
    2 * waarde2024.bezwaarBelasting < waarde2025.bezwaarBelasting ∧
    ∀ j ∈ [2022, 2023, 2024, 2025], ∀ a ∈ puntwaarde j, ∀ b ∈ puntwaarde (j + 1),
      a.beroep < b.beroep ∧ a.bezwaarBelasting < b.bezwaarBelasting ∧ a.beroepWozBpm < b.beroepWozBpm ∧
        a.bezwaarOverig < b.bezwaarOverig := by decide

/-- De uurtarieven van art. 2 lid 1, in euro. -/
@[artikel "2" 1]
structure Uurtarief where
  /-- Onder c: tolk. De € 1 per gereisde kilometer staat hier niet in. -/
  tolk : Nat
  /-- Onder e: verletkosten, ten minste. -/
  verletMin : Nat
  /-- Onder e: verletkosten, ten hoogste. -/
  verletMax : Nat
  deriving DecidableEq, Repr

/-- De uurtarieven in een kalenderjaar; `none`: niet nagegaan. -/
@[artikel "2" 1]
def uurtarief : Nat → Option Uurtarief
  | 2022 => some ⟨45, 7, 89⟩
  | 2023 => some ⟨49, 8, 98⟩
  | 2024 => some ⟨51, 8, 103⟩
  | 2025 => some ⟨53, 9, 106⟩
  | 2026 => some ⟨55, 9, 109⟩
  | _ => none

/-- Art. 1 onder e en 2 lid 1 onder e: verletkosten in euro. Het uurtarief hangt "van de omstandigheden" af (open norm), maar blijft
tussen de grenzen. -/
@[artikel "1", artikel "2" 1]
def art2_lid1_e_verletkosten (t : Uurtarief) (redelijkUurtarief uren : Nat) : Nat :=
  min (max redelijkUurtarief t.verletMin) t.verletMax * uren

/-- Een verlies van € 150 per uur wordt in 2026 niet helemaal vergoed: ten hoogste € 109 per uur, dus € 436 voor vier uur. Wie niets
verliest maar wel verletkosten heeft, krijgt ten minste € 9 per uur. -/
theorem verletkosten_2026 :
    (uurtarief 2026).map (art2_lid1_e_verletkosten · 150 4) = some 436 ∧
    (uurtarief 2026).map (art2_lid1_e_verletkosten · 0 4) = some 36 := by decide

/-- De uurtarieven dalen nooit, en de tolk wordt elk jaar duurder. -/
theorem uurtarief_stijgt :
    ∀ j ∈ [2022, 2023, 2024, 2025], ∀ a ∈ uurtarief j, ∀ b ∈ uurtarief (j + 1),
      a.tolk < b.tolk ∧ a.verletMin ≤ b.verletMin ∧ a.verletMax < b.verletMax := by decide

/-- Art. 1 onder a en 2 lid 1 onder a: punten × waarde per punt × wegingsfactor, in eurocent. Voor minder dan vier
samenhangende zaken (factor C2 is dan 1). In bijzondere omstandigheden kan de rechter afwijken (art. 2 lid 3). -/
@[artikel "1", artikel "2" 1]
def art2_lid1_rechtsbijstand (waarde : Nat) (g : Gewicht) (l : List Proceshandeling) : Nat :=
  waarde * (l.map tiendePunten).sum * g.factor / 10

/-- Art. 2 lid 1 onder a: een beroepschrift en een zitting in een gewone zaak leveren in 2026 € 1.868 op, tegen € 1.750 in 2024. -/
theorem beroepEnZitting_2026 :
    art2_lid1_rechtsbijstand waarde2026.beroep .gemiddeld [.beroepschrift, .zitting] = 186800 ∧
    art2_lid1_rechtsbijstand waarde2024.beroep .gemiddeld [.beroepschrift, .zitting] = 175000 := by decide

/-- **Een tweede keer verschijnen is een half punt waard**, bij de rechter en in bezwaar; al het andere één punt. -/
theorem tiendePunten_half (h : Proceshandeling) : tiendePunten h = 5 ↔ h = .nadereZitting ∨ h = .nadereHoorzitting := by cases h <;> decide

/-- Het gewicht van de zaak maakt een factor acht uit: een zeer lichte zaak levert een kwart op, een zeer zware het dubbele. -/
theorem gewicht_factoren : [Gewicht.zeerLicht, .licht, .gemiddeld, .zwaar, .zeerZwaar].map (art2_lid1_rechtsbijstand 1000 · [.beroepschrift]) = [25000, 50000, 100000, 150000, 200000] := by decide

end Wetgeving.BesluitProceskostenBestuursrecht
