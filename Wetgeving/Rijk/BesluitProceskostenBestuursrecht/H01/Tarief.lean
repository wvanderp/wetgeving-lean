import Basis.Verwijzing

/-!
# Besluit proceskosten bestuursrecht: de forfaitaire vergoeding voor rechtsbijstand

Bron: BWBR0006358, toestand 2024-01-01, geldend op 9 februari 2024. Art. 1 onder a, art. 2 lid 1 onder a en lid 3 en
de bijlage, voor zover het gaat om het beroep- en verweerschrift, de zitting en het bezwaar.
<https://wetten.overheid.nl/BWBR0006358/2024-02-09>

De waarde per punt verandert elk jaar. De rechter rekent met de waarde op de dag van zijn uitspraak; die waarde is
daarom invoer, met naast 2024 ook de waarden van 2022, 2023 en 2026 (Stcrt. 2025, 39855). In 2026 maakt de bijlage geen verschil
meer tussen soorten zaken: B1 en B2 noemen elk één bedrag.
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
  deriving DecidableEq, Repr

/-- Bijlage, onderdeel A: de punten, in tienden. -/
@[artikel "2" 1]
def tiendePunten : Proceshandeling → Nat
  | .nadereZitting => 5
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

/-- Bijlage, onderdeel B: de waarde per punt in euro. -/
@[artikel "2" 1]
structure Puntwaarde where
  /-- B1 onder 2: beroep en hoger beroep, "in de overige gevallen" (niet WOZ of bpm). -/
  beroep : Nat
  /-- B2 onder 1: bezwaar tegen een besluit op grond van een belastingvoorschrift. -/
  bezwaarBelasting : Nat
  deriving DecidableEq, Repr

@[artikel "2" 1] def waarde2022 : Puntwaarde := ⟨759, 269⟩
@[artikel "2" 1] def waarde2023 : Puntwaarde := ⟨837, 296⟩
@[artikel "2" 1] def waarde2024 : Puntwaarde := ⟨875, 310⟩
@[artikel "2" 1] def waarde2026 : Puntwaarde := ⟨934, 666⟩

/-- Art. 1 onder a en 2 lid 1 onder a: punten × waarde per punt × wegingsfactor, in eurocent. Voor minder dan vier
samenhangende zaken (factor C2 is dan 1). In bijzondere omstandigheden kan de rechter afwijken (art. 2 lid 3). -/
@[artikel "1", artikel "2" 1]
def art2_lid1_rechtsbijstand (waarde : Nat) (g : Gewicht) (l : List Proceshandeling) : Nat :=
  waarde * (l.map tiendePunten).sum * g.factor / 10

end Wetgeving.BesluitProceskostenBestuursrecht
