import wetgeving.Basis.Looptijd

/-!
# Gebiedsaanwijzingsbesluiten afdeling 6A Toezicht op kamerverhuur APV (I en II)

Besluiten van het college op grond van art. 2:37b lid 1 APV Nissewaard 2020:
* I: CVDR661034/1, vastgesteld op 20 juli 2021, geldend van 30 juli 2021;
* II: CVDR664082/1, vastgesteld op 2 november 2021, geldend van 13 november 2021.
Beide gelden zonder einddatum, dus ook op 9 februari 2024. De grenzen staan op kaarten bij de
besluiten; in welk gebied een adres ligt, is een van de kaart afgelezen feit.
-/

namespace Wetgeving.KamerverhuurNissewaard

/-- De aangewezen plaatsen. -/
inductive Gebied where
  /-- Besluit I onder A. -/
  | deHoek
  /-- I onder B. -/
  | sterrenkwartier
  /-- I onder C. -/
  | waterland
  /-- I onder D. -/
  | vierambachten
  /-- I onder E: 't Plateau e.o. -/
  | plateau
  /-- I onder F: Vriesland-Noord, de genoemde adressen aan Buntgras en Scherpgras. -/
  | vrieslandNoord
  /-- II onder A. -/
  | deAkkers
  /-- II onder B. -/
  | vriesland
  deriving DecidableEq, Repr

/-- Besluit I, art. I. -/
def besluitI_gebieden : List Gebied :=
  [.deHoek, .sterrenkwartier, .waterland, .vierambachten, .plateau, .vrieslandNoord]

/-- Besluit II, art. I. -/
def besluitII_gebieden : List Gebied := [.deAkkers, .vriesland]

/-- Besluit I, art. II: de dag na bekendmaking. -/
def besluitI_looptijd : Looptijd := ⟨⟨2021, 7, 30⟩, none⟩
/-- Besluit II, art. II. -/
def besluitII_looptijd : Looptijd := ⟨⟨2021, 11, 13⟩, none⟩

/-- **Koppelpunt APV 2:37b lid 1**: een plaats is op die datum aangewezen. `gebieden`: de gebieden
van de kaarten waarin de plaats ligt; leeg als zij in geen enkel gebied ligt. -/
def aangewezen (gebieden : List Gebied) (op : Datum) : Bool :=
  gebieden.any fun g =>
    (besluitI_gebieden.contains g && besluitI_looptijd.geldtOp op) ||
      (besluitII_gebieden.contains g && besluitII_looptijd.geldtOp op)

/-- Op de peildatum is elk van de acht gebieden aangewezen. -/
theorem aangewezen_peildatum (g : Gebied) : aangewezen [g] peildatum = true := by
  cases g <;> decide

/-- De Akkers was in oktober 2021 nog niet aangewezen, het Sterrenkwartier wel. -/
example : aangewezen [.deAkkers] ⟨2021, 10, 1⟩ = false ∧
    aangewezen [.sterrenkwartier] ⟨2021, 10, 1⟩ = true := by decide

end Wetgeving.KamerverhuurNissewaard
