import Basis.Kalender
import Basis.Verwijzing
import Wetgeving.Rijk.WetBasisregistratiePersonen.H02.Burger

/-!
# Wet BRP, hoofdstuk 4, afdeling 3: straf- en slotbepalingen (art. 4.17–4.21)

Bron: BWBR0033715, toestand 1 oktober 2026 (zie `H01/Algemeen.lean`).
-/

namespace Wetgeving.WetBasisregistratiePersonen

/-! ## Art. 4.17: bestuurlijke boete -/

/-- Art. 4.17: het maximum van de bestuurlijke boete in euro. -/
@[artikel "4.17"]
def art4_17_maximumEuro : Nat := 325

/-- Art. 4.17 onder a: de artikelen waarvan overtreding beboetbaar is. -/
@[artikel "4.17"]
def art4_17_a_artikelen : List String :=
  ["2.38", "2.39", "2.40 lid 5", "2.43", "2.44", "2.45", "2.46", "2.47", "2.50", "2.51", "2.52"]

/-- Art. 4.17: de beboetbare feiten. -/
@[artikel "4.17"]
inductive Art4_17_Feit where
  /-- a: overtreding van een van de genoemde plichten. -/
  | overtreding (artikel : String)
  /-- b: degene met een woonadres in de gemeente die bewust toelaat dat een ander met datzelfde
  woonadres is ingeschreven, terwijl hij weet dat dit onjuist is. -/
  | bewustToelatenOnjuisteInschrijving (weetOnjuist : Bool)
  deriving DecidableEq, Repr

/-- Art. 4.17: is het feit beboetbaar? -/
@[artikel "4.17"]
def art4_17_beboetbaar : Art4_17_Feit → Bool
  | .overtreding a => art4_17_a_artikelen.contains a
  | .bewustToelatenOnjuisteInschrijving w => w

/-- Art. 4.17: het college kan een boete opleggen tot ten hoogste het maximum. -/
@[artikel "4.17"]
def art4_17_boeteToegestaan (f : Art4_17_Feit) (bedrag : Nat) : Bool :=
  art4_17_beboetbaar f && decide (bedrag ≤ art4_17_maximumEuro)

/-- Te laat verhuizing doorgeven (art. 2.39) is beboetbaar; een boete van € 400 niet. -/
theorem art4_17_verhuizing :
    art4_17_boeteToegestaan (.overtreding "2.39") 325 = true ∧
    art4_17_boeteToegestaan (.overtreding "2.39") 400 = false := by decide

/-- Bevinding: art. 4.17 onder a noemt art. 2.48 (wie de plichten draagt) en 2.49 niet, maar dat
hoeft ook niet: de plichten van art. 2.38–2.47 rusten via art. 2.48 op de ouders of curator. De
briefadresgever is wel beboetbaar via art. 2.45 lid 3–4, het hoofd van een instelling alleen voor
art. 2.40 lid 5 en 2.50. Art. 2.80 (identiteitsdocument voor Onze Minister) is niet beboetbaar:
een niet-ingezetene die weigert, kan niet worden beboet. -/
theorem art4_17_art2_80_nietBeboetbaar :
    art4_17_beboetbaar (.overtreding "2.80") = false := by decide

/-- Art. 4.17 onder b vereist wetenschap: wie niet weet dat de inschrijving onjuist is, is niet
beboetbaar, ook niet als hij het had moeten weten. -/
theorem art4_17_b_wetenschap : art4_17_beboetbaar (.bewustToelatenOnjuisteInschrijving false) = false :=
  rfl

/-! ## Art. 4.18: archieftermijn -/

/-- Feiten bij art. 4.18. -/
@[artikel "4.18"]
structure Art4_18_Feiten where
  geboorte : Dag
  overlijden : Option Dag
  /-- De groep waartoe hij hoorde op de dag van overlijden. -/
  bijOverlijden : Inschrijvingsvorm
  /-- De groep op de dag honderd jaar na de geboorte (als hij toen leefde). -/
  op100 : Inschrijvingsvorm
  deriving DecidableEq, Repr

/-- De dag "vallende honderd jaar na de geboorte": de honderdste verjaardag. -/
def honderdJaarNa (geboorte : Dag) : Dag := Kalender.jarenLater geboorte 100

/-- Art. 4.18: de dag waarop de termijn van art. 12 lid 1 Archiefwet 1995 (overbrenging naar een archiefbewaarplaats) aanvangt. a: bij overlijden als
ingezetene, of als ingezetene van een openbaar lichaam, die dag. b: voor wie honderd jaar na de geboorte niet-ingezetene is, die dag. De vroegste van beide. -/
@[artikel "4.18"]
def art4_18_aanvang (f : Art4_18_Feiten) : Option Dag :=
  let h := honderdJaarNa f.geboorte
  let onderA : Option Dag := if f.bijOverlijden = .nietIngezetene then none else f.overlijden
  -- Wie eerder is overleden, houdt op de honderdste verjaardag de groep die hij bij overlijden had.
  let vormOp100 := if f.overlijden.any (· < h) then f.bijOverlijden else f.op100
  let onderB : Option Dag := if vormOp100 = .nietIngezetene then some h else none
  match onderA, onderB with
  | some a, some b => some (min a b)
  | some a, none => some a
  | none, b => b

/-- Bevinding: wie op zijn honderdste ingezetene is, daarna emigreert en in het buitenland overlijdt, valt onder geen van beide gevallen van art. 4.18: bij
overlijden niet-ingezetene, op de honderdjaardag wel ingezetene. Voor zijn persoonslijst begint de archieftermijn nooit. Voor een eilander geldt hetzelfde. -/
theorem art4_18_emigrantNa100 (v : Inschrijvingsvorm) (h : v ≠ .nietIngezetene) :
    art4_18_aanvang { geboorte := 0, overlijden := some 40000, bijOverlijden := .nietIngezetene, op100 := v } = none := by
  cases v <;> first | decide +kernel | exact absurd rfl h

/-- Wie als ingezetene of op een van de eilanden overlijdt, krijgt als aanvang de overlijdensdag. -/
theorem art4_18_overledenIngezetene (g d : Dag) (v : Inschrijvingsvorm) (hv : v ≠ .nietIngezetene) (h : d < honderdJaarNa g) :
    art4_18_aanvang { geboorte := g, overlijden := some d, bijOverlijden := v, op100 := .nietIngezetene } = some d := by
  simp [art4_18_aanvang, h, hv]

/-! ## Art. 4.19–4.21 -/

/-- Art. 4.19: de Wet gemeentelijke basisadministratie persoonsgegevens is ingetrokken. -/
@[artikel "4.19"]
def art4_19_ingetrokken : String := "Wet gemeentelijke basisadministratie persoonsgegevens"

/-- Art. 4.20: inwerkingtreding bij koninklijk besluit (6 januari 2014, de eerste toestand). -/
@[artikel "4.20"]
def art4_20_inwerkingtreding : String := "2014-01-06"

/-- Art. 4.21: de citeertitel. -/
@[artikel "4.21"]
def art4_21_citeertitel : String := "Wet basisregistratie personen"

end Wetgeving.WetBasisregistratiePersonen
