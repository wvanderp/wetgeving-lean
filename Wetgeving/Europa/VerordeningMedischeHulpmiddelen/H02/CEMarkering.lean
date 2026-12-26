import Basis.Verwijzing
import Wetgeving.Europa.VerordeningCE.H04.Markering

/-!
# Verordening (EU) 2017/745, art. 20 en bijlage VIII regel 15: condooms met CE-markering

Bron: geconsolideerde Nederlandse tekst van 9 november 2026 (CELEX 02017R0745-20261109). Art. 20 en regel 15 luiden als in de tekst van
20 maart 2023. <https://eur-lex.europa.eu/legal-content/NL/TXT/?uri=CELEX:02017R0745-20261109>
-/

namespace Wetgeving.VerordeningMedischeHulpmiddelen

/-- Risicoklassen. -/
inductive Klasse where
  | I | IIa | IIb | III
  deriving DecidableEq, Repr

/-- Een medisch hulpmiddel, voor zover regel 15 en art. 20 het gebruiken. -/
structure Hulpmiddel where
  /-- Gebruikt voor contraceptie of ter preventie van seksueel overdraagbare ziekten. -/
  contraceptieOfSoaPreventie : Bool
  implanteerbaarOfLangdurigInvasief : Bool := false
  naarMaatOfVoorOnderzoek : Bool := false
  deriving DecidableEq, Repr

/-- Bijlage VIII, regel 15. -/
def bijlageVIII_regel15 (h : Hulpmiddel) : Option Klasse :=
  if h.contraceptieOfSoaPreventie then
    some (if h.implanteerbaarOfLangdurigInvasief then .III else .IIb)
  else none

/-- Een condoom is klasse IIb. -/
def condoom : Hulpmiddel := { contraceptieOfSoaPreventie := true }

example : bijlageVIII_regel15 condoom = some .IIb := by decide

/-- Art. 20 lid 1: de verordening voorziet in CE-markering. -/
@[artikel "20" 1]
def art20_lid1_voorziet (h : Hulpmiddel) : Bool := !h.naarMaatOfVoorOnderzoek

/-- Art. 20 lid 1–5: de markering op een product. -/
@[artikel "20" 1]
structure Aangebracht where
  markering : VerordeningCE.Markering
  /-- Lid 1: het product wordt geacht aan de verordening te voldoen, of mag op grond van het
  overgangsrecht van art. 120 onder een richtlijncertificaat in de handel zijn (`inDeHandelOp` in `H10/Overgang.lean`). -/
  conformOfOvergangsrecht : Bool
  /-- Lid 3: zichtbaar, leesbaar en onuitwisbaar op het hulpmiddel of de steriele verpakking, of als dat
  niet kan op de verpakking. -/
  zichtbaarLeesbaarOnuitwisbaar : Bool
  /-- Lid 5: het nummer van de aangemelde instantie staat erbij. Een condoom is klasse IIb, waarbij een
  aangemelde instantie is betrokken. -/
  nummerAangemeldeInstantie : Bool
  deriving DecidableEq, Repr

/-- **Koppelpunt APV 3:15 lid 2 c**: het condoom draagt een geldige CE-markering. -/
def condoomMetGeldigeCEMarkering (a : Aangebracht) : Bool :=
  VerordeningCE.art30_geldig (art20_lid1_voorziet condoom) a.markering &&
    a.conformOfOvergangsrecht && a.zichtbaarLeesbaarOnuitwisbaar && a.nummerAangemeldeInstantie

/-- **Koppelpunt APV 3:15 lid 2 c** (`steedsVoldoendeCondoomsMetCEMarkering`): in elke werkruimte is
voldoende voorraad met een geldige markering. `nodig` is wat voor die werkruimte voldoende is, een
open norm. -/
def voldoendeCondooms (werkruimten : List (List Aangebracht)) (nodig : Nat) : Bool :=
  werkruimten.all fun voorraad =>
    decide (nodig ≤ (voorraad.filter condoomMetGeldigeCEMarkering).length)

end Wetgeving.VerordeningMedischeHulpmiddelen
