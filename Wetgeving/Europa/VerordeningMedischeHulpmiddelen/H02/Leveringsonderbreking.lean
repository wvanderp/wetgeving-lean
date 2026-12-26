import Basis.Looptijd
import Wetgeving.Europa.VerordeningMedischeHulpmiddelen.H02.CEMarkering

/-!
# Verordening (EU) 2017/745, art. 10 bis: waarschuwen als de levering stopt

Bron: geconsolideerde Nederlandse tekst van 9 november 2026 (CELEX 02017R0745-20261109). Van toepassing sinds 10 januari 2025 (art. 3 van
Verordening (EU) 2024/1860), ook voor hulpmiddelen met een oud certificaat (art. 120 lid 13).
<https://eur-lex.europa.eu/legal-content/NL/TXT/?uri=CELEX:02017R0745-20261109>
-/

namespace Wetgeving.VerordeningMedischeHulpmiddelen

/-- De eerste dag waarop art. 10 bis geldt. -/
def ingangLeveringsmelding : Looptijd := { van := ⟨2025, 1, 10⟩ }

/-- Een fabrikant verwacht dat de levering stopt of stokt (art. 10 bis lid 1). -/
@[artikel "10 bis" 1]
structure Leveringsstop where
  hulpmiddel : Hulpmiddel
  /-- De verwachte dag. -/
  verwacht : Datum
  /-- Redelijkerwijs voorzienbaar: (een risico op) ernstige schade voor patiënten of de volksgezondheid in een lidstaat. -/
  risicoErnstigeSchade : Bool
  uitzonderlijkeOmstandigheden : Bool := false
  deriving DecidableEq, Repr

/-- Art. 10 bis lid 1 en 120 lid 13: moet de fabrikant waarschuwen? Voor een hulpmiddel naar maat niet. `naarMaatOfVoorOnderzoek` is hier
gelezen als naar maat. -/
@[artikel "10 bis" 1, artikel "120" 13]
def Leveringsstop.melden (l : Leveringsstop) : Bool :=
  ingangLeveringsmelding.geldtOp l.verwacht && l.risicoErnstigeSchade && !l.hulpmiddel.naarMaatOfVoorOnderzoek

/-- Art. 10 bis lid 1: op tijd is ten minste zes maanden vooraf, behalve in uitzonderlijke omstandigheden. -/
@[artikel "10 bis" 1]
def Leveringsstop.opTijd (l : Leveringsstop) (gemeld : Datum) : Bool :=
  !l.melden || l.uitzonderlijkeOmstandigheden || decide ((gemeld.plusMaanden 6).nr ≤ l.verwacht.nr)

/-- Stopt een fabrikant op 1 juli 2027 met condooms en dreigt daardoor ernstige schade voor de volksgezondheid, dan moet hij dat uiterlijk op
1 januari 2027 melden. Dreigt die schade niet, dan hoeft hij niets te melden. -/
theorem condooms_stop :
    (Leveringsstop.mk condoom ⟨2027, 7, 1⟩ true false).opTijd ⟨2027, 1, 1⟩ = true ∧
    (Leveringsstop.mk condoom ⟨2027, 7, 1⟩ true false).opTijd ⟨2027, 1, 2⟩ = false ∧
    (Leveringsstop.mk condoom ⟨2027, 7, 1⟩ false false).melden = false := by decide

end Wetgeving.VerordeningMedischeHulpmiddelen
