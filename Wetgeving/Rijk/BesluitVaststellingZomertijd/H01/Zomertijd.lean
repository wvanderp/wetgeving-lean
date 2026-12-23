import Basis.Verwijzing
import Basis.Looptijd

/-!
# Besluit vaststelling zomertijd, art. 1 en 2

Bron: BWBR0013087, toestand 19 december 2001 (`BWBR0013087_2001-12-19_0.xml`), geldend op de
peildatum 9 februari 2024. <https://wetten.overheid.nl/BWBR0013087/2024-02-09>

Nodig voor APV 2:29 lid 8: "Bij de overgang van zomer- naar wintertijd en van winter- naar
zomertijd geldt de officiële tijd."
-/

namespace Wetgeving.BesluitVaststellingZomertijd

/-- Art. 1: in de zomertijd staat de klok "zestig minuten vooruit". -/
@[artikel "1"]
def art1_minuten : Nat := 60

/-- Een dag waarop de klok wordt verzet. -/
inductive Overgang where
  /-- Art. 2: de zomertijd vangt aan om 02.00 uur; de klok springt naar 03.00 uur. -/
  | begin
  /-- Art. 2: de zomertijd eindigt om 03.00 uur; de klok gaat terug naar 02.00 uur. -/
  | einde
  deriving DecidableEq, Repr

/-- De dag is de laatste zondag van een maand met 31 dagen (maart en oktober). -/
def laatsteZondagVan (maand : Nat) (d : Dag) : Bool :=
  let datum := Kalender.datumVan d
  datum.maand == maand && decide (25 ≤ datum.dag) && Kalender.weekdag d == .zondag

/-- Art. 2: de zomertijd loopt "met ingang van 2002" van de laatste zondag van maart om 02.00 uur
tot de laatste zondag van oktober om 03.00 uur. `none`: op die dag verandert de klok niet. -/
@[artikel "2"]
def art2_overgang (d : Dag) : Option Overgang :=
  if (Kalender.datumVan d).jaar < 2002 then none
  else if laatsteZondagVan 3 d then some .begin
  else if laatsteZondagVan 10 d then some .einde
  else none

/-- De kloktijd (minuut van de dag) waarop de klok wordt verzet. -/
@[artikel "2"]
def art2_kloktijd : Overgang → Nat
  | .begin => klok 2 0
  | .einde => klok 3 0

/-- In 2024 zijn het 31 maart en 27 oktober. Een week eerder verandert er niets. -/
example : art2_overgang (Datum.nr ⟨2024, 3, 31⟩) = some .begin ∧
    art2_overgang (Datum.nr ⟨2024, 10, 27⟩) = some .einde ∧
    art2_overgang (Datum.nr ⟨2024, 3, 24⟩) = none := by decide +kernel

end Wetgeving.BesluitVaststellingZomertijd
