import Basis.Kalender
import Basis.Verwijzing

/-!
# Verordening Europees Openbaar Ministerie, art. 27 en 28: een zaak overnemen en het onderzoek voeren

Bron: geconsolideerde tekst van 10 januari 2021 (CELEX 02017R1939-20210110).
<https://eur-lex.europa.eu/legal-content/NL/TXT/?uri=CELEX:02017R1939-20210110>
-/

namespace Wetgeving.VerordeningEOM

/-- Art. 28 lid 4: een Europese aanklager wil het onderzoek zelf doen, in plaats van de gedelegeerd Europese aanklager. -/
@[artikel "28" 4]
structure Overname where
  /-- "In uitzonderlijke gevallen" (open norm). -/
  uitzonderlijk : Bool
  /-- De permanente kamer heeft het goedgekeurd (ook art. 10 lid 4 onder f). -/
  goedgekeurd : Bool
  gemotiveerd : Bool
  /-- Noodzakelijk voor een doelmatig onderzoek. -/
  noodzakelijk : Bool
  /-- Onder a. -/
  ernstigFeit : Bool := false
  /-- Onder b. -/
  verdachteVanUnie : Bool := false
  /-- Onder c: opnieuw toewijzen binnen de lidstaat (lid 3) werkt niet. -/
  toewijzingWerktNiet : Bool := false
  /-- Art. 12 lid 1: hij is alleen plaatsvervanger; dan mag het niet. -/
  plaatsvervanger : Bool := false
  deriving DecidableEq, Repr

/-- Art. 28 lid 4 en 12 lid 1: hij mag het onderzoek zelf voeren. -/
@[artikel "28" 4, artikel "12" 1]
def Overname.toegestaan (o : Overname) : Bool :=
  o.uitzonderlijk && o.goedgekeurd && o.gemotiveerd && o.noodzakelijk &&
    (o.ernstigFeit || o.verdachteVanUnie || o.toewijzingWerktNiet) && !o.plaatsvervanger

/-- **Een Europese aanklager kan een zaak nooit alleen naar zich toe trekken**: zonder de permanente kamer gaat het niet, en een vervanger
kan het helemaal niet. -/
theorem overname_nietAlleen (o : Overname) (h : o.toegestaan = true) : o.goedgekeurd = true ∧ o.plaatsvervanger = false := by
  simp only [Overname.toegestaan, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ⟨h.1.1.1.1.2, h.2⟩

/-- Art. 27 lid 1: de laatste dag waarop het EOM kan besluiten een nationale zaak over te nemen: vijf dagen na de informatie, met ten hoogste
vijf dagen verlenging door de Europese hoofdaanklager. -/
@[artikel "27" 1]
def art27_lid1_uiterlijk (ontvangen : Dag) (verlengingDagen : Nat) : Dag := ontvangen + 5 + min verlengingDagen 5

/-- Na tien dagen weten de nationale autoriteiten altijd waar zij aan toe zijn. -/
theorem art27_lid1_hoogstensTien (d n : Nat) : d + 5 ≤ art27_lid1_uiterlijk d n ∧ art27_lid1_uiterlijk d n ≤ d + 10 := by
  have h : min n 5 ≤ 5 := Nat.min_le_right n 5
  exact ⟨Nat.le_add_right (d + 5) _, Nat.add_le_add_left h (d + 5)⟩

end Wetgeving.VerordeningEOM
