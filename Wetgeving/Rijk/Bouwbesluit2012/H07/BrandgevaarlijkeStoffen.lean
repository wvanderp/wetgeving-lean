import Basis.Verwijzing
/-!
# Bouwbesluit 2012, art. 7.6: brandgevaarlijke stoffen

Bron: BWBR0030461, toestand 7 september 2023, geldend op 31 december 2023. Alleen lid 2 en lid 3
onder a–d: het Activiteitenbesluit (art. 1.2, inrichting type A, onder i, 11°) verwijst daarnaar.
-/

namespace Wetgeving.Bouwbesluit2012

/-- De regels van tabel 7.6. -/
inductive Tabel7_6 where
  /-- ADR-klasse 2: gassen, spuitbussen. -/
  | klasse2
  /-- Klasse 3, verpakkingsgroep II. -/
  | klasse3groepII
  /-- Klasse 3, verpakkingsgroep III, zonder dieselolie, gasolie en lichte stookolie met een
  vlampunt tussen 61 en 100 °C. -/
  | klasse3groepIII
  | klasse4 | klasse5_1 | klasse5_2
  deriving DecidableEq, Repr

/-- Tabel 7.6: toegestane hoeveelheid in kilogram of liter. -/
def Tabel7_6.maximum : Tabel7_6 → Nat
  | .klasse3groepII => 25
  | .klasse5_2 => 1
  | _ => 50

/-- Een voorraad brandgevaarlijke stof. -/
inductive Stofvoorraad where
  /-- Een stof uit tabel 7.6 in kilogram of liter; aangebroken verpakkingen tellen vol mee (lid 4).
  `verpaktEnGebruikt`: voldoet aan lid 2 onder b en c. -/
  | tabel (stof : Tabel7_6) (hoeveelheid : Nat) (verpaktEnGebruikt : Bool)
  /-- Lid 3 onder a en b: brandstof in een motor of in een verlichtings-, verwarmings- of ander
  warmteontwikkelend toestel. -/
  | inMotorOfToestel
  /-- Lid 3 onder c: voor consumptie bestemde alcoholhoudende dranken. -/
  | drank
  /-- Lid 3 onder d: gasflessen, waterinhoud in liter. -/
  | gasflessen (liter : Nat)
  deriving DecidableEq, Repr

/-- Hoeveelheid van een tabelstof in de voorraad. -/
def hoeveelheidVan (l : List Stofvoorraad) (t : Tabel7_6) : Nat :=
  (l.map fun | .tabel s n _ => if s = t then n else 0 | _ => 0).sum

/-- Art. 7.6 lid 2 onder a: per stof de tabel en samen ten hoogste 100 kilogram of liter; onder b en
c; en lid 3 onder a–d, met gasflessen tot een totale waterinhoud van 115 liter. -/
@[artikel "7.6" 2]
def art7_6_lid2_lid3_toegestaan (l : List Stofvoorraad) : Bool :=
  let stoffen : List Tabel7_6 :=
    [.klasse2, .klasse3groepII, .klasse3groepIII, .klasse4, .klasse5_1, .klasse5_2]
  stoffen.all (fun t => decide (hoeveelheidVan l t ≤ t.maximum)) &&
    decide ((stoffen.map (hoeveelheidVan l)).sum ≤ 100) &&
    l.all (fun | .tabel _ _ v => v | _ => true) &&
    decide ((l.map fun | .gasflessen n => n | _ => 0).sum ≤ 115)

/-- De drankvoorraad van een café en een gasfles voor de terrasverwarming mogen; 30 liter aceton of
drie stoffen van 50, 50 en 10 liter niet. -/
example : art7_6_lid2_lid3_toegestaan [.drank, .gasflessen 50] = true ∧
    art7_6_lid2_lid3_toegestaan [.tabel .klasse3groepII 30 true] = false ∧
    art7_6_lid2_lid3_toegestaan
      [.tabel .klasse2 50 true, .tabel .klasse3groepIII 50 true, .tabel .klasse3groepII 10 true]
        = false := by decide

end Wetgeving.Bouwbesluit2012
