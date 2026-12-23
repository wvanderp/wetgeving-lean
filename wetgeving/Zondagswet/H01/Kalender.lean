import wetgeving.Zondagswet.H01.Verboden
import wetgeving.Basis.Kalender

/-!
# Zondagswet, art. 1: tijdstippen op de echte kalender

`Tijdstip` heeft de zondag en de feestdagen als invoer. Hier volgen zij uit de datum.
Hemelvaartsdag,
Goede Vrijdag en tweede Pinksterdag liggen vast ten opzichte van Pasen (+39, −2 en +50 dagen). De
dagen die de raad krachtens art. 7 lid 4 noemt, blijven invoer.
-/

namespace Wetgeving.Zondagswet

/-- De feestdagen van art. 1 waarop kalenderdag `d` valt. -/
def feestdagenOp (d : Dag) : List Feestdag :=
  let datum := Kalender.datumVan d
  let pasen := (Kalender.pasen datum.jaar).nr
  let vast (m dg : Nat) : Bool := datum.maand == m && datum.dag == dg
  (if d == pasen + 39 then [.hemelvaartsdag] else []) ++
  (if vast 12 25 then [.eersteKerstdag] else []) ++
  (if d == pasen + 1 then [.tweedePaasdag] else []) ++
  (if d == pasen + 50 then [.tweedePinksterdag] else []) ++
  (if vast 12 26 then [.tweedeKerstdag] else []) ++
  (if d + 2 == pasen then [.goedeVrijdag] else []) ++
  (if vast 1 1 then [.nieuwjaarsdag] else [])

/-- Het tijdstip op kalenderdag `d`, `minuut` minuten na middernacht. -/
def Tijdstip.op (d : Dag) (minuut : Nat) (aangewezenArt7Lid4 : Bool := false) : Tijdstip :=
  { zondag := Kalender.weekdag d == .zondag, feestdagen := feestdagenOp d
    aangewezenArt7Lid4 := aangewezenArt7Lid4, minuut := minuut }

/-- Hemelvaartsdag (9 mei 2024, een donderdag) geldt voor de hele wet als zondag; tweede Paasdag
(1 april 2024) niet. -/
example : art1_lid1_zondag (.op (Datum.nr ⟨2024, 5, 9⟩) 600) = true ∧
    art1_lid1_zondag (.op (Datum.nr ⟨2024, 4, 1⟩) 600) = false := by decide +kernel

end Wetgeving.Zondagswet
