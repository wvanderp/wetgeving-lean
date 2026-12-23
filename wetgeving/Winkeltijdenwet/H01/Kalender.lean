import wetgeving.Winkeltijdenwet.H01.Verboden
import wetgeving.Basis.Kalender

/-!
# Winkeltijdenwet, art. 2: tijdstippen op de echte kalender

`Tijdstip` nam de feestdagen als invoer. Hier volgen zij uit de datum, met Pasen uit
`wetgeving.Basis.Kalender`. Welke dag Goede Vrijdag, Hemelvaartsdag of Pinksteren is, ligt vast ten
opzichte van Pasen (−2, +39, +50 dagen).
-/

namespace Wetgeving.Winkeltijdenwet

/-- De dagen van art. 2 lid 1 onder b waarop kalenderdag `d` valt. -/
def feestdagenOp (d : Dag) : List Feestdag :=
  let datum := Kalender.datumVan d
  let pasen := (Kalender.pasen datum.jaar).nr
  let vast (m dg : Nat) : Bool := datum.maand == m && datum.dag == dg
  (if vast 1 1 then [.nieuwjaarsdag] else []) ++
  (if d + 2 == pasen then [.goedeVrijdag] else []) ++
  (if d == pasen + 1 then [.tweedePaasdag] else []) ++
  (if d == pasen + 39 then [.hemelvaartsdag] else []) ++
  (if d == pasen + 50 then [.tweedePinksterdag] else []) ++
  (if vast 12 24 then [.vierentwintigDecember] else []) ++
  (if vast 12 25 then [.eersteKerstdag] else []) ++
  (if vast 12 26 then [.tweedeKerstdag] else []) ++
  (if vast 5 4 then [.vierMei] else [])

/-- Het tijdstip van art. 2 op kalenderdag `d`, `minuut` minuten na middernacht. -/
def Tijdstip.op (d : Dag) (minuut : Nat) : Tijdstip :=
  { zondag := Kalender.weekdag d == .zondag, feestdagen := feestdagenOp d, minuut := minuut }

/-- 29 maart 2024 is Goede Vrijdag; 9 mei 2024 is Hemelvaartsdag; 9 februari 2024 is een gewone
vrijdag. -/
example : feestdagenOp (Datum.nr ⟨2024, 3, 29⟩) = [.goedeVrijdag] := by decide +kernel
example : feestdagenOp (Datum.nr ⟨2024, 5, 9⟩) = [.hemelvaartsdag] := by decide +kernel
example : Tijdstip.op (Datum.nr ⟨2024, 2, 9⟩) 600 =
    { zondag := false, feestdagen := [], minuut := 600 } := by decide +kernel

end Wetgeving.Winkeltijdenwet
