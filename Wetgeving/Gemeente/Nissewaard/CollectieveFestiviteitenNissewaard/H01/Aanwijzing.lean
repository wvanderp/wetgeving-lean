import Basis.Verwijzing
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.Bijlage1.BebouwdeKommen

/-!
# Aanwijzingsbesluiten collectieve festiviteiten Nissewaard 2020 en 2024

De besluiten voor 2025, 2026 en 2027 staan in `Vanaf2025.lean`.

Besluiten van het college op grond van APV 4:2 lid 1:

* 2024: CVDR703909/1, Gemeenteblad 2023, 496036, van 14 november 2023, bekendgemaakt op
  22 november 2023. Geldt op 9 februari 2024.
* 2020: CVDR634953/1, Gemeenteblad 2019, 318374, van 17 december 2019, bekendgemaakt op
  27 december 2019. Dit besluit noemt APV 6:5 lid 7.
-/

namespace Wetgeving.CollectieveFestiviteitenNissewaard

open Wetgeving.APVNissewaard2020.Bijlage1

/-- Het deel van de gemeente waarvoor een aanwijzing geldt (APV 4:2 lid 3). -/
inductive Gebied where
  | heleGemeente
  | kernen (ks : List Kern)
  /-- Binnen de tekening "Gebiedsbegrenzing centrum Spijkenisse". -/
  | centrumSpijkenisse
  | heleGemeenteBehalveCentrumSpijkenisse
  deriving DecidableEq, Repr

/-- Waar een inrichting ligt. -/
structure Plaats where
  kern : Kern
  /-- Binnen de tekening "Gebiedsbegrenzing centrum Spijkenisse". -/
  centrum : Bool := false
  deriving DecidableEq, Repr

/-- Ligt de plaats in het gebied? "Woonplaats" in de tabel lezen wij als de kern. -/
def Gebied.bevat : Gebied → Plaats → Bool
  | .heleGemeente, _ => true
  | .kernen ks, p => ks.contains p.kern
  | .centrumSpijkenisse, p => p.centrum
  | .heleGemeenteBehalveCentrumSpijkenisse, p => !p.centrum

/-- Een regel uit de tabel van art. 1. De tijden zijn hele uren. -/
structure Tijdvak where
  festiviteit : String
  datum : Datum
  vanUur : Nat
  totUur : Nat
  gebied : Gebied
  /-- De weekdag zoals die in de tabel staat (niet in 2020). -/
  vermeldeWeekdag : Option Weekdag := none
  deriving DecidableEq, Repr

/-- Een aanwijzingsbesluit voor een kalenderjaar. -/
structure Besluit where
  jaar : Nat
  bekendgemaakt : Datum
  looptijd : Looptijd
  tijdvakken : List Tijdvak
  deriving DecidableEq, Repr

/-- Koppelpunt voor APV 4:2 lid 1 onder b, 3 en 6: valt dit moment in een aangewezen dagdeel? -/
def Besluit.aangewezen (b : Besluit) (p : Plaats) (d : Datum) (minuut : Nat) : Bool :=
  b.looptijd.geldtOp d &&
    b.tijdvakken.any fun t =>
      t.datum == d && inTijdvak (klok t.vanUur 0) (klok t.totUur 0) minuut && t.gebied.bevat p

/-- APV 4:2 lid 4: bekendgemaakt ten minste vier weken voor het begin van het kalenderjaar. -/
def Besluit.tijdigBekendgemaakt (b : Besluit) : Bool :=
  decide (b.bekendgemaakt.nr + weken 4 ≤ (Datum.mk b.jaar 1 1).nr)

private def g24 : Gebied := .kernen [.geervliet, .heenvliet]
private def s24 : Gebied := .kernen [.spijkenisse]
private def hs20 : Gebied := .kernen [.hekelingen, .spijkenisse]

/-- Art. 1 en 3 van het besluit voor 2024: dertien tijdvakken. -/
@[artikel "1"]
def art1_besluit2024 : Besluit where
  jaar := 2024
  bekendgemaakt := ⟨2023, 11, 22⟩
  looptijd := ⟨⟨2024, 1, 1⟩, some ⟨2024, 12, 31⟩⟩
  tijdvakken :=
    [⟨"Nieuwjaarsnacht", ⟨2024, 1, 1⟩, 0, 2, .heleGemeente, some .maandag⟩,
     ⟨"Koningsnacht", ⟨2024, 4, 26⟩, 20, 24, .heleGemeente, some .vrijdag⟩,
     ⟨"Bevrijdingsdag", ⟨2024, 5, 5⟩, 13, 24, .heleGemeente, some .zondag⟩,
     ⟨"Paardenmarkt", ⟨2024, 5, 17⟩, 20, 24, g24, some .vrijdag⟩,
     ⟨"Paardenmarkt", ⟨2024, 5, 18⟩, 7, 24, g24, some .zaterdag⟩,
     ⟨"Paardenmarkt", ⟨2024, 5, 19⟩, 13, 24, g24, some .zondag⟩,
     ⟨"Paardenmarkt", ⟨2024, 5, 20⟩, 7, 24, g24, some .maandag⟩,
     ⟨"Spijkenisse Festival", ⟨2024, 8, 30⟩, 19, 24, s24, some .vrijdag⟩,
     ⟨"Spijkenisse Festival", ⟨2024, 8, 31⟩, 0, 3, s24, some .zaterdag⟩,
     ⟨"Spijkenisse Festival", ⟨2024, 8, 31⟩, 7, 24, s24, some .zaterdag⟩,
     ⟨"Spijkenisse Festival", ⟨2024, 9, 1⟩, 0, 3, s24, some .zondag⟩,
     ⟨"Spijkenisse Festival", ⟨2024, 9, 1⟩, 13, 24, s24, some .zondag⟩,
     ⟨"Oudejaarsavond", ⟨2024, 12, 31⟩, 20, 24, .heleGemeente, some .zaterdag⟩]

/-- Art. 1 en 3 van het besluit voor 2020: zeventien tijdvakken. -/
@[artikel "1"]
def art1_besluit2020 : Besluit where
  jaar := 2020
  bekendgemaakt := ⟨2019, 12, 27⟩
  looptijd := ⟨⟨2020, 1, 1⟩, some ⟨2020, 12, 31⟩⟩
  tijdvakken :=
    [⟨"Nieuwjaarsnacht", ⟨2020, 1, 1⟩, 0, 7, .heleGemeente, none⟩,
     ⟨"Koningsnacht", ⟨2020, 4, 26⟩, 20, 24, .heleGemeente, none⟩,
     ⟨"Koningsnacht", ⟨2020, 4, 27⟩, 0, 3, .heleGemeenteBehalveCentrumSpijkenisse, none⟩,
     ⟨"Koningsnacht", ⟨2020, 4, 27⟩, 0, 7, .centrumSpijkenisse, none⟩,
     ⟨"Koningsdag", ⟨2020, 4, 27⟩, 7, 24, .heleGemeente, none⟩,
     ⟨"Bevrijdingsdag", ⟨2020, 5, 5⟩, 13, 24, .heleGemeente, none⟩,
     ⟨"Paardenmarkt", ⟨2020, 5, 29⟩, 20, 24, g24, none⟩,
     ⟨"Paardenmarkt", ⟨2020, 5, 30⟩, 7, 24, g24, none⟩,
     ⟨"Paardenmarkt", ⟨2020, 5, 31⟩, 13, 24, g24, none⟩,
     ⟨"Paardenmarkt", ⟨2020, 6, 1⟩, 7, 24, g24, none⟩,
     ⟨"Spijkenisse Festival", ⟨2020, 8, 28⟩, 19, 24, hs20, none⟩,
     ⟨"Spijkenisse Festival", ⟨2020, 8, 29⟩, 0, 3, hs20, none⟩,
     ⟨"Spijkenisse Festival", ⟨2020, 8, 29⟩, 7, 24, hs20, none⟩,
     ⟨"Spijkenisse Festival", ⟨2020, 8, 30⟩, 13, 24, hs20, none⟩,
     ⟨"Spijkenisse Festival", ⟨2020, 8, 31⟩, 0, 1, hs20, none⟩,
     ⟨"Jaarmarkt Zuidland", ⟨2020, 9, 12⟩, 7, 24, .kernen [.zuidland], none⟩,
     ⟨"Oudejaarsavond", ⟨2020, 12, 31⟩, 20, 24, .heleGemeente, none⟩]

/-- Art. 2 verwijst voor de geluidsniveaus naar de waarden van APV 4:2 zelf; het besluit stelt
geen eigen normen. Het bereik is het bebouwde gedeelte van een inrichting type A of B. Zie
`APVNissewaard2020.H4.art4_2_besluitBereik`. -/
@[artikel "2"]
def art2_bereik (typeAofB bebouwdeGedeelte : Bool) : Bool := typeAofB && bebouwdeGedeelte

/-- Het besluit voor 2024 is op tijd bekendgemaakt en gold in dat jaar, maar niet meer op de peildatum. -/
theorem art1_2024_geldig :
    art1_besluit2024.looptijd.geldtOp ⟨2024, 2, 9⟩ = true ∧
    art1_besluit2024.looptijd.geldtOp peildatum = false ∧
    art1_besluit2024.tijdigBekendgemaakt = true := by decide

/-- **Bevinding.** Het besluit voor 2020 is vijf dagen voor het nieuwe jaar bekendgemaakt, niet
ten minste vier weken ervoor. -/
theorem art1_2020_teLaat :
    art1_besluit2020.tijdigBekendgemaakt = false ∧
    (Datum.mk 2020 1 1).nr - art1_besluit2020.bekendgemaakt.nr = 5 := by decide

/-- Alle data liggen in het jaar van het besluit en binnen de looptijd. -/
theorem art1_datumsInJaar :
    (∀ t ∈ art1_besluit2024.tijdvakken, t.datum.geldig = true ∧ t.datum.jaar = 2024) ∧
    ∀ t ∈ art1_besluit2020.tijdvakken, t.datum.geldig = true ∧ t.datum.jaar = 2020 := by decide

/-- **Bevinding.** De tabel van 2024 noemt 31 december een zaterdag; het was een dinsdag. Alle
andere weekdagen kloppen. -/
theorem art1_2024_foutieveWeekdag :
    (art1_besluit2024.tijdvakken.filter fun t =>
        t.vermeldeWeekdag != some (Kalender.weekdag t.datum.nr)).map (·.datum) = [⟨2024, 12, 31⟩] ∧
    Kalender.weekdag (Datum.nr ⟨2024, 12, 31⟩) = .dinsdag := by decide

/-- **Bevinding.** Het Spijkenisse Festival loopt in 2024 in de nacht door tot 03.00 uur. De
nachtperiode in de tabel van APV 4:2 lid 6 eindigt om 02.00 uur; voor het laatste uur is er dus
een aanwijzing maar geen norm in die tabel. -/
theorem art1_2024_naTweeUur :
    (art1_besluit2024.tijdvakken.filter fun t => t.vanUur == 0 && decide (2 < t.totUur)).map
      (·.datum) = [⟨2024, 8, 31⟩, ⟨2024, 9, 1⟩] := by decide

/-- Koningsdag staat in 2024 niet in de tabel; APV 4:2 lid 1 onder a noemt die dag al zelf. -/
example : art1_besluit2024.aangewezen ⟨.spijkenisse, true⟩ ⟨2024, 4, 27⟩ (klok 15 0) = false := by
  decide

/-- Tijdens de Paardenmarkt geldt de aanwijzing in Heenvliet, niet in Spijkenisse. -/
example : art1_besluit2024.aangewezen ⟨.heenvliet, false⟩ ⟨2024, 5, 20⟩ (klok 12 0) = true ∧
    art1_besluit2024.aangewezen ⟨.spijkenisse, false⟩ ⟨2024, 5, 20⟩ (klok 12 0) = false := by decide

end Wetgeving.CollectieveFestiviteitenNissewaard
