import Basis.Verwijzing
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Basis.Looptijd
import Wetgeving.Rijk.Gemeentewet.H11.Burgemeester
import Wetgeving.Rijk.Politiewet2012.H01.Politie

/-!
# Machtiging ontzegging verblijf horecaconcentratiegebied Spijkenisse (CVDR695768)

Besluit van de burgemeester van 8 mei 2023 op grond van art. 177 lid 1 Gemeentewet. Het machtigt de
teamchef C van het Politie Basisteam Nissewaard om namens de burgemeester een bevel van APV 2:78 lid 1 te
geven. Bron: Gemeenteblad 2023, 205905 (15 mei 2023).
-/

namespace Wetgeving.GebiedsontzeggingNissewaard

/-- Bijlage 2: de APV-artikelen waarvoor de machtiging geldt. -/
inductive Gedraging where
  | art2_1 | art2_10 | art2_11 | art2_16 | art2_26 | art2_31 | art2_47 | art2_48 | art2_48a | art2_49
  | art2_50 | art2_50a | art2_73 | art2_74 | art2_74a | art4_8 | art5_34
  deriving DecidableEq, Repr

/-- Art. 6: in werking op de dag na de uitgifte van het Gemeenteblad van 15 mei 2023. -/
@[artikel "6"]
def art6_looptijd : Looptijd := ⟨⟨2023, 5, 16⟩, none⟩

/-- Art. 4: de dagen waarop de machtiging geldt: vrijdag, zaterdag, zondag, oudjaarsdag, nieuwjaarsdag,
de dag voor Koningsdag en Koningsdag. -/
@[artikel "4"]
def art4_dag (d : Dag) : Bool :=
  let datum := Kalender.datumVan d
  let koning := (AlgemeneTermijnenwet.koningsdag datum.jaar).nr
  [Weekdag.vrijdag, .zaterdag, .zondag].contains (Kalender.weekdag d) ||
    (datum.maand == 12 && datum.dag == 31) || (datum.maand == 1 && datum.dag == 1) ||
    d == koning || d + 1 == koning

/-- Art. 4: het uiterste einde van een bevel, in minuten sinds dag 0: de eerstvolgende werkdag om
07.00 uur, maar niet langer dan 72 uur na het begin. -/
@[artikel "4"]
def art4_uiterlijk (dag : Dag) (minuut : Nat) : Nat :=
  let werkdag := AlgemeneTermijnenwet.eersteVanaf AlgemeneTermijnenwet.teltMee 14 (dag + 1)
  min (werkdag * 1440 + klok 7 0) (dag * 1440 + minuut + 72 * 60)

/-- De feiten over een bevel dat de politie namens de burgemeester geeft. -/
structure Bevel where
  /-- De dag en minuut waarop het bevel ingaat. -/
  dag : Dag
  minuut : Nat
  /-- De duur in minuten. -/
  duur : Nat
  /-- Art. 1: gegeven door de teamchef C van het Politie Basisteam Nissewaard. -/
  doorTeamchef : Bool := true
  /-- Zijn aanstelling, voor "ambtenaar van politie" in art. 177 lid 1 Gemeentewet. -/
  aanstelling : Politiewet2012.Aanstelling := .politie .politietaak
  /-- Art. 2: alleen voor openbare plaatsen in het horecaconcentratiegebied, begrensd door de
  Marrewijklaan, het Vredehofplein, de Eerste Heulbrugstraat, de Vierambachtenboezem, de Schenkelweg, de
  Dr. J.M. den Uyllaan en de Raadhuislaan. -/
  alleenHorecaconcentratiegebied : Bool := true
  /-- Art. 3: de persoon is aangehouden. -/
  naAanhouding : Bool := true
  /-- Art. 5: hij kon zijn zienswijze geven. -/
  zienswijzeGevraagd : Bool := true
  /-- Art. 5: schriftelijk uitgereikt met kaart, begin en einde, ondertekend namens de burgemeester. -/
  schriftelijkMetKaart : Bool := true
  deriving DecidableEq, Repr

/-- Art. 1–6: het bevel past binnen de machtiging. `grond`: een gedraging uit bijlage 2 is begaan of het
is aannemelijk dat zij bij terugkeer wordt begaan (art. 3). -/
@[artikel "1"]
def machtiging_toegestaan (b : Bevel) (grond : Bool) : Bool :=
  Gemeentewet.art177_machtigingMogelijk .overig (Politiewet2012.art2_ambtenaarVanPolitie b.aanstelling) &&
    art6_looptijd.geldtOp (Kalender.datumVan b.dag) && b.doorTeamchef &&
    b.alleenHorecaconcentratiegebied && grond && b.naAanhouding && art4_dag b.dag &&
    decide (b.dag * 1440 + b.minuut + b.duur ≤ art4_uiterlijk b.dag b.minuut) &&
    b.zienswijzeGevraagd && b.schriftelijkMetKaart

/-- Een bevel namens de burgemeester duurt nooit langer dan de 72 uur van APV 2:78 lid 1. -/
theorem machtiging_hoogstens72uur (b : Bevel) (g : Bool) (h : machtiging_toegestaan b g = true) :
    b.duur ≤ 72 * 60 := by
  simp only [machtiging_toegestaan, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 := Nat.le_trans h.1.1.2 (Nat.min_le_right _ _)
  omega

/-- Vrijdagavond 9 februari 2024 om 23.00 uur: het bevel kan tot maandag 07.00 uur duren (56 uur). Op
donderdagavond geldt de machtiging niet, op de dag voor Koningsdag 2024 (vrijdag 26 april) wel. -/
example :
    let b : Bevel := { dag := voorbeelddag.nr, minuut := klok 23 0, duur := 56 * 60 }
    machtiging_toegestaan b true = true ∧
    machtiging_toegestaan { b with duur := 56 * 60 + 1 } true = false ∧
    machtiging_toegestaan { b with dag := (⟨2024, 2, 8⟩ : Datum).nr, duur := 60 } true = false ∧
    machtiging_toegestaan { b with dag := (⟨2024, 4, 26⟩ : Datum).nr } true = true ∧
    machtiging_toegestaan b false = false ∧
    machtiging_toegestaan { b with naAanhouding := false } true = false ∧
    machtiging_toegestaan { b with aanstelling := .geen } true = false := by
  decide +kernel

/-- Op Goede Vrijdag 29 maart 2024 is de eerstvolgende werkdag dinsdag 2 april. Dan geldt het maximum van
72 uur: het bevel van 23.00 uur eindigt uiterlijk op maandag om 23.00 uur. -/
theorem bevel_pasen :
    art4_uiterlijk (⟨2024, 3, 29⟩ : Datum).nr (klok 23 0) =
      (⟨2024, 4, 1⟩ : Datum).nr * 1440 + klok 23 0 := by
  decide +kernel

end Wetgeving.GebiedsontzeggingNissewaard
