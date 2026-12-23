import Basis.Verwijzing
import Wetgeving.Rijk.BesluitOmgevingsrecht.H02.Inrichting

/-!
# Wet milieubeheer, art. 1.1: inrichting (tekst op 31 december 2023)

Bron: BWBR0003245, toestand 6 december 2023 (`BWBR0003245_2023-12-06_0.xml`), geldend op 31
december 2023. <https://wetten.overheid.nl/BWBR0003245/2023-12-31>

De APV verwijst naar "een inrichting in de zin van de Wet milieubeheer, zoals die wet luidde direct
voorafgaand aan de inwerkingtreding van de Omgevingswet" (2:60, 4:1, 4:6a, 4:13, 5:34). Art. 1.1
kent twee omschrijvingen:

* lid 1: iedere bedrijfsmatige (of zo omvangrijke) bedrijvigheid binnen een zekere begrenzing;
* lid 4: "elders in deze wet en de daarop berustende bepalingen" alleen een inrichting uit een
  aangewezen categorie (Besluit omgevingsrecht, bijlage I).

In de tekst die op 9 februari 2024 geldt, komt de definitie "inrichting" niet meer voor in art. 1.1.
-/

namespace Wetgeving.WetMilieubeheer

/-- Feiten over een bedrijvigheid. -/
structure Bedrijvigheid where
  /-- "door de mens … ondernomen". -/
  doorDeMens : Bool := true
  bedrijfsmatig : Bool
  /-- Open norm: "in een omvang alsof zij bedrijfsmatig was". -/
  omvangAlsofBedrijfsmatig : Bool := false
  /-- Open norm: "binnen een zekere begrenzing pleegt te worden verricht". Een eenmalig of
  zwervend gebruik voldoet niet. -/
  binnenBegrenzingPlegen : Bool
  /-- De feiten voor de aanwijzing in bijlage I van het Besluit omgevingsrecht. -/
  kenmerken : BesluitOmgevingsrecht.Kenmerken := {}
  deriving DecidableEq, Repr

/-- Art. 1.1 lid 1, "inrichting": "elke door de mens bedrijfsmatig of in een omvang alsof zij
bedrijfsmatig was, ondernomen bedrijvigheid die binnen een zekere begrenzing pleegt te worden
verricht". -/
@[artikel "1.1" 1]
def art1_1_lid1_inrichting (b : Bedrijvigheid) : Bool :=
  b.doorDeMens && (b.bedrijfsmatig || b.omvangAlsofBedrijfsmatig) && b.binnenBegrenzingPlegen

/-- Art. 1.1 lid 3 en 4: een inrichting die behoort tot een aangewezen categorie. Dit is het begrip
van de rest van de wet en van het Activiteitenbesluit, en het koppelpunt voor de APV. -/
@[artikel "1.1" 4]
def art1_1_lid4_inrichting (b : Bedrijvigheid) : Bool :=
  art1_1_lid1_inrichting b && BesluitOmgevingsrecht.art2_1_aangewezen b.kenmerken

/-- Feiten over twee installaties, voor lid 4, tweede volzin. -/
structure Samenhang where
  zelfdeOndernemingOfInstelling : Bool
  technischeBinding : Bool := false
  organisatorischeBinding : Bool := false
  functioneleBinding : Bool := false
  /-- Open norm. -/
  onmiddellijkeNabijheid : Bool
  deriving DecidableEq, Repr

/-- Art. 1.1 lid 4, tweede volzin: samen één inrichting. "Technische, organisatorische of
functionele bindingen" lezen we als alternatieven. -/
@[artikel "1.1" 4]
def art1_1_lid4_eenInrichting (s : Samenhang) : Bool :=
  s.zelfdeOndernemingOfInstelling &&
    (s.technischeBinding || s.organisatorischeBinding || s.functioneleBinding) &&
    s.onmiddellijkeNabijheid

/-! ## Gevolgen -/

/-- Een aangewezen inrichting voldoet ook aan lid 1. -/
theorem lid4_dan_lid1 (b : Bedrijvigheid) (h : art1_1_lid4_inrichting b = true) :
    art1_1_lid1_inrichting b = true := by
  simp only [art1_1_lid4_inrichting, Bool.and_eq_true] at h
  exact h.1

/-- **De keuze van het lid maakt uit.** Een bed and breakfast voor zes personen is een inrichting
volgens lid 1, maar niet aangewezen (lid 4). De APV noemt geen lid. -/
theorem lid1_lid4_verschillen :
    let bnb : Bedrijvigheid :=
      { bedrijfsmatig := true, binnenBegrenzingPlegen := true,
        kenmerken := { activiteiten := [.horeca (some 6) 0] } }
    art1_1_lid1_inrichting bnb = true ∧ art1_1_lid4_inrichting bnb = false := by decide

/-- Een café is in beide lezingen een inrichting. -/
example :
    let cafe : Bedrijvigheid :=
      { bedrijfsmatig := true, binnenBegrenzingPlegen := true,
        kenmerken := { activiteiten := [.horeca none 0] } }
    art1_1_lid1_inrichting cafe = true ∧ art1_1_lid4_inrichting cafe = true := by decide

/-- Wie thuis een paar dieren houdt, drijft geen inrichting: de aanwijzing (8.1 onder a kent geen
ondergrens) helpt niet als de bedrijvigheid niet bedrijfsmatig van aard of omvang is. -/
theorem hobbydieren_geenInrichting (k : BesluitOmgevingsrecht.Kenmerken) (d g : Bool) :
    art1_1_lid4_inrichting
      { doorDeMens := d, bedrijfsmatig := false, binnenBegrenzingPlegen := g, kenmerken := k } =
      false := by
  simp [art1_1_lid4_inrichting, art1_1_lid1_inrichting]

end Wetgeving.WetMilieubeheer
