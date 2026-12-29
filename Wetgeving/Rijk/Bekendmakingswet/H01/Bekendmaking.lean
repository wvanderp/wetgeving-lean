import Basis.Verwijzing
import Basis.Kalender

/-!
# Bekendmakingswet

Bron: BWBR0004287, toestand 2024-01-01_0, geldend op 9 februari 2024. De wet kent geen
hoofdstukken; H01 bevat art. 1, 2, 4–6, 7 lid 2, 8 en 10.
-/

namespace Wetgeving.Bekendmakingswet

/-- De publiekrechtelijke verbanden van art. 2 leden 1–5, het Rijk (art. 1) en overige
openbare lichamen en organen (art. 5 onder c en d). -/
inductive Lichaam where
  | rijk | provincie | gemeente | waterschap
  | openbaarLichaamCaribisch            -- lid 4: Bonaire, Sint Eustatius of Saba
  | gemeenschappelijkeRegeling          -- lid 5
  | overig                              -- art. 5 onder c en d
  deriving DecidableEq, Repr

/-- De bladen van art. 1 en 2. -/
inductive Blad where
  | staatsblad | staatscourant | provinciaalBlad | gemeenteblad | waterschapsblad
  | afkondigingsblad | publicatieblad
  deriving DecidableEq, Repr

/-- Art. 2 leden 1–5: het eigen publicatieblad van een openbaar lichaam. -/
@[artikel "2"]
def art2_blad : Lichaam → Option Blad
  | .provincie => some .provinciaalBlad
  | .gemeente => some .gemeenteblad
  | .waterschap => some .waterschapsblad
  | .openbaarLichaamCaribisch => some .afkondigingsblad
  | .gemeenschappelijkeRegeling => some .publicatieblad
  | .rijk | .overig => none

/-- De besluiten die art. 4–6 onderscheiden. -/
inductive Besluitsoort where
  /-- Wet, AMvB of ander koninklijk besluit met algemeen verbindende voorschriften (art. 4). -/
  | wetOfAmvb
  | algemeenVerbindendVoorschrift
  | beleidsregel
  /-- Ander besluit dat niet tot een of meer belanghebbenden is gericht. -/
  | anderNietGericht
  deriving DecidableEq, Repr

/-- Art. 4–6: het blad waarin een besluit van dit lichaam moet worden geplaatst. -/
@[artikel "4", artikel "5", artikel "6"]
def art4_5_6_voorgeschrevenBlad (l : Lichaam) (b : Besluitsoort) : Blad :=
  if b = .wetOfAmvb then .staatsblad else (art2_blad l).getD .staatscourant

/-- Plaatsing van een besluit in een blad. -/
structure Plaatsing where
  blad : Blad
  datum : Dag
  deriving DecidableEq, Repr

/-- Art. 4–6: bekendmaking op de voorgeschreven wijze. -/
@[artikel "6"]
def art6_bekendgemaakt (l : Lichaam) (b : Besluitsoort) (p : Plaatsing) : Bool :=
  p.blad == art4_5_6_voorgeschrevenBlad l b

/-- Hoe een bijlage bij een besluit bekend wordt gemaakt (art. 7 lid 2). -/
@[artikel "7" 2]
inductive Bijlagewijze where
  | inBlad (blad : Blad)
  /-- Een ander medium, zoals een website van een ministerie. -/
  | anderMedium (inBesluitAangewezen algemeenToegankelijk elektronisch : Bool)
  deriving DecidableEq, Repr

/-- Art. 7 lid 2: de bijlage is op de juiste wijze bekendgemaakt: in het voorgeschreven blad, of "wegens aard of omvang" via een in het
besluit aangewezen ander algemeen toegankelijk elektronisch medium. Dat laatste kan alleen "na voorafgaande instemming" van de minister
van Binnenlandse Zaken en Koninkrijksrelaties. -/
@[artikel "7" 2]
def art7_lid2_bekendgemaakt (l : Lichaam) (b : Besluitsoort) (wegensAardOfOmvang instemmingBZK : Bool) : Bijlagewijze → Bool
  | .inBlad blad => blad == art4_5_6_voorgeschrevenBlad l b
  | .anderMedium aangewezen toegankelijk elektronisch =>
    wegensAardOfOmvang && instemmingBZK && aangewezen && toegankelijk && elektronisch

/-- Art. 8 en 10 lid 2: de eerste dag waarop een algemeen verbindend voorschrift van een ander
dan het Rijk geldt. `aangewezen` is het tijdstip dat in of krachtens het voorschrift of de wet
is bepaald, berekend uit de bekendmaking. Zonder tijdstip is dat de achtste dag na de
bekendmaking. Een eerder tijdstip schuift door art. 8 op naar de bekendmaking. -/
@[artikel "10" 2]
def art10_lid2_inwerkingtreding (bekendgemaakt : Dag) (aangewezen : Option Dag) : Dag :=
  match aangewezen with
  | none => bekendgemaakt + 8
  | some d => max d bekendgemaakt

/-- Art. 10 lid 1: wetten, algemene maatregelen van bestuur en andere algemeen verbindende voorschriften van het Rijk treden, "indien een
aanduiding daaromtrent ontbreekt, in werking met ingang van de eerste dag van de tweede kalendermaand na de datum van bekendmaking". -/
@[artikel "10" 1]
def art10_lid1_inwerkingtreding (bekendgemaakt : Datum) (aangewezen : Option Datum) : Datum :=
  aangewezen.getD (Datum.plusMaanden ⟨bekendgemaakt.jaar, bekendgemaakt.maand, 1⟩ 2)

/-- De dag van de maand telt niet: wat op 1 of op 31 januari bekend is gemaakt, geldt vanaf 1 maart. Aan het eind van het jaar loopt de termijn
door in het volgende. -/
theorem art10_lid1_eersteVanTweedeMaand (j m d₁ d₂ : Nat) :
    art10_lid1_inwerkingtreding ⟨j, m, d₁⟩ none = art10_lid1_inwerkingtreding ⟨j, m, d₂⟩ none ∧
    art10_lid1_inwerkingtreding ⟨j, m, d₁⟩ none = (⟨j, m, 1⟩ : Datum).plusMaanden 2 ∧
    art10_lid1_inwerkingtreding ⟨2017, 11, 3⟩ none = ⟨2018, 1, 1⟩ := ⟨rfl, rfl, by decide⟩

/-- Art. 6, 8 en 10 lid 2 samen, voor een gemeentelijke verordening: vanaf wanneer zij geldt.
`none` als zij niet in het gemeenteblad is geplaatst. -/
@[artikel "6"]
def verordening_inwerkingtreding (p : Plaatsing) (aangewezen : Option Dag) : Option Dag :=
  if art6_bekendgemaakt .gemeente .algemeenVerbindendVoorschrift p then
    some (art10_lid2_inwerkingtreding p.datum aangewezen)
  else none

/-- Art. 8: nooit in werking vóór de bekendmaking. -/
theorem art8_nietVoorBekendmaking (bekend : Dag) (a : Option Dag) :
    bekend ≤ art10_lid2_inwerkingtreding bekend a := by
  cases a with
  | none => exact Nat.le_add_right _ _
  | some d => exact Nat.le_max_right _ _

/-- Een verordening die zelf "de dag na de dag van bekendmaking" aanwijst (zoals APV 6:6),
treedt op die dag in werking. -/
theorem verordening_dagNaBekendmaking (d : Dag) :
    verordening_inwerkingtreding ⟨.gemeenteblad, d⟩ (some (d + 1)) = some (d + 1) := by
  have h : max (d + 1) d = d + 1 := Nat.max_eq_left (Nat.le_succ d)
  simp [verordening_inwerkingtreding, art6_bekendgemaakt, art4_5_6_voorgeschrevenBlad, art2_blad,
    art10_lid2_inwerkingtreding, h]

example : verordening_inwerkingtreding ⟨.staatscourant, 100⟩ none = none := by decide
example : verordening_inwerkingtreding ⟨.gemeenteblad, 100⟩ none = some 108 := by decide

end Wetgeving.Bekendmakingswet
