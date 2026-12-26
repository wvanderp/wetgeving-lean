import Wetgeving.Rijk.Wegenverkeerswet1994.H01ba.Erkenningen

/-!
# Wegenverkeerswet 1994, art. 186c: erkenningen van vóór 2026

Bron: BWBR0006622, toestand 1 september 2026. <https://wetten.overheid.nl/BWBR0006622/2026-09-01>

Tot 1 januari 2026 had elke erkenning een eigen artikel. Art. 186c zet die oude erkenningen over. Welke nieuwe erkenning ervoor in
de plaats komt, zegt art. 29 van het Besluit erkenningen wegverkeer.
-/

namespace Wetgeving.Wegenverkeerswet1994

/-- Art. 186c lid 1: de oude artikelen, zoals zij op 31 december 2025 luidden. -/
@[artikel "186c" 1]
inductive OudeErkenning where
  /-- 61a: auto's van anderen op naam zetten. -/
  | art61a
  /-- 62: bedrijfsvoorraad. -/
  | art62
  /-- 66a: export. -/
  | art66a
  /-- 70a: kentekenplaten. -/
  | art70a
  /-- 83: apk. -/
  | art83
  /-- 92: inbouwen van aangewezen systemen en onderdelen. -/
  | art92
  /-- 100: wijzigingen aan voertuigen, waaronder gasinstallaties. -/
  | art100
  /-- 106a: schadevoertuigen. -/
  | art106a
  deriving DecidableEq, Repr

/-- Art. 186c lid 1 en 2: wat iemand op 1 januari 2026 van rechtswege heeft. De basiserkenning komt er zonder aanvraag bij, en de
oude erkenningen "berusten op artikel 4aud, eerste lid". -/
@[artikel "186c" 1, artikel "186c" 2]
def art186c_overgezet (oud : List OudeErkenning) : Erkenningen OudeErkenning := { basis := !oud.isEmpty, specifiek := oud }

/-- Elk bedrijf met een oude erkenning is meteen erkenninghouder. Wie er geen had, krijgt niets. -/
theorem art186c_vanRechtswege (oud : List OudeErkenning) :
    art1_lid1_erkenninghouder (art186c_overgezet oud) = !oud.isEmpty ∧ (art186c_overgezet oud).samen = true := by
  cases oud <;> simp [art1_lid1_erkenninghouder, art186c_overgezet, Erkenningen.samen]

/-- Art. 186c lid 3: wanneer zo'n bedrijf voor het eerst een verklaring omtrent het gedrag overlegt: vóór de vastgestelde datum
(onder a), of bij een eerdere aanvraag van een nieuwe erkenning (onder b). -/
@[artikel "186c" 3]
def art186c_lid3_eersteVerklaring (datum : Dag) (aanvraag : Option Dag) : Dag :=
  match aanvraag with
  | some a => if a < datum then a else datum
  | none => datum

/-- Een nieuwe aanvraag kan het moment alleen naar voren halen. -/
theorem art186c_lid3_nooitLater (d : Dag) (a : Option Dag) : art186c_lid3_eersteVerklaring d a ≤ d := by
  cases a with
  | none => exact Nat.le_refl _
  | some a =>
    simp only [art186c_lid3_eersteVerklaring]
    split
    · exact Nat.le_of_lt ‹_›
    · exact Nat.le_refl _

/-- Art. 186c lid 4: voor deze bedrijven begint de termijn van drie jaar pas bij hun eerste verklaring. Zolang die er niet is, kan
art. 4auc lid 1 niet worden overtreden. Daarna gelden dezelfde drie jaar als voor ieder ander. -/
theorem art186c_lid4_aanvang (d nu : Dag) :
    art4auc_lid1_opTijd none none nu = true ∧ art4auc_lid1_uiterlijk none (some d) = art4auc_lid1_uiterlijk (some d) none := by
  simp [art4auc_lid1_opTijd, art4auc_lid1_uiterlijk]

attribute [artikel "186c" 4] art186c_lid4_aanvang

end Wetgeving.Wegenverkeerswet1994
