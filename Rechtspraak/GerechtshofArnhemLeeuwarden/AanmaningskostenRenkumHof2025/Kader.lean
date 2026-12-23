import Basis.Motivering
import Rechtspraak.HogeRaad.HorenNevenverzoekenHR2019.Maatstaf
import Rechtspraak.HogeRaad.ProceskostenNietTijdigHR2012.Maatstaf
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H06.NietTijdigBeslissen
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H08.Uitspraak

/-!
# Het juridische kader: welke uitspraak behoorde de rechtbank te doen?

De keten uit rov. 2.5–2.12 als functie van de oordelen die de rechter moet geven. Het hof bevestigt als de rechtbank
besliste wat zij behoorde te beslissen (art. 8:113 lid 1 Awb).
-/

namespace Rechtspraak.AanmaningskostenRenkumHof2025

open Wetgeving Awb BesluitProceskostenBestuursrecht
open HorenNevenverzoekenHR2019 (Tegemoetkoming volledigAanBezwaar)

/-- Interpretatiekeuze: wanneer komt een besluit "geheel aan het beroep tegemoet" (art. 6:20 lid 3 Awb)? -/
inductive Lezing where
  /-- Rov. 2.10: als aan het bezwaar tegen het primaire besluit is tegemoetgekomen. Een kostenvergoeding telt niet
  mee, zoals bij de hoorplicht (HR 2019, rov. 2.4). -/
  | alleenBezwaar
  /-- De andere lezing: art. 6:20 zegt "aan het beroep". Wie een hogere kostenvergoeding wil, heeft nog niet alles
  gekregen. -/
  | ookNevenverzoeken
  deriving DecidableEq, Repr

@[overweging "2.10"]
def geheelTegemoet : Lezing → Tegemoetkoming → Bool
  | .alleenBezwaar, t => volledigAanBezwaar t
  | .ookNevenverzoeken, t => t.primairBesluit && t.nevenverzoeken

/-- De oordelen waarvan de uitkomst afhangt. -/
structure Oordelen where
  /-- Er is niet tijdig op het bezwaar beslist. -/
  nietTijdig : Bool
  /-- De aanmaningskosten zijn helemaal vernietigd. -/
  primairTegemoet : Bool
  /-- Alles wat daarnaast is gevraagd, zoals de kosten van het bezwaar, is toegekend. -/
  nevenTegemoet : Bool
  lezing : Lezing
  /-- Belang bij een oordeel over het niet tijdig beslissen. -/
  belangNietTijdig : Bool
  /-- Het aparte beroep tegen de uitspraak op bezwaar kan ondanks de termijn worden behandeld (art. 6:7–6:11 Awb). -/
  tweedeBeroepOpTijd : Bool
  /-- Belang bij een oordeel over de uitspraak op bezwaar zelf. -/
  belangUitspraak : Bool
  /-- De kosten van het beroepschrift zijn redelijkerwijs gemaakt. -/
  beroepschriftNodig : Bool
  /-- De kosten van de zitting bij de rechtbank zijn redelijkerwijs gemaakt voor dit beroep. -/
  zittingNodig : Bool
  gewicht : Gewicht
  deriving DecidableEq, Repr

/-- Rov. 2.8–2.10: moet ook de uitspraak op bezwaar zelf worden beoordeeld? Dat kan langs art. 6:20 lid 3 Awb of door
een eigen beroep. -/
@[overweging "2.8", overweging "2.9", overweging "2.10"]
def uitspraakTerBeoordeling (o : Oordelen) : Bool :=
  art6_20_lid3_medeBetrekking true (geheelTegemoet o.lezing ⟨o.primairTegemoet, o.nevenTegemoet⟩) ||
    o.tweedeBeroepOpTijd

/-- Rov. 2.11: het beroep is niet-ontvankelijk als bij geen enkel onderdeel nog belang bestaat. -/
@[overweging "2.11"]
def nietOntvankelijk (o : Oordelen) : Bool :=
  !art6_20_lid5_kanGegrond o.nietTijdig o.belangNietTijdig &&
    !(uitspraakTerBeoordeling o && o.belangUitspraak)

/-- Rov. 2.12: de proceskosten bij de rechtbank in eurocent, met de puntwaarde van 2023. -/
@[overweging "2.12"]
def proceskosten (o : Oordelen) : Nat :=
  if ProceskostenNietTijdigHR2012.behoortTeVeroordelen o.nietTijdig true true false then
    art8_75_kosten waarde2023.beroep o.gewicht
      [⟨.beroepschrift, o.beroepschriftNodig⟩, ⟨.zitting, o.zittingNodig⟩]
  else 0

/-- De beslissing van de rechtbank, voor zover het hof haar beoordeelt. -/
structure Dictum where
  nietOntvankelijk : Bool
  /-- In eurocent. -/
  proceskosten : Nat
  deriving DecidableEq, Repr

/-- Rov. 1.7: niet-ontvankelijk, met € 418,50 aan proceskosten. -/
@[overweging "1.7"]
def dictumRechtbank : Dictum := ⟨true, 41850⟩

/-- Wat de rechtbank bij deze oordelen behoorde te beslissen. -/
def behoort (o : Oordelen) : Dictum := ⟨nietOntvankelijk o, proceskosten o⟩

/-- Rov. 2.13 en onderdeel 4: het hof bevestigt de uitspraak van de rechtbank. -/
@[overweging "2.13", overweging "4"]
def bevestigt (o : Oordelen) : Bool := art8_113_afdoening dictumRechtbank (behoort o) = .bevestigen

/-- Wat een uitspraak over elk punt vaststelt; `none`: niets. -/
structure Vaststellingen where
  nietTijdig : Vaststelling := none
  primairTegemoet : Vaststelling := none
  nevenTegemoet : Vaststelling := none
  lezing : Option Lezing := none
  belangNietTijdig : Vaststelling := none
  tweedeBeroepOpTijd : Vaststelling := none
  belangUitspraak : Vaststelling := none
  beroepschriftNodig : Vaststelling := none
  zittingNodig : Vaststelling := none
  gewicht : Option Gewicht := none

def lezingen : Option Lezing → List Lezing
  | some l => [l]
  | none => [.alleenBezwaar, .ookNevenverzoeken]

def gewichten : Option Gewicht → List Gewicht
  | some g => [g]
  | none => [.zeerLicht, .licht, .gemiddeld, .zwaar, .zeerZwaar]

/-- Alle volledige oordelen die passen bij wat is vastgesteld. -/
def Vaststellingen.aanvullingen (v : Vaststellingen) : List Oordelen :=
  v.nietTijdig.opties.flatMap fun nietTijdig =>
  v.primairTegemoet.opties.flatMap fun primairTegemoet =>
  v.nevenTegemoet.opties.flatMap fun nevenTegemoet =>
  (lezingen v.lezing).flatMap fun lezing =>
  v.belangNietTijdig.opties.flatMap fun belangNietTijdig =>
  v.tweedeBeroepOpTijd.opties.flatMap fun tweedeBeroepOpTijd =>
  v.belangUitspraak.opties.flatMap fun belangUitspraak =>
  v.beroepschriftNodig.opties.flatMap fun beroepschriftNodig =>
  v.zittingNodig.opties.flatMap fun zittingNodig =>
  (gewichten v.gewicht).map fun gewicht =>
    { nietTijdig, primairTegemoet, nevenTegemoet, lezing, belangNietTijdig, tweedeBeroepOpTijd,
      belangUitspraak, beroepschriftNodig, zittingNodig, gewicht }

/-- De oordelen passen bij de vaststellingen. -/
def Vaststellingen.strookt (v : Vaststellingen) (o : Oordelen) : Prop :=
  v.nietTijdig.strookt o.nietTijdig ∧ v.primairTegemoet.strookt o.primairTegemoet ∧
  v.nevenTegemoet.strookt o.nevenTegemoet ∧ (v.lezing = none ∨ v.lezing = some o.lezing) ∧
  v.belangNietTijdig.strookt o.belangNietTijdig ∧ v.tweedeBeroepOpTijd.strookt o.tweedeBeroepOpTijd ∧
  v.belangUitspraak.strookt o.belangUitspraak ∧ v.beroepschriftNodig.strookt o.beroepschriftNodig ∧
  v.zittingNodig.strookt o.zittingNodig ∧ (v.gewicht = none ∨ v.gewicht = some o.gewicht)

/-- `aanvullingen` slaat geen mogelijkheid over: alles wat strookt, staat erin. -/
theorem Vaststellingen.volledig (v : Vaststellingen) (o : Oordelen) (h : v.strookt o) :
    o ∈ v.aanvullingen := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  have hl : o.lezing ∈ lezingen v.lezing := by
    rcases h4 with h | h <;> rw [h] <;> cases o.lezing <;> simp [lezingen]
  have hg : o.gewicht ∈ gewichten v.gewicht := by
    rcases h10 with h | h <;> rw [h] <;> cases o.gewicht <;> simp [gewichten]
  simp only [aanvullingen, List.mem_flatMap, List.mem_map]
  exact ⟨_, (Vaststelling.mem_opties _ _).2 h1, _, (Vaststelling.mem_opties _ _).2 h2,
    _, (Vaststelling.mem_opties _ _).2 h3, _, hl, _, (Vaststelling.mem_opties _ _).2 h5,
    _, (Vaststelling.mem_opties _ _).2 h6, _, (Vaststelling.mem_opties _ _).2 h7,
    _, (Vaststelling.mem_opties _ _).2 h8, _, (Vaststelling.mem_opties _ _).2 h9, _, hg, rfl⟩

end Rechtspraak.AanmaningskostenRenkumHof2025
