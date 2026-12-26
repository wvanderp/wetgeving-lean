import Wetgeving.Rijk.Gemeentewet.H05.Commissies
import Wetgeving.Rijk.WetAlgemeneRegelsHerindeling.H01.Begrippen

/-!
# Wet algemene regels herindeling, art. 31, 41 en 43: commissies en gemeenschappelijke regelingen

Bron: BWBR0003718, toestand 1 januari 2024.
<https://wetten.overheid.nl/BWBR0003718/2024-01-01>
-/

namespace Wetgeving.WetAlgemeneRegelsHerindeling

open Wetgeving.Kalender

/-- Art. 31: bestaat een commissie van hoofdstuk V Gemeentewet nog op deze dag? In een gemeente met herindelingsverkiezingen vervalt zij op de datum van
herindeling, tenzij het orgaan dat haar mag instellen, haar binnen een maand weer geldend verklaart. `hersteld`: welk orgaan dat deed, en wanneer. -/
@[artikel "31"]
def art31_bestaat (c : Gemeentewet.Commissie) (raadsverkiezing : Bool) (h : Dag) (hersteld : Option (Gemeentewet.Orgaan × Dag)) (dag : Dag) : Bool :=
  !raadsverkiezing || decide (dag < h) || hersteld.any fun (door, op) =>
    door == c.insteller && (AlgemeneTermijnenwet.einddag h (.maanden 1)).any (fun e => decide (op ≤ e)) && decide (op ≤ dag)

/-- **Zonder nieuw besluit is elke commissie weg**, en een raadscommissie kan alleen de nieuwe raad zelf redden, niet het college. -/
theorem art31_vervalt (c : Gemeentewet.Commissie) (h op dag : Dag) (hd : h ≤ dag) :
    art31_bestaat c true h none dag = false ∧ art31_bestaat .raadscommissie true h (some (.college, op)) dag = false := by
  simp [art31_bestaat, Nat.not_lt.2 hd, Gemeentewet.Commissie.insteller]

/-- Welke deelnemers een gemeenschappelijke regeling heeft (art. 41 lid 1–3 en 7). -/
@[artikel "41" 1, artikel "41" 2, artikel "41" 3, artikel "41" 7]
inductive Deelnemers where
  /-- Alleen gemeenten waarvan het hele gebied in dezelfde gemeente opgaat. -/
  | geheelInEenGemeente
  /-- Alleen gemeenten waarvan het gebied grotendeels in dezelfde gemeente opgaat. -/
  | grotendeelsInEenGemeente
  | overig
  deriving DecidableEq, Repr

/-- Wat er met de regeling gebeurt (art. 41 lid 1–3 en 7). -/
@[artikel "41" 1, artikel "41" 3, artikel "41" 7]
inductive Lot where
  | vervalt
  /-- Lid 3: blijft van kracht; de aangewezen gemeente neemt de plaats van de opgeheven in. -/
  | blijftMetPlaatsvervanger
  /-- Lid 7: het artikel geldt niet; de omvang van het gebied is bij of krachtens wet of bij koninklijk besluit vastgesteld. -/
  | anderRegime
  deriving DecidableEq, Repr

@[inherit_doc Lot, artikel "41" 1, artikel "41" 2, artikel "41" 3, artikel "41" 7]
def Deelnemers.lot (d : Deelnemers) (wettelijkGebied inRegelingVerklaard : Bool) : Lot :=
  if wettelijkGebied then .anderRegime else match d with
    | .geheelInEenGemeente => .vervalt
    | .grotendeelsInEenGemeente => if inRegelingVerklaard then .vervalt else .blijftMetPlaatsvervanger
    | .overig => .blijftMetPlaatsvervanger

/-- **Een veiligheidsregio vervalt nooit door een herindeling**, ook niet als alle deelnemers samengaan: haar gebied ligt bij wet vast (lid 7). De
herindelingsregeling kan het vervallen alleen uitbreiden tot regelingen van gemeenten die grotendeels samengaan. -/
theorem Deelnemers.vervaltAlleen (d : Deelnemers) (w i : Bool) :
    d.lot w i = .vervalt ↔ w = false ∧ (d = .geheelInEenGemeente ∨ (d = .grotendeelsInEenGemeente ∧ i = true)) := by
  cases d <;> cases w <;> cases i <;> decide

/-- Art. 41 lid 4: zes maanden om de regeling aan te passen, te verlengen met ten hoogste zes maanden. Voor provincies geldt dit ook (art. 43). -/
@[artikel "41" 4, artikel "43"]
def art41_lid4_uiterlijk (h : Datum) (verlenging : Nat) : Datum := h.plusMaanden (6 + min verlenging 6)

/-- Wie de voorzieningen treft (art. 41 lid 4 en 5). -/
@[artikel "41" 4, artikel "41" 5]
inductive Voorziener where
  | deelnemers | gedeputeerdeStaten
  /-- Als alleen burgemeesters meedoen. -/
  | commissarisVanDeKoning
  deriving DecidableEq, Repr

/-- Art. 41 lid 4 en 5: wie op deze dag aan zet is. Lezing: na de termijn kunnen de deelnemers niet meer met de versoepelde regels van lid 4 werken. -/
@[artikel "41" 4, artikel "41" 5]
def art41_aanZet (h : Datum) (verlenging : Nat) (alleenBurgemeesters : Bool) (dag : Datum) : Voorziener :=
  if dag.nr ≤ (art41_lid4_uiterlijk h verlenging).nr then .deelnemers
  else if alleenBurgemeesters then .commissarisVanDeKoning else .gedeputeerdeStaten

/-- **Hooguit een jaar na de herindeling is de knoop doorgehakt of ligt hij bij de provincie**, hoe lang de verlenging ook zou zijn. -/
theorem art41_binnenEenJaar (j v : Nat) (b : Bool) (dag : Datum) (hd : (Datum.mk (j + 1) 1 1).nr < dag.nr)
    (hv : 6 ≤ v) : art41_lid4_uiterlijk ⟨j, 1, 1⟩ v = ⟨j + 1, 1, 1⟩ ∧ art41_aanZet ⟨j, 1, 1⟩ v b dag ≠ .deelnemers := by
  have e : art41_lid4_uiterlijk ⟨j, 1, 1⟩ v = ⟨j + 1, 1, 1⟩ := by
    simp [art41_lid4_uiterlijk, Nat.min_eq_right hv, Datum.plusMaanden, maandLengte]
  refine ⟨e, ?_⟩
  simp only [art41_aanZet, e, Nat.not_le.2 hd, ite_false]
  cases b <;> decide

/-- Art. 43a: de raad van een nieuwe gemeente kan tot en met 15 januari van het eerste jaar een eigen ombudsman aanwijzen, en meldt dat binnen een
week aan de Nationale ombudsman. Het besluit werkt terug tot de datum van herindeling. -/
@[artikel "43a" 1, artikel "43a" 2]
def art43a_geldig (h besluit verzonden : Datum) : Bool :=
  decide (h.nr ≤ besluit.nr) && decide (besluit.nr ≤ Datum.nr ⟨h.jaar, 1, 15⟩) && decide (besluit.nr ≤ verzonden.nr) &&
    decide (verzonden.nr ≤ besluit.nr + weken 1)

end Wetgeving.WetAlgemeneRegelsHerindeling
