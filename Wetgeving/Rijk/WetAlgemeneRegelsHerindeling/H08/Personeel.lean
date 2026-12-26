import Wetgeving.Rijk.Gemeentewet.H07.SecretarisGriffier
import Wetgeving.Rijk.WetAlgemeneRegelsHerindeling.H06.Rechtsopvolging

/-!
# Wet algemene regels herindeling, art. 57, 59, 60 en 75: personeel en lopende zaken

Bron: BWBR0003718, toestand 1 januari 2024.
<https://wetten.overheid.nl/BWBR0003718/2024-01-01>
-/

namespace Wetgeving.WetAlgemeneRegelsHerindeling

/-- Wie in dienst is bij een gemeente die wordt opgeheven. -/
@[artikel "57" 1, artikel "59" 2, artikel "59" 5]
inductive Werknemer where
  | secretaris | griffier | ander
  deriving DecidableEq, Repr

/-- Art. 57 lid 1 en 59 lid 2, 4 en 5: bij wie de werknemer na de herindeling in dienst is. De secretaris en de griffier gaan niet mee over, tenzij
gedeputeerde staten dat op hun verzoek bepalen. -/
@[artikel "57" 1, artikel "59" 2, artikel "59" 4, artikel "59" 5]
def Werknemer.nieuweWerkgever {G : Type} (w : Werknemer) (opVerzoekDoorGS : Bool) (toegevoegdAan : List G) (aangewezen : Option G) : Option G :=
  if w == .ander || opVerzoekDoorGS then art44_lid1_opvolger toegevoegdAan aangewezen else none

/-- **Het personeel gaat mee, de twee hoogste ambtenaren niet.** -/
theorem Werknemer.alleenTopVerliestBaan {G : Type} (w : Werknemer) (g : G) :
    w.nieuweWerkgever false [g] none = none ↔ w = .secretaris ∨ w = .griffier := by
  cases w <;> simp [nieuweWerkgever, art44_lid1_opvolger]

/-- Art. 59 lid 1 en 5: op welke dag de secretaris of griffier van een opgeheven gemeente nog in functie is. -/
@[artikel "59" 1, artikel "59" 5]
def art59_inFunctie (aangewezen h dag : Dag) : Bool := Gemeentewet.aanwijzingGeldt aangewezen (some h) dag

/-- Art. 60 lid 1 en 2: de tijdelijke secretaris of griffier begint op de datum van herindeling en stopt als er een vaste is. -/
@[artikel "60" 1, artikel "60" 2]
def art60_inFunctie (h : Dag) (vasteVanaf : Option Dag) (dag : Dag) : Bool := Gemeentewet.aanwijzingGeldt h vasteVanaf dag

/-- **Een nieuwe gemeente zit geen dag zonder secretaris en griffier, en heeft er nooit twee.** Op elke dag vanaf de aanwijzing in de oude gemeente tot de komst
van een vaste is precies één van beiden in functie. -/
theorem art59_60_geenGat (a h v dag : Dag) (ha : a ≤ dag) (hv : dag < v) :
    art60_inFunctie h (some v) dag = !art59_inFunctie a h dag := by
  by_cases hd : h ≤ dag
  · simp [art59_inFunctie, art60_inFunctie, Gemeentewet.aanwijzingGeldt, ha, hv, hd, Nat.not_lt.2 hd]
  · simp [art59_inFunctie, art60_inFunctie, Gemeentewet.aanwijzingGeldt, ha, hd, Nat.not_le.1 hd]

/-- Art. 75: een zaak die op de dag vóór de herindeling aanhangig was, blijft bij dezelfde rechter. -/
@[artikel "75"]
def art75_zelfdeRechter (aanhangigSinds h : Dag) : Bool := decide (aanhangigSinds < h)

end Wetgeving.WetAlgemeneRegelsHerindeling
