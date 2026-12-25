import Wetgeving.Rijk.WetAlgemeneRegelsHerindeling.H01.Begrippen

/-!
# Wet algemene regels herindeling, art. 3, 4, 13 en 14: wie beslist en wie adviseert

Bron: BWBR0003718, toestand 1 januari 2024.
<https://wetten.overheid.nl/BWBR0003718/2024-01-01>
-/

namespace Wetgeving.WetAlgemeneRegelsHerindeling

/-- Waar een herindelingsregeling over gaat. -/
@[artikel "3", artikel "13"]
inductive Onderwerp where
  | gemeentelijkeIndeling
  /-- `provinciegrens`: de correctie gaat gepaard met een wijziging van een provinciegrens. -/
  | grenscorrectie (provinciegrens : Bool)
  /-- `eenProvincie`: één provincie, zonder dat grenzen van een andere wijzigen (art. 14 lid 3). `nietIngedeeld`: alleen de grens met niet
  provinciaal ingedeeld gebied wijzigt (art. 13 lid 2). -/
  | provincialeIndeling (eenProvincie nietIngedeeld : Bool)
  deriving DecidableEq, Repr

/-- Het onderwerp van een wijziging tussen gemeenten volgt uit het aantal inwoners (art. 1). -/
@[artikel "3" 1, artikel "3" 2]
def Gebiedswijziging.onderwerp (w : Gebiedswijziging) (provinciegrens : Bool) : Onderwerp :=
  if w.wijzigtIndeling then .gemeentelijkeIndeling else .grenscorrectie provinciegrens

/-- De vormen van een herindelingsregeling (art. 1 lid 1 onder f). -/
@[artikel "1" 1]
inductive Vorm where
  | wet | algemeneMaatregelVanBestuur
  | besluitProvincialeStaten
  /-- Gelijkluidende besluiten van alle betrokken raden. -/
  | gelijkluidendeRaadsbesluiten
  /-- Gelijkluidende besluiten van provinciale staten van alle betrokken provincies. -/
  | gelijkluidendeStatenbesluiten
  deriving DecidableEq, Repr

/-- Art. 3 lid 1: een wijziging van de gemeentelijke indeling geschiedt bij wet. -/
@[artikel "3" 1]
def art3_lid1_bevoegd (v : Vorm) : Bool := v == .wet

/-- Art. 3 lid 2: een grenscorrectie binnen de provincie. -/
@[artikel "3" 2]
def art3_lid2_bevoegd (v : Vorm) : Bool := v != .gelijkluidendeStatenbesluiten

/-- Art. 3 lid 3: een grenscorrectie die ook een provinciegrens wijzigt. -/
@[artikel "3" 3]
def art3_lid3_bevoegd : Vorm → Bool
  | .gelijkluidendeStatenbesluiten | .algemeneMaatregelVanBestuur | .wet => true
  | _ => false

/-- Art. 13: de provinciale indeling wijzigt bij wet; alleen de grens met niet provinciaal ingedeeld gebied kan bij amvb. -/
@[artikel "13" 1, artikel "13" 2]
def art13_bevoegd (nietIngedeeld : Bool) (v : Vorm) : Bool := v == .wet || (nietIngedeeld && v == .algemeneMaatregelVanBestuur)

/-- Art. 3 en 13 samen. -/
@[artikel "3", artikel "13"]
def Onderwerp.bevoegd : Onderwerp → Vorm → Bool
  | .gemeentelijkeIndeling => art3_lid1_bevoegd
  | .grenscorrectie false => art3_lid2_bevoegd
  | .grenscorrectie true => art3_lid3_bevoegd
  | .provincialeIndeling _ n => art13_bevoegd n

/-- De formele wetgever kan het altijd zelf. -/
theorem Onderwerp.wetAltijd (o : Onderwerp) : o.bevoegd .wet = true := by
  rcases o with _ | (_ | _) | ⟨_, _ | _⟩ <;> rfl

/-- **Raden kunnen hun grens samen verleggen, maar geen gemeente kan zo een tiende van haar inwoners winnen of verliezen.** Dan is een wet nodig. -/
theorem raden_alleenKlein (w : Gebiedswijziging) (p : Bool)
    (h : (w.onderwerp p).bevoegd .gelijkluidendeRaadsbesluiten = true) : w.grenscorrectie = true ∧ p = false := by
  rw [w.eenVanBeide]
  cases hw : w.wijzigtIndeling <;> cases p <;> simp_all [Gebiedswijziging.onderwerp, Onderwerp.bevoegd, art3_lid1_bevoegd, art3_lid3_bevoegd]

/-- Wie een herindelingsadvies kan vaststellen (art. 4 en 14). -/
@[artikel "4", artikel "14"]
inductive Adviesgever where
  /-- De raden van de betrokken gemeenten. -/
  | raden
  /-- Provinciale staten van de provincie waarin alles zich afspeelt. -/
  | provincialeStaten
  /-- Provinciale staten van de betrokken provincies gezamenlijk. -/
  | statenGezamenlijk
  /-- Provinciale staten van één van de betrokken provincies, tegen de zin van de andere. -/
  | statenAlleen
  deriving DecidableEq, Repr

/-- Art. 4 en 14: kan deze adviesgever een herindelingsadvies vaststellen? `verschil`: de besturen van de betrokken provincies verschillen van
oordeel over de wenselijkheid. -/
@[artikel "4" 1, artikel "4" 2, artikel "4" 3, artikel "14" 1, artikel "14" 2, artikel "14" 3]
def Onderwerp.kanAdviseren (verschil : Bool) : Onderwerp → Adviesgever → Bool
  | .gemeentelijkeIndeling, a => a == .raden || a == .provincialeStaten
  | .grenscorrectie false, _ => false
  | .grenscorrectie true, a => verschil && a == .statenAlleen
  | .provincialeIndeling true _, a => a == .provincialeStaten
  | .provincialeIndeling false _, a => a == .statenGezamenlijk || (verschil && a == .statenAlleen)

/-- **Een advies is er precies waar de provincies en gemeenten het niet zelf kunnen afmaken.** Kan een lager bestuur de regeling zelf vaststellen en
zijn de provincies het eens, dan voorziet de wet niet in een advies aan de minister. -/
theorem Onderwerp.adviesOfZelf (o : Onderwerp) (a : Adviesgever) (v : Vorm) (hv : v ≠ .wet) (ha : v ≠ .algemeneMaatregelVanBestuur)
    (hz : o.bevoegd v = true) : o.kanAdviseren false a = false := by
  rcases o with _ | (_ | _) | ⟨_, _ | _⟩ <;> cases v <;> simp_all [bevoegd, art3_lid1_bevoegd, art13_bevoegd, kanAdviseren]

/-- **Eén provincie kan een andere niet passeren zolang zij het eens zijn**; pas bij verschil van oordeel kan zij alleen adviseren. -/
theorem Onderwerp.alleenBijVerschil (o : Onderwerp) (v : Bool) (h : o.kanAdviseren v .statenAlleen = true) : v = true := by
  rcases o with _ | (_ | _) | ⟨_ | _, _⟩ <;> cases v <;> simp_all [kanAdviseren]

end Wetgeving.WetAlgemeneRegelsHerindeling
