import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Uitdrukkingen

/-!
# Wetboek van Strafvordering, Boek 4, titel I, III, V en VI: Hoge Raad in eerste aanleg, rechterlijke ambtenaren, rechtsmacht en rechtspersonen

Art. 484, 485, 510, 511 en 525–528.

Bron: BWBR0001903, toestand 2024-01-01_0, geldend op 9 februari 2024.
-/

namespace Wetgeving.WetboekVanStrafvordering

/-- Regels die bij de Hoge Raad in eerste aanleg wel of niet gelden (art. 484 lid 1). -/
@[artikel "484" 1]
inductive RegelEersteAanleg where
  /-- 3°: verplichtingen van de officier tegenover de procureur-generaal bij het hof. -/
  | toezichtOpVervolging
  /-- 5°: art. 262 en 313, 314: bezwaar tegen de dagvaarding en wijziging van de tenlastelegging. -/
  | bezwaarOfWijziging
  /-- 6°. -/
  | rechtsmiddel
  | andere
  deriving DecidableEq, Repr

/-- Art. 484 lid 1: geldt de regel? `ambtsmisdrijf`: vervolging volgens de Wet ministeriële verantwoordelijkheid. -/
@[artikel "484" 1]
def RegelEersteAanleg.geldt (ambtsmisdrijf : Bool) : RegelEersteAanleg → Bool
  | .toezichtOpVervolging | .rechtsmiddel => false
  | .bezwaarOfWijziging => !ambtsmisdrijf
  | .andere => true

/-- **Een minister die voor een ambtsmisdrijf terechtstaat, heeft geen bezwaar tegen de dagvaarding en geen hoger beroep**, maar de tenlastelegging ligt
ook vast: wijzigen kan niet. -/
theorem art484_minister : RegelEersteAanleg.bezwaarOfWijziging.geldt true = false ∧ RegelEersteAanleg.rechtsmiddel.geldt true = false := by decide

/-- Art. 484 lid 2: onbevoegd alleen als de verdachte verwijzing vraagt. -/
@[artikel "484" 2]
def art484_onbevoegd (andereRechterBevoegd verzocht : Bool) : Bool := andereRechterBevoegd && verzocht

/-- Art. 485 en 510 lid 3: medeverdachten volgen naar hetzelfde college. -/
@[artikel "485", artikel "510" 3]
def art485_zelfdeCollege (medeverdachte : Bool) : Bool := medeverdachte

/-- Art. 510 en 511: zou een rechterlijk ambtenaar voor zijn eigen gerecht (of een gerecht daaronder) terechtstaan, dan wijst de Hoge Raad een ander
gerecht van gelijke rang aan; spoedmaatregelen kunnen ook bij het eigen gerecht. De beschikking wordt betekend. -/
@[artikel "510" 1, artikel "510" 2, artikel "510" 4, artikel "511" 1, artikel "511" 2]
def art510_anderGerecht (rechterlijkAmbtenaar eigenGerechtOfRessort spoedmaatregel : Bool) : Bool :=
  rechterlijkAmbtenaar && eigenGerechtOfRessort && !spoedmaatregel

/-- Een geschil over rechtsmacht (art. 525). -/
@[artikel "525" 1]
inductive Rechtsmachtgeschil where
  /-- 1°: positief: `rechters` rechters hebben de zaak tegelijk. -/
  | positief (rechters : Nat)
  /-- 2°: negatief: `rechters` verklaren zich onbevoegd in strijdige uitspraken. -/
  | negatief (rechters : Nat) (strijdig : Bool)
  deriving DecidableEq, Repr

@[artikel "525" 1, artikel "525" 2]
def Rechtsmachtgeschil.aanwezig : Rechtsmachtgeschil → Bool
  | .positief n => decide (2 ≤ n)
  | .negatief n strijdig => decide (2 ≤ n) && strijdig

/-- Art. 526: na de kennisgeving is de vervolging geschorst tot de beschikking onherroepelijk is, behalve voor spoedmaatregelen, voorlopige hechtenis en
onderzoek dat mag doorgaan. -/
@[artikel "526" 1, artikel "526" 2, artikel "526" 3, artikel "526" 4, artikel "526" 5]
def art526_magDoorgaan (geschorst spoedOfHechtenis onderzoekVoortgezet : Bool) : Bool := !geschorst || spoedOfHechtenis || onderzoekVoortgezet

/-- Art. 527: cassatie binnen veertien dagen, voor de verdachte vanaf de betekening. -/
@[artikel "527" 1, artikel "527" 2, artikel "527" 3, artikel "527" 4]
def art527_cassatieTot (beschikking betekening : Dag) (doorVerdachte : Bool) : Dag := uitersteDag (if doorVerdachte then betekening else beschikking) 14

/-- Wat voor organisatie terechtstaat (art. 528). -/
@[artikel "528" 1, artikel "528" 2]
inductive Rechtsorganisatie where
  | rechtspersoonOfDoelvermogen
  | rederij
  | maatschapOfVennootschap
  deriving DecidableEq, Repr

inductive Functionaris528 where
  | bestuurder
  | boekhouder
  | lidRederij
  | aansprakelijkeVennoot
  deriving DecidableEq, Repr

/-- Art. 528 lid 1 en 2: wie vertegenwoordigt, zelf of bij gemachtigde? De rechter kan een bepaalde bestuurder of vennoot laten komen (lid 3). -/
@[artikel "528" 1, artikel "528" 2, artikel "528" 3]
def Rechtsorganisatie.vertegenwoordiger : Rechtsorganisatie → Functionaris528 → Bool
  | .rechtspersoonOfDoelvermogen, f => f == .bestuurder
  | .rederij, f => f == .boekhouder || f == .lidRederij
  | .maatschapOfVennootschap, f => f == .aansprakelijkeVennoot

end Wetgeving.WetboekVanStrafvordering
