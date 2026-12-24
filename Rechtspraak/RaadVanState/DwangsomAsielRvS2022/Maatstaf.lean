import Basis.Verwijzing

/-!
# ABRvS 30 november 2022: de bestuurlijke dwangsom mag weg, de rechterlijke niet

Bron: [ECLI:NL:RVS:2022:3353](https://uitspraken.rechtspraak.nl/details?id=ECLI:NL:RVS:2022:3353) (rechterlijke dwangsom) en
[ECLI:NL:RVS:2022:3352](https://uitspraken.rechtspraak.nl/details?id=ECLI:NL:RVS:2022:3352) (bestuurlijke dwangsom). De
nummers van de overwegingen zijn die van 3353. Het ging om art. 1 van de Tijdelijke wet opschorting dwangsommen IND.
-/

namespace Rechtspraak.DwangsomAsielRvS2022

/-- R.o. 5.5: beroep "zonder de mogelijkheid van een rechterlijke dwangsom of alternatief dwangmiddel" is onvoldoende voor
art. 47 Handvest. Een dwangsom is niet "per se noodzakelijk"; een ander middel mag ook. -/
@[overweging "5.5"]
def voldoendeRechtsbescherming (rechterlijkeDwangsomMogelijk alternatiefDwangmiddel : Bool) : Bool :=
  rechterlijkeDwangsomMogelijk || alternatiefDwangmiddel

/-- Wat als alternatief is aangevoerd. -/
@[overweging "5.6"]
inductive Alternatief where
  /-- De minister rapporteert aan de Staten-Generaal. -/
  | rapportageplicht
  /-- Schadevergoeding achteraf. -/
  | schadevergoeding
  deriving DecidableEq, Repr

/-- R.o. 5.6: geen van beide is toereikend. De rapportage gaat niet over de individuele vreemdeling, en met
schadevergoeding kan hij "niet alsnog afdwingen" dat er wordt beslist. -/
@[overweging "5.6"]
def Alternatief.toereikend : Alternatief → Bool
  | .rapportageplicht | .schadevergoeding => false

/-- R.o. 5.6 en 8: zonder dwangsom en met alleen deze alternatieven is de afschaffing onverbindend. -/
@[overweging "5.6", overweging "8"]
theorem afschaffing_onverbindend (a : Alternatief) : voldoendeRechtsbescherming false a.toereikend = false := by
  cases a <;> rfl

end Rechtspraak.DwangsomAsielRvS2022
