import Basis.Verwijzing

/-!
# Vreemdelingenwet 2000, art. 2ff–2ii: de screening aan de buitengrens

Bron: BWBR0011823, toestand 17 december 2026 (Stb. 2026, 127). <https://wetten.overheid.nl/BWBR0011823/2026-12-17>

Wat de screening inhoudt, staat in de Screeningsverordening, Verordening (EU) 2024/1356. Deze artikelen verdelen de taken.
-/

namespace Wetgeving.Vreemdelingenwet2000

/-- De onderdelen van de screening waar art. 2ff en 2gg over gaan. -/
@[artikel "2ff", artikel "2gg"]
inductive Screeningstaak where
  /-- Art. 14 Screeningsverordening, met de afname van biometrische gegevens. -/
  | identiteit
  /-- Art. 15 Screeningsverordening. -/
  | veiligheid
  /-- Registratie in Eurodac. -/
  | eurodac
  /-- Art. 12 lid 1 Screeningsverordening: de voorlopige medische controle. -/
  | medisch
  /-- Art. 12 en 13 Screeningsverordening: kwetsbaarheid, met de personen van art. 13 lid 3. -/
  | kwetsbaarheid
  /-- Al het andere, zoals het invullen van het formulier en de doorverwijzing. -/
  | overig
  deriving DecidableEq, Repr

vereist Screeningsverordening art "14" voor Screeningstaak omdat "identificatie of verificatie van de identiteit"
vereist Screeningsverordening art "15" voor Screeningstaak omdat "de veiligheidscontrole"

/-- Wie een taak uitvoert. -/
@[artikel "2ff"]
inductive Screener where
  | minister
  | marechaussee
  /-- Art. 2gg: gekwalificeerd medisch personeel en andere personen voor wie de minister zorgt. -/
  | specialist
  /-- Art. 2ff lid 3: een bij AMvB aangewezen instantie. -/
  | aangewezen
  deriving DecidableEq, Repr

/-- Art. 2ff lid 1–3 en 2gg lid 1: wie de taak uitvoert. Lid 3 geldt "onverminderd het eerste en tweede lid" en kan er dus alleen iemand naast zetten. -/
@[artikel "2ff" 1, artikel "2ff" 2, artikel "2gg" 1]
def art2ff_uitvoerder (aanBuitengrens : Bool) : Screeningstaak → Screener
  | .identiteit | .veiligheid | .eurodac => if aanBuitengrens then .marechaussee else .minister
  | .medisch | .kwetsbaarheid => .specialist
  | .overig => .minister

/-- **De marechaussee keurt niemand medisch.** Zij doet aan de grens alleen identiteit, veiligheid en Eurodac, en in het binnenland niets van de screening. -/
theorem art2ff_marechaussee (g : Bool) (t : Screeningstaak) :
    art2ff_uitvoerder g t = .marechaussee ↔ g = true ∧ (t = .identiteit ∨ t = .veiligheid ∨ t = .eurodac) := by
  cases g <;> cases t <;> simp [art2ff_uitvoerder]

/-- Wie toezicht houdt op de grondrechten bij screening en grensprocedure. -/
@[artikel "2hh", artikel "2ii"]
inductive Toezichthouder where
  /-- Art. 2ii: neemt altijd deel. -/
  | collegeRechtenVanDeMens
  /-- Art. 65 lid 2 Politiewet 2012: toezicht op de marechaussee. -/
  | inspectieJustitieEnVeiligheid
  /-- Art. 2hh lid 2: bij AMvB aangewezen. -/
  | aangewezen
  deriving DecidableEq, Repr

vereist Politiewet2012 art "65" lid 2 voor Toezichthouder omdat "het toezicht van de inspectie op de screening"

/-- Art. 2hh en 2ii: wie zonder nader besluit deelneemt aan het toezichtmechanisme. De AMvB van art. 2hh lid 2 kan anderen toevoegen, "onverminderd" de eerste twee. -/
@[artikel "2hh" 2, artikel "2ii"]
def art2hh_deelnemers (amvbWijstAan : Bool) : List Toezichthouder :=
  [.collegeRechtenVanDeMens, .inspectieJustitieEnVeiligheid] ++ if amvbWijstAan then [.aangewezen] else []

/-- Het College voor de rechten van de mens doet mee, wat de regering ook besluit. -/
theorem art2ii_altijd (a : Bool) : .collegeRechtenVanDeMens ∈ art2hh_deelnemers a := by cases a <;> decide

end Wetgeving.Vreemdelingenwet2000
