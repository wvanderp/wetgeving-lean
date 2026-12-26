import Basis.Verwijzing
/-!
# Arbeidsomstandighedenwet, art. 1 en 15: werkgever en bedrijfshulpverlening

Bron: BWBR0010346, toestand 1 juli 2026. Art. 1 en 15 zijn van 1 januari 2025 (Stb. 2024, 409). Dat gaf art. 1 een andere indeling: de
begrippen staan nu op alfabet, zonder nummers. Aan wie werkgever en werknemer zijn, veranderde niets.
<https://wetten.overheid.nl/BWBR0010346/2026-07-01>
-/

namespace Wetgeving.Arbeidsomstandighedenwet

/-- De verhouding tussen de exploitant en iemand die voor of bij hem werkt. -/
inductive Werkverhouding where
  /-- Art. 1 lid 1, werkgever onder a: arbeidsovereenkomst of publiekrechtelijke aanstelling. `uitgeleend`: ter
  beschikking gesteld aan een derde die deze arbeid gewoonlijk doet verrichten. -/
  | arbeidsovereenkomst (uitgeleend : Bool)
  /-- Art. 1 lid 1, werkgever onder b: aan de exploitant ter beschikking gesteld. -/
  | ingeleend
  /-- Art. 1 lid 2, werkgever onder a: onder gezag, zonder arbeidsovereenkomst; een vrijwilliger is geen werknemer
  (lid 2, werknemer). -/
  | onderGezag (vrijwilliger : Bool)
  /-- Art. 1 lid 2, werkgever onder b: niet onder gezag, in een woning, in een geval dat een algemene maatregel van bestuur aanwijst. -/
  | inWoning (aangewezenGeval vrijwilliger : Bool)
  /-- Art. 1 lid 1: zelfstandige, "zonder werkgever of werknemer te zijn". -/
  | zelfstandige
  deriving DecidableEq, Repr

/-- Art. 1 lid 1 en 2: de ander is werknemer van de exploitant. -/
@[artikel "1"]
def art1_werknemer : Werkverhouding → Bool
  | .arbeidsovereenkomst uitgeleend => !uitgeleend
  | .ingeleend => true
  | .onderGezag vrijwilliger => !vrijwilliger
  | .inWoning aangewezenGeval vrijwilliger => aangewezenGeval && !vrijwilliger
  | .zelfstandige => false

/-- Een vrijwilliger is alleen werknemer als hij toch een arbeidsovereenkomst heeft of is ingeleend. Voor de bedrijfshulpverlening telt hij
anders niet mee. -/
theorem vrijwilliger_geenWerknemer (geval : Bool) :
    art1_werknemer (.onderGezag true) = false ∧ art1_werknemer (.inWoning geval true) = false := by cases geval <;> decide

/-- Een aangewezen bedrijfshulpverlener (art. 15 lid 1). -/
structure Bedrijfshulpverlener where
  verhouding : Werkverhouding
  /-- Lid 2 a. -/
  kanEersteHulp : Bool
  /-- Lid 2 b. -/
  kanBrandEnGevolgenBeperken : Bool
  /-- Lid 2 c. -/
  kanAlarmerenEnEvacueren : Bool
  deriving DecidableEq, Repr

/-- Lid 1 en 3: een werknemer met de opleiding en uitrusting voor de taken van lid 2. Dat alle
hulpverleners elk alle taken beheersen eist de wet niet; samen moeten zij het kunnen. -/
@[artikel "15" 3]
def art15_lid3_dekt (bhv : List Bedrijfshulpverlener) : Bool :=
  let w := bhv.filter (art1_werknemer ·.verhouding)
  !w.isEmpty && w.any (·.kanEersteHulp) && w.any (·.kanBrandEnGevolgenBeperken) &&
    w.any (·.kanAlarmerenEnEvacueren)

/-- Art. 15: de bedrijfshulpverlening is geregeld. De plicht rust alleen op een werkgever.
`aantalEnOrganisatieVoldoende` is de open norm van lid 3. -/
@[artikel "15"]
def art15_voldoet (werkzaam : List Werkverhouding) (bhv : List Bedrijfshulpverlener)
    (aantalEnOrganisatieVoldoende : Bool) : Bool :=
  !werkzaam.any art1_werknemer || (art15_lid3_dekt bhv && aantalEnOrganisatieVoldoende)

/-- **Koppelpunt APV 3:15 lid 2 j**: de beheerder voldoet aan professionele eisen voor
bedrijfshulpverlening. De APV zegt niet welke eisen; de taken van art. 15 lid 2 zijn de wettelijke
omschrijving van bedrijfshulpverlening. -/
def beheerderGeschiktVoorBhv (b : Bedrijfshulpverlener) : Bool :=
  b.kanEersteHulp && b.kanBrandEnGevolgenBeperken && b.kanAlarmerenEnEvacueren

/-- Werken bij een exploitant alleen zelfstandigen, dan verplicht de wet niet tot
bedrijfshulpverlening. APV 3:15 lid 2 j vraagt haar dan toch van de beheerder. -/
theorem alleenZelfstandigen_geenPlicht (n : Nat) :
    art15_voldoet (List.replicate n .zelfstandige) [] false = true := by
  simp [art15_voldoet, art1_werknemer]

end Wetgeving.Arbeidsomstandighedenwet
