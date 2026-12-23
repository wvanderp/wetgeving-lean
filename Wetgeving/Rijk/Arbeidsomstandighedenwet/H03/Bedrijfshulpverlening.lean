import Basis.Verwijzing
/-!
# Arbeidsomstandighedenwet, art. 1 en 15: werkgever en bedrijfshulpverlening

Bron: BWBR0010346, toestand 20 juni 2023, geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0010346/2024-02-09>
-/

namespace Wetgeving.Arbeidsomstandighedenwet

/-- De verhouding tussen de exploitant en iemand die voor of bij hem werkt. -/
inductive Werkverhouding where
  /-- Art. 1 lid 1 a 1°: arbeidsovereenkomst of publiekrechtelijke aanstelling. `uitgeleend`: ter
  beschikking gesteld aan een derde die deze arbeid gewoonlijk doet verrichten. -/
  | arbeidsovereenkomst (uitgeleend : Bool)
  /-- Art. 1 lid 1 a 2°: aan de exploitant ter beschikking gesteld. -/
  | ingeleend
  /-- Art. 1 lid 2 a 1°: onder gezag, zonder arbeidsovereenkomst; een vrijwilliger is geen werknemer
  (lid 2 b). -/
  | onderGezag (vrijwilliger : Bool)
  /-- Art. 1 lid 3 k: zelfstandige. -/
  | zelfstandige
  deriving DecidableEq, Repr

/-- Art. 1 lid 1 en 2: de ander is werknemer van de exploitant. -/
@[artikel "1"]
def art1_werknemer : Werkverhouding → Bool
  | .arbeidsovereenkomst uitgeleend => !uitgeleend
  | .ingeleend => true
  | .onderGezag vrijwilliger => !vrijwilliger
  | .zelfstandige => false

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
