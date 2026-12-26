import Basis.Verwijzing
import Basis.Tijd

/-!
# Scheepvaartverkeerswet, hoofdstuk 1: begrippen en bevoegd gezag (art. 1 en 2)

Bron: BWBR0004364, toestand 4 juni 2026. <https://wetten.overheid.nl/BWBR0004364/2026-06-04>

APV 5:24 lid 4 wijkt voor situaties waarin de Scheepvaartverkeerswet voorziet. Het
Binnenvaartpolitiereglement berust op art. 4 van deze wet; de Verordening nautisch beheer
Zuid-Holland 2022 op art. 2 lid 3 en 4.
-/

namespace Wetgeving.Scheepvaartverkeerswet

/-- Wie een scheepvaartweg beheert (art. 1 lid 4: waterstaatkundig beheer, of vaarwegbeheer als
dat afzonderlijk bij een openbaar lichaam berust). -/
inductive Beheerder where
  | rijk
  | provincie
  | gemeente
  | waterschap
  /-- Een openbaar lichaam als bedoeld in art. 8 lid 1 Wet gemeenschappelijke regelingen. -/
  | gemeenschappelijkeRegeling
  | geen
  deriving DecidableEq, Repr

/-- De organen die art. 2 als bevoegd gezag kent. -/
inductive BevoegdGezag where
  | minister
  | gedeputeerdeStaten
  | burgemeesterEnWethouders
  | dagelijksBestuurWaterschap
  | dagelijksBestuurGemeenschappelijkeRegeling
  deriving DecidableEq, Repr

/-- Water, voor zover art. 1 lid 1 onder d het nodig heeft. -/
structure Water where
  /-- Binnenwater of Nederlandse territoriale zee, met de aanwezige waterstaatswerken. -/
  binnenwaterOfTerritorialeZee : Bool := true
  /-- Openstaand voor het openbaar scheepvaartverkeer. -/
  openVoorScheepvaart : Bool
  beheerder : Beheerder
  deriving DecidableEq, Repr

/-- Art. 1 lid 1 onder d: scheepvaartwegen. De openstelling betrekken we ook op de territoriale
zee, die voor het openbaar verkeer openstaat. -/
@[artikel "1" 1]
def art1_lid1_d_scheepvaartweg (w : Water) : Bool :=
  w.binnenwaterOfTerritorialeZee && w.openVoorScheepvaart

/-- Aanwijzingen die van de hoofdregel van art. 2 lid 1 afwijken. -/
structure Aanwijzingen where
  /-- Lid 3: het bevoegd gezag dat provinciale staten voor een waterschapsweg bepalen. -/
  waterschapsweg : Option BevoegdGezag := none
  /-- Lid 4: provinciale staten wijzen gedeputeerde staten aan voor de eenheid van het doorgaande
  verkeer. -/
  gedeputeerdeStatenLid4 : Bool := false
  /-- Lid 5: de minister wijst een ander orgaan aan voor een rijksweg. -/
  rijkswegLid5 : Option BevoegdGezag := none
  deriving DecidableEq, Repr

/-- Art. 2 lid 1 en 3–5: het bevoegd gezag voor een scheepvaartweg (binnenwater; lid 2 over de
territoriale zee is weggelaten). `none`: provinciale staten hebben voor een waterschapsweg nog
niets bepaald. -/
@[artikel "2"]
def art2_bevoegdGezag (b : Beheerder) (a : Aanwijzingen) : Option BevoegdGezag :=
  match b with
  | .rijk => some (a.rijkswegLid5.getD .minister)
  | .provincie => some .gedeputeerdeStaten
  | .gemeenschappelijkeRegeling => some .dagelijksBestuurGemeenschappelijkeRegeling
  | .gemeente | .geen =>
      some (if a.gedeputeerdeStatenLid4 then .gedeputeerdeStaten else .burgemeesterEnWethouders)
  | .waterschap => if a.gedeputeerdeStatenLid4 then some .gedeputeerdeStaten else a.waterschapsweg

/-- **Provinciale staten kunnen alleen water van de gemeente, van een waterschap of zonder beheerder aan gedeputeerde staten geven** (lid 4). Voor
rijkswater en water van een gemeenschappelijke regeling maakt hun aanwijzing niets uit. -/
theorem art2_lid4_bereik (b : Beheerder) (a : Aanwijzingen) (h : b = .rijk ∨ b = .gemeenschappelijkeRegeling) :
    art2_bevoegdGezag b { a with gedeputeerdeStatenLid4 := true } = art2_bevoegdGezag b { a with gedeputeerdeStatenLid4 := false } := by
  rcases h with h | h <;> subst h <;> rfl

/-- Op gemeentelijk water en op water zonder beheerder is het college bevoegd gezag. -/
theorem art2_gemeente : art2_bevoegdGezag .gemeente {} = some .burgemeesterEnWethouders ∧
    art2_bevoegdGezag .geen {} = some .burgemeesterEnWethouders := by decide

end Wetgeving.Scheepvaartverkeerswet
