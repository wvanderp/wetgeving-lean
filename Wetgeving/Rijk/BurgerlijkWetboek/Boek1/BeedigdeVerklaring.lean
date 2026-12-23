import Basis.Verwijzing

/-!
# Burgerlijk Wetboek Boek 1, art. 1:45: beëdigde verklaring over de geboorte

Bron: BWBR0002656, toestand 1 januari 2024 (`BWBR0002656_2024-01-01_0.xml`), geldend op de
peildatum 9 februari 2024. <https://wetten.overheid.nl/BWBR0002656/2024-02-09>
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Een verklaring van een aanstaande echtgenoot over zijn geboorte. -/
@[artikel "1:45"]
structure Art1_45_Verklaring where
  /-- De geboortegegevens kunnen niet worden geverifieerd. -/
  nietVerifieerbaar : Bool
  /-- Hij is niet in staat een geboorteakte over te leggen. -/
  geenGeboorteakteMogelijk : Bool
  /-- Beëdigd afgelegd tegenover de ambtenaar van de burgerlijke stand die het huwelijk zal voltrekken. -/
  beedigdVoorHuwelijksambtenaar : Bool
  geslacht : Bool := true
  plaatsEnLand : Bool := true
  /-- De geboortedatum, "zo nauwkeurig mogelijk". -/
  geboortedatum : Bool := true
  gegevensOuders : Bool := true
  deriving DecidableEq, Repr

/-- **Koppelpunt art. 2.8 lid 2 onder c Wet BRP.** Art. 1:45 lid 1: de verklaring mocht worden afgelegd en
bevat wat zij moet inhouden. -/
@[artikel "1:45" 1]
def art1_45_lid1_geldig (v : Art1_45_Verklaring) : Bool :=
  v.nietVerifieerbaar && v.geenGeboorteakteMogelijk && v.beedigdVoorHuwelijksambtenaar &&
    v.geslacht && v.plaatsEnLand && v.geboortedatum && v.gegevensOuders

/-- Art. 1:45 lid 2: de huwelijksakte meldt de verklaring. -/
@[artikel "1:45" 2]
def art1_45_lid2_vermelden (v : Art1_45_Verklaring) : Bool := art1_45_lid1_geldig v

/-- Wie wel een geboorteakte kan overleggen, kan die niet door een verklaring vervangen. -/
theorem art1_45_alleenZonderAkte (v : Art1_45_Verklaring) (h : v.geenGeboorteakteMogelijk = false) :
    art1_45_lid1_geldig v = false := by simp [art1_45_lid1_geldig, h]

end Wetgeving.BurgerlijkWetboek
