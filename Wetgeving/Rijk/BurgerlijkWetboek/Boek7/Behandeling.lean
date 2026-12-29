import Basis.Verwijzing

/-!
# Burgerlijk Wetboek Boek 7: de geneeskundige behandeling en het geheim van de patiënt (art. 7:446, 7:457 en 7:464)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Een medische handeling, met wat art. 7:446 erover vraagt. -/
@[artikel "7:446" 1, artikel "7:446" 2, artikel "7:446" 4]
structure Behandeling where
  /-- "in de uitoefening van een geneeskundig beroep of bedrijf" -/
  geneeskundigBeroep : Bool := true
  /-- Een handeling op het gebied van de geneeskunst (lid 2 en 3), rechtstreeks op een persoon gericht. -/
  geneeskunst : Bool := true
  /-- De hulpverlener heeft zich tegenover een opdrachtgever verbonden. -/
  overeenkomst : Bool := true
  /-- Lid 4: beoordelen of begeleiden in opdracht van een ander, bijvoorbeeld voor een uitkering, verzekering, opleiding of baan. -/
  keuringVoorAnder : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:446 lid 1 en 4: er is een behandelingsovereenkomst. -/
@[artikel "7:446" 1, artikel "7:446" 4]
def Behandeling.behandelingsovereenkomst (b : Behandeling) : Bool := b.geneeskundigBeroep && b.geneeskunst && b.overeenkomst && !b.keuringVoorAnder

/-- Art. 7:464 lid 1: zonder behandelingsovereenkomst gelden de regels "van overeenkomstige toepassing", als de aard van de verhouding zich niet verzet. -/
@[artikel "7:464" 1]
def Behandeling.overeenkomstig (b : Behandeling) (aardVerzetZich : Bool) : Bool :=
  b.geneeskundigBeroep && b.geneeskunst && !b.behandelingsovereenkomst && !aardVerzetZich

/-- Wie inlichtingen over de patiënt wil (art. 7:457). -/
@[artikel "7:457" 1, artikel "7:457" 2, artikel "7:457" 3]
inductive Inlichtingenvrager where
  | patient
  /-- Lid 2: rechtstreeks betrokken bij de behandeling, of vervanger. `noodzakelijk`: hij heeft de gegevens nodig voor zijn werk daarin. -/
  | medebehandelaar (noodzakelijk : Bool)
  /-- Lid 3: van wie toestemming voor de behandeling nodig is, zoals een ouder. `goedHulpverlener`: inlichten past bij de zorg van een goed hulpverlener. -/
  | vertegenwoordiger (goedHulpverlener : Bool)
  /-- Bijvoorbeeld de werkgever of de familie. -/
  | ander
  deriving DecidableEq, Repr

/-- Art. 7:457: de hulpverlener mag deze persoon inlichten. `schaadtAnder`: de persoonlijke levenssfeer van een ander wordt geschaad. -/
@[artikel "7:457" 1, artikel "7:457" 2, artikel "7:457" 3]
def Inlichtingenvrager.magInlichtingen (toestemming schaadtAnder wettelijkVerplicht : Bool) : Inlichtingenvrager → Bool
  | .patient => true
  | .medebehandelaar n => n || wettelijkVerplicht || (toestemming && !schaadtAnder)
  | .vertegenwoordiger g => g || wettelijkVerplicht
  | .ander => wettelijkVerplicht || (toestemming && !schaadtAnder)

/-- Art. 7:457 lid 1 geldt: rechtstreeks bij een behandelingsovereenkomst, en via art. 7:464 lid 1 ook daarbuiten. -/
@[artikel "7:457" 1, artikel "7:464" 1]
def Behandeling.geheim (b : Behandeling) (aardVerzetZich : Bool) : Bool := b.behandelingsovereenkomst || b.overeenkomstig aardVerzetZich

/-- **Een keuringsarts heeft geen behandelingsovereenkomst, maar wel een geheim.** -/
theorem art7_464_keuring : let keuring : Behandeling := { keuringVoorAnder := true }
    keuring.behandelingsovereenkomst = false ∧ keuring.geheim false = true := by decide

/-- **De werkgever krijgt niets te horen zonder toestemming of wet**, de patiënt altijd. -/
theorem art7_457_werkgever (s : Bool) : Inlichtingenvrager.ander.magInlichtingen false s false = false ∧ Inlichtingenvrager.ander.magInlichtingen false s true = true ∧
    Inlichtingenvrager.patient.magInlichtingen false s false = true := by cases s <;> decide

/-- Art. 7:464 lid 2 onder b: mag de gekeurde de uitslag als eerste horen, zodat hij kan beslissen of een ander haar krijgt? Niet bij een al bestaande arbeidsverhouding of
verzekering, of een opleiding waartoe hij al is toegelaten. -/
@[artikel "7:464" 2]
def art7_464_lid2_eersteKennis (b : Behandeling) (wilUitslag bestaandeVerhouding : Bool) : Bool := b.keuringVoorAnder && wilUitslag && !bestaandeVerhouding

/-- **Een sollicitant kan de uitslag van zijn keuring tegenhouden, een werknemer niet.** -/
theorem art7_464_sollicitant : art7_464_lid2_eersteKennis { keuringVoorAnder := true } true false = true ∧
    art7_464_lid2_eersteKennis { keuringVoorAnder := true } true true = false := by decide

end Wetgeving.BurgerlijkWetboek
