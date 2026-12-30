import Basis.Verwijzing

/-!
# Wetboek van Burgerlijke Rechtsvordering, Boek 2: de executoriale titel

Bron: BWBR0001827. Art. 430. <https://wetten.overheid.nl/BWBR0001827>
-/

namespace Wetgeving.WetboekVanBurgerlijkeRechtsvordering

/-- Een stuk waarmee iemand wil laten innen of ontruimen (art. 430 lid 1). -/
@[artikel "430" 1]
inductive Executiestuk where
  | vonnis (inNederland : Bool)
  | beschikking (nederlandseRechter : Bool)
  | authentiekeAkte (inNederland : Bool)
  /-- Een ander stuk; `aangewezen`: de wet noemt het een executoriale titel. -/
  | ander (aangewezen : Bool)
  deriving DecidableEq, Repr

/-- Art. 430 lid 1: is het stuk een executoriale titel? -/
@[artikel "430" 1]
def Executiestuk.isTitel : Executiestuk → Bool
  | .vonnis b | .beschikking b | .authentiekeAkte b | .ander b => b

/-- Art. 430: kan de deurwaarder ermee aan de slag? Het is de grosse van een titel, met "In naam van de Koning" erboven (lid 2), en zij is
eerst betekend (lid 3). -/
@[artikel "430" 1, artikel "430" 2, artikel "430" 3]
def Executiestuk.uitvoerbaar (s : Executiestuk) (inNaamVanDeKoning betekend : Bool) : Bool := s.isTitel && inNaamVanDeKoning && betekend

/-- **Een titel alleen is niet genoeg.** Zonder de aanhef of zonder betekening gebeurt er niets, en een buitenlands vonnis is hier geen titel. -/
theorem art430_drieEisen (s : Executiestuk) (k b : Bool) : (s.uitvoerbaar k b = true ↔ s.isTitel = true ∧ k = true ∧ b = true) ∧
    (Executiestuk.vonnis false).uitvoerbaar true true = false ∧ (Executiestuk.vonnis true).uitvoerbaar true true = true := by
  simp [Executiestuk.uitvoerbaar, Executiestuk.isTitel, and_assoc]

end Wetgeving.WetboekVanBurgerlijkeRechtsvordering
