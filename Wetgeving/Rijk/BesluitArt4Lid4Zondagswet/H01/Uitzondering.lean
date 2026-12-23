import Basis.Verwijzing
/-!
# Besluit van 27 november 1953 bij de Zondagswet, art. 1

Bron: BWBR0002122, toestand 1 augustus 1989 (`BWBR0002122_1989-08-01_0.xml` uit de BWB-repository;
de laatste toestand, ook geldend op de peildatum 9 februari 2024).
<https://wetten.overheid.nl/BWBR0002122/2024-02-09>

Dit is de algemene maatregel van bestuur van art. 4 lid 4 Zondagswet. Art. 1 bepaalt wat "niet als
openbare vermakelijkheden in de zin van de Zondagswet" wordt beschouwd. Art. 2 (bij art. 5 lid 2
Zondagswet) is vervallen; art. 3 regelt alleen de inwerkingtreding.
-/

namespace Wetgeving.BesluitArt4Lid4Zondagswet

/-- Art. 1: de genoemde soorten bijeenkomsten. -/
@[artikel "1"]
inductive Soort where
  | toneelvoorstelling | filmvoorstelling | concert | andereOpenbareBijeenkomst
  deriving DecidableEq, Repr

/-- De feiten over een bijeenkomst waar art. 1 naar kijkt. -/
structure Bijeenkomst where
  soort : Soort := .andereOpenbareBijeenkomst
  /-- Zij wordt in een besloten ruimte gehouden. -/
  inBeslotenRuimte : Bool := false
  /-- Open norm: zij heeft "de geestelijke, zedelijke of culturele verheffing of ontwikkeling van
  het publiek ten doel". -/
  verheffingTenDoel : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1: "toneelvoorstellingen, filmvoorstellingen, concerten en andere openbare bijeenkomsten,
welke in besloten ruimten worden gehouden en de geestelijke, zedelijke of culturele verheffing of
ontwikkeling van het publiek ten doel hebben".

**Interpretatie:** de bijzin na de komma geldt voor de hele opsomming, dus ook voor een toneel- of
filmvoorstelling of concert. Het soort maakt dan niet uit, want "andere openbare bijeenkomsten"
vangt elk ander soort op. -/
@[artikel "1"]
def art1_uitgezonderd (b : Bijeenkomst) : Bool :=
  b.inBeslotenRuimte && b.verheffingTenDoel

/-- In de open lucht is niets uitgezonderd, wat ook het soort of het doel is. -/
theorem art1_openlucht (b : Bijeenkomst) (h : b.inBeslotenRuimte = false) :
    art1_uitgezonderd b = false := by simp [art1_uitgezonderd, h]

/-- Een concert met cultureel doel is in een zaal uitgezonderd, in het park niet. -/
example :
    art1_uitgezonderd ⟨.concert, true, true⟩ = true ∧
    art1_uitgezonderd ⟨.concert, false, true⟩ = false := by decide

end Wetgeving.BesluitArt4Lid4Zondagswet
