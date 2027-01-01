import Basis.Verwijzing

/-!
# Burgerlijk Wetboek Boek 7: weer aan het werk na ziekte (art. 7:658a)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Ontslag op staande voet staat in `DringendeReden.lean` en `OntslagStaandeVoet.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Weer aan het werk (art. 7:658a) -/

/-- De stand van zaken bij een zieke werknemer. -/
@[artikel "7:658a" 1]
structure Ziektegeval where
  /-- Hij is door ziekte verhinderd "de bedongen arbeid te verrichten". -/
  ziekVoorEigenWerk : Bool
  /-- Het staat vast dat hij zijn eigen werk niet meer kan doen. -/
  eigenWerkUitgesloten : Bool := false
  /-- Het staat ook vast dat in het bedrijf "geen andere passende arbeid voorhanden is". Zolang dat niet is uitgezocht, is dit `false`. -/
  geenAnderWerkInBedrijf : Bool := false
  /-- Het tijdvak waarin hij recht heeft op loon loopt nog (art. 7:629, WAO 71a lid 9 of WIA 25 lid 9); `Ziekteverzuim.ziektegeval` rekent het uit. -/
  loontijdvak : Bool := true
  /-- Hij heeft de AOW-leeftijd bereikt. -/
  aowLeeftijd : Bool := false
  deriving DecidableEq, Repr

/-- Waar de werkgever de inschakeling moet bevorderen. -/
@[artikel "7:658a" 1]
inductive Spoor where
  | eigenBedrijf | andereWerkgever
  deriving DecidableEq, Repr

/-- Art. 7:658a lid 1: de taak van de werkgever. Een ander bedrijf komt pas in beeld als het eigen bedrijf niets meer te bieden heeft, en niet na de AOW-leeftijd. -/
@[artikel "7:658a" 1]
def Ziektegeval.taak (z : Ziektegeval) : List Spoor :=
  if !z.ziekVoorEigenWerk then [] else .eigenBedrijf ::
    if z.eigenWerkUitgesloten && z.geenAnderWerkInBedrijf && z.loontijdvak && !z.aowLeeftijd then [.andereWerkgever] else []

/-- Art. 7:658a lid 4: passende arbeid: berekend voor "de krachten en bekwaamheden van de werknemer", tenzij aanvaarding niet van hem kan worden gevergd. -/
@[artikel "7:658a" 4]
def art7_658a_lid4_passend (voorKrachtenEnBekwaamheden nietTeVergen : Bool) : Bool := voorKrachtenEnBekwaamheden && !nietTeVergen

/-- **Kan de werknemer in het bedrijf iets anders doen, dan hoeft de werkgever niet buiten te zoeken.** Bij een zieke AOW'er ook niet. -/
theorem art7_658a_tweedeSpoor (z : Ziektegeval) (h : z.geenAnderWerkInBedrijf = false ∨ z.aowLeeftijd = true) : z.taak.contains .andereWerkgever = false := by
  obtain ⟨a, b, c, d, e⟩ := z
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp_all <;> decide

/-- Werk waar iemand om sociale redenen niet toe te dwingen is, telt niet als aanbod. -/
theorem art7_658a_passend (k : Bool) : art7_658a_lid4_passend k true = false ∧ art7_658a_lid4_passend true false = true := by cases k <;> decide

end Wetgeving.BurgerlijkWetboek
