import Basis.Verwijzing

/-!
# Wet op de naburige rechten, art. 1, 2 en 11: een optreden opnemen

Bron: BWBR0005921, toestand 1 januari 2026 (`BWBR0005921_2026-01-01_0.xml`). <https://wetten.overheid.nl/BWBR0005921/2026-01-01>
-/

namespace Wetgeving.WetOpDeNaburigeRechten

/-- Wat iemand voor de camera doet (art. 1 onder a). -/
@[artikel "1"]
inductive Optreden where
  /-- Een werk of folklore opvoeren, zingen, voordragen of op een andere manier uitvoeren. -/
  | werk
  /-- Een variété- of circusnummer of een poppenspel. -/
  | nummer
  /-- Iets anders, zoals een ruzie in de pauze of aanwijzingen van de regisseur. -/
  | geen
  deriving DecidableEq, Repr

/-- Art. 1 onder a: is hij hierbij uitvoerende kunstenaar? Een toneelspeler is dat als hij speelt. -/
@[artikel "1"]
def Optreden.uitvoering (o : Optreden) : Bool := o != .geen

/-- De handelingen waarvoor toestemming van de kunstenaar nodig is (art. 2 lid 1). -/
@[artikel "1", artikel "2" 1]
inductive Handeling where
  /-- a: opnemen, "voor de eerste maal vastleggen" (art. 1 onder b). -/
  | opnemen
  /-- b: een bestaande opname kopiëren (art. 1 onder f). -/
  | reproduceren
  /-- c: verkopen, verhuren, uitlenen, afleveren of anders in het verkeer brengen. -/
  | inVerkeerBrengen
  /-- d: uitzenden, online zetten of anders openbaar maken. -/
  | openbaarMaken
  deriving DecidableEq, Repr

/-- Art. 2 lid 1 en 11: is er inbreuk op het recht van de uitvoerende kunstenaar? `eigenGebruik`: zonder commercieel oogmerk, door een natuurlijke persoon en
uitsluitend voor eigen oefening, studie of gebruik. Art. 11 noemt alleen "het reproduceren van een opname". De uitzonderingen van art. 10, zoals nieuws en citaat,
zijn hier niet uitgewerkt: `andereBeperking` zegt of er een geldt. -/
@[artikel "2" 1, artikel "11"]
def inbreuk (o : Optreden) (h : Handeling) (toestemming eigenGebruik : Bool) (andereBeperking : Bool := false) : Bool :=
  o.uitvoering && !toestemming && !andereBeperking && !(h == .reproduceren && eigenGebruik)

/-- **Een optreden zelf filmen mag niet zonder toestemming, ook niet voor thuis.** Een bestaande opname kopiëren voor eigen gebruik mag wel. -/
theorem zelfFilmen (o : Optreden) (h : o.uitvoering = true) (e : Bool) : inbreuk o .opnemen false e = true ∧ inbreuk o .reproduceren false true = false := by
  simp [inbreuk, h]

/-- **Een uitbrander is geen optreden.** De regisseur die schreeuwt en de acteur die het ondergaat, hebben er geen naburig recht op. Speelt de acteur, dan wel. -/
theorem uitbrander (h : Handeling) (t e b : Bool) : inbreuk .geen h t e b = false ∧ inbreuk .werk .openbaarMaken false true = true ∧
    inbreuk .nummer .inVerkeerBrengen false false = true ∧ inbreuk .werk .opnemen true false = false := by
  refine ⟨by simp [inbreuk, Optreden.uitvoering], by decide, by decide, by decide⟩

end Wetgeving.WetOpDeNaburigeRechten
