import Basis.Verwijzing

/-!
# Burgerlijk Wetboek Boek 6: ongerechtvaardigde verrijking

Bron: BWBR0005289, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005289/2026-12-09>
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 6:212 lid 2 en 3: de vermindering van de verrijking, in centen. De kosten die
zonder de verrijking niet zouden zijn gemaakt, tellen mee in de periode waarin de verrijkte
redelijkerwijs nog geen vergoeding hoefde te verwachten. -/
@[artikel "6:212" 2, artikel "6:212" 3]
structure VerminderingVerrijking where
  bedrag : Nat
  nietToerekenbaar : Bool
  hoefdeNogGeenVergoedingTeVerwachten : Bool
  zonderVerrijkingNietGemaakteUitgaven : Nat := 0

/-- Art. 6:212 lid 2 en 3: de aftrek bij het bepalen van de resterende verrijking.
Een bedrag wordt maar eenmaal afgetrokken. -/
@[artikel "6:212" 2, artikel "6:212" 3]
def VerminderingVerrijking.aftrek (v : VerminderingVerrijking) : Nat :=
  if v.hoefdeNogGeenVergoedingTeVerwachten then v.bedrag + v.zonderVerrijkingNietGemaakteUitgaven
  else if v.nietToerekenbaar then v.bedrag else 0

/-- Art. 6:212: het redelijke bedrag van de schadevergoeding bij ongerechtvaardigde
verrijking ten koste van de benadeelde, in centen. De schade, de resterende verrijking en
een door de omstandigheden bepaalde redelijke bovengrens beperken de vergoeding. -/
@[artikel "6:212" 1, artikel "6:212" 2, artikel "6:212" 3]
def art6_212_vergoeding (schade verrijking : Nat) (redelijkMaximum : Option Nat := none)
    (verminderingen : List VerminderingVerrijking := []) : Nat :=
  let vergoeding := min schade (verrijking - (verminderingen.map (·.aftrek)).sum)
  redelijkMaximum.elim vergoeding (min vergoeding)

/-- Dezelfde uitgave verlaagt de vergoeding alleen als zij zonder de verrijking zou zijn
uitgebleven en werd gedaan voordat de verrijkte met vergoeding rekening hoefde te houden. -/
theorem art6_212_lid3_uitgaven :
    let uitgave : VerminderingVerrijking :=
      { bedrag := 0, nietToerekenbaar := false, hoefdeNogGeenVergoedingTeVerwachten := true,
        zonderVerrijkingNietGemaakteUitgaven := 300 }
    art6_212_vergoeding 1200 1000 none [uitgave] = 700 ∧
    art6_212_vergoeding 1200 1000 none [{ uitgave with hoefdeNogGeenVergoedingTeVerwachten := false }] = 1000 ∧
    art6_212_vergoeding 600 1000 (some 500) [uitgave] = 500 := by decide

/-- **Ging de verrijking buiten zijn schuld verloren, dan telt dat deel niet mee** (lid 2), ook nadat hij met vergoeding rekening moest houden. Is het verlies hem wel toe te rekenen, dan blijft hij het hele bedrag schuldig. Uitgaven tellen
alleen bij lid 3. -/
theorem art6_212_lid2_verloren :
    let verlies : VerminderingVerrijking :=
      { bedrag := 400, nietToerekenbaar := true, hoefdeNogGeenVergoedingTeVerwachten := false, zonderVerrijkingNietGemaakteUitgaven := 100 }
    art6_212_vergoeding 1200 1000 none [verlies] = 600 ∧
    art6_212_vergoeding 1200 1000 none [{ verlies with nietToerekenbaar := false }] = 1000 ∧
    art6_212_vergoeding 1200 1000 none [{ verlies with nietToerekenbaar := false, hoefdeNogGeenVergoedingTeVerwachten := true }] = 500 := by decide

end Wetgeving.BurgerlijkWetboek
