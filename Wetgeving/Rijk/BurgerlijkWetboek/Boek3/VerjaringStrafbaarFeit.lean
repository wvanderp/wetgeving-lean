import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verjaring
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Rechtsmacht
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Verval

/-!
# Burgerlijk Wetboek Boek 3, art. 3:310 lid 4: schade door een strafbaar feit

Bron: BWBR0005291, toestand 1 juli 2025 (`BWBR0005291_2025-07-01_0.xml`).
<https://wetten.overheid.nl/BWBR0005291/2025-07-01>

De vordering tegen de dader verjaart niet zolang hij nog kan worden vervolgd. Wanneer dat is, volgt uit art. 70–77d van het [Wetboek van Strafrecht](../../WetboekVanStrafrecht/README.md).
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 3:310 lid 4: de laatste dag van de vordering tot vergoeding van schade tegen wie het strafbare feit beging, met de strafrechtelijke verjaring. `zaak`: daaruit volgt of de Nederlandse strafwet toepasselijk is (art. 2–8d van het Wetboek van Strafrecht). `volkenrechtelijkeUitzondering`: het volkenrecht staat daaraan in de weg (art. 8d), bijvoorbeeld door immuniteit van de dader. `geschorst`: het aantal dagen dat de strafrechtelijke verjaring was geschorst. `overledenOp`: de dag waarop de dader stierf. Strekt de vordering niet tot vergoeding van schade, of geldt de Nederlandse strafwet niet, dan blijft het bij de gewone termijn. Het strafrechtelijke einde komt van `Verjaringsbegin.uiterlijk` in het Wetboek van Strafrecht en volgt de telling daar (`WetboekVanStrafrecht.laatsteDag`): dezelfde datum zoveel jaar later, zonder de extra schrikkeldag van `termijnEinde`. -/
@[artikel "3:310" 4]
def schadeDoorStrafbaarFeit (v : Vordering) (zaak : WetboekVanStrafrecht.Zaak) (begin_ : WetboekVanStrafrecht.Verjaringsbegin) (f : WetboekVanStrafrecht.Verjaringsfeit) (vervolgingsdaden : List Dag := []) (geschorst : Nat := 0) (overledenOp : Option Dag := none) (volkenrechtelijkeUitzondering : Bool := false) : Option Dag :=
  if v.vergoedtSchade && zaak.strafwetToepasselijk volkenrechtelijkeUitzondering then art3_310_lid4_laatsteDag v.laatsteDag (begin_.uiterlijk f vervolgingsdaden geschorst) overledenOp else v.laatsteDag

/-- **Bij een feit dat nooit verjaart, verjaart ook de schadevordering niet, tot de dader sterft.** Tot en met die dag was zij niet verjaard, ook als de gewone termijn allang voorbij was; loopt de gewone termijn nog, dan blijft die gelden. -/
theorem art3_310_lid4_dood (v : Vordering) (z : WetboekVanStrafrecht.Zaak) (b : WetboekVanStrafrecht.Verjaringsbegin) (f : WetboekVanStrafrecht.Verjaringsfeit) (d : Dag) (h : f.termijn = none) (hv : v.vergoedtSchade = true) (hz : z.strafwetToepasselijk = true) :
    schadeDoorStrafbaarFeit v z b f = none ∧ schadeDoorStrafbaarFeit v z b f [] 0 (some d) = v.laatsteDag.map (max · d) := by
  simp only [schadeDoorStrafbaarFeit, hv, hz, Bool.and_self, ite_true, WetboekVanStrafrecht.Verjaringsbegin.uiterlijk, h, Option.map_none, art3_310_lid4_laatsteDag]
  cases v.laatsteDag <;> exact ⟨rfl, rfl⟩

/-- **Alleen schade, en alleen als de Nederlandse strafwet geldt.** Een boete, een nalatenschap of een feit waarvoor Nederland geen rechtsmacht heeft, houdt de gewone termijn, en een vordering tegen een dader met volkenrechtelijke immuniteit ook (art. 8d van het Wetboek van Strafrecht). -/
theorem art3_310_lid4_anders (v : Vordering) (z : WetboekVanStrafrecht.Zaak) (b : WetboekVanStrafrecht.Verjaringsbegin) (f : WetboekVanStrafrecht.Verjaringsfeit) (s : List Dag) (g : Nat) (o : Option Dag) (u : Bool) (h : v.vergoedtSchade = false ∨ z.strafwetToepasselijk u = false) :
    schadeDoorStrafbaarFeit v z b f s g o u = v.laatsteDag ∧ schadeDoorStrafbaarFeit v z b f s g o true = v.laatsteDag := by
  refine ⟨?_, by simp [schadeDoorStrafbaarFeit, WetboekVanStrafrecht.art8d_volkenrecht]⟩
  rcases h with h | h <;> simp [schadeDoorStrafbaarFeit, h]

/-- Welke vorderingen lid 4 bedoelt. -/
theorem Vordering.vergoedtSchade_welke (b : Option Dag) (d : Dag) : (Vordering.schade b d).vergoedtSchade = true ∧ (Vordering.milieuschade b d).vergoedtSchade = true ∧ (Vordering.letselschade b none).vergoedtSchade = true ∧ (Vordering.bedongenBoete b d).vergoedtSchade = false ∧
    (Vordering.nakomingOvereenkomst d).vergoedtSchade = false ∧ (Vordering.nalatenschap d).vergoedtSchade = false := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Is de strafrechtelijke verjaring honderd dagen geschorst, dan heeft het slachtoffer ook honderd dagen langer.** Een diefstal van 9 februari 2012, meteen bekend: de gewone vijf jaar eindigen in 2017, de strafvervolging na twaalf jaar. Een vervolgingsdaad in 2020 geeft weer twaalf jaar. In een zaak buiten de Nederlandse strafwet blijft het 2017. -/
theorem art3_310_lid4_geschorst : let d := Datum.nr ⟨2012, 2, 9⟩; let f := WetboekVanStrafrecht.voorbeeldDiefstal; let hier := WetboekVanStrafrecht.voorbeeldBuitenland 5 true; let elders := WetboekVanStrafrecht.voorbeeldBuitenland 0 true
    let tot (z : WetboekVanStrafrecht.Zaak) (s : List Dag) (g : Nat) (o : Option Dag) := schadeDoorStrafbaarFeit (.schade (some d) d) z { gepleegdOp := d } f s g o
    tot hier [] 0 none = some (Datum.nr ⟨2024, 2, 9⟩) ∧ tot hier [] 100 none = some (Datum.nr ⟨2024, 2, 9⟩ + 100) ∧ tot hier [Datum.nr ⟨2020, 1, 1⟩] 0 none = some (Datum.nr ⟨2032, 1, 1⟩) ∧
    tot hier [] 100 (some (Datum.nr ⟨2019, 5, 1⟩)) = some (Datum.nr ⟨2019, 5, 1⟩) ∧ tot elders [] 100 none = some (Datum.nr ⟨2017, 2, 9⟩) := by decide +kernel

end Wetgeving.BurgerlijkWetboek
