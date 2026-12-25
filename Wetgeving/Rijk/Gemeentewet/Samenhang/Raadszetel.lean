import Wetgeving.Rijk.Gemeentewet.H03.Wethouders
import Wetgeving.Rijk.Gemeentewet.Samenhang.Grondwet

/-!
# Van strafvonnis tot raadszetel: één persoon door vier wetten

Iemand wordt veroordeeld en ontzet van het kiesrecht. Wat betekent dat voor zijn stem, zijn plaats in de raad en het
wethouderschap, en wanneer krijgt hij alles terug? Het antwoord loopt door het Wetboek van Strafrecht (art. 28 en 31), de Kieswet
(art. B 3 en B 5), de Gemeentewet (art. 10 en 36a) en de Grondwet (art. 54 en 130). Alle vier rekenen met dezelfde `Kieswet.Persoon`.
-/

namespace Wetgeving.Gemeentewet

open WetboekVanStrafrecht (Ontzettingsvonnis maand jaar)

/-- **Wie van het kiesrecht is ontzet, staat overal buiten de raad**: hij mag niet kiezen, geen raadslid worden en geen wethouder. -/
theorem ontzet_buitenRaad {G : Type} [DecidableEq G] (p : Kieswet.Persoon G) (g : G) (dag stemming : Datum)
    (vog : Option WetJustitieleEnStrafvorderlijkeGegevens.Verklaring) (o : Option Woonontheffing) (elders : Bool)
    (h : p.ontzet dag = true) :
    Kieswet.art_B3_kiesgerechtigd (· == g) p ⟨dag, stemming⟩ = false ∧ art10_vereisten p g dag = false ∧
      art36a_vereisten p g dag vog o elders = false := by
  simp [Kieswet.art_B3_kiesgerechtigd, art10_vereisten, art36a_vereisten, h]

/-- **Drie jaar is het minste.** Ontzette de rechter iemand volgens de wet van het kiesrecht, dan kan hij vanaf de dag dat het vonnis
onherroepelijk is ten minste drie jaar geen raadslid zijn, welk misdrijf en welke straf het ook waren. Ook volgens de Grondwet is hij
dan uitgesloten. -/
theorem ontzet_drieJaarBuitenRaad {G : Type} [DecidableEq G] (p : Kieswet.Persoon G) (g : G) (v : Ontzettingsvonnis)
    (hv : v ∈ p.ontzettingen) (hm : p.ontzettingenMogelijk) (hr : v.ontzetting.recht = .kiesrecht) (hw : v.volgensDeWet = true)
    (o : Dag) (ho : v.onherroepelijkOp = some o) (dag : Datum) (h1 : o ≤ dag.nr) (h2 : dag.nr < o + jaar 3) :
    art10_vereisten p g dag = false ∧ (p.alsKiezer dag).uitgesloten = true := by
  have hz : p.ontzet dag = true := by
    simp only [Kieswet.Persoon.ontzet, Kieswet.ontzetVanKiesrecht, List.any_eq_true]
    exact ⟨v, hv, by simp [hr, v.kiesrecht_drieJaar hr hw o dag.nr ho h1 h2]⟩
  exact ⟨by simp [art10_vereisten, hz], by rw [Kieswet.art_B5_grondwet54 p dag hm, hz]⟩

/-! ## Een voorbeeld met data -/

/-- Een verzonnen vonnis: achttien maanden gevangenisstraf en ontzetting van het kiesrecht, onherroepelijk op 1 juni 2021. De ontzetting
duurt twee jaar langer dan de straf, de kortste duur van art. 31. -/
def voorbeeldVonnis : Ontzettingsvonnis where
  ontzetting := { recht := .kiesrecht, bijDeWetGenoemd := true, gevangenisstraf := some (maand 18) }
  onherroepelijkOp := some (Datum.nr ⟨2021, 6, 1⟩)
  duur := some (maand 18 + jaar 2)

/-- Een verzonnen inwoner van gemeente 1. -/
def voorbeeldInwoner : Kieswet.Persoon Nat where
  geboren := ⟨1980, 5, 4⟩
  nederlander := true
  unieburger := true
  woonplaats := .gemeente 1
  ontzettingen := [voorbeeldVonnis]

/-- Bij de raadsverkiezing van maart 2022 staat hij buiten. Op 11 november 2024 is de laatste dag van de ontzetting; een dag later kan hij
weer raadslid worden, en in maart 2026 stemt hij mee. Zonder ontzetting had dezelfde straf hem zijn stem niet gekost. -/
theorem voorbeeld_verloop :
    voorbeeldVonnis.volgensDeWet = true ∧
    Kieswet.art_B3_kiesgerechtigd (· == 1) voorbeeldInwoner ⟨⟨2022, 1, 31⟩, ⟨2022, 3, 16⟩⟩ = false ∧
    art10_vereisten voorbeeldInwoner 1 ⟨2024, 11, 11⟩ = false ∧ art10_vereisten voorbeeldInwoner 1 ⟨2024, 11, 12⟩ = true ∧
    Kieswet.art_B3_kiesgerechtigd (· == 1) voorbeeldInwoner ⟨⟨2026, 2, 2⟩, ⟨2026, 3, 18⟩⟩ = true ∧
    Kieswet.art_B3_kiesgerechtigd (· == 1) { voorbeeldInwoner with ontzettingen := [] } ⟨⟨2022, 1, 31⟩, ⟨2022, 3, 16⟩⟩ = true := by
  decide

end Wetgeving.Gemeentewet
