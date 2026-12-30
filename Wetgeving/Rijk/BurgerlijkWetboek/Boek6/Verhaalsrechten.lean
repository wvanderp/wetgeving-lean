import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.AansprakelijkheidVoorZaken
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.GevaarlijkeStoffen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.VerhaalWerkgever

/-!
# Burgerlijk Wetboek Boek 6: tijdelijke regeling verhaalsrechten (art. 6:197)

Bron: BWBR0005289, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005289/2026-12-09>

Een aantal nieuwe risicoaansprakelijkheden is er alleen voor het slachtoffer. Wie hem al betaalde, zoals zijn werkgever, een uitkeringsinstantie of zijn verzekeraar, kan er geen verhaal op bouwen.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- De regel waarop aansprakelijkheid berust. -/
@[artikel "6:197" 1, artikel "6:197" 2]
inductive Aansprakelijkheidsregel where
  /-- Een artikel van Boek 6, met zijn nummer, bijvoorbeeld 174. -/
  | boek6 (artikelnummer : Nat)
  /-- Boek 8: gevaarlijke stoffen aan boord van een zeeschip of binnenschip, op de weg of het spoor (afdeling 4 van titel 6, 11 en 19 en afdeling 1 van titel 14). -/
  | boek8GevaarlijkeStoffen
  deriving DecidableEq, Repr

/-- Art. 6:197 lid 1 en 2: deze regel telt niet mee voor verhaal en subrogatie. -/
@[artikel "6:197" 1, artikel "6:197" 2]
def Aansprakelijkheidsregel.alleenVoorSlachtoffer : Aansprakelijkheidsregel → Bool
  | .boek6 n => [165, 166, 169, 171, 173, 174, 175, 176, 177].contains n
  | .boek8GevaarlijkeStoffen => true

/-- **Een vallende dakpan en een bijtende hond worden verschillend behandeld**: opstallen (6:174) staan op de lijst, dieren (6:179), ondergeschikten (6:170) en producten (6:185) niet. -/
theorem art6_197_lijst : (Aansprakelijkheidsregel.boek6 174).alleenVoorSlachtoffer = true ∧ ([162, 170, 172, 179, 185].map fun n => (Aansprakelijkheidsregel.boek6 n).alleenVoorSlachtoffer) = [false, false, false, false, false] := by decide

/-- Wie het slachtoffer betaalde en verhaal zoekt (art. 6:197 lid 1 en 2). -/
@[artikel "6:197" 1, artikel "6:197" 2]
inductive Verhaalzoeker where
  /-- Lid 1 onder a: de werkgever die loon doorbetaalde (art. 6:107a). -/
  | werkgever
  /-- Lid 1: een uitvoerder van de genoemde wetten over arbeidsongeschiktheid, ziekte, nabestaanden, langdurige zorg en ondersteuning, of volgens de Verhaalswet ongevallen ambtenaren. -/
  | uitvoerder
  /-- Lid 2: een schadeverzekeraar (art. 7:962). `aansprakelijkheidsverzekering`: de uitkering betrof de aansprakelijkheid van zijn verzekerde, en een ander was volgens deze regels mede aansprakelijk. -/
  | verzekeraar (aansprakelijkheidsverzekering : Bool)
  deriving DecidableEq, Repr

/-- Art. 6:197 lid 1–3: kan hij op deze regel verhaal nemen? Ook niet door een afspraak met het slachtoffer (`viaOvereenkomst`, lid 3). -/
@[artikel "6:197" 1, artikel "6:197" 2, artikel "6:197" 3]
def Verhaalzoeker.kanVerhalen (v : Verhaalzoeker) (r : Aansprakelijkheidsregel) (_viaOvereenkomst : Bool) : Bool := !r.alleenVoorSlachtoffer || match v with
  | .verzekeraar a => a
  | _ => false

/-- Art. 6:197 lid 1 onder a: wat de werkgever kan verhalen (art. 6:107a), met alleen de regels die daarvoor tellen. `volgensRegel`: wat de aansprakelijke het slachtoffer volgens deze regel zou moeten betalen. -/
@[artikel "6:197" 1]
def werkgeversverhaal (r : Aansprakelijkheidsregel) (volgensRegel loon : Nat) : Nat := if Verhaalzoeker.werkgever.kanVerhalen r false then (Loonschade.mk volgensRegel loon).voorWerkgever else 0

/-- **Valt een werknemer door een gebrekkige trap, dan krijgt hij zelf zijn schade vergoed, maar zijn werkgever het doorbetaalde loon niet.** Valt hij door een hond, dan wel. -/
theorem art6_197_trap (s l : Nat) (h : l ≤ s) : (Risicobron.opstal true true true).vestigt true = true ∧ werkgeversverhaal (.boek6 174) s l = 0 ∧ werkgeversverhaal (.boek6 179) s l = l := by
  refine ⟨rfl, by simp [werkgeversverhaal, Verhaalzoeker.kanVerhalen, Aansprakelijkheidsregel.alleenVoorSlachtoffer], ?_⟩
  simp [werkgeversverhaal, Verhaalzoeker.kanVerhalen, Aansprakelijkheidsregel.alleenVoorSlachtoffer, Loonschade.voorWerkgever, Loonschade.voorGekwetste]; omega

/-- **Een contract helpt er niet omheen**, en alleen een aansprakelijkheidsverzekeraar kan nog bij een medeaansprakelijke terecht. -/
theorem art6_197_lid3_contract (r : Aansprakelijkheidsregel) (h : r.alleenVoorSlachtoffer = true) (c : Bool) : (Verhaalzoeker.verzekeraar false).kanVerhalen r c = false ∧ (Verhaalzoeker.verzekeraar true).kanVerhalen r c = true ∧ Verhaalzoeker.uitvoerder.kanVerhalen r c = false := by
  simp [Verhaalzoeker.kanVerhalen, h]

vereist WetWerkEnInkomenNaarArbeidsvermogen art "99" voor Verhaalzoeker omdat "art. 6:197 lid 1 onder a: het verhaal van het UWV"
vereist WetOpDeArbeidsongeschiktheidsverzekering art "90" voor Verhaalzoeker omdat "art. 6:197 lid 1 onder a: het verhaal volgens de WAO"
vereist Ziektewet art "52a" voor Verhaalzoeker omdat "art. 6:197 lid 1 onder a: het verhaal volgens de Ziektewet"

/-- **De hele lijst van art. 6:197, getoetst aan elk artikel van de titel.** Buiten de negen genoemde artikelen telt alles mee. -/
theorem art6_197_volledig : ((List.range 36).map (· + 162)).filter (fun n => (Aansprakelijkheidsregel.boek6 n).alleenVoorSlachtoffer) = [165, 166, 169, 171, 173, 174, 175, 176, 177] := by decide

end Wetgeving.BurgerlijkWetboek
