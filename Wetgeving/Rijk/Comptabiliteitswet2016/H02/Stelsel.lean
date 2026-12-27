import Basis.Kalender
import Wetgeving.Rijk.Comptabiliteitswet2016.H02.Samenstelling

/-!
# Comptabiliteitswet 2016: begrotingsstelsel en universaliteit (art. 2.4 en 2.13–2.19)

Bron: BWBR0039429, toestand van 4 juni 2026.
<https://wetten.overheid.nl/BWBR0039429/2026-06-04>
-/

namespace Wetgeving.Comptabiliteitswet2016

/-! ## Welk stelsel (art. 2.13 en 2.19) -/

/-- Art. 2.13 lid 1 en 2.19: het stelsel voor een begroting. De Nationale Schuld werkt met het kasstelsel, en voor rente met het transactiestelsel. Agentschappen staan in art. 2.20 (`Agentschapsoort.stelsel`). -/
@[artikel "2.13" 1, artikel "2.19"]
def Begroting.stelsel (b : Begroting) (rente : Bool) : Stelsel :=
  if b = .nationaleSchuld then (if rente then .transactie else .kas) else .verplichtingenKas

/-- **De rente op de staatsschuld is het enige geld dat buiten elk "begrotingsstelsel" valt.** Zij telt in het jaar waarover zij verschuldigd is, ook als zij later wordt betaald. -/
theorem stelsel_rente (b : Begroting) (r : Bool) : ((b.stelsel r).isBegrotingsstelsel = false ↔ b = .nationaleSchuld ∧ r = true) ∧ (Begroting.nationaleSchuld.stelsel true).uitgavejaar ⟨2020, 2026, 2027, 2026⟩ = 2026 ∧ (Begroting.nationaleSchuld.stelsel false).uitgavejaar ⟨2020, 2026, 2027, 2026⟩ = 2027 := by
  refine ⟨?_, by decide, by decide⟩
  unfold Begroting.stelsel
  by_cases h : b = .nationaleSchuld <;> cases r <;> simp [h, Stelsel.isBegrotingsstelsel]

/-- Eén begrotingsartikel in de financiële administratie, in euro (art. 2.13 lid 2). -/
@[artikel "2.13" 2]
structure Artikelstand where
  geraamdeVerplichtingen : Int
  aangegaan : Int
  geraamdeUitgaven : Int
  betaald : Int
  geraamdeOntvangsten : Int
  ontvangen : Int
  deriving DecidableEq, Repr

/-- Art. 2.13 lid 2 onder c: wat nog moet worden betaald op verplichtingen die er al zijn. Vereenvoudigd tot het totaal van het artikel; de wet vraagt het per verplichting. -/
@[artikel "2.13" 2]
def Artikelstand.openstaand (s : Artikelstand) : Int := s.aangegaan - s.betaald

/-- Art. 2.13 lid 2 onder d: de ruimte in de kasuitgaven waarvoor nog niets is aangegaan. -/
@[artikel "2.13" 2]
def Artikelstand.vrijeRuimte (s : Artikelstand) : Int := s.geraamdeUitgaven - s.aangegaan

/-- **Geld in kas is geen geld dat vrij is.** Van de honderd miljoen is er pas dertig betaald, maar voor negentig zijn al contracten getekend: vrij is tien. -/
theorem vrijeRuimte_voorbeeld (s : Artikelstand) : s.vrijeRuimte = (s.geraamdeUitgaven - s.betaald) - s.openstaand ∧ (Artikelstand.mk 100 90 100 30 0 0).vrijeRuimte = 10 ∧ (Artikelstand.mk 100 90 100 30 0 0).openstaand = 60 := by
  refine ⟨?_, by decide, by decide⟩
  unfold Artikelstand.vrijeRuimte Artikelstand.openstaand; omega

/-! ## In welk jaar (art. 2.4, 2.14 en 2.15) -/

/-- Art. 2.4: het begrotingsjaar is het kalenderjaar. -/
@[artikel "2.4"]
def begrotingsjaar (d : Datum) : Nat := d.jaar

/-- Waarop een financiële verplichting berust (art. 2.14 lid 1). -/
@[artikel "2.14" 1]
inductive Verplichtingsbron where
  | verdrag | wet | koninklijkBesluit | ministerieleRegeling | beschikking
  | afspraak (controleerbaarVastgelegd : Bool)
  deriving DecidableEq, Repr

/-- Art. 2.14 lid 1: telt het als financiële verplichting? Aan een ander dienstonderdeel alleen door een vastgelegde afspraak (onder b). -/
@[artikel "2.14" 1]
def Verplichtingsbron.telt (aanDerde : Bool) : Verplichtingsbron → Bool
  | .afspraak vast => vast
  | _ => aanDerde

/-- Een verplichting met haar datums. -/
@[artikel "2.14" 2, artikel "2.14" 3, artikel "2.14" 4]
structure Verplichting where
  /-- Lid 2: de datum waarop zij controleerbaar vastligt. -/
  vastgelegd : Datum
  betaald : Datum
  /-- Lid 3: de minister van Financiën wees de categorie aan, en van de keuze is gebruikgemaakt. -/
  viaKasjaar : Bool := false
  /-- Lid 4: zij bleek pas na de jaarafsluiting, in dit lopende begrotingsjaar. -/
  geblekenNaAfsluiting : Option Nat := none
  deriving DecidableEq, Repr

/-- Art. 2.14 lid 2–4: ten laste van welk begrotingsjaar? Interpretatiekeuze: een vergeten verplichting (lid 4) gaat voor, omdat het oude jaar al dicht is. -/
@[artikel "2.14" 2, artikel "2.14" 3, artikel "2.14" 4]
def Verplichting.jaar (v : Verplichting) : Nat :=
  match v.geblekenNaAfsluiting with
  | some j => j
  | none => begrotingsjaar (if v.viaKasjaar then v.betaald else v.vastgelegd)

/-- **Wie op oudejaarsdag tekent, drukt op het oude jaar, ook al wordt er pas in maart betaald.** Een vergeten contract komt ten laste van het jaar waarin het opduikt. -/
theorem verplichting_jaar : let o : Datum := ⟨2026, 12, 31⟩; let m : Datum := ⟨2027, 3, 1⟩
    (Verplichting.mk o m false none).jaar = 2026 ∧ (Verplichting.mk o m true none).jaar = 2027 ∧ (Verplichting.mk o m false (some 2028)).jaar = 2028 := by decide

/-- **Een mondelinge toezegging telt niet**, en een beschikking aan een andere dienst van het Rijk ook niet. -/
theorem verplichting_vastgelegd (d : Bool) (b : Verplichtingsbron) : (Verplichtingsbron.afspraak false).telt d = false ∧ (Verplichtingsbron.afspraak true).telt d = true ∧ (b.telt false = true ↔ b = .afspraak true) := by
  cases d <;> cases b <;> simp [Verplichtingsbron.telt]

/-- Een kasuitgave of kasontvangst (art. 2.15 lid 1), met de datums die ertoe doen. -/
@[artikel "2.15" 1]
inductive Kasmutatie where
  /-- a. -/
  | betaling (verricht : Datum)
  /-- b: schulden en vorderingen worden verrekend. -/
  | verrekening (vastgelegd : Datum)
  /-- c: toevoeging aan of onttrekking uit een kasreserve of begrotingsreserve. -/
  | reserve (geboekt : Datum)
  deriving DecidableEq, Repr

/-- Art. 2.15 lid 2: in welk begrotingsjaar. -/
@[artikel "2.15" 2]
def Kasmutatie.jaar : Kasmutatie → Nat
  | .betaling d | .verrekening d | .reserve d => begrotingsjaar d

/-- Art. 2.15 lid 1: verlaat er geld de schatkist? -/
@[artikel "2.15" 1]
def Kasmutatie.liquide : Kasmutatie → Bool
  | .betaling _ => true
  | .verrekening _ | .reserve _ => false

/-- **Een kasuitgave zonder kas.** Ook verrekenen en sparen tellen als uitgave, al is er geen euro overgemaakt. -/
theorem kasuitgave_zonderKas (d : Datum) : [Kasmutatie.betaling d, .verrekening d, .reserve d].map (·.jaar) = [d.jaar, d.jaar, d.jaar] ∧ [Kasmutatie.betaling d, .verrekening d, .reserve d].map (·.liquide) = [true, false, false] := ⟨rfl, rfl⟩

/-! ## Alles bruto en binnen begrotingsverband (art. 2.16–2.18) -/

/-- Ten laste of ten gunste van wie een bedrag wordt doorberekend (art. 2.17 lid 1). -/
@[artikel "2.17" 1]
inductive Doorberekening where
  /-- a. -/
  | andereRijksbegroting
  /-- b: een andere publiekrechtelijke rechtspersoon of een rechtspersoon met een wettelijke taak. -/
  | publiek
  /-- c: een andere derde; `alleenAdministratie`: het Rijk verwerkt de uitgave alleen. -/
  | derde (alleenAdministratie : Bool)
  /-- d: een andere staat of volkenrechtelijke organisatie; `alleenAfspraken`: het Rijk voert alleen vastgelegde internationale afspraken uit. -/
  | staatOfOrganisatie (alleenAfspraken : Bool)
  deriving DecidableEq, Repr

/-- Hoe een bedrag in de boeken kan staan. -/
@[artikel "2.16" 1, artikel "2.17" 1, artikel "2.17" 4]
inductive Boeking where
  | binnen | buiten
  deriving DecidableEq, Repr

/-- Geld waarmee het Rijk te maken heeft. -/
@[artikel "2.16" 1, artikel "2.16" 2, artikel "2.17" 1, artikel "2.17" 3, artikel "2.17" 4]
inductive Bedrag where
  | eigen
  /-- `gaatDoor`: de doorberekening vindt plaats (lid 3). -/
  | doorTeBerekenen (aan : Doorberekening) (gaatDoor : Bool)
  /-- Lid 4: aan de staat toevertrouwd geld van een ander; `vervallen`: het is van de staat geworden. -/
  | toevertrouwd (vervallen : Bool)
  deriving DecidableEq, Repr

/-- Art. 2.17 lid 1: mag deze doorberekening buiten begrotingsverband? -/
@[artikel "2.17" 1]
def Doorberekening.magBuiten : Doorberekening → Bool
  | .andereRijksbegroting | .publiek => true
  | .derde alleenAdministratie => alleenAdministratie
  | .staatOfOrganisatie alleenAfspraken => alleenAfspraken

/-- Art. 2.16 en 2.17 lid 1, 3 en 4: mag deze boeking? Doorberekenen buiten begrotingsverband is een keuze ("kunnen"), het geld van een ander moet erbuiten ("worden"). -/
@[artikel "2.16" 1, artikel "2.16" 2, artikel "2.17" 1, artikel "2.17" 3, artikel "2.17" 4]
def Bedrag.toegestaan : Bedrag → Boeking → Bool
  | .toevertrouwd vervallen, b => (b == .binnen) == vervallen
  | .doorTeBerekenen aan gaatDoor, .buiten => aan.magBuiten && gaatDoor
  | _, .binnen => true
  | .eigen, .buiten => false

/-- Art. 2.17 lid 2: staat de uitgave erbuiten, dan ook de doorberekening die erbij hoort. -/
@[artikel "2.17" 2]
def samenGeboekt (uitgave doorberekening : Boeking) : Bool := uitgave == .binnen || doorberekening == .buiten

/-- **Gaat de doorberekening niet door, dan komt het bedrag alsnog in de begroting.** Buiten de begroting blijft alleen wat een ander echt betaalt, of wat van een ander is. -/
theorem buitenBegrotingsverband (b : Bedrag) : (b.toegestaan .buiten = true ↔ (∃ a, a.magBuiten = true ∧ b = .doorTeBerekenen a true) ∨ b = .toevertrouwd false) ∧ samenGeboekt .buiten .binnen = false ∧ samenGeboekt .buiten .buiten = true := by
  refine ⟨?_, by decide, by decide⟩
  cases b with
  | eigen => simp [Bedrag.toegestaan]
  | toevertrouwd v => cases v <;> simp [Bedrag.toegestaan]
  | doorTeBerekenen a g => cases g <;> simp [Bedrag.toegestaan]

/-- Art. 2.18: wanneer uitgaven en ontvangsten tegen elkaar mogen wegvallen. -/
@[artikel "2.18"]
inductive Saldeergrond where
  /-- a: een terugbetaling op een eerdere uitgave; `zelfdeJaar`. -/
  | terugOpUitgave (zelfdeJaar : Bool)
  /-- b: een terugbetaling op een eerdere ontvangst, uit welk jaar ook. -/
  | terugOpOntvangst
  /-- c: tussen begrotingsstaten, voor personeel en materieel. -/
  | tussenBegrotingen (personeelOfMaterieel : Bool)
  /-- d. -/
  | binnenBegroting
  /-- e: ontvangstenderving; `wettelijkGeregeld`. -/
  | ontvangstenderving (wettelijkGeregeld : Bool)
  /-- f: een lening om een uitstaande schuld om te zetten. -/
  | conversie
  | ander
  deriving DecidableEq, Repr

/-- Art. 2.16 en 2.18: mag er worden gesaldeerd? Anders gelden bruto bedragen. -/
@[artikel "2.16" 1, artikel "2.16" 2, artikel "2.18"]
def Saldeergrond.mag : Saldeergrond → Bool
  | .terugOpUitgave b | .tussenBegrotingen b | .ontvangstenderving b => b
  | .terugOpOntvangst | .binnenBegroting | .conversie => true
  | .ander => false

/-- **Teveel betaalde subsidie die pas in januari terugkomt, is een ontvangst van het nieuwe jaar.** In december was zij van de uitgave afgetrokken. Teruggegeven belasting mag altijd worden afgetrokken, uit welk jaar ook. -/
theorem salderen_overJaargrens : (Saldeergrond.terugOpUitgave false).mag = false ∧ (Saldeergrond.terugOpUitgave true).mag = true ∧ Saldeergrond.terugOpOntvangst.mag = true ∧ (Saldeergrond.tussenBegrotingen false).mag = false ∧ Saldeergrond.binnenBegroting.mag = true ∧ (Saldeergrond.ontvangstenderving false).mag = false ∧
    Saldeergrond.conversie.mag = true ∧ Saldeergrond.ander.mag = false := by decide

end Wetgeving.Comptabiliteitswet2016
