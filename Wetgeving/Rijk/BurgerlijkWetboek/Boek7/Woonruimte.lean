import Bronnen.Ministeries.H01.Geschiedenis
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.HuurAfwijken
import Wetgeving.Rijk.Omgevingswet.H05.BevoegdGezag

/-!
# Burgerlijk Wetboek Boek 7, titel 4, afdeling 5: woonruimte, algemeen (art. 7:232–7:245)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

`Verhuurobject.woonruimte` en `Woning.zelfstandig` (art. 7:233 en 7:234) staan in `Verhuurobject.lean`, kleine herstellingen en onderverhuur (art. 7:217, 7:240 en 7:244) in `HuurHuurder.lean`, en aangewezen gebreken (art. 7:241) in `HuurGebreken.lean`. Bedragen in centen.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (maandenLater)

/-! ## Woonwagen, standplaats en ligplaats (art. 7:235–7:236a) -/

/-- Hoe het met de bouwregels voor een woonwagen staat (art. 7:235). -/
@[artikel "7:235"]
inductive Bouwmelding where
  | geen
  /-- De omgevingsvergunning voor de bouwactiviteit is verleend (art. 5.1 lid 2 onder a Omgevingswet). -/
  | vergunning
  /-- Het in gebruik nemen is gemeld. `verplicht`: zonder melding is het op grond van art. 4.3 lid 1 onder a Omgevingswet verboden. -/
  | melding (verplicht : Bool)
  deriving DecidableEq, Repr

@[artikel "7:235"]
def Bouwmelding.voldoet : Bouwmelding → Bool
  | .geen => false
  | .vergunning => true
  | .melding verplicht => verplicht

/-- Een plek om te wonen die geen gewoon huis is. -/
@[artikel "7:235", artikel "7:236", artikel "7:236a"]
inductive Woonplek where
  /-- Art. 7:235: een voor bewoning bestemd gebouw. -/
  | wagen (opStandplaats verplaatsbaar : Bool) (bouw : Bouwmelding)
  /-- Art. 7:236: een kavel. `aansluitbaar`: er zijn voorzieningen die op het leidingnet kunnen worden aangesloten. -/
  | kavel (voorWoonwagen aansluitbaar : Bool)
  /-- Art. 7:236a: een plaats in het water. -/
  | water (omAfTeMeren objectVoorBewoning : Bool)
  /-- De woonboot zelf. -/
  | woonboot
  deriving DecidableEq, Repr

/-- Art. 7:235, 7:236 en 7:236a: wat er in de zin van de huurtitel wordt verhuurd; `none`: geen van de drie. -/
@[artikel "7:235", artikel "7:236", artikel "7:236a"]
def Woonplek.object : Woonplek → Option Verhuurobject
  | .wagen op verplaatsbaar bouw => if op && verplaatsbaar && bouw.voldoet then some .woonwagen else none
  | .kavel voorWagen aansluitbaar => if voorWagen && aansluitbaar then some .standplaats else none
  | .water afmeren bewoning => if afmeren && bewoning then some .ligplaats else none
  | .woonboot => none

vereist Omgevingswet art "5.1" lid 2 voor Bouwmelding.voldoet omdat "de vergunning voor de bouwactiviteit maakt van een wagen een woonwagen"
vereist Omgevingswet art "4.3" lid 1 voor Bouwmelding.voldoet omdat "de rijksregels verbieden het in gebruik nemen zonder melding"

/-- **Een illegaal geplaatste woonwagen geeft de huurder geen huurbescherming.** Is de vergunning nodig en niet verleend, dan is het voor de huurtitel geen woonwagen. Een melding telt alleen als zij verplicht was; wie voor niets meldt, valt erbuiten. -/
theorem art7_235_illegaal : (Omgevingswet.art5_1_vergunningplicht .bouw true = true ∧ Bouwmelding.geen.voldoet = false) ∧ (Woonplek.wagen true true .geen).object = none ∧ (Woonplek.wagen true true .vergunning).object = some .woonwagen ∧
    (Woonplek.wagen true true (.melding true)).object = some .woonwagen ∧ (Woonplek.wagen true true (.melding false)).object = none ∧ (Woonplek.wagen false true .vergunning).object = none ∧ (Woonplek.wagen true false .vergunning).object = none := by decide

/-- **Wie een ligplaats huurt, is beschermd; wie een woonboot huurt, niet.** Een drijvende boot is niet onroerend en dus geen woonruimte. Een kavel zonder aansluitingen is geen standplaats. -/
theorem art7_236a_woonboot (w : Woning) : (Woonplek.water true true).object = some .ligplaats ∧ Verhuurobject.ligplaats.woonruimte = true ∧ Woonplek.woonboot.object = none ∧ (Verhuurobject.zaak { gebouwOfWerk := true } (.wonen w) false).woonruimte = false ∧
    (Woonplek.kavel true false).object = none ∧ (Woonplek.kavel true true).object = some .standplaats ∧ (Woonplek.water true false).object = none ∧ (Woonplek.kavel false true).object = none ∧ (Woonplek.water false true).object = none := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Wanneer de afdeling geldt (art. 7:232) -/

/-- De bepalingen die bij een hospita de eerste negen maanden niet gelden (art. 7:232 lid 3), naast de rest. -/
@[artikel "7:232" 3]
inductive Woonhuurbepaling where
  /-- Art. 7:206 lid 3. -/
  | zelfHerstellen
  /-- Art. 7:270. -/
  | woningruil
  /-- Art. 7:271 lid 5: gronden in de opzegging. -/
  | opzeggingsgronden
  /-- Art. 7:272–7:277: de huur loopt door tot de rechter beslist, en alleen op de gronden van de wet. -/
  | beslissingRechter
  /-- Art. 7:281: ontbinding voor een andere functie in het omgevingsplan. -/
  | andereFunctie
  /-- Alles wat lid 3 niet noemt, zoals de opzegtermijn (art. 7:271 lid 6). -/
  | overig
  deriving DecidableEq, Repr

/-- Een huur die onder afdeling 5 kan vallen (art. 7:232). -/
@[artikel "7:232" 1, artikel "7:232" 2, artikel "7:232" 3]
structure Woonhuur where
  object : Verhuurobject
  ingegaan : Dag
  /-- Lid 2: naar zijn aard slechts van korte duur, zoals een vakantiehuis. -/
  naarAardKort : Bool := false
  /-- Lid 3: deel van een woning waarin de verhuurder zijn hoofdverblijf heeft. -/
  bijVerhuurderInHuis : Bool := false
  /-- Lid 3: deze huurder huurde in die woning al eerder. -/
  eerderGehuurd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:232 lid 1 en 2: geldt afdeling 5? -/
@[artikel "7:232" 1, artikel "7:232" 2]
def Woonhuur.afdeling5 (h : Woonhuur) : Bool := h.object.woonruimte && !h.naarAardKort

/-- Art. 7:232 lid 3: loopt op dag `d` de proeftijd van een hospita nog? -/
@[artikel "7:232" 3]
def Woonhuur.hospitaproeftijd (h : Woonhuur) (d : Dag) : Bool :=
  h.object.woonruimte && !h.object.zelfstandigeWoning && h.bijVerhuurderInHuis && !h.eerderGehuurd && decide (d < maandenLater h.ingegaan 9)

/-- Art. 7:232: geldt deze bepaling op dag `d`? -/
@[artikel "7:232" 1, artikel "7:232" 2, artikel "7:232" 3]
def Woonhuur.geldt (h : Woonhuur) (b : Woonhuurbepaling) (d : Dag) : Bool := h.afdeling5 && (b == .overig || !h.hospitaproeftijd d)

/-- Een kamer in een huis, en een heel huis. -/
def voorbeeldKamer : Verhuurobject := .zaak voorbeeldWoning (.wonen ⟨false, true⟩) false
def voorbeeldHuis : Verhuurobject := .zaak voorbeeldWoning (.wonen ⟨true, false⟩) false

/-- **De eerste negen maanden kan een hospita van een vervelende huurder af zonder reden**, met de gewone opzegtermijn. Daarna, of als de huurder er al eerder huurde, niet meer. Een hele woning en een kamer in een ander huis kennen geen proeftijd; een vakantiehuis valt
helemaal buiten de afdeling. -/
theorem art7_232_hospita : let h : Woonhuur := { object := voorbeeldKamer, ingegaan := Datum.nr ⟨2026, 1, 15⟩, bijVerhuurderInHuis := true }; let d := Datum.nr ⟨2026, 10, 14⟩
    h.geldt .opzeggingsgronden d = false ∧ h.geldt .overig d = true ∧ h.geldt .opzeggingsgronden (d + 1) = true ∧ Woonhuur.geldt { h with eerderGehuurd := true } .opzeggingsgronden d = true ∧
    Woonhuur.geldt { h with bijVerhuurderInHuis := false } .opzeggingsgronden d = true ∧ Woonhuur.geldt { h with object := voorbeeldHuis } .opzeggingsgronden d = true ∧ Woonhuur.geldt { h with naarAardKort := true } .overig (d + 1) = false ∧
    Woonhuur.geldt { h with object := voorbeeldKantoor } .overig d = false := by decide +kernel

/-! ## Prijs, huurprijs en servicekosten (art. 7:237 en 7:246) -/

/-- Waarvoor de huurder betaalt (art. 7:237). -/
@[artikel "7:237" 1, artikel "7:237" 2, artikel "7:237" 3, artikel "7:237" 4]
inductive Huurpost where
  /-- Het enkele gebruik van de woonruimte. -/
  | gebruik
  /-- Elektriciteit, gas of water voor het woongedeelte; `eigenMeter`: op basis van een individuele meter in dat gedeelte. -/
  | nutsvoorziening (eigenMeter : Bool)
  /-- Een andere zaak of dienst in verband met de bewoning, zoals schoonmaak of warmte uit een blokketel. -/
  | dienst
  /-- Een vergoeding voor een gegarandeerde energieprestatie, door energie besparen én opwekken. -/
  | energieprestatie (schriftelijk : Bool)
  deriving DecidableEq, Repr

/-- De soorten bedragen waarvoor afdeling 5 eigen regels heeft. -/
@[artikel "7:237" 2, artikel "7:237" 3, artikel "7:237" 4]
inductive Huurkosten where
  | huurprijs | nutsvoorzieningen | servicekosten | energieprestatievergoeding
  deriving DecidableEq, Repr

/-- Art. 7:237 lid 2–4: wat een post is; `none`: een energieprestatievergoeding die niet schriftelijk is afgesproken. Energie zonder eigen meter hoort bij de servicekosten. -/
@[artikel "7:237" 2, artikel "7:237" 3, artikel "7:237" 4]
def Huurpost.soort : Huurpost → Option Huurkosten
  | .gebruik => some .huurprijs
  | .nutsvoorziening eigenMeter => some (if eigenMeter then .nutsvoorzieningen else .servicekosten)
  | .dienst => some .servicekosten
  | .energieprestatie schriftelijk => if schriftelijk then some .energieprestatievergoeding else none

/-- Wat de huurder per maand betaalt. -/
abbrev Huurrekening := List (Huurpost × Nat)

/-- Art. 7:237 lid 1: de prijs, het geheel van de verplichtingen. -/
@[artikel "7:237" 1]
def Huurrekening.prijs (r : Huurrekening) : Nat := (r.map (·.2)).sum

/-- Het deel van één soort. -/
@[artikel "7:237" 2, artikel "7:237" 3, artikel "7:237" 4]
def Huurrekening.deel (r : Huurrekening) (s : Huurkosten) : Nat := ((r.filter (·.1.soort == some s)).map (·.2)).sum

/-- **De "huur" van € 900 op je bankafschrift is meestal niet de huurprijs.** Hier is € 650 huurprijs; alleen daarop zien de huurverhoging en de waarborgsom. Warmte van de blokverwarming is servicekosten, ook al heeft de woning een warmtemeter: de wet noemt bij de eigen meter alleen
elektriciteit, gas en water. -/
theorem art7_237_afschrift : let r : Huurrekening := [(.gebruik, 65000), (.nutsvoorziening true, 12000), (.nutsvoorziening false, 3000), (.dienst, 10000)]
    r.prijs = 90000 ∧ r.deel .huurprijs = 65000 ∧ r.deel .nutsvoorzieningen = 12000 ∧ r.deel .servicekosten = 13000 ∧ r.deel .energieprestatievergoeding = 0 := by decide

/-- **Niets op de rekening valt tussen de soorten weg**, behalve een energieprestatievergoeding zonder schriftelijke afspraak. -/
theorem art7_237_geheel (r : Huurrekening) (h : r.all (·.1 != .energieprestatie false) = true) :
    r.prijs = r.deel .huurprijs + r.deel .nutsvoorzieningen + r.deel .servicekosten + r.deel .energieprestatievergoeding := by
  have stap (p : Huurpost) (n : Nat) (xs : Huurrekening) (s : Huurkosten) : Huurrekening.deel ((p, n) :: xs) s = (if p.soort == some s then n else 0) + Huurrekening.deel xs s := by
    simp only [Huurrekening.deel, List.filter_cons]; split <;> simp
  induction r with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨p, n⟩ := x
    simp only [List.all_cons, Bool.and_eq_true] at h
    have ih := ih h.2
    have hp : Huurrekening.prijs ((p, n) :: xs) = n + Huurrekening.prijs xs := by simp [Huurrekening.prijs]
    rw [hp, stap, stap, stap, stap, ih]
    have h1 := h.1
    rcases p with _ | b | _ | b
    · simp [Huurpost.soort]; omega
    · cases b <;> simp [Huurpost.soort] <;> omega
    · simp [Huurpost.soort]; omega
    · cases b
      · simp at h1
      · simp [Huurpost.soort]; omega

/-! ## Onze Minister (art. 7:239) -/

/-- Art. 7:239: "Onze Minister" is de Minister van Binnenlandse Zaken en Koninkrijksrelaties. -/
@[artikel "7:239"]
def art7_239_onzeMinister : Ministeries.Ministerie := .binnenlandseZakenKoninkrijksrelaties

/-- **De minister uit de wet gaat weer over het wonen.** Van 2024 tot 2026 was er een apart ministerie voor volkshuisvesting en klopte art. 7:239 niet met de taakverdeling. -/
theorem art7_239_wonen : (Bronnen.Ministeries.standOp ⟨2026, 12, 30⟩).drager .volkshuisvestingEnRuimte2024 = some (.bij art7_239_onzeMinister) ∧ (Bronnen.Ministeries.standOp ⟨2025, 6, 1⟩).drager .volkshuisvestingEnRuimte2024 ≠ some (.bij art7_239_onzeMinister) := by decide +kernel

/-! ## Isolatie en een nieuwe ketel (art. 7:243) -/

/-- Een verbetering die de huurder wil (art. 7:243 lid 2). -/
@[artikel "7:243" 2]
inductive Woningverbetering where
  /-- a: isolatie van gevel, dak, ramen en andere uitwendige scheidingen. -/
  | isolatieSchil
  /-- b: isolatie van de vloer boven de kruipruimte. -/
  | isolatieKruipruimte
  /-- c: een verwarmingsketel met dit opwekkingsrendement in procenten, voor een ketel van zoveel jaar oud. -/
  | ketel (rendement leeftijdOude : Nat)
  /-- Bijvoorbeeld zonnepanelen of een warmtepomp. -/
  | anders
  deriving DecidableEq, Repr

/-- Art. 7:243 lid 2: is dit een voorziening waar de huurder om kan vragen? -/
@[artikel "7:243" 2]
def Woningverbetering.voorziening : Woningverbetering → Bool
  | .isolatieSchil | .isolatieKruipruimte => true
  | .ketel rendement leeftijd => decide (80 ≤ rendement) && decide (10 ≤ leeftijd)
  | .anders => false

/-- Art. 7:243 lid 1: kan de rechter de verhuurder verplichten de verbetering op eigen kosten aan te brengen? Alleen in een gebouw, en als de huurder een redelijke huurverhoging wil betalen. -/
@[artikel "7:243" 1]
def art7_243_verplichten (v : Verhuurobject) (w : Woningverbetering) (bereidTotVerhoging : Bool) : Bool := v.woonruimte && (match v with | .zaak .. => true | _ => false) && w.voorziening && bereidTotVerhoging

/-- Art. 7:243 lid 1, slot: hiervan kan niet ten nadele van de huurder worden afgeweken. -/
@[artikel "7:243" 1]
def art7_243_dwang : Huurdwang := .halfdwingend

/-- **De huurder kan dubbel glas afdwingen, maar geen zonnepanelen of warmtepomp**, en een nieuwe ketel pas als de oude tien jaar is. Bij een woonwagen kan hij niets afdwingen. Tekent hij dat hij van dit recht afziet, dan kan hij dat vernietigen. -/
theorem art7_243_dubbelGlas (w : Woningverbetering) : art7_243_verplichten voorbeeldHuis .isolatieSchil true = true ∧ art7_243_verplichten voorbeeldHuis .isolatieKruipruimte true = true ∧ art7_243_verplichten voorbeeldHuis .isolatieSchil false = false ∧ art7_243_verplichten voorbeeldHuis .anders true = false ∧
    art7_243_verplichten voorbeeldHuis (.ketel 80 10) true = true ∧ art7_243_verplichten voorbeeldHuis (.ketel 95 9) true = false ∧ art7_243_verplichten voorbeeldHuis (.ketel 79 20) true = false ∧ art7_243_verplichten .woonwagen w true = false ∧
    art7_243_dwang.beding true = .vernietigbaar := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, rfl, by decide⟩

end Wetgeving.BurgerlijkWetboek
