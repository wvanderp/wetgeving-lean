import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Servicekosten
import Wetgeving.Rijk.OvergangswetNieuwBurgerlijkWetboek.Titel7.Servicekosten

/-!
# Burgerlijk Wetboek Boek 7: servicekosten bij huurcontracten van vóór 2027 (art. 7:237 lid 3 en 7:259–7:261, oude tekst)

Bron: BWBR0005290, toestand 9 december 2026. <https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Art. 208ga van de Overgangswet houdt deze oude regels in stand voor elk huurcontract van vóór 1 januari 2027, zolang het loopt (`art208ga_nieuwRecht`). Zij kenden naast de servicekosten een aparte soort: kosten voor nutsvoorzieningen met een individuele meter.
-/

namespace Wetgeving.BurgerlijkWetboek

open OvergangswetNieuwBurgerlijkWetboek (art208ga_nieuwRecht)

/-- Art. 7:237 lid 2–4 tot en met 2026: wat een post is. Energie met een eigen meter was een eigen soort, en elke andere zaak of dienst "in verband met de bewoning" was servicekosten, ook als het Besluit servicekosten haar niet noemde. -/
@[artikel "7:237" 2, artikel "7:237" 3, artikel "7:237" 4]
def Huurpost.soort2026 : Huurpost → Option Huurkosten
  | .nutsvoorziening eigenMeter => some (if eigenMeter then .nutsvoorzieningen else .servicekosten)
  | .dienst _ => some .servicekosten
  | p => p.soort

/-- Art. 7:237 en art. 208ga Overgangswet: wat de post is bij een huurcontract van deze dag. -/
@[artikel "7:237" 3]
def Huurpost.soortBij (gesloten : Dag) (p : Huurpost) : Option Huurkosten := if art208ga_nieuwRecht gesloten .begrip then p.soort else p.soort2026

/-- **Dezelfde gasrekening is bij een contract van 31 december 2026 geen servicekosten en bij een contract van een dag later wel.** Een dienst die niet op de lijst staat, telt alleen bij het oude contract mee. -/
theorem huurpost2027 : let oud := Datum.nr ⟨2026, 12, 31⟩; let gas := Huurpost.nutsvoorziening true; let extra := Huurpost.dienst .andere
    gas.soortBij oud = some .nutsvoorzieningen ∧ gas.soortBij (oud + 1) = some .servicekosten ∧ extra.soortBij oud = some .servicekosten ∧ extra.soortBij (oud + 1) = none ∧ (Huurpost.nutsvoorziening false).soort2026 = some .servicekosten := by decide +kernel

/-- **Bij een oud contract viel geen enkele dienst tussen de soorten weg**; alleen een energieprestatievergoeding zonder schriftelijke afspraak heeft geen soort. -/
theorem art7_237_geheel2026 (r : Huurrekening) (h : r.all (·.1 != .energieprestatie false) = true) :
    r.prijs = r.deel .huurprijs Huurpost.soort2026 + r.deel .nutsvoorzieningen Huurpost.soort2026 + r.deel .servicekosten Huurpost.soort2026 + r.deel .energieprestatievergoeding Huurpost.soort2026 := by
  apply art7_237_geheel
  rw [List.all_eq_true] at h ⊢
  intro x hx
  have := h x hx
  rcases x with ⟨_ | b | _ | b, n⟩
  · rfl
  · rfl
  · rfl
  · cases b <;> first | rfl | simp at this

/-- **Warmte met een eigen meter hoorde al bij de servicekosten**: de wet noemde bij de eigen meter alleen elektriciteit, gas en water. -/
theorem art7_237_afschrift2026 : let r : Huurrekening := [(.gebruik, 65000), (.nutsvoorziening true, 12000), (.nutsvoorziening false, 3000), (.dienst .warmteEnKoude, 10000)]
    let d := (r.deel · Huurpost.soort2026)
    d .huurprijs = 65000 ∧ d .nutsvoorzieningen = 12000 ∧ d .servicekosten = 13000 ∧ d .energieprestatievergoeding = 0 := by decide

/-- Art. 7:259 lid 1 tot en met 2026: de betalingsverplichting voor een kostensoort: het afgesproken bedrag. Zonder afspraak bij een eigen meter het wettelijke tarief of een redelijke vergoeding (`redelijk`), en bij servicekosten het bedrag uit de ministeriële regeling (niet in Lean). -/
@[artikel "7:259" 1]
def art7_259_verschuldigd2026 (soort : Huurkosten) (afgesproken : Option Nat) (redelijk ministerieel : Nat) : Nat := afgesproken.getD (if soort == .servicekosten then ministerieel else redelijk)

/-- **Bij een oud contract gaat een afspraak over de servicekosten voor, bij een nieuw contract telt zij niet.** Zonder afspraak bepaalde de minister het bedrag; nu is het wat het voorschrift zegt of wat redelijk is. -/
theorem art7_259_afspraakVervalt (a r m : Nat) (s : Huurkosten) : art7_259_verschuldigd2026 s (some a) r m = a ∧ art7_259_verschuldigd2026 .servicekosten none r m = m ∧ art7_259_verschuldigd2026 .nutsvoorzieningen none r m = r ∧ art7_259_verschuldigd none r none = r := ⟨rfl, rfl, rfl, rfl⟩

/-- Art. 7:260 lid 1 tot en met 2026: waarover de huurcommissie kon beslissen: servicekosten, en energie met een eigen meter. -/
@[artikel "7:260" 1]
def Huurpost.valtOnderGeschil2026 (p : Huurpost) : Bool := p.soort2026 == some .servicekosten || p.soort2026 == some .nutsvoorzieningen

/-- **Over een dienst die niet op de lijst staat, kan alleen de huurder met een oud contract naar de huurcommissie.** Gas en servicekosten samen kon ook toen al. -/
theorem art7_260_oudContract : let extra := Huurpost.dienst .andere; let gas := Huurpost.nutsvoorziening true
    Servicekostenverzoek.ontvankelijk { tijdvakken := [(extra, [12])] } Huurpost.valtOnderGeschil2026 = true ∧ Servicekostenverzoek.ontvankelijk { tijdvakken := [(extra, [12])] } = false ∧
    Servicekostenverzoek.ontvankelijk { tijdvakken := [(extra, [12]), (gas, [12])] } Huurpost.valtOnderGeschil2026 = true ∧ Servicekostenverzoek.ontvankelijk { tijdvakken := [(.gebruik, [12])] } Huurpost.valtOnderGeschil2026 = false := by decide

/-- Art. 7:261 lid 1 en 3: gaat de regel over het voorschot voor deze post? Lid 1 (verhogen) en lid 3 (verlagen) gingen tot en met 2026 alleen over energie met een eigen meter, en gaan nu over servicekosten. Art. 208ga noemt alleen lid 1, dus bij een oud contract geldt voor lid 3 al de nieuwe tekst, met het oude begrip servicekosten. -/
@[artikel "7:261" 1, artikel "7:261" 3]
def Huurpost.voorschotregel (p : Huurpost) (gesloten : Dag) (verlagen : Bool) : Bool :=
  p.soortBij gesloten == some (if art208ga_nieuwRecht gesloten (if verlagen then .voorschotVerlagen else .voorschotVerhogen) then .servicekosten else .nutsvoorzieningen)

/-- **Wie een oud contract heeft, kan een te hoog voorschot voor gas via de eigen meter niet meer laten verlagen**: lid 3 spreekt alleen nog van servicekosten, en bij dat contract is het gas dat niet. Verhogen is dan nog wel aan lid 1 gebonden. Waarschijnlijk is lid 3 in art. 208ga vergeten. Een voorschot voor meubels kan
nu wel omlaag. -/
theorem art7_261_lid3_vergeten : let oud := Datum.nr ⟨2026, 12, 31⟩; let gas := Huurpost.nutsvoorziening true; let meubels := Huurpost.dienst .roerendeZaken
    gas.voorschotregel oud true = false ∧ gas.voorschotregel oud false = true ∧ gas.voorschotregel (oud + 1) true = true ∧ gas.voorschotregel (oud + 1) false = true ∧
    meubels.voorschotregel oud true = true ∧ meubels.voorschotregel oud false = false ∧ meubels.voorschotregel (oud + 1) false = true := by decide +kernel

end Wetgeving.BurgerlijkWetboek
