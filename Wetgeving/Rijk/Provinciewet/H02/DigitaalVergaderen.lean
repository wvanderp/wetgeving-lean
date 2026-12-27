import Basis.VerkeerdeVerwijzing
import Basis.Looptijd
import Wetgeving.Rijk.Provinciewet.H02.Vergadering

/-!
# Provinciewet, art. 19a en het nieuwe art. 20: digitaal vergaderen vanaf 1 januari 2027

Bron: Wet digitaal vergaderen decentrale overheden, art. II (Stb. 2026, 409); inwerkingtreding op 1 januari 2027 (Stb. 2026, 475).
<https://zoek.officielebekendmakingen.nl/stb-2026-409.html>

**Dit geldt nog niet.** Het Basiswettenbestand toont art. 19a nog niet in de Provinciewet. Zodra het geldt, wordt art. 20 lid 2 en 3 vernummerd tot lid 3 en 4;
hier hebben zij de nieuwe nummers.
-/

namespace Wetgeving.Provinciewet

/-- De dag waarop art. 19a, het nieuwe art. 20 en de wijzigingen van art. 29, 80 en 81 in werking treden. -/
@[artikel "19a"]
def art19a_inwerking : Datum := ⟨2027, 1, 1⟩

/-- Wat een digitale vergadering niet kan behandelen (art. 19a lid 4), en al het andere. -/
@[artikel "19a" 4]
inductive Art19a_Onderwerp where
  /-- a: benoeming, herbenoeming of ontslag van de commissaris (art. 61–61b). -/
  | commissarisbenoeming
  /-- b: de eed of belofte van art. 14, 40a, 64, 79g en 79t. -/
  | eedOfBelofte
  /-- c: de eerste vergadering in nieuwe samenstelling (art. 18). -/
  | eersteVergadering
  | ander
  deriving DecidableEq, Repr

/-- Een digitale vergadering van provinciale staten (art. 19a). Tijden in uren vanaf een vast begin. -/
@[artikel "19a"]
structure DigitaleVergadering where
  /-- Lid 1: bijzondere omstandigheden verhinderen in ernstige mate een fysieke vergadering. -/
  fysiekVerhinderd : Bool
  /-- Lid 1: een zwaarwegend openbaar belang verzet zich tegen uitstel. -/
  nietUitTeStellen : Bool
  /-- Lid 2: wanneer openbaar is gemaakt dat de vergadering digitaal is. -/
  aangekondigd : Nat
  aanvang : Nat
  /-- Lid 3: het publiek kan gelijktijdig in beeld en geluid meekijken. -/
  teVolgen : Bool
  onderwerpen : List Art19a_Onderwerp
  deriving DecidableEq, Repr

/-- Art. 19a lid 1–4: voldoet de vergadering aan de eisen? De aankondiging komt uiterlijk zes uur vooraf. -/
@[artikel "19a" 1, artikel "19a" 2, artikel "19a" 3, artikel "19a" 4]
def DigitaleVergadering.voldoet (v : DigitaleVergadering) : Bool :=
  v.fysiekVerhinderd && v.nietUitTeStellen && decide (v.aangekondigd + 6 ≤ v.aanvang) && v.teVolgen && v.onderwerpen.all (· == .ander)

/-- Mogen provinciale staten op deze dag zo vergaderen? -/
@[artikel "19a" 1]
def DigitaleVergadering.toegestaan (v : DigitaleVergadering) (op : Datum) : Bool := decide (art19a_inwerking.nr ≤ op.nr) && v.voldoet

/-- **Provinciale staten kunnen nu nog niet digitaal vergaderen**; vanaf 1 januari 2027 beslissen alleen de eisen van het artikel. -/
theorem art19a_nogNiet (v : DigitaleVergadering) : v.toegestaan peildatum = false ∧ v.toegestaan ⟨2026, 12, 31⟩ = false ∧ v.toegestaan ⟨2027, 1, 1⟩ = v.voldoet := by
  have h1 : decide (art19a_inwerking.nr ≤ peildatum.nr) = false := by decide +kernel
  have h2 : decide (art19a_inwerking.nr ≤ (⟨2026, 12, 31⟩ : Datum).nr) = false := by decide +kernel
  have h3 : decide (art19a_inwerking.nr ≤ (⟨2027, 1, 1⟩ : Datum).nr) = true := by decide +kernel
  simp only [DigitaleVergadering.toegestaan, h1, h2, h3, Bool.false_and, Bool.true_and, and_self]

/-- Elke eis telt, en elk van de drie uitgezonderde onderwerpen houdt de vergadering tegen. -/
theorem art19a_elkeEis (f n t : Bool) : (DigitaleVergadering.mk f n 10 16 t []).voldoet = (f && n && t) ∧ (DigitaleVergadering.mk true true 10 15 true []).voldoet = false ∧
    [Art19a_Onderwerp.commissarisbenoeming, .eedOfBelofte, .eersteVergadering, .ander].map (fun o => (DigitaleVergadering.mk true true 0 6 true [.ander, o]).voldoet) =
      [false, false, false, true] := by cases f <;> cases n <;> cases t <;> decide

/-- Wie digitaal is aangesloten bij de opening (art. 20 lid 2, nieuw). -/
@[artikel "20" 2]
structure DigitaleOpening where
  /-- Onder a: ieder lid, de voorzitter en de griffier hebben toegang. -/
  allenToegang : Bool
  zitting : Nat
  /-- Onder b: leden die via een eigen apparaat deelnemen. -/
  deelnemend : Nat
  /-- Onder b: ook de voorzitter en de griffier nemen zo deel. -/
  voorzitterEnGriffier : Bool
  /-- Onder c: de leden zijn herkenbaar in beeld en geluid. -/
  herkenbaar : Bool
  deriving DecidableEq, Repr

/-- Art. 20 lid 2 en 4 (nieuw): mag de vergadering worden geopend en dit onderwerp worden behandeld? In de opnieuw belegde vergadering vervalt onderdeel b voor
de onderwerpen van de eerste; toegang en herkenbaarheid blijven nodig. -/
@[artikel "20" 2, artikel "20" 3]
def DigitaleOpening.magBehandelen (o : DigitaleOpening) (tweedeVergadering onderwerpVanEerste : Bool) : Bool :=
  o.allenToegang && o.herkenbaar && ((tweedeVergadering && onderwerpVanEerste) || (art20_quorum o.zitting o.deelnemend && o.voorzitterEnGriffier))

/-- Zonder herkenbaar beeld gaat het nooit door, ook niet de tweede keer. **Heeft één lid geen toegang, dan kunnen de staten niet beginnen.** -/
theorem digitaleOpening_elkeEis (a v h : Bool) : (DigitaleOpening.mk a 39 20 v h).magBehandelen false false = (a && h && v) ∧ (DigitaleOpening.mk a 39 19 true h).magBehandelen false true = false ∧
    (DigitaleOpening.mk a 39 1 v h).magBehandelen true true = (a && h) ∧ (DigitaleOpening.mk true 39 19 true true).magBehandelen true false = false := by
  cases a <;> cases v <;> cases h <;> decide

/-- Art. 19a lid 3: art. 23 lid 2 en 3 gelden niet, dus een digitale vergadering kan niet besloten worden en er ontstaat geen geheimhouding van rechtswege. -/
@[artikel "19a" 3]
def vergaderingBesloten (digitaal deurenDicht statenBeslissen : Bool) : Bool := !digitaal && art23_besloten deurenDicht statenBeslissen

/-- **Digitaal kunnen provinciale staten niets geheims bespreken.** -/
theorem art19a_nietsGeheim (d s o : Bool) : art23_lid4_geheimhouding (vergaderingBesloten true d s) o = false ∧ vergaderingBesloten false d s = art23_besloten d s := by
  simp [vergaderingBesloten, art23_lid4_geheimhouding]

/-- De artikelen over de vergadering die art. 80 lid 5 vanaf 2027 op een statencommissie van toepassing verklaart: "19 en 19b en 21 tot en met 23". -/
@[artikel "80" 5]
def art80_lid5_vanaf2027 : List String := ["19", "19b", "21", "22", "23"]

/-- **Een statencommissie kan ook na 2027 niet digitaal vergaderen, als men het leest zoals het er staat.** Art. 80 lid 5 noemt art. 19b, dat niet bestaat, in plaats
van art. 19a. Het Staatsblad heeft de fout alleen in de Provinciewet: art. 82 lid 5 Gemeentewet noemt wel art. 19a. -/
@[verkeerdeVerwijzing in "80" lid 5, staat "19b", bedoeld "19a" vanaf "2027-01-01"]
theorem art80_lid5_19b : "19a" ∉ art80_lid5_vanaf2027 ∧ "19b" ∈ art80_lid5_vanaf2027 := by decide

end Wetgeving.Provinciewet
