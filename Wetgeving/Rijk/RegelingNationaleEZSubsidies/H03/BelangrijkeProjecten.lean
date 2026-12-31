import Basis.Verwijzing
import Basis.VerkeerdeVerwijzing
import Basis.Looptijd

/-!
# Regeling nationale EZ-, LVVN- en KGG-subsidies, titel 3.27: Important Projects of Common European Interest (IPCEI)

Bron: BWBR0035474, toestand 31 december 2026. <https://wetten.overheid.nl/BWBR0035474/2026-12-31>

Subsidie voor het Nederlandse deel van grote Europese projecten in halfgeleiders en kunstmatige intelligentie. Bedragen zijn hele euro's,
percentages hele procenten.

Keuzes:
* Art. 3.27.8 lid 2 geeft punten "per het toepasselijke onderdeel of subonderdeel", lid 3 vermenigvuldigt "per onderdeel". Wij rekenen met één
  score van 1 tot en met 10 per onderdeel. Andere lezing: elk subonderdeel krijgt een score en telt afzonderlijk mee.
* Of een project past bij de Europese doelen en hoe goed het plan is, is een oordeel.
-/

namespace Wetgeving.RegelingNationaleEZSubsidies

open Wetgeving.Kalender

/-- Art. 3.27.2 lid 1: de drie deelgebieden. -/
@[artikel "3.27.2" 1]
inductive Deelgebied where
  /-- a: algemene en pre-commerciële ontwikkeling van geavanceerde halfgeleidertechnologieën. -/
  | halfgeleidersAlgemeen
  /-- b: onderzoek en ontwikkeling van geavanceerde halfgeleidertechnologieën. -/
  | halfgeleidersOnderzoek
  /-- c: onderzoek en ontwikkeling van kunstmatige-intelligentietechnologieën. -/
  | kunstmatigeIntelligentie
  deriving DecidableEq, Repr

/-- Art. 3.27.2 lid 2 onder b: de activiteiten van een onderneming die geen directe partner is, onder 1° tot en met 7°. -/
@[artikel "3.27.2" 2]
inductive Activiteit where
  | industrieelOnderzoek | experimenteleOntwikkeling | haalbaarheidsstudie
  | onderzoeksinfrastructuur
  /-- 5°: onderzoeksinfrastructuur voor de activiteiten onder 1° tot en met 3° in het project zelf. -/
  | onderzoeksinfrastructuurVoorProject
  | testinfrastructuur
  /-- 7°: alleen een middelgrote of kleine onderneming. -/
  | uitbreidingsinvestering
  deriving DecidableEq, Repr

/-- Art. 3.27.2 lid 1 onder b en c: welke economische activiteit bij welk deelgebied kan. Onderdeel a kent alleen directe partners. -/
@[artikel "3.27.2" 1]
def art3_27_2_lid1_toegestaan : Deelgebied → Activiteit → Bool
  | .halfgeleidersAlgemeen, _ => false
  | .halfgeleidersOnderzoek, a => a != .onderzoeksinfrastructuurVoorProject && a != .testinfrastructuur
  | .kunstmatigeIntelligentie, a => a != .onderzoeksinfrastructuur && a != .uitbreidingsinvestering

/-- Alleen onderzoek, ontwikkeling en een haalbaarheidsstudie zijn op beide onderzoeksgebieden subsidiabel; elke vorm van bouwen of uitbreiden
maar op één. -/
theorem art3_27_2_beide (a : Activiteit) :
    (art3_27_2_lid1_toegestaan .halfgeleidersOnderzoek a && art3_27_2_lid1_toegestaan .kunstmatigeIntelligentie a) = true ↔
      a = .industrieelOnderzoek ∨ a = .experimenteleOntwikkeling ∨ a = .haalbaarheidsstudie := by cases a <;> decide

/-! ## Hoogte van de subsidie (art. 3.27.3) -/

inductive Omvang where
  | groot | middelgroot | klein
  deriving DecidableEq, Repr

/-- Art. 3.27.3 lid 1 onder b: het basispercentage van de subsidiabele kosten. Een grote onderneming krijgt niets voor uitbreiding. -/
@[artikel "3.27.3" 1]
def art3_27_3_lid1_basis (a : Activiteit) (o : Omvang) : Nat :=
  match a with
  | .industrieelOnderzoek | .haalbaarheidsstudie | .onderzoeksinfrastructuur | .onderzoeksinfrastructuurVoorProject => 50
  | .experimenteleOntwikkeling | .testinfrastructuur => 25
  | .uitbreidingsinvestering => match o with | .groot => 0 | .middelgroot => 10 | .klein => 20

/-- Art. 3.27.3 lid 2 onder a en b: de verhoging voor een middelgrote of kleine onderneming. -/
@[artikel "3.27.3" 2]
def art3_27_3_lid2_omvang (a : Activiteit) (o : Omvang) : Nat :=
  match a with
  | .industrieelOnderzoek | .experimenteleOntwikkeling | .haalbaarheidsstudie | .testinfrastructuur =>
    match o with | .groot => 0 | .middelgroot => 10 | .klein => 20
  | _ => 0

/-- Art. 3.27.3 lid 2 onder c en d: 10 punten extra als is voldaan aan een van de voorwaarden uit de algemene groepsvrijstellingsverordening. -/
@[artikel "3.27.3" 2]
def art3_27_3_lid2_voorwaarde (a : Activiteit) (voldaan : Bool) : Nat :=
  match a with
  | .industrieelOnderzoek | .experimenteleOntwikkeling | .testinfrastructuur => if voldaan then 10 else 0
  | _ => 0

/-- Art. 3.27.3 lid 1 en 2: het percentage van de subsidiabele kosten. -/
@[artikel "3.27.3" 1, artikel "3.27.3" 2]
def art3_27_3_percentage (a : Activiteit) (o : Omvang) (voldaan : Bool) : Nat :=
  art3_27_3_lid1_basis a o + art3_27_3_lid2_omvang a o + art3_27_3_lid2_voorwaarde a voldaan

/-- **Er moet altijd eigen geld bij: nooit meer dan 80%.** Dat hoogste percentage krijgt alleen een kleine onderneming voor industrieel
onderzoek dat aan een extra voorwaarde voldoet. -/
theorem art3_27_3_hoogstens80 (a : Activiteit) (o : Omvang) (v : Bool) :
    art3_27_3_percentage a o v ≤ 80 ∧
      (art3_27_3_percentage a o v = 80 ↔ a = .industrieelOnderzoek ∧ o = .klein ∧ v = true) := by
  cases a <;> cases o <;> cases v <;> decide

/-- Voor onderzoeksinfrastructuur maakt de omvang van de onderneming niets uit. -/
theorem art3_27_3_infrastructuur (a : Activiteit) (h : a = .onderzoeksinfrastructuur ∨ a = .onderzoeksinfrastructuurVoorProject)
    (o : Omvang) (v : Bool) : art3_27_3_percentage a o v = 50 := by rcases h with h | h <;> subst h <;> cases o <;> cases v <;> rfl

/-- Art. 3.27.3 lid 1 onder c: niet-economisch onderzoek door een onderzoeksorganisatie. -/
@[artikel "3.27.3" 1]
def art3_27_3_onderzoeksorganisatie : Nat := 80

/-- Een onderzoeksorganisatie krijgt altijd wat voor een onderneming het hoogst haalbare is. -/
theorem art3_27_3_organisatieMeest (a : Activiteit) (o : Omvang) (v : Bool) :
    art3_27_3_percentage a o v ≤ art3_27_3_onderzoeksorganisatie := (art3_27_3_hoogstens80 a o v).1

/-- Art. 3.27.3 lid 3 onder b: het maximum per aanvrager in een project, per soort activiteit. -/
@[artikel "3.27.3" 3]
def art3_27_3_lid3_maximum : Activiteit → Deelgebied → Nat
  | .industrieelOnderzoek, _ | .experimenteleOntwikkeling, _ => 15000000
  | .haalbaarheidsstudie, _ | .uitbreidingsinvestering, _ | .testinfrastructuur, _ => 7500000
  | .onderzoeksinfrastructuur, g | .onderzoeksinfrastructuurVoorProject, g => if g = .kunstmatigeIntelligentie then 7500000 else 15000000

/-- Art. 3.27.3 lid 4: het maximum van alles samen. Bij onderdeel a per aanvrager, bij b en c per project. -/
@[artikel "3.27.3" 4]
def art3_27_3_lid4_maximum : Deelgebied → Nat
  | .halfgeleidersAlgemeen => 50000000
  | .halfgeleidersOnderzoek => 15000000
  | .kunstmatigeIntelligentie => 60000000

/-- De subsidie voor één activiteit van één aanvrager, met de maxima van lid 3 en 4. -/
@[artikel "3.27.3" 3, artikel "3.27.3" 4]
def art3_27_3_subsidie (g : Deelgebied) (a : Activiteit) (o : Omvang) (voldaan : Bool) (kosten : Nat) : Nat :=
  min (kosten * art3_27_3_percentage a o voldaan / 100) (min (art3_27_3_lid3_maximum a g) (art3_27_3_lid4_maximum g))

/-- **Bij halfgeleideronderzoek kan één aanvrager het hele projectmaximum opmaken; bij kunstmatige intelligentie zijn er vier nodig.** -/
theorem art3_27_3_aanvragersNodig :
    art3_27_3_lid4_maximum .halfgeleidersOnderzoek = art3_27_3_lid3_maximum .industrieelOnderzoek .halfgeleidersOnderzoek ∧
      art3_27_3_lid4_maximum .kunstmatigeIntelligentie = 4 * art3_27_3_lid3_maximum .industrieelOnderzoek .kunstmatigeIntelligentie := by decide

/-! ## Afwijzen en rangschikken (art. 3.27.5, 3.27.7 en 3.27.8) -/

/-- Wat over een aanvraag bekend is. -/
@[artikel "3.27.7"]
structure Aanvraag where
  deelgebied : Deelgebied
  kosten : Nat
  /-- De te verlenen subsidie van de aanvrager die het minst krijgt. -/
  laagsteSubsidie : Nat
  /-- Het project wordt uitgevoerd in een Nederlands samenwerkingsverband. -/
  samenwerkingsverband : Bool
  /-- Het deel van de kosten dat een deelnemende onderzoeksorganisatie maakt, in euro's. -/
  kostenOnderzoeksorganisatie : Nat := 0
  /-- De dag waarop het voorlopige projectvoorstel is ingediend, voor 17.00 uur. -/
  voorstel : Option Datum
  /-- De punten voor de onderdelen a, b, c en d, en bij kunstmatige intelligentie e. -/
  punten : List Nat
  deriving DecidableEq, Repr

/-- Art. 3.27.7 lid 2, telkens onder 1°: de laatste dag voor het voorlopige projectvoorstel. -/
@[artikel "3.27.7" 2]
def art3_27_7_voorstelUiterlijk : Deelgebied → Datum
  | .halfgeleidersAlgemeen | .halfgeleidersOnderzoek => ⟨2026, 2, 2⟩
  | .kunstmatigeIntelligentie => ⟨2026, 3, 25⟩

/-- Art. 3.27.7 lid 1 onder c: maakt de onderzoeksorganisatie in een samenwerkingsverband meer dan 65% van de kosten? -/
@[artikel "3.27.7" 1]
def art3_27_7_lid1_onevenwichtig (a : Aanvraag) : Bool := a.samenwerkingsverband && decide (65 * a.kosten < 100 * a.kostenOnderzoeksorganisatie)

/-- Art. 3.27.7 lid 2: is de laagste subsidie te klein? Bij kunstmatige intelligentie geldt de grens alleen in een samenwerkingsverband. -/
@[artikel "3.27.7" 2]
def art3_27_7_teKlein (a : Aanvraag) : Bool :=
  (a.deelgebied != .kunstmatigeIntelligentie || a.samenwerkingsverband) && decide (a.laagsteSubsidie < 125000)

/-- Art. 3.27.8 lid 1: het aantal onderdelen dat een score krijgt: a tot en met d, en bij kunstmatige intelligentie ook e. -/
@[artikel "3.27.8" 1]
def art3_27_8_onderdelen : Deelgebied → Nat
  | .kunstmatigeIntelligentie => 5
  | _ => 4

/-- Art. 3.27.8 lid 2: een geldige beoordeling: voor elk onderdeel een score van 1 tot en met 10. -/
@[artikel "3.27.8" 2]
def Aanvraag.geldigBeoordeeld (a : Aanvraag) : Bool :=
  a.punten.length == art3_27_8_onderdelen a.deelgebied && a.punten.all fun p => decide (1 ≤ p) && decide (p ≤ 10)

/-- Art. 3.27.7 lid 1 en 2: de rekenbare gronden om af te wijzen. De gronden die een oordeel vragen of alleen voor directe partners gelden,
staan er niet in. -/
@[artikel "3.27.7" 1, artikel "3.27.7" 2]
def art3_27_7_afwijzen (a : Aanvraag) : Bool :=
  art3_27_7_lid1_onevenwichtig a || !a.voorstel.any (fun d => decide (d.nr ≤ (art3_27_7_voorstelUiterlijk a.deelgebied).nr)) ||
    decide (a.kosten < 5000000) || art3_27_7_teKlein a || a.punten.any (· < 6)

/-- **Eén onvoldoende is genoeg voor afwijzing**, hoe hoog de andere punten ook zijn. -/
theorem art3_27_7_eenOnvoldoende (a : Aanvraag) (p : Nat) (hp : p ∈ a.punten) (h : p < 6) : art3_27_7_afwijzen a = true := by
  have : a.punten.any (· < 6) = true := List.any_eq_true.2 ⟨p, hp, by simpa using h⟩
  simp [art3_27_7_afwijzen, this]

/-- **De titel loopt tot 2031, maar er kan niemand meer bij.** Wie geen voorstel had ingediend voor de dagen in februari en maart 2026, wordt
afgewezen. De verlenging helpt dus alleen projecten die toen al waren aangemeld. -/
theorem art3_27_7_geenNieuwkomers (a : Aanvraag) (h : ∀ d, a.voorstel = some d → Datum.nr ⟨2026, 12, 22⟩ ≤ d.nr) :
    art3_27_7_afwijzen a = true := by
  have hg : ∀ g, (art3_27_7_voorstelUiterlijk g).nr < Datum.nr ⟨2026, 12, 22⟩ := by intro g; cases g <;> decide +kernel
  cases hv : a.voorstel with
  | none => simp [art3_27_7_afwijzen, hv]
  | some d => simp [art3_27_7_afwijzen, hv, Nat.not_le.2 (Nat.lt_of_lt_of_le (hg a.deelgebied) (h d hv))]

/-- Art. 3.27.8 lid 3: de rangschikkingsscore. Bij halfgeleiders telt onderdeel a vier keer en elk ander onderdeel twee keer; bij kunstmatige
intelligentie telt alles één keer. -/
@[artikel "3.27.8" 3]
def art3_27_8_score (g : Deelgebied) (punten : List Nat) : Nat :=
  match g, punten with
  | .kunstmatigeIntelligentie, ps => ps.sum
  | _, [] => 0
  | _, a :: rest => 4 * a + 2 * rest.sum

private theorem vierVormen (l : List Nat) (h : l.length = 4) : ∃ a b c d, l = [a, b, c, d] := by
  match l, h with
  | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩

/-- **Bij halfgeleiders weegt de bijdrage aan de Europese doelen even zwaar als twee andere onderdelen samen.** De hoogste score is er 100 en
wie niet is afgewezen, heeft er ten minste 60. -/
theorem art3_27_8_halfgeleiders (a : Aanvraag) (hg : a.deelgebied ≠ .kunstmatigeIntelligentie) (hb : a.geldigBeoordeeld = true)
    (h : art3_27_7_afwijzen a = false) :
    60 ≤ art3_27_8_score a.deelgebied a.punten ∧ art3_27_8_score a.deelgebied a.punten ≤ 100 := by
  have ho : art3_27_8_onderdelen a.deelgebied = 4 := by cases hd : a.deelgebied <;> simp_all [art3_27_8_onderdelen]
  simp only [Aanvraag.geldigBeoordeeld, ho, Bool.and_eq_true, beq_iff_eq] at hb
  obtain ⟨w, x, y, z, hp⟩ := vierVormen _ hb.1
  have h6 : a.punten.any (· < 6) = false := by simp only [art3_27_7_afwijzen, Bool.or_eq_false_iff] at h; exact h.2
  have h10 := hb.2
  rw [hp] at h6 h10
  simp at h6 h10
  have hs : art3_27_8_score a.deelgebied a.punten = 4 * w + 2 * (x + (y + z)) := by
    rw [hp]; cases hd : a.deelgebied <;> simp_all [art3_27_8_score]
  rw [hs]; omega

/-- Een AI-project haalt hooguit 50 punten, een halfgeleiderproject 100. De scores van de twee gebieden zijn dus niet met elkaar te
vergelijken; art. 3.27.5 zegt niet dat er voor elk gebied een eigen plafond is. -/
theorem art3_27_8_schaal :
    art3_27_8_score .kunstmatigeIntelligentie [10, 10, 10, 10, 10] = 50 ∧ art3_27_8_score .halfgeleidersOnderzoek [10, 10, 10, 10] = 100 := by
  decide

/-! ## Termijnen (art. 3.27.6 en 3.27.15) -/

/-- Art. 3.27.6 lid 1: starten binnen zes maanden na de verlening. -/
@[artikel "3.27.6" 1]
def art3_27_6_startUiterlijk (verleend : Dag) : Dag := maandenLater verleend 6

/-- Art. 3.27.6 lid 2: de realisatietermijn in jaren. -/
@[artikel "3.27.6" 2]
def art3_27_6_jaren : Deelgebied → Nat
  | .kunstmatigeIntelligentie => 4
  | _ => 7

/-- Art. 3.27.15: de titel vervalt met ingang van 23 december 2031, en blijft gelden voor subsidies die voor die datum zijn verleend. -/
@[artikel "3.27.15"]
def art3_27_15_vantoepassing (verleend dag : Dag) : Bool :=
  decide (dag < Datum.nr ⟨2031, 12, 23⟩) || decide (verleend < Datum.nr ⟨2031, 12, 23⟩)

/-- Tot 22 december 2026 stond in art. 3.27.15 een vroegere dag: 23 december 2026. -/
def art3_27_15_oudeVervaldag : Datum := ⟨2026, 12, 23⟩

/-- **De verlenging kwam één dag voor het vervallen.** Zonder haar kon er vanaf 23 december 2026 niets meer worden verleend; nu nog vijf jaar. -/
theorem art3_27_15_netOpTijd :
    Datum.nr ⟨2026, 12, 22⟩ + 1 = art3_27_15_oudeVervaldag.nr ∧
      jarenLater art3_27_15_oudeVervaldag.nr 5 = Datum.nr ⟨2031, 12, 23⟩ ∧
      art3_27_15_vantoepassing art3_27_15_oudeVervaldag.nr art3_27_15_oudeVervaldag.nr = true := by decide +kernel

/-- Een subsidie van de laatste dag, 22 december 2031, kan bij halfgeleiders doorlopen tot eind 2038. De titel blijft daarop van toepassing. -/
theorem art3_27_15_naloop :
    let verleend := Datum.nr ⟨2031, 12, 22⟩
    datumVan (jarenLater verleend (art3_27_6_jaren .halfgeleidersOnderzoek)) = ⟨2038, 12, 22⟩ ∧
      datumVan (art3_27_6_startUiterlijk verleend) = ⟨2032, 6, 22⟩ ∧
      art3_27_15_vantoepassing verleend (jarenLater verleend 7) = true ∧
      art3_27_15_vantoepassing (verleend + 1) (jarenLater verleend 7) = false := by decide +kernel

/-! ## Intellectuele eigendom (art. 3.27.9) -/

/-- Art. 3.27.9 lid 1 onder c, 1° tot en met 3°: drie manieren om met de rechten van een onderzoeksorganisatie om te gaan; één is genoeg ("of"). -/
@[artikel "3.27.9" 1]
structure Rechtenregeling where
  /-- 1°: resultaten zonder rechten ruim verspreid, en de rechten geheel voor de organisatie. -/
  verspreidEnEigen : Bool
  /-- 2°: verdeling als passende afspiegeling van ieders bijdrage. -/
  evenredigVerdeeld : Bool
  /-- 3°: een vergoeding tegen de marktprijs. -/
  marktprijs : Bool
  deriving DecidableEq, Repr

@[artikel "3.27.9" 1]
def Rechtenregeling.inOrde (r : Rechtenregeling) : Bool := r.verspreidEnEigen || r.evenredigVerdeeld || r.marktprijs

/-- Art. 3.27.9 lid 2: de bijdrage van de ondernemingen kan van de marktprijs af.

De leden 2 en 3 noemen "subonderdeel 4°", maar lid 1 onder c heeft er drie; de vergoeding staat onder 3°. -/
@[artikel "3.27.9" 2]
def art3_27_9_lid2_teBetalen (marktprijs bijdrage : Nat) : Nat := marktprijs - bijdrage

verkeerdeVerwijzing in "3.27.9" lid 2, staat "3.27.9" lid 1 onder "4°", bedoeld "3.27.9" lid 1 onder "3°",
  omdat "lid 1 onder c heeft maar drie subonderdelen"
verkeerdeVerwijzing in "3.27.9" lid 3, staat "3.27.9" lid 1 onder "4°", bedoeld "3.27.9" lid 1 onder "3°",
  omdat "lid 1 onder c heeft maar drie subonderdelen"

/-- Droegen de ondernemingen al meer bij dan de rechten waard zijn, dan betalen zij niets meer, en de regeling is dan nog steeds in orde. -/
theorem art3_27_9_alBetaald (r : Rechtenregeling) (h : r.marktprijs = true) (prijs bijdrage : Nat) (hb : prijs ≤ bijdrage) :
    r.inOrde = true ∧ art3_27_9_lid2_teBetalen prijs bijdrage = 0 := by
  simp [Rechtenregeling.inOrde, art3_27_9_lid2_teBetalen, h, Nat.sub_eq_zero_of_le hb]

/-- Art. 3.27.10 lid 3: voorrang op een gebouwde onderzoeksinfrastructuur: ten minste 10% meebetaald, evenredig en openbaar. -/
@[artikel "3.27.10" 3]
def art3_27_10_lid3_voorrang (investering bijdrage : Nat) (evenredig openbaar : Bool) : Bool :=
  decide (investering ≤ 10 * bijdrage) && evenredig && openbaar

/-- Geheime voorrang mag nooit, ook niet voor wie alles betaalde. -/
theorem art3_27_10_nietGeheim (i b : Nat) (e : Bool) : art3_27_10_lid3_voorrang i b e false = false := by simp [art3_27_10_lid3_voorrang]

/-- De subsidie blijft onder de grens per activiteit en onder die per deelgebied, hoe hoog de kosten ook zijn. -/
theorem art3_27_3_subsidie_begrensd (g : Deelgebied) (a : Activiteit) (o : Omvang) (v : Bool) (k : Nat) :
    art3_27_3_subsidie g a o v k ≤ art3_27_3_lid3_maximum a g ∧ art3_27_3_subsidie g a o v k ≤ art3_27_3_lid4_maximum g := by
  unfold art3_27_3_subsidie; omega

/-- Een kunstmatige-intelligentieproject van één aanvrager mag met minder dan € 125.000 subsidie toe; elk ander project niet. -/
theorem art3_27_7_teKlein_uitzondering (a : Aanvraag) (h : a.laagsteSubsidie < 125000) :
    art3_27_7_teKlein a = false ↔ a.deelgebied = .kunstmatigeIntelligentie ∧ a.samenwerkingsverband = false := by
  cases hd : a.deelgebied <;> cases hs : a.samenwerkingsverband <;> simp [art3_27_7_teKlein, hd, hs, h]

end Wetgeving.RegelingNationaleEZSubsidies
