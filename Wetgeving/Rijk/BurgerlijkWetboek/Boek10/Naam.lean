import Basis.Verwijzing
import Basis.Kalender
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Naam
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Minderjarigheid
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.BurgerlijkeStand
import Wetgeving.Rijk.BurgerlijkWetboek.Boek10.Algemeen
import Wetgeving.Rijk.RijkswetNederlanderschap.H04.Naturalisatie

/-!
# Burgerlijk Wetboek Boek 10, titel 2: de naam (art. 10:18 t/m 10:26)

Bron: BWBR0030068, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0030068/2026-07-01>

Art. 10:18: de titel geeft mede uitvoering aan het Verdrag van München van 5 september 1980 (Trb. 1981, 72); dat gaat voor (`art10_18_uitvoering`).
Art. 10:19 lid 1 en 2 geven het naamrecht van een vreemdeling; art. 10:20 dat van een Nederlander. Art. 10:19 volgt de terugverwijzing
van het IPR van de staat van de nationaliteit (art. 10:5 volgt die niet): dat staat in `art10_19_renvoi`. De naamregels van Boek 1
(art. 1:5, 1:24 en 1:233) worden gebruikt waar ze er zijn.

Een bindend verdrag, zoals dat van München, gaat volgens art. 10:1 voor op deze titel (`naamrecht`).

Gekozen lezingen, met de andere erbij:
- Art. 10:19 lid 2, "het recht van de staat waarmee hij ... het nauwst verbonden is": een staat van zijn nationaliteit, zoals art. 10:11 lid 1 zegt. Andere
  lezing: elke staat, want de woorden "van zijn nationaliteit" ontbreken hier.
- Art. 10:19 lid 2: ook na een rechtskeuze telt het IPR van de gekozen staat mee, want lid 1, tweede zin, zegt "onder recht" zonder uitzondering. Andere lezing: wie
  kiest, kiest het materiële recht van die staat.
- Art. 10:17 lid 1 (vluchtelingen: het recht van de woonplaats) gaat over "de persoonlijke staat". De naam heeft een eigen titel, die naar de nationaliteit kijkt; wij
  passen 10:17 daarom niet op de naam toe. Andere lezing: de naam hoort bij de persoonlijke staat.
- Art. 10:22 lid 1: wie er een nationaliteit bij krijgt en ook Nederlander is, valt onder art. 10:20; dat artikel geldt "ongeacht" andere nationaliteiten.
- Art. 10:25 lid 1, "tot twee jaar na": de dag twee jaar later telt nog mee. Andere lezing: de dag ervoor is de laatste.
- Art. 10:25 lid 1 onder a, c en f: een kind van zestien "kan ... zelf" verklaren, naast de ouders. Onder b verklaart het zelf, in plaats van de ouders.
- Art. 10:25 lid 1 onder b, "minderjarigheid": naar Nederlands recht (art. 1:233), omdat het om een Nederlandse naamskeuze gaat. Andere lezing: naar het
  nationale recht van het kind (art. 10:11 lid 1).

Open: art. 1:5 lid 8 laat de ouders alleen voor hun eerste kind kiezen. Of dat ook voor de keuze van art. 10:25 geldt, zegt de tekst niet. De regels van 10:25 zeggen
daarom alleen wie wanneer uit welke namen kan kiezen; `art10_25_volgendKind` laat zien waar dat van Boek 1 afwijkt.

Waar de wet een oordeel vraagt (`andereGrond`, `inhoudBekend`, `onverenigbaar`, `nlDoorErkenning`), is dat invoer (ADR 0003). Het
recht van een andere staat dat niet in Lean staat, is invoer in de vorm van een terugverwijzing (`terug`) of een `Bool`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Het verdrag achter de titel (art. 10:18) -/

/-- Art. 10:18: de titel geeft mede uitvoering aan het Verdrag van München. Wat dat verdrag over de naam bepaalt (`verdrag`), gaat volgens art. 10:1
voor; `none`: het regelt dit niet. -/
@[artikel "10:18"]
def art10_18_uitvoering (verdrag : Option Staat) (titel : Staat) : Staat := art10_1_voorrang verdrag titel

/-- Het verdrag gaat voor; de titel vult aan. -/
theorem art10_18_verdragVoor : art10_18_uitvoering (some "V") "T" = "V" ∧ art10_18_uitvoering none "T" = "T" := by decide

/-! ## Het naamrecht van een vreemdeling (art. 10:19) -/

/-- Art. 10:19 lid 1, tweede zin, en lid 2 (waar het naamrecht het recht van de staat is): het recht van een staat, met zijn regels van
internationaal privaatrecht. `terug` geeft per staat waarnaar het IPR voor de naam terugverwijst (`none`: niet). Dat wordt hier gevolgd, in
één stap; anders dan bij art. 10:5. Voor Nederland is het al het Nederlandse IPR dat het recht aanwijst; dan is er niets terug te verwijzen. -/
@[artikel "10:19" 1, artikel "10:19" 2]
def art10_19_renvoi (s : Staat) (terug : Staat → Option Staat) : Staat :=
  if s = nederland then nederland else (terug s).getD s

/-- Zonder terugverwijzing blijft het recht van de staat zelf gelden. -/
theorem art10_19_renvoi_geen (s : Staat) : art10_19_renvoi s (fun _ => none) = s := by
  unfold art10_19_renvoi; split <;> simp_all

/-- Vraagsoort voor de omstandigheden van art. 10:19 lid 1. -/
inductive Vraagsoort where
  /-- De geslachtsnaam en de voornamen zelf. -/
  | naam
  /-- Elke andere vraag. -/
  | andere
  deriving DecidableEq, Repr

/-- Art. 10:19 lid 1, derde zin: de omstandigheden waarvan de naam afhangt, worden uitsluitend voor de naam beoordeeld naar het naamrecht
(`naamrecht`). Voor elke andere vraag blijft het recht van die vraag zelf gelden (`eigenRecht`). -/
@[artikel "10:19" 1]
def art10_19_lid1_omstandigheden (naamrecht eigenRecht : Staat) : Vraagsoort → Staat
  | .naam => naamrecht
  | .andere => eigenRecht

/-- **Het naamrecht en het eigen recht kunnen verschillen: de vraag naar de naam volgt het naamrecht, elke andere vraag het eigen recht.** -/
theorem art10_19_lid1_omstandigheden_naamAnders (naamrecht eigenRecht : Staat) (h : naamrecht ≠ eigenRecht) :
    art10_19_lid1_omstandigheden naamrecht eigenRecht .naam ≠ art10_19_lid1_omstandigheden naamrecht eigenRecht .andere := by
  exact h

/-- Art. 10:19 lid 1: de geslachtsnaam en de voornamen van een vreemdeling met één nationaliteit worden bepaald door het recht van die staat.
Een vreemdeling is hier iemand zonder de Nederlandse nationaliteit; een Nederlander valt onder art. 10:20. Met meer nationaliteiten geldt lid 2
(hier `none`). Een staatloze heeft geen nationale staat: voor hem geldt volgens art. 10:16 lid 1 het recht van zijn gewone verblijfplaats. Dat
geldt ook als zijn nationaliteit niet kan worden vastgesteld; `p.staten` bevat dus alleen vastgestelde nationaliteiten. -/
@[artikel "10:19" 1, artikel "10:16" 1]
def art10_19_lid1 (p : Nationaliteiten) (terug : Staat → Option Staat) : Option Staat :=
  match p.staten with
  | [s] => if s == nederland then none else some (art10_19_renvoi s terug)
  | [] => (art10_16_nationaalRecht p false).map (art10_19_renvoi · terug)
  | _ => none

/-- **De naam van een staatloze volgt het recht van zijn gewone verblijfplaats.** -/
theorem art10_19_lid1_staatloos (v : Staat) : art10_19_lid1 { staten := [], verblijfplaats := some v } (fun _ => none) = some v := by
  simp [art10_19_lid1, art10_16_nationaalRecht, art10_16_geldt, art10_19_renvoi_geen]

/-- Een vreemdeling met meer dan één nationaliteit, zonder de Nederlandse: de voorwaarde van art. 10:19 lid 2. -/
def Nationaliteiten.vreemdMeer (p : Nationaliteiten) : Bool :=
  decide (2 ≤ p.staten.length) && !(p.staten.contains nederland)

/-- **Twee nationaliteiten, geen daarvan Nederlands: dat is een vreemdeling met meer nationaliteiten, en valt onder lid 2.** -/
theorem art10_19_lid2_tweeNationaliteiten (a b : Staat) (ha : a ≠ nederland) (hb : b ≠ nederland) :
    Nationaliteiten.vreemdMeer { staten := [a, b] } = true := by
  simp [Nationaliteiten.vreemdMeer, Ne.symm ha, Ne.symm hb]

/-- **Eén nationaliteit is geen meer dan één: lid 2 geldt daar niet.** -/
theorem art10_19_lid2_eenNationaliteit (a : Staat) : Nationaliteiten.vreemdMeer { staten := [a] } = false := by
  simp [Nationaliteiten.vreemdMeer]

/-- Art. 10:19 lid 2: een vreemdeling met meer nationaliteiten heeft als nationale recht het recht van de nationaliteit die tevens zijn gewone
verblijfplaats is, of bij gebreke daaraan van de staat waarmee hij het nauwst is verbonden (art. 10:11 lid 1, `Nationaliteiten.nationaalRecht`).
Dat gaat niet op als een rechtskeuze geldt voor het recht van een andere van zijn nationaliteiten (`keuze`). Die keuze telt alleen in goede
vorm volgens art. 10:10 (`uitdrukkelijk`, `anderszinsDuidelijk`); de toelating staat in lid 2 zelf. -/
@[artikel "10:19" 2]
def art10_19_lid2 (p : Nationaliteiten) (terug : Staat → Option Staat) (keuze : Option Staat)
    (uitdrukkelijk anderszinsDuidelijk : Bool) : Option Staat :=
  if p.vreemdMeer then
    let gekozen : Option Staat := match keuze with
      | some k => if p.staten.contains k && Rechtskeuze.geldig ⟨true, uitdrukkelijk, anderszinsDuidelijk⟩ then some k else none
      | none => none
    match gekozen <|> p.nationaalRecht with
    | some s => some (art10_19_renvoi s terug)
    | none => none
  else none

/-- **Anders dan art. 10:5 volgt het naamrecht de terugverwijzing van het IPR: het naamrecht van de staat is dan het recht waarheen wordt
terugverwezen, niet de staat zelf.** -/
theorem art10_19_renvoiAnders (s t : Staat) (hs : s ≠ nederland) (h : t ≠ s) :
    art10_19_renvoi s (fun _ => some t) ≠ art10_5_toepassing s (some t) := by
  simp [art10_19_renvoi, art10_5_toepassing, hs]
  exact h

/-- **Een Nederlander met alleen de Nederlandse nationaliteit valt niet onder lid 1, maar onder art. 10:20.** -/
theorem art10_19_lid1_nederlander (t : Staat → Option Staat) :
    art10_19_lid1 { staten := [nederland] } t = none := by
  simp [art10_19_lid1, nederland]

/-- **Een Nederlander met meer nationaliteiten valt niet onder lid 2, maar onder art. 10:20.** -/
theorem art10_19_lid2_nederlander (p : Nationaliteiten) (t : Staat → Option Staat) (k : Option Staat) (u a : Bool)
    (h : nederland ∈ p.staten) : art10_19_lid2 p t k u a = none := by
  have hv : p.vreemdMeer = false := by simp [Nationaliteiten.vreemdMeer, h]
  unfold art10_19_lid2
  simp [hv]

/-- **Zonder rechtskeuze en zonder terugverwijzing geeft lid 2 het nationale recht van art. 10:11 lid 1.** -/
theorem art10_19_lid2_alsArt10_11 (p : Nationaliteiten) (u a : Bool) (h : p.vreemdMeer = true) :
    art10_19_lid2 p (fun _ => none) none u a = p.nationaalRecht := by
  rw [art10_19_lid2, ite_eq_left h]
  cases hn : p.nationaalRecht <;> simp [art10_19_renvoi_geen]

/-- **Een geldige rechtskeuze voor een van zijn nationaliteiten wint van het nationale recht, ook als de gewone verblijfplaats in een andere
staat ligt.** -/
theorem art10_19_lid2_keuzeWint (p : Nationaliteiten) (terug : Staat → Option Staat) (k : Staat) (u a : Bool)
    (h : p.vreemdMeer = true) (hk : k ∈ p.staten) (hv : (u || a) = true) :
    art10_19_lid2 p terug (some k) u a = some (art10_19_renvoi k terug) := by
  rw [art10_19_lid2, ite_eq_left h]
  simp [hk, Rechtskeuze.geldig, Rechtskeuze.vormGoed, hv]

/-- **Een rechtskeuze die niet in goede vorm is (niet uitdrukkelijk en niet anderszins duidelijk), telt niet.** -/
theorem art10_19_lid2_vormEis (p : Nationaliteiten) (terug : Staat → Option Staat) (k : Staat)
    (h : p.vreemdMeer = true) (hk : k ∈ p.staten) :
    art10_19_lid2 p terug (some k) false false = art10_19_lid2 p terug none false false := by
  unfold art10_19_lid2
  rw [ite_eq_left h, ite_eq_left h]
  simp [hk, Rechtskeuze.geldig, Rechtskeuze.vormGoed]

/-- **Een rechtskeuze voor een staat die geen nationaliteit van de persoon is, telt niet.** -/
theorem art10_19_lid2_vreemdeKeuze (p : Nationaliteiten) (terug : Staat → Option Staat) (k : Staat)
    (h : p.vreemdMeer = true) (hk : k ∉ p.staten) (u a : Bool) :
    art10_19_lid2 p terug (some k) u a = art10_19_lid2 p terug none u a := by
  unfold art10_19_lid2
  rw [ite_eq_left h, ite_eq_left h]
  simp [hk]

/-- **Heeft een vreemdeling met meer nationaliteiten zijn gewone verblijfplaats in één van die staten, dan geldt het recht van die staat, als hij geen
rechtskeuze deed en er niet wordt terugverwezen.** Dat is de regel van art. 10:11 lid 1. -/
theorem art10_19_lid2_verblijfWint (p : Nationaliteiten) (v : Staat) (hv : p.verblijfplaats = some v) (hin : v ∈ p.staten)
    (h : p.vreemdMeer = true) (u a : Bool) :
    art10_19_lid2 p (fun _ => none) none u a = some v := by
  have hn : p.nationaalRecht = some v := art10_11_lid1_verblijfWint p v p.nauwstVerbonden hv hin
  rw [art10_19_lid2, ite_eq_left h]
  simp [hn, art10_19_renvoi_geen]

/-! ## De Nederlandse naam (art. 10:20) -/

/-- Art. 10:20: de geslachtsnaam en de voornamen van een Nederlander worden, ongeacht zijn andere nationaliteit, bepaald door het Nederlandse
recht. Dat geldt ook als vreemd recht geldt voor de familierechtelijke betrekkingen die de naam kunnen beïnvloeden (`_familierecht`). Het
geeft `some nederland` voor een Nederlander; anders zegt het artikel niets (`none`). -/
@[artikel "10:20"]
def art10_20_naamrecht (p : Nationaliteiten) (_familierecht : Staat) : Option Staat :=
  if p.staten.contains nederland then some nederland else none

/-- **Voor een Nederlander telt het familierecht niet: het Nederlandse recht blijft het naamrecht.** -/
theorem art10_20_familierechtTelt (p : Nationaliteiten) (f g : Staat) :
    art10_20_naamrecht p f = art10_20_naamrecht p g := rfl

/-- **Een Nederlander met een andere nationaliteit: art. 10:20 geeft het Nederlandse recht, en art. 10:19 zegt niets.** -/
theorem art10_20_naastArt10_19 (p : Nationaliteiten) (f : Staat) (t : Staat → Option Staat) (h : nederland ∈ p.staten) :
    art10_20_naamrecht p f = some nederland ∧ art10_19_lid1 p t = none ∧ art10_19_lid2 p t none true false = none := by
  refine ⟨by simp [art10_20_naamrecht, h], ?_, art10_19_lid2_nederlander p t none true false h⟩
  rcases p with ⟨staten, v, n⟩
  rcases staten with _ | ⟨s, _ | ⟨x, xs⟩⟩
  · simp at h
  · simp at h
    subst h
    simp [art10_19_lid1]
  · simp [art10_19_lid1]

/-- Het recht dat iemands naam bepaalt: eerst een bindende regeling (art. 10:1), dan art. 10:20 voor een Nederlander, en voor een vreemdeling art. 10:19 lid 1
of 2. `bindend`: het recht dat een verdrag aanwijst. -/
@[artikel "10:19" 1, artikel "10:19" 2, artikel "10:20"]
def naamrecht (bindend : Option Staat) (p : Nationaliteiten) (terug : Staat → Option Staat) (keuze : Option Staat)
    (uitdrukkelijk anderszinsDuidelijk : Bool) : Option Staat :=
  art10_1_voorrang (bindend.map some)
    (art10_20_naamrecht p nederland <|> art10_19_lid1 p terug <|> art10_19_lid2 p terug keuze uitdrukkelijk anderszinsDuidelijk)

/-- **Een verdrag gaat voor, dan de Nederlandse nationaliteit, dan pas de rechtskeuze en de verblijfplaats.** -/
theorem naamrecht_volgorde : let geen : Staat → Option Staat := fun _ => none
    naamrecht (some "V") { staten := [nederland, "A"] } geen none false false = some "V" ∧
    naamrecht none { staten := ["A", nederland], verblijfplaats := some "A" } geen (some "A") true false = some nederland ∧
    naamrecht none { staten := ["A", "B"], verblijfplaats := some "A" } geen (some "B") true false = some "B" ∧
    naamrecht none { staten := ["A", "B"], verblijfplaats := some "A" } geen none false false = some "A" ∧
    naamrecht none { staten := ["A"], verblijfplaats := some "B" } geen none false false = some "A" := by decide

/-! ## Een latere vermelding van een andere naam (art. 10:21) -/

/-- Art. 10:21: wie de nationaliteit van meer dan een staat bezit, kan de ambtenaar verzoeken op zijn geboorteakte een latere vermelding te plaatsen van de
naam "die hij voert in overeenstemming met het niet toegepaste recht van een van die Staten". `toegepast`: het recht dat op zijn naam is toegepast
(`naamrecht`); `staat`: de staat wiens recht de andere naam geeft; `voertNaam`: hij voert de naam volgens dat recht. -/
@[artikel "10:21"]
def art10_21_vermelding (p : Nationaliteiten) (toegepast : Staat) (verzoek : Bool) (staat : Staat) (voertNaam : Bool) : Bool :=
  verzoek && decide (2 ≤ p.staten.length) && p.staten.contains staat && toegepast != staat && voertNaam

/-- **Alleen een naam die hij echt voert, volgens het niet toegepaste recht van een van zijn meer nationaliteiten, kan er later bij.** -/
theorem art10_21_grenzen : let p : Nationaliteiten := { staten := [nederland, "Spanje"] }
    art10_21_vermelding p nederland true "Spanje" true = true ∧ art10_21_vermelding p nederland true "Spanje" false = false ∧
    art10_21_vermelding p nederland true nederland true = false ∧ art10_21_vermelding p nederland true "Italië" true = false ∧
    art10_21_vermelding p nederland false "Spanje" true = false ∧ art10_21_vermelding { staten := ["Spanje"] } nederland true "Spanje" true = false := by
  decide

/-! ## Verandering van nationaliteit (art. 10:22) -/

/-- Art. 10:22 lid 1: verandert iemands nationaliteit, dan is het recht van de staat van de nieuwe nationaliteit van toepassing. Het recht omvat ook hier het IPR
van die staat (art. 10:19 lid 1, tweede zin). `nieuw`: de nieuwe nationaliteit; `ookNederlander`: hij is (ook) Nederlander, zodat art. 10:20 geldt (zie de
kop). Verlies zonder nieuwe nationaliteit (`none`) valt hier niet onder; dan geldt art. 10:19 voor wat overblijft. -/
@[artikel "10:22" 1]
def art10_22_lid1 (nieuw : Option Staat) (ookNederlander : Bool) (terug : Staat → Option Staat) : Option Staat :=
  nieuw.map fun s => if ookNederlander then nederland else art10_19_renvoi s terug

/-- **Na de verandering geeft lid 1 hetzelfde recht als art. 10:19 lid 1 of art. 10:20 voor de nieuwe nationaliteit.** Wie Nederlander is geworden, kan dus niet via
een terugverwijzing onder vreemd recht vallen. -/
theorem art10_22_lid1_bindtAan10_19 (n : Staat) (t : Staat → Option Staat) (h : n ≠ nederland) :
    art10_19_lid1 { staten := [n] } t = art10_22_lid1 (some n) false t ∧
    art10_20_naamrecht { staten := [nederland] } n = art10_22_lid1 (some nederland) false t ∧ art10_22_lid1 (some n) true t = some nederland ∧
    art10_22_lid1 none false t = none := by
  simp [art10_19_lid1, art10_22_lid1, art10_20_naamrecht, art10_19_renvoi, h]

/-- Hoe een vreemdeling het Nederlanderschap verkrijgt, met wat de Rijkswet op het Nederlanderschap (RWN) daarbij over zijn naam zegt. -/
inductive VerkrijgingNederlanderschap where
  /-- Door optie (art. 6 RWN). `keuzeGeldig`: er is volgens art. 10:25 lid 1 onder b een naam gekozen door wie dat mocht (`art10_25_b_gekozen`). -/
  | optie (keuzeGeldig geenNaam spellingOnzeker andereLettertekens : Bool)
  /-- Door verlening (art. 7 e.v. RWN). `gewijzigd`: de naam is bij het besluit gewijzigd. -/
  | verlening (geenNaam spellingOnzeker andereLettertekens belangInburgering toestemming gewijzigd : Bool)
  /-- Van rechtswege, bijvoorbeeld door erkenning. -/
  | vanRechtswege
  deriving DecidableEq, Repr

/-- Art. 10:22 lid 2: de verkrijging van het Nederlanderschap door een vreemdeling verandert zijn geslachtsnaam en voornamen niet, "behoudens" een naamskeuze bij
de optie (art. 10:25 onder b), en art. 6 lid 6 en art. 12 RWN: het vaststellen van een ontbrekende of onzekere naam, het overbrengen in gebruikelijke
lettertekens en, alleen bij verlening, de wijziging voor de inburgering. Uitkomst: de naam in de akten verandert. -/
@[artikel "10:22" 2]
def art10_22_lid2_wijzigt : VerkrijgingNederlanderschap → Bool
  | .optie keuzeGeldig geenNaam spellingOnzeker andereLettertekens => keuzeGeldig ||
    Wetgeving.RijkswetNederlanderschap.naamVastgesteld geenNaam spellingOnzeker || Wetgeving.RijkswetNederlanderschap.naamOvergebracht andereLettertekens
  | .verlening geenNaam spellingOnzeker andereLettertekens belang toestemming gewijzigd =>
    Wetgeving.RijkswetNederlanderschap.naamVastgesteld geenNaam spellingOnzeker || Wetgeving.RijkswetNederlanderschap.naamOvergebracht andereLettertekens ||
      (Wetgeving.RijkswetNederlanderschap.art12_lid2_naamswijziging belang toestemming && gewijzigd)
  | .vanRechtswege => false

/-- **Wie Nederlander wordt, houdt zijn naam, tenzij een van de genoemde uitzonderingen zich voordoet.** De wijziging voor de inburgering vraagt belang,
toestemming en een besluit; van rechtswege verandert er nooit iets. -/
theorem art10_22_lid2_grenzen : art10_22_lid2_wijzigt (.optie false false false false) = false ∧ art10_22_lid2_wijzigt (.optie true false false false) = true ∧
    art10_22_lid2_wijzigt (.optie false true false false) = true ∧ art10_22_lid2_wijzigt (.optie false false true false) = true ∧
    art10_22_lid2_wijzigt (.optie false false false true) = true ∧ art10_22_lid2_wijzigt (.verlening false false false false false false) = false ∧
    art10_22_lid2_wijzigt (.verlening true false false false false false) = true ∧ art10_22_lid2_wijzigt (.verlening false true false false false false) = true ∧
    art10_22_lid2_wijzigt (.verlening false false true false false false) = true ∧ art10_22_lid2_wijzigt (.verlening false false false true true true) = true ∧
    art10_22_lid2_wijzigt (.verlening false false false true true false) = false ∧ art10_22_lid2_wijzigt (.verlening false false false false true true) = false ∧
    art10_22_lid2_wijzigt (.verlening false false false true false true) = false ∧ art10_22_lid2_wijzigt .vanRechtswege = false := by decide

/-- Art. 10:22: de naam na de verandering van nationaliteit. Lid 1: het nieuwe recht bepaalt ook of die verandering gevolgen heeft voor de naam ("daaronder begrepen
de regels van dat recht betreffende de gevolgen"; `gevolg`). Lid 2: bij het Nederlanderschap blijft de naam, behalve bij een uitzondering (`nieuweNaam`). -/
@[artikel "10:22" 1, artikel "10:22" 2]
def art10_22_naam {α : Type} (verkrijging : Option VerkrijgingNederlanderschap) (gevolg : α → α) (nieuweNaam voor : α) : α :=
  match verkrijging with
  | some v => if art10_22_lid2_wijzigt v then nieuweNaam else voor
  | none => gevolg voor

/-- **Het nieuwe vreemde recht kan de naam veranderen; het verkrijgen van het Nederlanderschap op zichzelf niet.** -/
theorem art10_22_naam_grenzen {α : Type} (g : α → α) (n v : α) : art10_22_naam none g n v = g v ∧ art10_22_naam (some .vanRechtswege) g n v = v ∧
    art10_22_naam (some (.optie true false false false)) g n v = n := by
  simp [art10_22_naam, art10_22_lid2_wijzigt]

/-! ## Afwijken van de akte zonder de inhoud van het recht (art. 10:23) -/

/-- Art. 10:23 lid 1: kan de ambtenaar de inhoud van het recht dat op de naam van toepassing is niet vaststellen, dan past hij het Nederlandse
recht toe. `vreemd`: het recht dat de naam zou bepalen; `inhoudBekend`: invoer, of de ambtenaar die inhoud kan vaststellen. -/
@[artikel "10:23" 1]
def art10_23_lid1_toegepast (vreemd : Staat) (inhoudBekend : Bool) : Staat :=
  if inhoudBekend then vreemd else nederland

/-- Art. 10:23 lid 1, tweede deel: dan deelt hij zijn beslissing onverwijld mee aan de officier van justitie "in het arrondissement waarin de rechtbank is gelegen
waar de akte in de registers van de burgerlijke stand is opgenomen" (`arrondissementAkte`). Uitkomst: van welk arrondissement; `none`: er is niets mee te
delen, want de inhoud is bekend of het toepasselijke recht is het Nederlandse. -/
@[artikel "10:23" 1]
def art10_23_lid1_mededeling (vreemd : Staat) (inhoudBekend : Bool) (arrondissementAkte : String) : Option String :=
  if !inhoudBekend && vreemd != nederland then some arrondissementAkte else none

/-- **Alleen als vreemd recht niet is vast te stellen, past de ambtenaar het Nederlandse recht toe en deelt hij dat mee.** -/
theorem art10_23_lid1_grenzen (vreemd : Staat) (i : Bool) (a : String) (h : vreemd ≠ nederland) :
    art10_23_lid1_toegepast vreemd false = nederland ∧ art10_23_lid1_mededeling vreemd false a = some a ∧
    art10_23_lid1_toegepast vreemd true = vreemd ∧ art10_23_lid1_mededeling vreemd true a = none ∧ art10_23_lid1_mededeling nederland i a = none := by
  simp [art10_23_lid1_toegepast, art10_23_lid1_mededeling, h]

/-- Wie de verbetering vraagt (art. 10:23 lid 2). -/
inductive Verbeteringsverzoeker where
  | belanghebbende
  /-- Het openbaar ministerie, met een vordering. -/
  | openbaarMinisterie
  | ander
  deriving DecidableEq, Repr

/-- Art. 10:23 lid 2, eerste zin: "de aldus opgemaakte akte", met Nederlands recht omdat de inhoud van het vreemde recht niet was vast te stellen, kan met
overeenkomstige toepassing van art. 1:24 worden verbeterd op verzoek van iedere belanghebbende of op vordering van het openbaar ministerie. -/
@[artikel "10:23" 2]
def art10_23_lid2_verbeterbaar (vreemd : Staat) (inhoudBekend : Bool) (door : Verbeteringsverzoeker) : Bool :=
  !inhoudBekend && vreemd != nederland && door != .ander

/-- Art. 10:23 lid 2, tweede zin: het verzoek van een belanghebbende wordt van rechtswege kosteloos behandeld. Voor de vordering van het openbaar ministerie staat
dat er niet. -/
@[artikel "10:23" 2]
def art10_23_lid2_kosteloos (vreemd : Staat) (inhoudBekend : Bool) (door : Verbeteringsverzoeker) : Bool :=
  art10_23_lid2_verbeterbaar vreemd inhoudBekend door && door == .belanghebbende

/-- **Verbeteren op deze grond kan alleen bij een akte die zo is opgemaakt, op verzoek van een belanghebbende (kosteloos) of op vordering van het openbaar
ministerie.** Was het toepasselijke recht al Nederlands, dan is er geen zo opgemaakte akte. -/
theorem art10_23_lid2_grenzen : art10_23_lid2_verbeterbaar "Iran" false .belanghebbende = true ∧
    art10_23_lid2_verbeterbaar "Iran" false .openbaarMinisterie = true ∧ art10_23_lid2_verbeterbaar "Iran" false .ander = false ∧
    art10_23_lid2_verbeterbaar "Iran" true .belanghebbende = false ∧ art10_23_lid2_verbeterbaar nederland false .belanghebbende = false ∧
    art10_23_lid2_kosteloos "Iran" false .belanghebbende = true ∧ art10_23_lid2_kosteloos "Iran" false .openbaarMinisterie = false ∧
    art10_23_lid2_kosteloos "Iran" true .belanghebbende = false := by decide

/-- Art. 10:23 lid 2, "met overeenkomstige toepassing van artikel 24 van Boek 1": de rechtbank gelast de verbetering, zoals bij een akte met een misslag. De ambtenaar
kan het niet zelf doen (art. 1:24a), want het gaat niet om een kennelijke fout. -/
@[artikel "10:23" 2, artikel "1:24" 1]
def art10_23_lid2_doorRechtbank (vreemd : Staat) (inhoudBekend : Bool) (door : Verbeteringsverzoeker) : Bool :=
  art10_23_lid2_verbeterbaar vreemd inhoudBekend door && Registerfout.onvolledigOfMisslag.rechtbankNodig

/-- **Elke verbetering op grond van art. 10:23 gaat langs de rechtbank.** -/
theorem art10_23_lid2_altijdRechtbank (v : Staat) (i : Bool) (d : Verbeteringsverzoeker) :
    art10_23_lid2_doorRechtbank v i d = art10_23_lid2_verbeterbaar v i d := by
  simp [art10_23_lid2_doorRechtbank, Registerfout.rechtbankNodig]

/-! ## Erkenning van een naam uit het buitenland (art. 10:24) -/

/-- Hoe een naam in een buitenlandse akte is gekomen (art. 10:24 lid 1). -/
structure Naamakte where
  /-- De naam is "ter gelegenheid van de geboorte buiten Nederland" vastgelegd. -/
  bijGeboorteBuitenNederland : Bool := false
  /-- Of hij is gewijzigd "als gevolg van een buiten Nederland tot stand gekomen wijziging in de persoonlijke staat". -/
  doorWijzigingBuitenNederland : Bool := false
  /-- De akte is opgemaakt overeenkomstig de plaatselijke voorschriften. -/
  volgensPlaatselijkeVoorschriften : Bool := true
  /-- De akte is opgemaakt door een bevoegde instantie. -/
  bevoegdeInstantie : Bool := true
  deriving DecidableEq, Repr

/-- Art. 10:24 lid 1: zo'n vastgelegde of gewijzigde naam wordt in Nederland erkend. De openbare orde kan zich verzetten (`onverenigbaar`, het oordeel), maar niet
"op de enkele grond dat een ander recht is toegepast dan uit de bepalingen van deze wet zou zijn gevolgd": er moet een andere grond zijn (`andereGrond`). De
erkende naam gaat voor op wat art. 10:19 of 10:20 zou geven. -/
@[artikel "10:24" 1]
def art10_24_lid1_erkend (a : Naamakte) (onverenigbaar andereGrond : Bool) : Bool :=
  (a.bijGeboorteBuitenNederland || a.doorWijzigingBuitenNederland) && a.volgensPlaatselijkeVoorschriften && a.bevoegdeInstantie &&
    !(onverenigbaar && andereGrond)

/-- **Alleen een naam die buiten Nederland bij de geboorte of door een wijziging in de persoonlijke staat ontstond, in een behoorlijke akte, wordt erkend.** -/
theorem art10_24_lid1_akte : art10_24_lid1_erkend { bijGeboorteBuitenNederland := true } false false = true ∧
    art10_24_lid1_erkend { doorWijzigingBuitenNederland := true } false false = true ∧ art10_24_lid1_erkend {} false false = false ∧
    art10_24_lid1_erkend { bijGeboorteBuitenNederland := true, volgensPlaatselijkeVoorschriften := false } false false = false ∧
    art10_24_lid1_erkend { bijGeboorteBuitenNederland := true, bevoegdeInstantie := false } false false = false := by decide

/-- **Een ander recht dat is toegepast, is op zichzelf geen reden om de naam niet te erkennen.** -/
theorem art10_24_lid1_enkeleGrond : art10_24_lid1_erkend { bijGeboorteBuitenNederland := true } true false = true := rfl

/-- **Is er naast het andere recht nog een onverenigbaarheid met de openbare orde, dan wordt de naam niet erkend.** -/
theorem art10_24_lid1_weigert : art10_24_lid1_erkend { bijGeboorteBuitenNederland := true } true true = false := rfl

/-- Art. 10:24: de naam in Nederland. Een erkende naam (lid 1, `erkend`) gaat voor op de naam die het naamrecht van art. 10:19 of 10:20 zou geven, en een naamskeuze volgens
art. 10:25 (lid 2, `keuze`: door wie mocht kiezen, voor een naam die mocht) gaat weer voor de erkende naam. -/
@[artikel "10:24" 1, artikel "10:24" 2]
def art10_24_naam (volgensNaamrecht : Geslachtsnaam) (erkend keuze : Option Geslachtsnaam) : Geslachtsnaam :=
  (keuze <|> erkend).getD volgensNaamrecht

/-- **Eerst de keuze van art. 10:25, dan de erkende naam, dan pas het naamrecht.** -/
theorem art10_24_volgorde (n e k : Geslachtsnaam) (o : Option Geslachtsnaam) : art10_24_naam n o (some k) = k ∧ art10_24_naam n (some e) none = e ∧
    art10_24_naam n none none = n := by
  simp [art10_24_naam]

/-! ## Naamskeuze na een buitenlandse gebeurtenis (art. 10:25) -/

/-- De onderdelen a tot en met f van art. 10:25 lid 1. -/
inductive Onderdeel25 where
  | a | b | c | d | e | f
  deriving DecidableEq, Repr

/-- De namen die 1:5 voor het geval van een onderdeel toestaat. Onder a en f geldt 1:5 lid 2 (erkenning of vaststelling van het ouderschap); onder
b, d en e de geboorte met twee ouders (1:5 lid 4 en 5 onder a; onder b noemt art. 10:25 geen lid van 1:5, dit is de lezing); onder c de adoptie
door twee adoptanten: de namen van lid 3 zin 2 (`adoptieOverig`). Zin 1 en zin 4 geven dezelfde namen (`art10_25_lid1_c_zinnen`). Zin 3, één
adoptant, past niet bij "hun beider" in c; dat is een lezing. -/
def Onderdeel25.naamgeval : Onderdeel25 → Naamgeval
  | .a => .erkenning
  | .f => .vaststelling
  | .b | .d | .e => .geboorteTweeOuders
  | .c => .adoptieOverig

/-- Wie de naamskeuze mag afleggen (art. 10:25 lid 1). -/
inductive Keuzemaker where
  /-- De moeder en de erkenner (onder a). -/
  | moederEnErkenner
  /-- De moeder en de persoon wiens ouderschap gerechtelijk is vastgesteld (onder f). -/
  | moederEnVastgesteldeOuder
  /-- De ouders gezamenlijk (onder b, c, d en e). -/
  | ouders
  /-- Het kind zelf, als het zestien jaar is of was (onder a, b, c en f). -/
  | kind
  deriving DecidableEq, Repr

/-- "Alsnog, tot twee jaar na" het moment `gebeurtenis`: de termijn van art. 10:25 lid 1 onder a, c, e en f. Een verklaring van voor die gebeurtenis is geen
verklaring erna. -/
def binnenTweeJaar (verklaring gebeurtenis : Datum) : Bool :=
  decide (gebeurtenis.nr ≤ verklaring.nr) && decide (verklaring.nr ≤ Kalender.jarenLater gebeurtenis.nr 2)

/-- Het kind heeft op het moment `op` zestien jaar bereikt. -/
def zestienOp (geboren op : Datum) : Bool := geboren.leeftijdBereikt op 16

/-- **De termijn van twee jaar loopt van de gebeurtenis zelf tot en met de dag twee jaar later.** -/
theorem binnenTweeJaar_grens :
    binnenTweeJaar ⟨2028, 6, 1⟩ ⟨2026, 6, 1⟩ = true ∧ binnenTweeJaar ⟨2028, 6, 2⟩ ⟨2026, 6, 1⟩ = false ∧
      binnenTweeJaar ⟨2026, 6, 1⟩ ⟨2026, 6, 1⟩ = true ∧ binnenTweeJaar ⟨2026, 5, 31⟩ ⟨2026, 6, 1⟩ = false := by
  decide +kernel

/-- **Zestien is het kind op de zestiende verjaardag zelf, niet een dag eerder.** -/
theorem zestienOp_grens :
    zestienOp ⟨2010, 6, 1⟩ ⟨2026, 6, 1⟩ = true ∧ zestienOp ⟨2010, 6, 2⟩ ⟨2026, 6, 1⟩ = false := by
  decide +kernel

/-- Art. 10:25 lid 1 onder a: een kind dat buiten Nederland rechtsgeldig is erkend of gewettigd, en daardoor het Nederlanderschap heeft verkregen of
behouden, staat daardoor in familierechtelijke betrekking tot de erkenner (`betrekking`). Zijn naam is niet bepaald met een naamskeuze van 1:5 lid 2
(`zonderKeuze`); een naam die zonder keuze uit de wet volgt, telt dus niet. De moeder en de erkenner mogen dan alsnog, tot twee jaar na de erkenning
of wettiging, gezamenlijk verklaren. Was het kind op dat moment zestien, dan mag het zelf binnen dezelfde termijn verklaren.
`nlDoorErkenning`: invoer, het Nederlanderschap is door die erkenning verkregen of behouden. -/
@[artikel "10:25" 1]
def art10_25_lid1_a (geboren erkenning verklaring : Datum) (buitenlands betrekking nlDoorErkenning zonderKeuze : Bool) : List Keuzemaker :=
  if buitenlands && betrekking && nlDoorErkenning && zonderKeuze && binnenTweeJaar verklaring erkenning then
    .moederEnErkenner :: (if zestienOp geboren erkenning then [.kind] else [])
  else []

/-- Art. 10:25 lid 1 onder b: een kind dat tijdens zijn minderjarigheid door een Nederlander is erkend, of door wettiging het kind van een Nederlander
is geworden, verkrijgt door optie het Nederlanderschap. Staat het op het moment van de optie tot beide ouders in familierechtelijke betrekking
(`beideOuders`), dan verklaren de ouders ter gelegenheid van de optie gezamenlijk. Was het kind op dat moment zestien, dan "verklaart het zelf", in plaats van de ouders.
Hier geldt geen termijn van twee jaar: de keuze is er alleen "ter gelegenheid van de optie" (`bijOptie`). `nlDoorOptie`: door die optie verkrijgt het kind het
Nederlanderschap. `erkenning` is het moment van erkenning of wettiging; `optie` het moment van de optie.
`meerderjarigVerklaard`: invoer, of het kind al vóór de erkenning met toepassing van art. 1:253ha meerderjarig was verklaard. Dan was het bij de
erkenning niet minderjarig (1:233) en valt het niet onder b. Een verklaring na de erkenning telt niet mee; de aanroeper geeft dan `false`. Er is
geen standaardwaarde: de aanroeper moet dat zeggen. -/
@[artikel "10:25" 1]
def art10_25_lid1_b (geboren erkenning optie : Datum) (erkendDoorNederlander beideOuders meerderjarigVerklaard nlDoorOptie bijOptie : Bool) : List Keuzemaker :=
  if erkendDoorNederlander && art1_233_minderjarig geboren erkenning meerderjarigVerklaard && decide (erkenning.nr ≤ optie.nr) && beideOuders &&
      nlDoorOptie && bijOptie then
    if zestienOp geboren optie then [.kind] else [.ouders]
  else []

/-- Art. 10:25 lid 1 onder c: een kind dat door een buiten Nederland uitgesproken adoptie het Nederlanderschap heeft verkregen, en wiens naam na de
adoptie niet is bepaald met een naamskeuze van 1:5 lid 3 (`zonderKeuze`), kunnen de ouders alsnog gezamenlijk verklaren, tot twee jaar nadat de uitspraak in
kracht van gewijsde is gegaan (`gewijsde`). Was het kind op dat moment zestien, dan kan het zelf binnen dezelfde termijn verklaren. -/
@[artikel "10:25" 1]
def art10_25_lid1_c (geboren gewijsde verklaring : Datum) (buitenlandseAdoptie nlDoorAdoptie zonderKeuze : Bool) : List Keuzemaker :=
  if buitenlandseAdoptie && nlDoorAdoptie && zonderKeuze && binnenTweeJaar verklaring gewijsde then
    .ouders :: (if zestienOp geboren gewijsde then [.kind] else [])
  else []

/-- Art. 10:25 lid 1 onder d: de verklaring van 1:5 lid 4 kan voor de geboorte worden afgelegd, als ten minste een van de ouders op dat moment het
Nederlanderschap bezit. `ouderNederlander` geeft per ouder, als invoer (een feit), of die op dat moment het Nederlanderschap bezit. Dat ten minste
een van hen het bezit, is de norm van deze regel. `geboren`: de dag van geboorte; `none`: het kind is nog niet geboren. -/
@[artikel "10:25" 1]
def art10_25_lid1_d (verklaring : Datum) (geboren : Option Datum) (ouderNederlander : List Bool) : List Keuzemaker :=
  if ouderNederlander.any id && geboren.all (verklaring.nr < ·.nr) then [.ouders] else []

/-- Art. 10:25 lid 1 onder e: een buiten Nederland geboren kind dat door geboorte in familierechtelijke betrekking tot beide ouders staat en het
Nederlanderschap bezit, en waarvan de naam in de geboorteakte niet is bepaald met een naamskeuze van 1:5 lid 4 (`zonderKeuze`), kunnen de ouders gezamenlijk
alsnog verklaren, tot twee jaar na de geboorte. Het kind zelf kan hier niet verklaren. -/
@[artikel "10:25" 1]
def art10_25_lid1_e (geboren verklaring : Datum) (buitenlandsGeboren beideOuders nlBezit zonderKeuze : Bool) : List Keuzemaker :=
  if buitenlandsGeboren && beideOuders && nlBezit && zonderKeuze && binnenTweeJaar verklaring geboren then [.ouders] else []

/-- Art. 10:25 lid 1 onder f: het ouderschap van een kind is buiten Nederland rechtsgeldig vastgesteld, en het kind heeft daardoor het
Nederlanderschap verkregen of behouden. Is de naam na de vaststelling niet bepaald met een naamskeuze van 1:5 lid 2 (`zonderKeuze`), dan kunnen de moeder en
de persoon wiens ouderschap gerechtelijk is vastgesteld gezamenlijk verklaren, tot twee jaar nadat de beslissing in kracht van gewijsde is
gegaan (`gewijsde`). Was het kind op dat moment zestien, dan kan het zelf binnen die termijn verklaren. -/
@[artikel "10:25" 1]
def art10_25_lid1_f (geboren gewijsde verklaring : Datum) (buitenlandsVastgesteld nlDoorOuderschap zonderKeuze : Bool) : List Keuzemaker :=
  if buitenlandsVastgesteld && nlDoorOuderschap && zonderKeuze && binnenTweeJaar verklaring gewijsde then
    .moederEnVastgesteldeOuder :: (if zestienOp geboren gewijsde then [.kind] else [])
  else []

/-- **Onder a verklaart alleen wie aan alle voorwaarden voldoet: buiten Nederland erkend, betrekking tot de erkenner, Nederlanderschap door die erkenning, geen
naamskeuze,
binnen twee jaar.** -/
theorem art10_25_lid1_a_voorwaarden (g e v : Datum) (bu be nl no : Bool) :
    art10_25_lid1_a g e v bu be nl no ≠ [] ↔ (bu = true ∧ be = true ∧ nl = true ∧ no = true ∧ binnenTweeJaar v e = true) := by
  cases bu <;> cases be <;> cases nl <;> cases no <;> cases hb : binnenTweeJaar v e <;> simp [art10_25_lid1_a, hb]

/-- **Onder a kan het kind zelf verklaren alleen als het op de erkenning zestien was, en binnen dezelfde voorwaarden.** -/
theorem art10_25_lid1_a_kind (g e v : Datum) (bu be nl no : Bool) :
    Keuzemaker.kind ∈ art10_25_lid1_a g e v bu be nl no ↔
      (bu = true ∧ be = true ∧ nl = true ∧ no = true ∧ binnenTweeJaar v e = true ∧ zestienOp g e = true) := by
  cases bu <;> cases be <;> cases nl <;> cases no <;> cases hb : binnenTweeJaar v e <;> cases hz : zestienOp g e <;>
    simp [art10_25_lid1_a, hb, hz]

/-- **Onder b is er alleen een keuze als een Nederlander het kind als minderjarige en voor de optie erkende, het bij de optie twee ouders heeft, door die optie Nederlander wordt, en
de verklaring bij die gelegenheid komt.** -/
theorem art10_25_lid1_b_voorwaarden (g e o : Datum) (ed bo mv nl bij : Bool) :
    art10_25_lid1_b g e o ed bo mv nl bij ≠ [] ↔ (ed = true ∧ art1_233_minderjarig g e mv = true ∧ e.nr ≤ o.nr ∧ bo = true ∧ nl = true ∧ bij = true) := by
  by_cases ho : e.nr ≤ o.nr <;> cases ed <;> cases bo <;> cases nl <;> cases bij <;> cases hm : art1_233_minderjarig g e mv <;> cases hz : zestienOp g o <;>
    simp [art10_25_lid1_b, hm, hz, ho]

/-- **Was het kind al vóór de erkenning meerderjarig verklaard, dan valt het niet onder b, hoe de optie ook verloopt.** -/
theorem art10_25_lid1_b_meerderjarigVerklaard (g e o : Datum) (ed bo nl bij : Bool) :
    art10_25_lid1_b g e o ed bo true nl bij = [] := by
  simp [art10_25_lid1_b, art1_233_minderjarig]

/-- **Onder b verklaart óf het kind zelf (zestien bij de optie), óf de ouders samen (jonger), nooit allebei.** -/
@[artikel "10:25" 1]
theorem art10_25_lid1_b_wie (g e o : Datum) (ed bo mv nl bij : Bool) (h : art10_25_lid1_b g e o ed bo mv nl bij ≠ []) :
    art10_25_lid1_b g e o ed bo mv nl bij = if zestienOp g o then [.kind] else [.ouders] := by
  unfold art10_25_lid1_b at h ⊢
  split
  · rfl
  · simp_all

/-- **Onder c verklaart alleen wie aan alle voorwaarden voldoet: buitenlandse adoptie, Nederlanderschap door die adoptie, geen naamskeuze, binnen twee jaar.** -/
theorem art10_25_lid1_c_voorwaarden (g w v : Datum) (bu nl no : Bool) :
    art10_25_lid1_c g w v bu nl no ≠ [] ↔ (bu = true ∧ nl = true ∧ no = true ∧ binnenTweeJaar v w = true) := by
  cases bu <;> cases nl <;> cases no <;> cases hb : binnenTweeJaar v w <;> simp [art10_25_lid1_c, hb]

/-- **Onder c kan het kind zelf verklaren alleen als het zestien was toen de uitspraak in kracht van gewijsde ging, en binnen dezelfde voorwaarden.** -/
theorem art10_25_lid1_c_kind (g w v : Datum) (bu nl no : Bool) :
    Keuzemaker.kind ∈ art10_25_lid1_c g w v bu nl no ↔
      (bu = true ∧ nl = true ∧ no = true ∧ binnenTweeJaar v w = true ∧ zestienOp g w = true) := by
  cases bu <;> cases nl <;> cases no <;> cases hb : binnenTweeJaar v w <;> cases hz : zestienOp g w <;>
    simp [art10_25_lid1_c, hb, hz]

/-- **Onder e verklaren de ouders alleen als alle voorwaarden gelden: buitenlandse geboorte, beide ouders, Nederlanderschap, geen naamskeuze, binnen twee jaar.** -/
theorem art10_25_lid1_e_voorwaarden (g v : Datum) (bu bo nl no : Bool) :
    art10_25_lid1_e g v bu bo nl no ≠ [] ↔
      (bu = true ∧ bo = true ∧ nl = true ∧ no = true ∧ binnenTweeJaar v g = true) := by
  cases bu <;> cases bo <;> cases nl <;> cases no <;> cases hb : binnenTweeJaar v g <;> simp [art10_25_lid1_e, hb]

/-- **Onder f verklaren de moeder en de vastgestelde ouder alleen als alle voorwaarden gelden, binnen twee jaar nadat de
beslissing in kracht van gewijsde ging.** -/
theorem art10_25_lid1_f_voorwaarden (g w v : Datum) (bu nl no : Bool) :
    art10_25_lid1_f g w v bu nl no ≠ [] ↔ (bu = true ∧ nl = true ∧ no = true ∧ binnenTweeJaar v w = true) := by
  cases bu <;> cases nl <;> cases no <;> cases hb : binnenTweeJaar v w <;> simp [art10_25_lid1_f, hb]

/-- **Onder f kan het kind zelf verklaren alleen als het zestien was toen de uitspraak in kracht van gewijsde ging, en binnen dezelfde voorwaarden.** -/
theorem art10_25_lid1_f_kind (g w v : Datum) (bu nl no : Bool) :
    Keuzemaker.kind ∈ art10_25_lid1_f g w v bu nl no ↔
      (bu = true ∧ nl = true ∧ no = true ∧ binnenTweeJaar v w = true ∧ zestienOp g w = true) := by
  cases bu <;> cases nl <;> cases no <;> cases hb : binnenTweeJaar v w <;> cases hz : zestienOp g w <;>
    simp [art10_25_lid1_f, hb, hz]

/-- **Onder a kan het kind zelf alleen verklaren als het op het moment van de erkenning zestien was.** -/
theorem art10_25_lid1_a_kindZestien (g e v : Datum) (bu be nl no : Bool)
    (h : Keuzemaker.kind ∈ art10_25_lid1_a g e v bu be nl no) : zestienOp g e = true := by
  unfold art10_25_lid1_a at h
  split at h
  · split at h
    · simp_all
    · simp_all
  · simp at h

/-- **Onder a verklaart niemand na de termijn van twee jaar.** -/
theorem art10_25_lid1_a_termijn (g e v : Datum) (bu be nl no : Bool) (h : binnenTweeJaar v e = false) :
    art10_25_lid1_a g e v bu be nl no = [] := by
  simp [art10_25_lid1_a, h]

/-- **Onder e kan het kind zelf niet verklaren; alleen de ouders gezamenlijk.** -/
theorem art10_25_lid1_e_geenKind (g v : Datum) (bu bo nl no : Bool) :
    Keuzemaker.kind ∉ art10_25_lid1_e g v bu bo nl no := by
  unfold art10_25_lid1_e
  split <;> simp

/-- **Voor de geboorte kunnen de ouders kiezen als een van hen dan Nederlander is; de ander hoeft dat niet te zijn. Vanaf de geboorte geldt onder d niet meer, maar
onder e.** -/
theorem art10_25_lid1_d_voorGeboorte : let d : Datum := ⟨2026, 6, 1⟩
    art10_25_lid1_d d none [false, false] = [] ∧ art10_25_lid1_d d none [false, true] = [.ouders] ∧ art10_25_lid1_d d none [true, false] = [.ouders] ∧
    art10_25_lid1_d d (some ⟨2026, 6, 2⟩) [true, true] = [.ouders] ∧ art10_25_lid1_d d (some d) [true, true] = [] ∧
    art10_25_lid1_e d d true true true true = [.ouders] ∧ art10_25_lid1_e ⟨2026, 6, 2⟩ d true true true true = [] := by
  decide +kernel

/-- Art. 10:25 lid 2: bij onder b wordt de verklaring afgelegd ten overstaan van de ambtenaar van de burgerlijke stand van de gemeente waar de
optie in ontvangst wordt genomen (`bijOptiegemeente`). In de overige gevallen kan de verklaring ten overstaan van iedere ambtenaar. -/
@[artikel "10:25" 2]
def art10_25_lid2_ambtenaar (onderdeel : Onderdeel25) (bijOptiegemeente : Bool) : Bool :=
  onderdeel != Onderdeel25.b || bijOptiegemeente

/-- **Onder b moet de verklaring bij de ambtenaar van de optiegemeente; onder de andere onderdelen niet.** -/
theorem art10_25_lid2_onderB : art10_25_lid2_ambtenaar .b false = false ∧ art10_25_lid2_ambtenaar .b true = true ∧
    ([Onderdeel25.a, .c, .d, .e, .f].all (art10_25_lid2_ambtenaar · false)) = true := by decide

/-- Art. 10:25 lid 3: heeft het kind naast de Nederlandse nog een of meer andere nationaliteiten, dan kan ook de geslachtsnaam worden gekozen die
het kind alleen volgens het recht van een van die andere nationaliteiten zou kunnen krijgen. `volgensVreemdRecht`: invoer, of die naam alleen
uit dat recht volgt. `p`: de nationaliteiten van het kind na de gebeurtenis waar het onderdeel over gaat, dus onder b met
het Nederlanderschap door de optie, en onder d zoals zij bij de geboorte zullen zijn. `naRegistratie`: de nationaliteiten die het kind "na registratie zal verkrijgen". -/
@[artikel "10:25" 3]
def art10_25_lid3_vreemdeNaam (p : Nationaliteiten) (naRegistratie : List Staat) (volgensVreemdRecht : Geslachtsnaam → Bool) (k : Geslachtsnaam) : Bool :=
  p.staten.contains nederland && (p.staten ++ naRegistratie).any (· != nederland) && volgensVreemdRecht k

/-- De naam die bij een keuze van onderdeel `o` mag: wat 1:5 voor dat geval toestaat, of een naam van lid 3. De nationaliteiten van het kind en
het andere recht zijn invoer. Onder lid 1 onder g telt de andere nationaliteit niet mee: dat zit in deze functie. -/
@[artikel "10:25" 1, artikel "10:25" 3]
def art10_25_naamMag (o : Onderdeel25) (n : Naambronnen) (p : Nationaliteiten) (naRegistratie : List Staat) (volgensVreemdRecht : Geslachtsnaam → Bool)
    (k : Geslachtsnaam) : Bool :=
  o.naamgeval.keuzeToegestaan n k || art10_25_lid3_vreemdeNaam p naRegistratie volgensVreemdRecht k

/-- **Onder lid 1 onder g telt de andere nationaliteit niet mee: een naam die 1:5 voor het onderdeel toestaat, mag ook als het kind geen andere
nationaliteit heeft, en met elke nationaliteit.** -/
theorem art10_25_lid1_g_lid1Naam (o : Onderdeel25) (n : Naambronnen) (p : Nationaliteiten) (na : List Staat) (f : Geslachtsnaam → Bool) (k : Geslachtsnaam)
    (h : o.naamgeval.keuzeToegestaan n k = true) : art10_25_naamMag o n p na f k = true := by
  simp [art10_25_naamMag, h]

/-- **Voor een naam die niet uit lid 3 volgt, maakt een andere nationaliteit van het kind geen verschil: lid 1 onder g.** -/
theorem art10_25_lid1_g_onverschillig (o : Onderdeel25) (n : Naambronnen) (p q : Nationaliteiten) (na : List Staat) (f : Geslachtsnaam → Bool)
    (k : Geslachtsnaam) (hf : f k = false) : art10_25_naamMag o n p na f k = art10_25_naamMag o n q na f k := by
  simp [art10_25_naamMag, art10_25_lid3_vreemdeNaam, hf]

/-- **De oorspronkelijke naam van het kind kan onder c, bij een adoptie door twee personen, maar onder a niet.** Het voorbeeld: de moeder heet De Vries,
de erkenner Smit, het kind Jansen; het kind heeft
alleen de Nederlandse nationaliteit, dus lid 3 speelt niet. -/
theorem art10_25_cWelANiet :
    art10_25_naamMag .c ⟨["De Vries"], ["Smit"], ["Jansen"]⟩ { staten := [nederland] } [] (fun _ => false) ["Jansen"] = true ∧
      art10_25_naamMag .a ⟨["De Vries"], ["Smit"], ["Jansen"]⟩ { staten := [nederland] } [] (fun _ => false) ["Jansen"] = false := by
  constructor
  · decide
  · decide

/-- **De namen die c toestaat, zijn die van lid 3 zin 2, en ook die van zin 1 en zin 4: voor twee adoptanten maakt de zin niet uit.** -/
theorem art10_25_lid1_c_zinnen (n : Naambronnen) (k : Geslachtsnaam) :
    Naamgeval.adoptieGehuwdManVrouw.keuzeToegestaan n k = (Onderdeel25.naamgeval .c).keuzeToegestaan n k ∧
      Naamgeval.partneradoptie.keuzeToegestaan n k = (Onderdeel25.naamgeval .c).keuzeToegestaan n k := by
  constructor <;> rfl

/-- **Een naam die 1:5 voor onderdeel a niet toestaat, en die ook geen naam van lid 3 is, kan onder a niet.** -/
theorem art10_25_naamUit15 (n : Naambronnen) (p : Nationaliteiten) (na : List Staat) (f : Geslachtsnaam → Bool) (k : Geslachtsnaam)
    (h1 : Naamgeval.erkenning.keuzeToegestaan n k = false)
    (h2 : art10_25_lid3_vreemdeNaam p na f k = false) : art10_25_naamMag .a n p na f k = false := by
  simp [art10_25_naamMag, Onderdeel25.naamgeval, h1, h2]

/-- **Voor een tweede kind geven art. 10:25 en art. 1:5 lid 8 een andere uitkomst.** Het eerste kind heet Smit, naar de vader; het tweede is in Spanje geboren en heet in de akte García.
Onder e staat art. 10:25 de naam De Vries toe. Naar Boek 1 telt die keuze niet: het kind houdt García, tot de ouders verklaren dat het net zo heet als het eerste. -/
theorem art10_25_volgendKind :
    let n : Naambronnen := ⟨["De Vries"], ["Smit"], []⟩
    let kind : Naamsituatie :=
      { geval := Onderdeel25.e.naamgeval, bronnen := n, eerdere := [{ naam := ["Smit"] }], afwijkend := some ["García"],
        keuzeOuders := some ⟨["De Vries"], .aangifte⟩ }
    art10_25_naamMag .e n { staten := [nederland, "Spanje"] } [] (fun _ => false) ["De Vries"] = true ∧ kind.naam = ["García"] ∧
      { kind with verklaardZelfdeNaam := true }.naam = ["Smit"] ∧ { kind with eerdere := [] }.naam = ["De Vries"] := by decide

/-- **Lid 3 geeft alleen een extra naam aan een kind dat Nederlander is en nog een andere nationaliteit heeft, of die na de registratie zal krijgen.** -/
theorem art10_25_lid3_grenzen : let ja : Geslachtsnaam → Bool := fun _ => true
    art10_25_lid3_vreemdeNaam { staten := [nederland, "Spanje"] } [] ja ["García"] = true ∧
    art10_25_lid3_vreemdeNaam { staten := [nederland] } ["Spanje"] ja ["García"] = true ∧
    art10_25_lid3_vreemdeNaam { staten := [nederland] } [] ja ["García"] = false ∧
    art10_25_lid3_vreemdeNaam { staten := ["Spanje", "Italië"] } [] ja ["García"] = false ∧
    art10_25_lid3_vreemdeNaam { staten := [nederland, "Spanje"] } [] (fun _ => false) ["García"] = false := by decide

/-- Art. 10:22 lid 2 met art. 10:25 onder b: er is bij de optie geldig een naam gekozen: door wie dat mocht (`door`; `none`: niemand), een naam die mocht (`naamMag`,
`art10_25_naamMag`), ten overstaan van de ambtenaar van de gemeente waar de optie in ontvangst is genomen (lid 2). -/
@[artikel "10:22" 2, artikel "10:25" 1, artikel "10:25" 2]
def art10_25_b_gekozen (keuzemakers : List Keuzemaker) (door : Option Keuzemaker) (naamMag bijOptiegemeente : Bool) : Bool :=
  door.any keuzemakers.contains && naamMag && art10_25_lid2_ambtenaar .b bijOptiegemeente

/-- **De naam verandert bij de optie pas als er echt is gekozen, door wie dat mag, voor een naam die mag en bij de juiste ambtenaar.** Kiezen de ouders terwijl het kind al
zestien is, dan verandert er niets. -/
theorem art10_22_lid2_keuzeBijOptie : let k := art10_25_lid1_b ⟨2010, 1, 1⟩ ⟨2015, 1, 1⟩ ⟨2026, 9, 1⟩ true true false true true
    let wijzigt := fun door mag amb => art10_22_lid2_wijzigt (.optie (art10_25_b_gekozen k door mag amb) false false false)
    wijzigt (some .kind) true true = true ∧ wijzigt (some .ouders) true true = false ∧ wijzigt none true true = false ∧
    wijzigt (some .kind) false true = false ∧ wijzigt (some .kind) true false = false := by decide +kernel

/-! ## Akten van voor 1990 (art. 10:26) -/

/-- Art. 10:26: de vermelding van de geslachtsnaam en de voornamen in een akte die vóór 1 januari 1990 in de registers is opgenomen, wordt op
verzoek van een belanghebbende gewijzigd volgens deze titel, door een latere vermelding. Gaat het om een vreemdeling (`vreemdeling`), dan moet de
wijziging blijken uit een stuk van een bevoegde autoriteit van het land van zijn nationaliteit (`stuk`). -/
@[artikel "10:26"]
def art10_26_wijzigt (opgenomen : Datum) (verzoek vreemdeling stuk : Bool) : Bool :=
  verzoek && decide (opgenomen.nr < (⟨1990, 1, 1⟩ : Datum).nr) && (!vreemdeling || stuk)

/-- De geslachtsnaam en de voornamen in een akte. -/
structure Aktenaam where
  geslachtsnaam : Geslachtsnaam
  voornamen : List String
  deriving DecidableEq, Repr

/-- Een akte met de namen zoals zij is opgemaakt, en de latere vermeldingen. -/
structure Aktevermelding where
  akte : Aktenaam
  latereVermeldingen : List Aktenaam := []
  deriving DecidableEq, Repr

/-- Art. 10:26, eerste en derde zin: de wijziging, van geslachtsnaam en voornamen, gebeurt "door de plaatsing van een latere vermelding". De akte zelf blijft dus
zoals zij was. `volgensTitel`: de namen volgens deze titel. -/
@[artikel "10:26"]
def art10_26_naWijziging (wijzigt : Bool) (volgensTitel : Aktenaam) (v : Aktevermelding) : Aktevermelding :=
  if wijzigt then { v with latereVermeldingen := v.latereVermeldingen ++ [volgensTitel] } else v

/-- **Een wijziging komt als latere vermelding bij de akte, met geslachtsnaam en voornamen; de oorspronkelijke tekst verandert nooit.** -/
theorem art10_26_akteBlijft (w : Bool) (n : Aktenaam) (v : Aktevermelding) : (art10_26_naWijziging w n v).akte = v.akte ∧
    (art10_26_naWijziging true n v).latereVermeldingen = v.latereVermeldingen ++ [n] ∧ art10_26_naWijziging false n v = v := by
  cases w <;> simp [art10_26_naWijziging]

/-- **Voor een akte van voor 1990 telt een Nederlander zonder stuk mee, en een vreemdeling met het stuk van zijn autoriteit.** -/
theorem art10_26_stukOfNl :
    art10_26_wijzigt ⟨1980, 1, 1⟩ true true true = true ∧ art10_26_wijzigt ⟨1980, 1, 1⟩ true false false = true ∧
      art10_26_wijzigt ⟨1989, 12, 31⟩ true false false = true ∧ art10_26_wijzigt ⟨1980, 1, 1⟩ false false true = false := by
  decide +kernel

/-- **Een akte die op of na 1 januari 1990 is opgenomen, wordt niet volgens art. 10:26 gewijzigd.** -/
theorem art10_26_na1990 (d : Datum) (h : (⟨1990, 1, 1⟩ : Datum).nr ≤ d.nr) (v vr st : Bool) :
    art10_26_wijzigt d v vr st = false := by
  simp [art10_26_wijzigt, Nat.not_lt.mpr h]

/-- **Bij een vreemdeling zonder stuk van de autoriteit van zijn nationaliteit wordt een akte van voor 1990 niet gewijzigd.** -/
theorem art10_26_vreemdZonderStuk (d : Datum) (h : d.nr < (⟨1990, 1, 1⟩ : Datum).nr) :
    art10_26_wijzigt d true true false = false := by
  simp [art10_26_wijzigt, h]

/-! ## Vereist: wat in een andere regeling ligt en hier nog niet in Lean staat -/

vereist WetOpDeRechtsbijstand voor art10_23_lid2_kosteloos omdat "art. 10:23 lid 2: het verzoek van een belanghebbende wordt van rechtswege kosteloos behandeld; de Wet op de rechtsbijstand staat in Lean zonder regels en het artikel is niet vastgesteld (geen netwerk, de XML van die wet is niet in de cache)"

end Wetgeving.BurgerlijkWetboek
