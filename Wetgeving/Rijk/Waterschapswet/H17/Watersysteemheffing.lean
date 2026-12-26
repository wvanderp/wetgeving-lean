import Wetgeving.Rijk.Gemeentewet.H15.OnroerendeZaakbelastingen
import Wetgeving.Rijk.Omgevingswet.H02.Waterschap
import Wetgeving.Rijk.Waterschapswet.H16.Belastingen
import Wetgeving.Rijk.Waterschapswet.H17.Kostentoedeling

/-!
# Waterschapswet, hoofdstuk XVII en XVIIa: de watersysteemheffing en de wegenheffing (art. 116–119, 121–122b)

Bron: BWBR0005108, toestand van 1 januari 2026.
<https://wetten.overheid.nl/BWBR0005108/2026-01-01>

De verdeling van de kosten over de categorieën (art. 120) staat in `H17/Kostentoedeling.lean`. Sinds 1 januari 2026 (Stb. 2025, 63) kunnen woningen en andere gebouwen een verschillend tarief hebben, en is de oude opslag van 400% voor wegen weg. Overgangsrecht
is er voor deze heffing niet: art. 166 gaat alleen over de zuiveringsheffing.
-/

namespace Wetgeving.Waterschapswet

/-! ## Art. 116 en 118: wat voor zaak is het? -/

/-- Een stuk grond dat natuurterrein kan zijn (art. 116). -/
@[artikel "116"]
inductive Terrein where
  /-- `duurzaamNatuur`: inrichting en beheer zijn (nagenoeg) geheel en duurzaam afgestemd op behoud of ontwikkeling van natuur. -/
  | grond (duurzaamNatuur : Bool)
  /-- Bos of open water, met de oppervlakte in vierkante meter. -/
  | bosOfOpenWater (m2 : Nat)
  deriving DecidableEq, Repr

/-- Art. 116: is het een natuurterrein? Interpretatiekeuze: de grens van één hectare geldt voor bossen én open wateren; de zin kan ook zo worden gelezen dat zij alleen voor open water geldt. -/
@[artikel "116"]
def Terrein.natuurterrein : Terrein → Bool
  | .grond duurzaamNatuur => duurzaamNatuur
  | .bosOfOpenWater m2 => decide (10000 ≤ m2)

/-- **Een productiebos van één hectare telt als natuur, een weiland met bloemen niet vanzelf.** -/
theorem natuurterrein_grens (n : Bool) : (Terrein.bosOfOpenWater 10000).natuurterrein = true ∧ (Terrein.bosOfOpenWater 9999).natuurterrein = false ∧ (Terrein.grond n).natuurterrein = n := ⟨by decide, by decide, rfl⟩

/-- De eigenaren die watersysteemheffing betalen, naast de ingezetenen (art. 117 lid 1 onder b–d). -/
@[artikel "117" 1, artikel "118" 1, artikel "118" 3, artikel "118" 4]
inductive Zaaksoort where
  | ongebouwd | natuur | gebouwd
  deriving DecidableEq, Repr

/-- Een deel van een kadastraal perceel (art. 118). -/
@[artikel "118" 1, artikel "118" 2, artikel "118" 5]
structure Perceelsdeel where
  /-- Lid 1: een gebouwd eigendom, of een deel of samenstel daarvan. -/
  gebouwd : Bool
  /-- Lid 2: ongebouwd, maar het vormt een samenstel met een gebouwd eigendom, zoals een tuin. -/
  samenstelMetGebouwd : Bool := false
  /-- Lid 2: de waarde blijft bij de Wet WOZ buiten aanmerking (art. 18 lid 4 van die wet). -/
  buitenWozWaarde : Bool := false
  /-- Lid 5: openbare weg of waterweg, spoorbaan of waterverdedigingswerk van een publiekrechtelijke rechtspersoon. -/
  openbaarWerk : Bool := false
  /-- Lid 5: het deel dient als woning. -/
  dientAlsWoning : Bool := false
  terrein : Terrein := .grond false
  deriving DecidableEq, Repr

vereist WetWaarderingOnroerendeZaken art "18" lid 4 voor Perceelsdeel omdat "ongebouwde eigendommen waarvan de waarde buiten aanmerking blijft"

/-- Art. 118 lid 1–5: tot welke soort zaak het deel hoort. Eerst de openbare werken, dan wat gebouwd is of erbij hoort, dan de natuur; de rest is ongebouwd. -/
@[artikel "118" 1, artikel "118" 2, artikel "118" 3, artikel "118" 4, artikel "118" 5]
def Perceelsdeel.soort (p : Perceelsdeel) : Zaaksoort :=
  if p.openbaarWerk && !p.dientAlsWoning then .ongebouwd
  else if p.gebouwd || (p.samenstelMetGebouwd && !p.buitenWozWaarde) then .gebouwd
  else if p.terrein.natuurterrein then .natuur else .ongebouwd

/-- **Een snelweg en een dijk betalen als weiland**, ook al zijn het bouwwerken; de dijkwoning erop betaalt als huis. Een tuin hoort bij het huis, en een landgoedbos dat voor de WOZ niet meetelt bij de natuur. -/
theorem perceelsdeel_soort (g s w o : Bool) (t : Terrein) : (Perceelsdeel.mk g s w true false t).soort = .ongebouwd ∧ (Perceelsdeel.mk true s w o true t).soort = .gebouwd ∧ (Perceelsdeel.mk false true false false false t).soort = .gebouwd ∧
    (Perceelsdeel.mk false true true false false (.bosOfOpenWater 20000)).soort = .natuur ∧ (Perceelsdeel.mk false false w false false (.grond false)).soort = .ongebouwd ∧ (Perceelsdeel.mk true s w false false t).soort = .gebouwd := by
  cases g <;> cases s <;> cases w <;> cases o <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Wat over een inwoner vaststaat bij het begin van het kalenderjaar (art. 116). -/
@[artikel "116", artikel "117" 1]
structure Bewoner where
  /-- Volgens de basisregistratie personen woont hij in het gebied. -/
  woontInGebied : Bool
  /-- Hij heeft daar het gebruik van een woonruimte. -/
  gebruiktWoonruimte : Bool
  /-- Hij hoort bij een huishouden van meer personen. -/
  gezamenlijkHuishouden : Bool := false
  /-- De heffingsambtenaar wees hem voor dat huishouden aan. -/
  aangewezen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 116 en 117 lid 1 onder a: krijgt hij als ingezetene een aanslag? Per huishouden één, op naam van wie de ambtenaar aanwijst. -/
@[artikel "116", artikel "117" 1]
def Bewoner.heffingplichtig (b : Bewoner) : Bool := b.woontInGebied && b.gebruiktWoonruimte && (!b.gezamenlijkHuishouden || b.aangewezen)

/-- **Een gezin betaalt evenveel als iemand alleen**: één bedrag per woonruimte. -/
theorem bewoner_elkeEis (w g a : Bool) : (Bewoner.mk w g false a).heffingplichtig = (w && g) ∧ (Bewoner.mk w g true a).heffingplichtig = (w && g && a) := by cases w <;> cases g <;> cases a <;> decide

/-! ## Art. 117: waaraan het geld wordt besteed -/

/-- Art. 117 lid 3 en 122d lid 5 onder d: hoeveel hernieuwbare energie het waterschap uit de heffing mag opwekken, als veelvoud van zijn primaire energiegebruik voor die taak: twee keer bij de watersysteemheffing, drie keer bij de zuiveringsheffing. -/
@[artikel "117" 3, artikel "122d" 5]
def energieMaximum (primairGebruik : Nat) : Waterschapsbelasting → Nat
  | .watersysteemheffing => 2 * primairGebruik
  | .zuiveringsheffing => 3 * primairGebruik
  | .precario | .rechten | .wegenheffing => 0

/-- Waarvoor de opbrengst van de watersysteemheffing dient (art. 117 lid 1–3). -/
@[artikel "117" 1, artikel "117" 2, artikel "117" 3]
inductive BestedingWatersysteem where
  | beheerWatersystemen
  /-- Lid 2: de bijdrage aan het Rijk voor de dijkversterking. -/
  | bijdrageHoogwaterbescherming
  /-- Lid 3: `onvermijdelijk`: de gecompenseerde uitstoot komt van het waterbeheer en is redelijkerwijs niet te vermijden. In kWh. -/
  | hernieuwbareEnergie (onvermijdelijk : Bool) (opwek primairGebruik : Nat)
  | ander
  deriving DecidableEq, Repr

vereist Waterwet art "7.24" voor BestedingWatersysteem omdat "lid 2: de verschuldigde bijdrage"

/-- Art. 117 lid 1–3: mag de opbrengst hieraan worden besteed? -/
@[artikel "117" 1, artikel "117" 2, artikel "117" 3]
def BestedingWatersysteem.mag : BestedingWatersysteem → Bool
  | .beheerWatersystemen | .bijdrageHoogwaterbescherming => true
  | .hernieuwbareEnergie onvermijdelijk opwek gebruik => onvermijdelijk && decide (opwek ≤ energieMaximum gebruik .watersysteemheffing)
  | .ander => false

/-- Art. 117 lid 4 en 122d lid 7: hoe het primaire energiegebruik wordt bepaald, staat in een ministeriële regeling; die moet er komen. Zij berust op deze wet. -/
@[artikel "117" 4, artikel "122d" 7]
def energiegebruikRegeling : Grondwet.Opdracht := ⟨.bijOfKrachtens, true⟩

/-- **Een waterschap mag van belastinggeld een zonnepark bouwen, tot twee keer het eigen gebruik voor het waterbeheer.** Voor de zuivering is het drie keer. -/
theorem energie_grenzen (o : Bool) (g : Nat) : (BestedingWatersysteem.hernieuwbareEnergie o (2 * g) g).mag = o ∧ (BestedingWatersysteem.hernieuwbareEnergie true (2 * g + 1) g).mag = false ∧ BestedingWatersysteem.beheerWatersystemen.mag = true ∧ BestedingWatersysteem.bijdrageHoogwaterbescherming.mag = true ∧
    BestedingWatersysteem.ander.mag = false ∧ energieMaximum g .zuiveringsheffing = energieMaximum g .watersysteemheffing + g ∧ energiegebruikRegeling.nageleefd (some .krachtensWet) = true ∧ energiegebruikRegeling.nageleefd none = false := by
  refine ⟨by simp [BestedingWatersysteem.mag, energieMaximum], ?_, rfl, rfl, rfl, ?_, by decide, by decide⟩
  · have : ¬ 2 * g + 1 ≤ 2 * g := by omega
    simp [BestedingWatersysteem.mag, energieMaximum, this]
  simp only [energieMaximum]; omega

/-! ## Art. 119: wie voor een zaak betaalt -/

/-- Een recht op een onroerende zaak (art. 119 lid 2). -/
@[artikel "119" 2]
inductive Zakelijkrecht where
  | eigendom | beklemming | erfpacht
  /-- `alleenLeidingen`: uitsluitend gevestigd voor aanleg of onderhoud van leidingen. -/
  | opstal (alleenLeidingen : Bool)
  | vruchtgebruik | gebruik | bewoning
  deriving DecidableEq, Repr

/-- Art. 119 lid 2 en 3: hoe hoger, hoe eerder de gerechtigde betaalt; `none`: hij betaalt niet. Bij een recht voor leidingen blijft de eigenaar heffingplichtig. -/
@[artikel "119" 2, artikel "119" 3]
def Zakelijkrecht.rang : Zakelijkrecht → Option Nat
  | .eigendom => some 0
  | .beklemming | .erfpacht => some 1
  | .opstal alleenLeidingen => if alleenLeidingen then none else some 2
  | .vruchtgebruik | .gebruik | .bewoning => some 3

/-- Art. 119 lid 2 en 3: gaat dit recht voor het andere? -/
@[artikel "119" 2, artikel "119" 3]
def Zakelijkrecht.gaatVoor (a b : Zakelijkrecht) : Bool :=
  match a.rang, b.rang with
  | some x, some y => decide (y < x)
  | some _, none => true
  | none, _ => false

/-- **De erfpachter betaalt en niet de eigenaar van de grond; bij een hoogspanningskabel blijft het de eigenaar.** Een vruchtgebruiker gaat voor iedereen. -/
theorem zakelijkrecht_volgorde (l : Bool) : Zakelijkrecht.erfpacht.gaatVoor .eigendom = true ∧ Zakelijkrecht.beklemming.gaatVoor .eigendom = true ∧ (Zakelijkrecht.opstal l).gaatVoor .erfpacht = !l ∧ Zakelijkrecht.eigendom.gaatVoor (.opstal l) = l ∧
    [Zakelijkrecht.vruchtgebruik, .gebruik, .bewoning].all (fun r => r.gaatVoor (.opstal l) && r.gaatVoor .erfpacht && r.gaatVoor .beklemming && r.gaatVoor .eigendom) = true ∧ Zakelijkrecht.eigendom.gaatVoor .erfpacht = false := by cases l <;> decide

/-- Erfpacht en beklemming staan op gelijke hoogte, en ook vruchtgebruik, gebruik en bewoning. -/
theorem zakelijkrecht_gelijk (a b : Zakelijkrecht) (h : a.rang = b.rang) (hn : a.rang.isSome = true) : a.gaatVoor b = false ∧ Zakelijkrecht.erfpacht.rang = Zakelijkrecht.beklemming.rang ∧ Zakelijkrecht.vruchtgebruik.rang = Zakelijkrecht.gebruik.rang ∧ Zakelijkrecht.gebruik.rang = Zakelijkrecht.bewoning.rang := by
  refine ⟨?_, rfl, rfl, rfl⟩
  unfold Zakelijkrecht.gaatVoor
  rw [← h]
  cases hr : a.rang with
  | none => simp [hr] at hn
  | some x => simp

/-- Art. 119 lid 1 en 122 lid 6: geldt deze persoon als rechthebbende? Wie bij het begin van het kalenderjaar in de basisregistratie kadaster staat, tenzij blijkt dat hij dat niet is. Voor de peiling over een wateraanvoerproject telt het moment van die peiling. -/
@[artikel "119" 1, artikel "122" 6]
def art119_rechthebbende (inKadaster blijktGeenRechthebbende : Bool) : Bool := inKadaster && !blijktGeenRechthebbende

theorem art119_weerlegbaar (k b : Bool) : art119_rechthebbende k b = true ↔ k = true ∧ b = false := by simp [art119_rechthebbende]

/-! ## Art. 121: maatstaf en tarief -/

/-- De heffingsmaatstaf per categorie (art. 121 lid 1). -/
@[artikel "121" 1]
inductive Maatstaf where
  /-- a: een gelijk bedrag per woonruimte. -/
  | perWoonruimte
  /-- b en c: een gelijk bedrag per hectare. -/
  | perHectare
  /-- d: een percentage van de WOZ-waarde, met een eigen percentage voor woningen en voor andere zaken. -/
  | percentageWaarde
  deriving DecidableEq, Repr

/-- Art. 121 lid 1: de maatstaf; `none` staat voor de ingezetenen. -/
@[artikel "121" 1]
def maatstaf : Option Zaaksoort → Maatstaf
  | none => .perWoonruimte
  | some .ongebouwd | some .natuur => .perHectare
  | some .gebouwd => .percentageWaarde

vereist WetWaarderingOnroerendeZaken art "22" voor maatstaf omdat "onder d: de waarde op de voet van hoofdstuk IV"

/-- Art. 121 lid 3: blijft dit deel van een gebouwde zaak buiten de maatstaf? Kerken, zuiveringswerken, losse werktuigen en waterbeheersingswerken, behalve de delen die als woning dienen. Kassen, landgoederen en wat een gemeente zelf vrijstelt, tellen mee. -/
@[artikel "121" 3, artikel "121" 4]
def deelVrijgesteld (d : Gemeentewet.Deel) : Bool :=
  match d.vrijstelling with
  | some .eredienst | some .afvalwaterzuivering | some .waterwerken => !d.isWoning
  | some .werktuigen => true
  | _ => false

/-- Art. 121 lid 1 onder d en lid 3: de waarde waarover een gebouwde zaak wordt aangeslagen. -/
@[artikel "121" 1, artikel "121" 3]
def heffingswaarde (z : Gemeentewet.OnroerendeZaak) : Nat := Gemeentewet.waardeVan (!deelVrijgesteld ·) z.delen

/-- **Een kweker betaalt de gemeente niets over zijn kassen, maar het waterschap wel.** Wie voor de onroerendezaakbelasting betaalt, betaalt bij het waterschap over minstens zoveel waarde. -/
theorem heffingswaarde_naastOzb (z : Gemeentewet.OnroerendeZaak) : z.maatstafEigenaar ≤ heffingswaarde z ∧ heffingswaarde ⟨[⟨800, .geen, false, true, some .glasopstanden⟩]⟩ = 800 ∧ (Gemeentewet.OnroerendeZaak.mk [⟨800, .geen, false, true, some .glasopstanden⟩]).maatstafEigenaar = 0 ∧
    heffingswaarde ⟨[⟨500, .geen, false, true, some .eredienst⟩, ⟨200, .volledig, true, true, some .eredienst⟩, ⟨90, .geen, false, true, some .werktuigen⟩, ⟨70, .geen, false, true, some .afvalwaterzuivering⟩, ⟨60, .geen, false, true, some .waterwerken⟩]⟩ = 200 := by
  refine ⟨Gemeentewet.waardeVan_le _ _ (fun d h => ?_) _, by decide, by decide, by decide⟩
  obtain ⟨w, f, i, g, v⟩ := d
  rcases v with _ | v
  · rfl
  · cases v <;> cases i <;> cases g <;> simp_all [Gemeentewet.Deel.vrijgesteld, deelVrijgesteld]

/-- De waarden en tarieven waarmee art. 121 lid 2 rekent. Waarden: alle woningen, en alle andere gebouwde zaken, in het gebied samen. -/
@[artikel "121" 2]
structure Tariefverhouding where
  /-- De waarde twee jaar vóór de inwerkingtreding van het lid, dus 1 januari 2024. -/
  woningen2024 : Nat
  overig2024 : Nat
  woningenNu : Nat
  overigNu : Nat
  /-- De percentages, in een vaste eenheid. -/
  tariefWoningen : Nat
  tariefOverig : Nat
  deriving DecidableEq, Repr

/-- Art. 121 lid 2: staat het tarief voor niet-woningen tot dat voor woningen als de waardeontwikkeling van woningen tot die van niet-woningen? Kruislings vermenigvuldigd, zonder delen. -/
@[artikel "121" 2]
def Tariefverhouding.klopt (t : Tariefverhouding) : Bool := t.tariefOverig * (t.overigNu * t.woningen2024) == t.tariefWoningen * (t.woningenNu * t.overig2024)

/-- **Stijgen huizen meer in waarde dan bedrijven, dan gaat het tarief voor bedrijven omhoog.** De regel houdt de verdeling van 2024 vast: woningen samen en andere gebouwen samen brengen steeds in dezelfde verhouding geld op als hun waarden in 2024, hoe de prijzen ook lopen. -/
theorem tariefverhouding_vast (t : Tariefverhouding) (h : t.klopt = true) : (t.tariefOverig * t.overigNu) * t.woningen2024 = (t.tariefWoningen * t.woningenNu) * t.overig2024 ∧
    (Tariefverhouding.mk 1000 500 1200 500 100 120).klopt = true ∧ (Tariefverhouding.mk 1000 500 1200 500 100 100).klopt = false ∧ (Tariefverhouding.mk 1000 500 1000 500 100 100).klopt = true := by
  refine ⟨?_, by decide, by decide, by decide⟩
  simp only [Tariefverhouding.klopt, beq_iff_eq, ← Nat.mul_assoc] at h; exact h

/-- Ieder in een categorie betaalt naar dezelfde maatstaf. Ingezetenen en eigenaren van grond merken van de WOZ-waarde niets. -/
theorem maatstaf_wie (z : Zaaksoort) : maatstaf none = .perWoonruimte ∧ (maatstaf (some z) = .percentageWaarde ↔ z = .gebouwd) ∧ maatstaf (some .ongebouwd) = .perHectare ∧ maatstaf (some .natuur) = .perHectare := by cases z <;> decide

/-! ## Art. 122: hoger en lager tarief -/

/-- Waarom een zaak een ander tarief heeft (art. 122 lid 1–3). -/
@[artikel "122" 1, artikel "122" 2, artikel "122" 3]
inductive Differentiatie where
  /-- Lid 1: buitendijks. -/
  | buitendijks
  /-- Lid 1: volgens de legger van art. 2.39 Omgevingswet als waterberging gebruikt. -/
  | waterberging (inLegger : Bool)
  /-- Lid 2: in een bemalen gebied. -/
  | bemalen
  /-- Lid 3 onder a: in hoofdzaak glasopstanden. -/
  | glasopstanden
  /-- Lid 3 onder b. -/
  | verhardeOpenbareWeg
  /-- Lid 3 onder c: ongebouwd, waar een wateraanvoerproject tot stand komt; `gedragen`: na de peiling van lid 5. -/
  | wateraanvoer (gedragen : Bool)
  deriving DecidableEq, Repr

/-- Art. 122 lid 1–3 en 5: (hoogste verlaging, hoogste verhoging) in procenten. -/
@[artikel "122" 1, artikel "122" 2, artikel "122" 3, artikel "122" 5]
def Differentiatie.grenzen : Differentiatie → Nat × Nat
  | .buitendijks => (75, 0)
  | .waterberging inLegger => if inLegger then (75, 0) else (0, 0)
  | .bemalen | .glasopstanden | .verhardeOpenbareWeg => (0, 100)
  | .wateraanvoer gedragen => if gedragen then (0, 100) else (0, 0)

/-- Art. 122 lid 1–4: mag dit tarief? `basis`: het gewone tarief. De afwijkingen kunnen naast elkaar. Interpretatiekeuze: de percentages worden dan opgeteld; de wet zegt niet of het optellen of vermenigvuldigen is. -/
@[artikel "122" 1, artikel "122" 2, artikel "122" 3, artikel "122" 4]
def tariefMag (basis tarief : Nat) (redenen : List Differentiatie) : Bool :=
  let omlaag := (redenen.map (·.grenzen.1)).sum
  let omhoog := (redenen.map (·.grenzen.2)).sum
  decide ((100 - omlaag) * basis ≤ 100 * tarief) && decide (100 * tarief ≤ (100 + omhoog) * basis)

/-- **Een kas in een bemalen polder kan drie keer het gewone tarief betalen**, een weiland buiten de dijk een kwart. Wegen kunnen sinds 2026 nog hooguit het dubbele betalen, waar dat eerst vijf keer kon zijn. -/
theorem tarief_grenzen (l g : Bool) : tariefMag 100 300 [.bemalen, .glasopstanden] = true ∧ tariefMag 100 301 [.bemalen, .glasopstanden] = false ∧ tariefMag 100 25 [.buitendijks] = true ∧ tariefMag 100 24 [.buitendijks] = false ∧ tariefMag 100 200 [.verhardeOpenbareWeg] = true ∧
    tariefMag 100 201 [.verhardeOpenbareWeg] = false ∧ tariefMag 100 101 [] = false ∧ tariefMag 100 99 [] = false ∧ tariefMag 100 25 [.waterberging l] = l ∧ tariefMag 100 200 [.wateraanvoer g] = g ∧ tariefMag 100 125 [.buitendijks, .bemalen] = true := by cases l <;> cases g <;> decide

/-- Art. 122 lid 1 met art. 2.39 Omgevingswet: een waterberging krijgt alleen korting als zij in de legger staat; van een vrijgesteld werk is er geen legger. -/
theorem waterberging_legger (w v : Bool) : (Differentiatie.waterberging (Omgevingswet.art2_39_inLegger w v)).grenzen = if w && !v then (75, 0) else (0, 0) := by cases w <;> cases v <;> rfl

/-- De peiling voor een wateraanvoerproject (art. 122 lid 5). -/
@[artikel "122" 5]
structure Wateraanvoerpeiling where
  /-- a: het aantal belanghebbenden dat om het project vroeg. -/
  verzoeken : Nat
  /-- b: alle potentiële heffingplichtigen konden zich binnen een redelijke termijn uitspreken. -/
  gelegenheid : Bool
  potentieel : Nat
  voor : Nat
  tegen : Nat
  deriving DecidableEq, Repr

/-- Art. 122 lid 5: mag de opslag? Minstens één verzoek, minstens de helft sprak zich uit, en daarvan is minstens twee derde vóór. -/
@[artikel "122" 5]
def Wateraanvoerpeiling.gedragen (p : Wateraanvoerpeiling) : Bool :=
  decide (1 ≤ p.verzoeken) && p.gelegenheid && decide (p.potentieel ≤ 2 * (p.voor + p.tegen)) && decide (2 * (p.voor + p.tegen) ≤ 3 * p.voor) && decide (0 < p.voor)

/-- **Een derde van de grondeigenaren kan de anderen aan een wateraanvoerproject laten meebetalen**: van honderd eigenaren zijn vierendertig stemmen vóór en
zestien tegen genoeg. -/
theorem wateraanvoer_derde (g : Bool) : (Wateraanvoerpeiling.mk 1 g 100 34 16).gedragen = g ∧ (Wateraanvoerpeiling.mk 0 true 100 34 16).gedragen = false ∧ (Wateraanvoerpeiling.mk 1 true 100 34 15).gedragen = false ∧ (Wateraanvoerpeiling.mk 1 true 100 34 17).gedragen = true ∧
    (Wateraanvoerpeiling.mk 1 true 100 34 18).gedragen = false ∧ (∀ p : Wateraanvoerpeiling, p.gedragen = true → p.potentieel ≤ 3 * p.voor) := by
  refine ⟨by cases g <;> decide, by decide, by decide, by decide, by decide, fun p h => ?_⟩
  simp only [Wateraanvoerpeiling.gedragen, Bool.and_eq_true, decide_eq_true_eq] at h; omega

/-- Art. 122 lid 7: mag het percentage van de opslag voor wateraanvoer per zaak verschillen? Ja; het belang bij het project mag dan meetellen, bijvoorbeeld door de ligging. Bij de andere gronden zegt de wet dat niet. -/
@[artikel "122" 7]
def verschilPerZaakMag : Differentiatie → Bool
  | .wateraanvoer _ => true
  | .buitendijks | .waterberging _ | .bemalen | .glasopstanden | .verhardeOpenbareWeg => false

theorem verschilPerZaak_alleenWateraanvoer (d : Differentiatie) : verschilPerZaakMag d = true ↔ ∃ g, d = .wateraanvoer g := by cases d <;> simp [verschilPerZaakMag]

/-! ## Art. 122a en 122b: de wegenheffing -/

/-- Art. 122a lid 1 en 2 en 122b lid 1: mag deze persoon een aanslag wegenheffing krijgen? Als het waterschap de wegentaak heeft, binnen het gebied waar het die uitvoert, en als de verordening de categorie noemt. Elke categorie van art. 117 kan. -/
@[artikel "122a" 1, artikel "122a" 2, artikel "122a" 3, artikel "122b" 1]
def wegenheffingMag (wegenInReglement inTaakgebied categorieInVerordening : Bool) : Bool := (Bevoegdheidsbron.taak .wegenbeheer wegenInReglement).bevoegd && inTaakgebied && categorieInVerordening

/-- Art. 122b lid 2: welke regels voor de verdeling van de wegenkosten gelden: die van het reglement. Art. 118–121 alleen als het reglement ze van toepassing verklaart. -/
@[artikel "122b" 2]
def wegenkostenArtikelen (reglementVerklaartVanToepassing : List String) : List String := reglementVerklaartVanToepassing.filter ["118", "119", "120", "121"].contains

/-- Art. 122b lid 3: kan de wegenheffing in de watersysteemheffing opgaan? -/
@[artikel "122b" 3]
def wegenheffingInWatersysteemheffing : Bool := true

/-- **Zonder wegentaak geen wegenheffing, en de provincie bepaalt hoe de kosten worden verdeeld**, niet de wet. De hogere tarieven van art. 122 kan het reglement niet van toepassing verklaren. -/
theorem wegenheffing_grenzen (r g c : Bool) : wegenheffingMag r g c = (r && g && c) ∧ wegenkostenArtikelen ["119", "120", "122"] = ["119", "120"] ∧ wegenkostenArtikelen [] = [] ∧ wegenheffingInWatersysteemheffing = true ∧ Taak.wegenbeheer.kerntaak = false := by
  cases r <;> cases g <;> cases c <;> decide

end Wetgeving.Waterschapswet
