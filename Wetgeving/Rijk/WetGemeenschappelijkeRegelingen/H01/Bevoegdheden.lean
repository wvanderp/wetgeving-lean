import Basis.VerkeerdeVerwijzing
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H10.Mandaat
import Wetgeving.Rijk.Bekendmakingswet.H01.Beschikbaarheid
import Wetgeving.Rijk.Gemeentewet.H09.Raad
import Wetgeving.Rijk.Gemeentewet.H10.Uitoefening
import Wetgeving.Rijk.Gemeentewet.H15.AndereBelastingen
import Wetgeving.Rijk.Gemeentewet.H15.Verordening
import Wetgeving.Rijk.Provinciewet.H15.Heffing
import Wetgeving.Rijk.Waterschapswet.H18.Heffing
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Toezicht

/-!
# Wet gemeenschappelijke regelingen, art. 30–33d: welke bevoegdheden, en wie ze uitoefent

Bron: BWBR0003740, toestand van 12 februari 2025.
<https://wetten.overheid.nl/BWBR0003740/2025-02-12>

Dezelfde regels staan in art. 43–46d (provincies), 50b–50ed (waterschappen), 54–57d, 63–66d, 76–79d en 86–89d (mengvormen) en 130–133 (Caribisch Nederland). Waar een hoofdstuk afwijkt, hangt de regel
hier van het hoofdstuk af.
-/

namespace Wetgeving.WetGemeenschappelijkeRegelingen

/-! ## Belastingen (art. 30 lid 1 onder a) -/

/-- Een heffing die deelnemers zouden kunnen overdragen. -/
@[artikel "30" 1, artikel "43" 1, artikel "50b" 1, artikel "54" 1, artikel "63" 1, artikel "76" 1, artikel "86" 1, artikel "130" 1]
inductive Heffing where
  /-- Precariobelasting (art. 228 Gemeentewet). -/
  | precarioGemeente
  /-- Rioolheffing (art. 228a Gemeentewet). -/
  | riool
  /-- Rechten (art. 229 lid 1 Gemeentewet). -/
  | rechtenGemeente (r : Gemeentewet.Recht)
  /-- Precariobelasting (art. 222c Provinciewet). -/
  | precarioProvincie
  /-- Rechten (art. 223 Provinciewet). -/
  | rechtenProvincie
  /-- Rechten (art. 115 Waterschapswet). -/
  | rechtenWaterschap
  /-- Rechten op grond van een andere, bijzondere wet. -/
  | rechtenAndereWet
  /-- Afvalstoffenheffing (art. 15.33 Wet milieubeheer). -/
  | afvalstoffen
  /-- De belasting van art. 60 en de rechten van art. 62 Wet financiën openbare lichamen BES. -/
  | caribisch
  /-- Elke andere belasting, zoals de onroerendezaakbelasting. -/
  | andere
  deriving DecidableEq, Repr

vereist Waterschapswet art "115" voor Heffing omdat "rechten van het waterschap"
vereist WetMilieubeheer art "15.33" voor Heffing omdat "de afvalstoffenheffing"
vereist WetFinancienOpenbareLichamenBES art "60" voor Heffing omdat "de belasting die een samenwerkingslichaam kan heffen (art. 130)"
vereist WetFinancienOpenbareLichamenBES art "62" voor Heffing omdat "de rechten die een samenwerkingslichaam kan heffen (art. 130)"

/-- Art. 30, 43, 50b, 54, 63, 76, 86 en 130, lid 1 onder a: mag een openbaar lichaam van dit hoofdstuk deze heffing krijgen? -/
@[artikel "30" 1, artikel "43" 1, artikel "50b" 1, artikel "54" 1, artikel "63" 1, artikel "76" 1, artikel "86" 1, artikel "130" 1]
def Heffing.magNaar (x : Heffing) (h : Hoofdstuk) : Bool :=
  match x with
  | .precarioGemeente => h == .gemeenten
  | .riool => h.overheden.contains .gemeente
  | .rechtenGemeente r => h == .gemeenten || (h.overheden.contains .gemeente && r != .vermakelijkheden)
  | .precarioProvincie | .rechtenProvincie => h.metProvincie
  | .rechtenWaterschap => h.overheden.contains .waterschap
  | .rechtenAndereWet => h != .waterschappen
  | .afvalstoffen => h == .gemeenten || h == .gemeentenProvincies
  | .caribisch => h == .caribisch
  | .andere => false

/-- De tabel naast de tekst: per heffing de hoofdstukken I tot en met VII. **De precariobelasting en de vermakelijkhedenretributie van gemeenten kunnen alleen naar een lichaam van uitsluitend gemeenten**;
de afvalstoffenheffing valt weg zodra er een waterschap meedoet, en een lichaam van waterschappen kan geen rechten uit een andere wet krijgen. -/
theorem heffing_tabel : let rij (x : Heffing) := Hoofdstuk.europees.map x.magNaar
    rij .precarioGemeente = [true, false, false, false, false, false, false] ∧ rij .riool = [true, false, false, true, true, true, false] ∧
    rij (.rechtenGemeente .gebruikBezittingen) = [true, false, false, true, true, true, false] ∧ rij (.rechtenGemeente .genotDiensten) = [true, false, false, true, true, true, false] ∧
    rij (.rechtenGemeente .vermakelijkheden) = [true, false, false, false, false, false, false] ∧ rij .precarioProvincie = [false, true, false, true, false, true, true] ∧
    rij .rechtenProvincie = [false, true, false, true, false, true, true] ∧ rij .rechtenWaterschap = [false, false, true, false, true, true, true] ∧
    rij .rechtenAndereWet = [true, true, false, true, true, true, true] ∧ rij .afvalstoffen = [true, false, false, true, false, false, false] ∧ rij .caribisch = [false, false, false, false, false, false, false] ∧
    rij .andere = [false, false, false, false, false, false, false] := by decide

/-- In Caribisch Nederland (art. 130) zijn het de eigen belasting en rechten, en rechten uit andere wetten. -/
theorem heffing_caribisch : [Heffing.caribisch, .rechtenAndereWet, .rechtenProvincie, .riool, .afvalstoffen, .andere].map (·.magNaar .caribisch) = [true, true, false, false, false, false] := by decide

/-- De gemeentelijke belastingen van hoofdstuk XV Gemeentewet, als heffing van deze wet. -/
@[artikel "30" 1]
def Heffing.vanGemeente : Gemeentewet.GemeentelijkeBelasting → List Heffing
  | .precario => [.precarioGemeente]
  | .riool => [.riool]
  | .rechten => [.rechtenGemeente .gebruikBezittingen, .rechtenGemeente .genotDiensten, .rechtenGemeente .vermakelijkheden]
  | _ => [.andere]

/-- **De gemeenteraad kan de parkeerbelasting wel aan het college overlaten, maar niet aan een openbaar lichaam.** Van de twaalf gemeentelijke belastingen kunnen er drie naar een samenwerkingsverband. -/
theorem heffing_parkeren : Gemeentewet.Art156_Heffing.parkeerbelasting.overdraagbaar = true ∧ (Heffing.vanGemeente .parkeren).all (·.magNaar .gemeenten) = false ∧
    ([.onroerendezaak, .ruimte, .leegstand, .baat, .forensen, .toeristen, .parkeren, .honden, .reclame, .precario, .riool, .rechten] : List Gemeentewet.GemeentelijkeBelasting).filter
      (fun b => (Heffing.vanGemeente b).all (·.magNaar .gemeenten)) = [.precario, .riool, .rechten] := by decide

/-- De provinciale belastingen van hoofdstuk XV Provinciewet (art. 222, 222c en 223), als heffing van deze wet. -/
@[artikel "43" 1, artikel "54" 1, artikel "76" 1, artikel "86" 1]
def Heffing.vanProvincie : Provinciewet.ProvincialeBelasting → Heffing
  | .opcenten => .andere
  | .precario => .precarioProvincie
  | .rechten => .rechtenProvincie

/-- **Precariobelasting en rechten van de provincie kunnen naar elk openbaar lichaam waaraan een provincie meedoet; de opcenten niet.** Die heft de Belastingdienst (art. 232g Provinciewet). -/
theorem heffing_provincie (h : Hoofdstuk) (b : Provinciewet.ProvincialeBelasting) : (Heffing.vanProvincie b).magNaar h = (h.metProvincie && !b.doorRijksbelastingdienst) := by cases h <;> cases b <;> decide

/-- De belastingen van art. 113 Waterschapswet, als heffing van deze wet. -/
@[artikel "50b" 1, artikel "63" 1, artikel "76" 1, artikel "86" 1]
def Heffing.vanWaterschap : Waterschapswet.Waterschapsbelasting → Heffing
  | .rechten => .rechtenWaterschap
  | .precario | .watersysteemheffing | .wegenheffing | .zuiveringsheffing => .andere

/-- **De watersysteemheffing en de zuiveringsheffing blijven bij het waterschap zelf; een samenwerkingsverband kan alleen zijn rechten krijgen.** Een gezamenlijk belastingkantoor kan de aanslagen wel opleggen en innen, maar dat is uitvoering: het tarief stelt het algemeen
bestuur van elk waterschap vast (art. 110 Waterschapswet). Die rechten zijn ook voor hoofdstuk XVIII een waterschapsbelasting. -/
theorem heffing_waterschap (h : Hoofdstuk) (b : Waterschapswet.Waterschapsbelasting) : ((Heffing.vanWaterschap b).magNaar h = true ↔ b = .rechten ∧ h.overheden.contains .waterschap = true) ∧ Waterschapswet.art115_lid2_rechtIsBelasting "XVIII" = true ∧
    (Waterschapswet.Ambtenaarherkomst.samenwerkingsverband .openbaarLichaam true).toegestaan = true ∧ Waterschapswet.art110_geldig .algemeenBestuur true = true := by cases h <;> cases b <;> decide

/-- Art. 32, 45, 50d, 56, 65, 78, 88 en 132: een belastingverordening regelt voor welke colleges of ambtenaren de bevoegdheden uit deze hoofdstukken gelden, per wet. -/
@[artikel "32", artikel "45", artikel "50d", artikel "56", artikel "65", artikel "78", artikel "88", artikel "132"]
def Hoofdstuk.heffingshoofdstukken (h : Hoofdstuk) : List (String × String) :=
  h.overheden.map fun
    | .gemeente => ("Gemeentewet", "XV")
    | .provincie => ("Provinciewet", "XV")
    | .waterschap => ("Waterschapswet", "XVIII")
    | .caribisch => ("Wet financiën openbare lichamen Bonaire, Sint Eustatius en Saba", "IV")

/-- Art. 45, 56, 78 en 88: wie in het openbaar lichaam de functionarissen uit hoofdstuk XV Provinciewet vervangt, wijst de belastingverordening aan. Zonder provincie gelden die functies niet. -/
@[artikel "45", artikel "56", artikel "78", artikel "88"]
def Hoofdstuk.provincialeFunctionaris (h : Hoofdstuk) (r : Gemeentewet.Rijksorgaan) : Option Provinciewet.ProvincialeFunctionaris :=
  if h.heffingshoofdstukken.any (·.1 == "Provinciewet") then some (Provinciewet.provincialeFunctionaris r) else none

/-- **De inspecteur is ook bij een samenwerkingsverband met een provincie de heffingsambtenaar van art. 227a Provinciewet.** Bij alleen gemeenten komt die er niet aan te pas. -/
theorem provincialeFunctionaris_waar (h : Hoofdstuk) : h.provincialeFunctionaris (.functionaris .inspecteur) = (if h.metProvincie then some (.belastingambtenaar .heffing) else none) ∧
    Hoofdstuk.gemeenten.provincialeFunctionaris .tweedeKamer = none ∧ Hoofdstuk.provincies.provincialeFunctionaris .tweedeKamer = some (.orgaan .staten) := by cases h <;> decide

/-- Art. 50d, 65, 78 en 88: wie in het openbaar lichaam de functionarissen uit hoofdstuk XVIII Waterschapswet vervangt, wijst de belastingverordening aan. Zonder waterschap gelden die functies niet. -/
@[artikel "50d", artikel "65", artikel "78", artikel "88"]
def Hoofdstuk.waterschapsfunctionaris (h : Hoofdstuk) (r : Gemeentewet.Rijksorgaan) : Option Waterschapswet.Waterschapsfunctionaris :=
  if h.heffingshoofdstukken.any (·.1 == "Waterschapswet") then some (Waterschapswet.waterschapsfunctionaris r) else none

/-- **De inspecteur is ook bij een samenwerkingsverband met een waterschap de heffingsambtenaar van art. 123 Waterschapswet.** -/
theorem waterschapsfunctionaris_waar (h : Hoofdstuk) : h.waterschapsfunctionaris (.functionaris .inspecteur) = (if h.overheden.contains .waterschap then some (.belastingambtenaar .heffing) else none) ∧
    Hoofdstuk.waterschappen.waterschapsfunctionaris .tweedeKamer = some (.orgaan .algemeenBestuur) ∧ Hoofdstuk.gemeentenProvincies.waterschapsfunctionaris .tweedeKamer = none ∧
    (h.heffingshoofdstukken.contains ("Waterschapswet", "XVIII") = true → h.waterschapsfunctionaris .belastingdeurwaarder = some (Waterschapswet.waterschapsfunctionaris .belastingdeurwaarder)) := by cases h <;> decide

vereist Waterschapswet art "123" voor Hoofdstuk.heffingshoofdstukken omdat "hoofdstuk XVIII: wie heft en invordert"

/-- Elke wet met een heffing die naar het lichaam kan, levert ook haar heffingsambtenaren. -/
theorem heffingshoofdstukken_passen (h : Hoofdstuk) : (h.heffingshoofdstukken.any (·.1 == "Gemeentewet")) = Heffing.riool.magNaar h ∧
    (h.heffingshoofdstukken.any (·.1 == "Provinciewet")) = Heffing.rechtenProvincie.magNaar h ∧ (h.heffingshoofdstukken.any (·.1 == "Waterschapswet")) = Heffing.rechtenWaterschap.magNaar h ∧
    Hoofdstuk.alleDrie.heffingshoofdstukken = [("Gemeentewet", "XV"), ("Provinciewet", "XV"), ("Waterschapswet", "XVIII")] ∧
    Hoofdstuk.caribisch.heffingshoofdstukken = [("Wet financiën openbare lichamen Bonaire, Sint Eustatius en Saba", "IV")] := by cases h <;> decide

/-! ## Overdracht aan het samenwerkingsverband (art. 30 lid 1–3) -/

/-- Een bevoegdheid die men wil overdragen. -/
@[artikel "30" 1, artikel "43" 1, artikel "50b" 1, artikel "54" 1, artikel "63" 1, artikel "76" 1, artikel "86" 1, artikel "130" 1]
inductive Bevoegdheid where
  | belasting (x : Heffing)
  /-- Algemeen verbindende voorschriften, zoals een verordening. -/
  | verordenen
  /-- Andere besluiten en handelingen. -/
  | besluiten
  deriving DecidableEq, Repr

/-- De grenzen van art. 30 lid 1, aanhef. -/
@[artikel "30" 1, artikel "43" 1, artikel "50b" 1, artikel "54" 1, artikel "63" 1, artikel "76" 1, artikel "86" 1, artikel "130" 1]
structure Overdrachtsgrens where
  /-- De bevoegdheid komt de besturen van de deelnemers zelf toe. -/
  vanDeelnemers : Bool
  /-- Zij gaat over de belangen waarvoor de regeling is getroffen. -/
  binnenBelang : Bool
  /-- Zij blijft binnen het gebied waarvoor de regeling geldt. -/
  binnenGebied : Bool
  deriving DecidableEq, Repr

/-- Lid 1: kan deze bevoegdheid bij de regeling worden overgedragen? Een gemeenschappelijk orgaan en een bedrijfsvoeringsorganisatie kunnen geen belasting heffen en geen algemene regels stellen (onder b). -/
@[artikel "30" 1, artikel "43" 1, artikel "50b" 1, artikel "54" 1, artikel "63" 1, artikel "76" 1, artikel "86" 1, artikel "130" 1]
def Bevoegdheid.kanWordenOvergedragen (b : Bevoegdheid) (h : Hoofdstuk) (v : Vorm) (g : Overdrachtsgrens) : Bool :=
  g.vanDeelnemers && g.binnenBelang && g.binnenGebied && v.eigenBestuur && match b with
    | .belasting x => v == .openbaarLichaam && x.magNaar h
    | .verordenen => v == .openbaarLichaam
    | .besluiten => true

/-- **Alleen een openbaar lichaam kan burgers regels opleggen of belasting laten betalen.** De andere vormen besluiten alleen in losse gevallen. -/
theorem overdracht_vormen (h : Hoofdstuk) : let g : Overdrachtsgrens := ⟨true, true, true⟩
    [Vorm.openbaarLichaam, .gemeenschappelijkOrgaan, .bedrijfsvoeringsorganisatie, .centrum].map (Bevoegdheid.verordenen.kanWordenOvergedragen h · g) = [true, false, false, false] ∧
    [Vorm.openbaarLichaam, .gemeenschappelijkOrgaan, .bedrijfsvoeringsorganisatie, .centrum].map (Bevoegdheid.besluiten.kanWordenOvergedragen h · g) = [true, true, true, false] ∧
    (∀ x, (Bevoegdheid.belasting x).kanWordenOvergedragen h .openbaarLichaam g = x.magNaar h ∧ (Bevoegdheid.belasting x).kanWordenOvergedragen h .gemeenschappelijkOrgaan g = false ∧
      (Bevoegdheid.belasting x).kanWordenOvergedragen h .bedrijfsvoeringsorganisatie g = false) := by
  refine ⟨by cases h <;> decide, by cases h <;> decide, fun x => ⟨?_, rfl, rfl⟩⟩
  simp [Bevoegdheid.kanWordenOvergedragen, Vorm.eigenBestuur]

/-- Elke grens telt: niemand draagt over wat hij zelf niet heeft, wat buiten de belangen valt of buiten het gebied. -/
theorem overdracht_grenzen (a b c : Bool) (h : Hoofdstuk) : Bevoegdheid.besluiten.kanWordenOvergedragen h .openbaarLichaam ⟨a, b, c⟩ = (a && b && c) := by cases a <;> cases b <;> cases c <;> cases h <;> decide

/-- Een verordening van het openbaar lichaam naast die van een deelnemer (lid 3). `P`: plaatsen. -/
@[artikel "30" 3, artikel "43" 3, artikel "50b" 3, artikel "54" 3, artikel "63" 3, artikel "76" 3, artikel "86" 3, artikel "130" 3]
structure Verordeningsamenloop (P : Type) where
  zelfdeOnderwerp : Bool
  /-- De verordening van het lichaam regelt de onderlinge verhouding. -/
  regeltVerhouding : Bool
  /-- Waar de verordening van de deelnemer volgens haar ophoudt te gelden. -/
  ophoudt : P → Bool := fun _ => false

/-- Lid 3, eerste zin: bij hetzelfde onderwerp moet de verordening van het lichaam de verhouding regelen. -/
@[artikel "30" 3, artikel "43" 3, artikel "50b" 3, artikel "54" 3, artikel "63" 3, artikel "76" 3, artikel "86" 3, artikel "130" 3]
def Verordeningsamenloop.voldoet {P : Type} (s : Verordeningsamenloop P) : Bool := !s.zelfdeOnderwerp || s.regeltVerhouding

/-- Lid 3, tweede zin: geldt de verordening van de deelnemer op deze plaats nog? -/
@[artikel "30" 3, artikel "43" 3, artikel "50b" 3, artikel "54" 3, artikel "63" 3, artikel "76" 3, artikel "86" 3, artikel "130" 3]
def Verordeningsamenloop.deelnemerGeldt {P : Type} (s : Verordeningsamenloop P) (p : P) : Bool := !(s.zelfdeOnderwerp && s.regeltVerhouding && s.ophoudt p)

/-- **De APV blijft gelden, ook in een recreatiegebied, tot de verordening van het schap uitdrukkelijk zegt dat zij daar wijkt**, en dan alleen op die plek en over dat onderwerp. -/
theorem verordening_wijktNietVanzelf {P : Type} (p : P) (o : P → Bool) (z : Bool) : (Verordeningsamenloop.mk true false o).voldoet = false ∧ (Verordeningsamenloop.mk true false o).deelnemerGeldt p = true ∧
    (Verordeningsamenloop.mk true true o).voldoet = true ∧ (Verordeningsamenloop.mk true true o).deelnemerGeldt p = !o p ∧ (Verordeningsamenloop.mk false z o).deelnemerGeldt p = true ∧ (Verordeningsamenloop.mk false z o).voldoet = true := by
  simp [Verordeningsamenloop.voldoet, Verordeningsamenloop.deelnemerGeldt]

/-! ## Privaatrecht (art. 31 en 31a) -/

/-- Art. 31, 44, 50c, 55, 64, 77, 87 en 131: kan het samenwerkingsverband zelf een overeenkomst sluiten? Als het rechtspersoon is en de regeling dat niet beperkt. -/
@[artikel "31", artikel "44", artikel "50c", artikel "55", artikel "64", artikel "77", artikel "87", artikel "131"]
def kanContracteren (v : Vorm) (doorRegelingBeperkt : Bool) : Bool := v.rechtspersoon && !doorRegelingBeperkt

/-- Een gemeenschappelijk orgaan kan niet zelf inkopen: daarvoor is een deelnemer nodig. -/
theorem contracteren (v : Vorm) (b : Bool) : kanContracteren .gemeenschappelijkOrgaan b = false ∧ kanContracteren v true = false ∧ kanContracteren .openbaarLichaam false = true ∧
    kanContracteren .bedrijfsvoeringsorganisatie false = true := by cases v <;> cases b <;> decide

/-- Een plan om een stichting, vennootschap of vereniging op te richten of eraan mee te doen (art. 31a). -/
@[artikel "31a" 1, artikel "31a" 2, artikel "44a" 1, artikel "44a" 2, artikel "50ca" 1, artikel "50ca" 2, artikel "55a" 1, artikel "55a" 2, artikel "64a" 1, artikel "64a" 2, artikel "77a" 1, artikel "77a" 2,
  artikel "87a" 1, artikel "87a" 2]
structure Deelneming where
  vorm : Vorm
  /-- De regeling voorziet in deze mogelijkheid. -/
  inRegeling : Bool
  /-- Het is bijzonder aangewezen voor het openbaar belang (oordeel). -/
  bijzonderAangewezen : Bool
  /-- Lid 2: het ontwerp is naar de raden van alle deelnemers gezonden. -/
  ontwerpToegezonden : Bool
  /-- Lid 2: zij konden hun wensen en bedenkingen geven. -/
  gelegenheidRaden : Bool
  deriving DecidableEq, Repr

/-- Art. 31a en gelijke artikelen: mag het? Dezelfde eisen als voor het college (art. 160 lid 2 Gemeentewet), en de regeling moet erin voorzien. -/
@[artikel "31a" 1, artikel "31a" 2, artikel "44a" 1, artikel "44a" 2, artikel "50ca" 1, artikel "50ca" 2, artikel "55a" 1, artikel "55a" 2, artikel "64a" 1, artikel "64a" 2, artikel "77a" 1, artikel "77a" 2,
  artikel "87a" 1, artikel "87a" 2]
def Deelneming.mag (d : Deelneming) : Bool := d.vorm.rechtspersoon && d.inRegeling && Gemeentewet.art160_lid2_magDeelnemen d.bijzonderAangewezen d.ontwerpToegezonden d.gelegenheidRaden

/-- Elke eis telt. **Staat het niet in de regeling, dan kan een openbaar lichaam geen bv oprichten, ook al zijn alle raden vóór.** -/
theorem deelneming_elkeEis (r b o g : Bool) : (Deelneming.mk .openbaarLichaam r b o g).mag = (r && b && o && g) ∧ (Deelneming.mk .gemeenschappelijkOrgaan r b o g).mag = false := by
  cases r <;> cases b <;> cases o <;> cases g <;> decide

/-! ## Het algemeen bestuur (art. 33 en 33a) -/

/-- Art. 33, 46, 50e, 57, 66, 79 en 89: wie een overgedragen bevoegdheid uitoefent: het algemeen bestuur, "tenzij bij wet of in de regeling anders is bepaald". -/
@[artikel "33", artikel "46", artikel "50e", artikel "57", artikel "66", artikel "79", artikel "89"]
def bevoegdBestuur (v : Vorm) (bijWet inRegeling : Option Bestuur) : Option Bestuur := bijWet <|> inRegeling <|> v.hoofd

/-- De wet gaat voor de regeling, en de regeling voor de hoofdregel. -/
theorem bevoegdBestuur_volgorde (a b : Bestuur) : bevoegdBestuur .openbaarLichaam none none = some .algemeen ∧ bevoegdBestuur .openbaarLichaam none (some b) = some b ∧
    bevoegdBestuur .openbaarLichaam (some a) (some b) = some a ∧ bevoegdBestuur .bedrijfsvoeringsorganisatie none none = some .vanOrganisatie := ⟨rfl, rfl, rfl, rfl⟩

/-- Een bevoegdheid van het algemeen bestuur, voor zover de wet er iets over zegt (art. 25 lid 3 en 33a lid 2). -/
@[artikel "33a" 2, artikel "25" 3, artikel "46a" 2, artikel "50ea" 2, artikel "57a" 2, artikel "66a" 2, artikel "79a" 2, artikel "89a" 2]
inductive AlgemeneBevoegdheid where
  /-- Onder a: de begroting of de jaarrekening vaststellen. -/
  | begrotingOfJaarrekening
  /-- Onder b: de rechten van art. 30 lid 1 onder a heffen. -/
  | rechtenHeffen
  /-- Onder c: verordeningen die door strafbepaling of bestuursdwang worden gehandhaafd. -/
  | gehandhaafdeVerordening
  | overig
  deriving DecidableEq, Repr

/-- Art. 33a lid 1 en 2 en 25 lid 3: kan het algemeen bestuur dit overdragen aan het dagelijks bestuur of een bestuurscommissie? -/
@[artikel "33a" 1, artikel "33a" 2, artikel "25" 3, artikel "46a" 1, artikel "46a" 2, artikel "50ea" 1, artikel "50ea" 2, artikel "57a" 1, artikel "57a" 2, artikel "66a" 1, artikel "66a" 2, artikel "79a" 1,
  artikel "79a" 2, artikel "89a" 1, artikel "89a" 2]
def AlgemeneBevoegdheid.overdraagbaar (b : AlgemeneBevoegdheid) (aardVerzetZich : Bool) : Bool := b == .overig && !aardVerzetZich

/-- **Het algemeen bestuur kan minder uit handen geven dan een raad.** De raad kan het college rechten laten heffen en nadere regels laten stellen (art. 156 Gemeentewet), het algemeen bestuur niet. -/
theorem overdraagbaar_strengerDanRaad (a : Bool) : AlgemeneBevoegdheid.rechtenHeffen.overdraagbaar a = false ∧ Gemeentewet.Art156_Heffing.rechten.overdraagbaar = true ∧
    AlgemeneBevoegdheid.gehandhaafdeVerordening.overdraagbaar a = false ∧ Gemeentewet.art156_overdraagbaar (.gehandhaafdeVerordening true) false = true ∧
    AlgemeneBevoegdheid.begrotingOfJaarrekening.overdraagbaar a = false ∧ AlgemeneBevoegdheid.overig.overdraagbaar a = !a := by cases a <;> decide

/-- Hoe het algemeen bestuur het gebruik van een overgedragen bevoegdheid stuurt (art. 33a lid 4). -/
@[artikel "33a" 4, artikel "46a" 4, artikel "50ea" 4, artikel "57a" 4, artikel "66a" 4, artikel "79a" 4, artikel "89a" 4]
inductive Sturing where
  /-- Een middel van de Awb. -/
  | awb (s : Awb.Sturing)
  /-- Een beperking bij de overdracht. -/
  | beperking
  deriving DecidableEq, Repr

/-- Art. 33a lid 4, "in afwijking van artikel 10:16, eerste lid" Awb: beleidsregels, en ook beperkingen. -/
@[artikel "33a" 4, artikel "46a" 4, artikel "50ea" 4, artikel "57a" 4, artikel "66a" 4, artikel "79a" 4, artikel "89a" 4]
def Sturing.mag : Sturing → Bool
  | .awb s => Awb.Overdrachtssoort.delegatie.magSturen false s
  | .beperking => true

/-- Beperken kan, maar een opdracht voor één geval geven kan het algemeen bestuur na de overdracht niet meer. -/
theorem sturing : [Sturing.awb .beleidsregels, .awb .instructie, .beperking].map (·.mag) = [true, false, true] := by decide

/-- Art. 33a lid 5 en gelijke leden: na overdracht gelden dezelfde regels voor uitoefening en toezicht. `regels`: wat voor het algemeen bestuur gold. -/
@[artikel "33a" 5, artikel "46a" 5, artikel "50ea" 5, artikel "57a" 5, artikel "66a" 5, artikel "79a" 5, artikel "89a" 5]
def regelsNaOverdracht {R : Type} (regels : List R) : List R := regels

/-- Overdracht is geen ontsnapping: geen regel valt weg. -/
theorem regelsNaOverdracht_alle {R : Type} (l : List R) (r : R) : r ∈ regelsNaOverdracht l ↔ r ∈ l := Iff.rfl

/-- Waar lid 3 naar verwijst voor de bekendmaking van een overdrachtsbesluit. -/
@[artikel "33a" 3, artikel "46a" 3, artikel "50ea" 3, artikel "57a" 3, artikel "66a" 3, artikel "79a" 3, artikel "89a" 3]
inductive Bekendmakingsverwijzing where
  /-- Art. 19 Bekendmakingswet. -/
  | bekendmakingswet19
  /-- Twee artikelen van deze wet die sinds 1 juli 2021 zijn vervallen. -/
  | vervallen (artikelen : String × String)
  deriving DecidableEq, Repr

@[inherit_doc Bekendmakingsverwijzing, artikel "33a" 3, artikel "46a" 3, artikel "50ea" 3, artikel "57a" 3, artikel "66a" 3, artikel "79a" 3, artikel "89a" 3]
def Hoofdstuk.overdrachtBekend : Hoofdstuk → Option Bekendmakingsverwijzing
  | .gemeenten => some .bekendmakingswet19
  | .provincies => some (.vervallen ("45c", "45d"))
  | .waterschappen => some (.vervallen ("50db", "50dc"))
  | .gemeentenProvincies => some (.vervallen ("56b", "56c"))
  | .gemeentenWaterschappen => some (.vervallen ("65b", "65c"))
  | .alleDrie => some (.vervallen ("78b", "78c"))
  | .provinciesWaterschappen => some (.vervallen ("88b", "88c"))
  | .caribisch => none

/-- Art. 33a lid 3 met art. 19 Bekendmakingswet: is het overdrachtsbesluit raadpleegbaar? `none`: de wet verwijst naar een vervallen artikel, of regelt niets. Ook bij een bestuurscommissie geldt art. 19 (art. 25
lid 1). -/
@[artikel "33a" 3, artikel "25" 1]
def overdrachtRaadpleegbaar (h : Hoofdstuk) (b : Bekendmakingswet.Beschikbaarstelling) : Option Bool := if h.overdrachtBekend == some .bekendmakingswet19 then some b.voldoet else none

/-- **Alleen bij gemeenten is te toetsen of een overdracht aan het dagelijks bestuur goed is gepubliceerd**, met dezelfde eis als voor een overdracht door de raad. -/
theorem overdrachtRaadpleegbaar_waar (b : Bekendmakingswet.Beschikbaarstelling) : overdrachtRaadpleegbaar .gemeenten b = some (Gemeentewet.overdrachtBekendgemaakt b) ∧
    Hoofdstuk.europees.filter (fun h => (overdrachtRaadpleegbaar h b).isSome) = [.gemeenten] := ⟨rfl, rfl⟩

/-- **In zes van de zeven hoofdstukken verwijst de wet voor de bekendmaking van een overdracht naar artikelen die niet meer bestaan.** Alleen art. 33a is in 2021 aangepast. -/
@[verkeerdeVerwijzing in "46a" lid 3, staat "45c" en "45d", bedoeld Bekendmakingswet "19",
  verkeerdeVerwijzing in "50ea" lid 3, staat "50db" en "50dc", bedoeld Bekendmakingswet "19",
  verkeerdeVerwijzing in "57a" lid 3, staat "56b" en "56c", bedoeld Bekendmakingswet "19",
  verkeerdeVerwijzing in "66a" lid 3, staat "65b" en "65c", bedoeld Bekendmakingswet "19",
  verkeerdeVerwijzing in "79a" lid 3, staat "78b" en "78c", bedoeld Bekendmakingswet "19",
  verkeerdeVerwijzing in "89a" lid 3, staat "88b" en "88c", bedoeld Bekendmakingswet "19"]
theorem overdrachtBekend_kapot : Hoofdstuk.europees.filter (fun h => h.overdrachtBekend == some .bekendmakingswet19) = [.gemeenten] ∧
    (Hoofdstuk.europees.filterMap (·.overdrachtBekend)).length = 7 := by decide

/-! ## Het dagelijks bestuur en de voorzitter (art. 33b–33d) -/

/-- Wie van de deelnemers de bevoegdheden heeft overgedragen. In de mengvormen hangt daarvan af welk hoofdstuk geldt. -/
@[artikel "56a" 1, artikel "65a" 1, artikel "78a" 1, artikel "88a" 1]
structure Overdragers where
  gemeenten : Bool := false
  provincies : Bool := false
  waterschappen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 56a, 60, 65a, 66b, 69, 78a, 79b, 82, 88a, 89b en 92: welk van de hoofdstukken I, II en III in een mengvorm geldt voor taakverwaarlozing, vernietiging en het dagelijks bestuur. "Mede door" de
provincies: II. "Mede door" de gemeenten: I (hoofdstuk V), of "uitsluitend door" de gemeenten (IV en VI). "Uitsluitend door" de waterschappen: III. `none`: de wet zegt niets. -/
@[artikel "56a" 1, artikel "56a" 2, artikel "60" 1, artikel "60" 2, artikel "65a" 1, artikel "65a" 2, artikel "66b" 1, artikel "66b" 2, artikel "69" 1, artikel "69" 2, artikel "78a" 1, artikel "78a" 2,
  artikel "78a" 3, artikel "79b" 1, artikel "79b" 2, artikel "82" 1, artikel "82" 2, artikel "82" 3, artikel "88a" 1, artikel "88a" 2, artikel "89b" 1, artikel "89b" 2, artikel "92" 1, artikel "92" 2]
def Hoofdstuk.regime (h : Hoofdstuk) (o : Overdragers) : Option Hoofdstuk :=
  match h with
  | .gemeentenProvincies => if o.provincies then some .provincies else if o.gemeenten then some .gemeenten else none
  | .gemeentenWaterschappen => if o.gemeenten then some .gemeenten else if o.waterschappen then some .waterschappen else none
  | .alleDrie => if o.provincies then some .provincies else if o.gemeenten && !o.waterschappen then some .gemeenten else if o.waterschappen && !o.gemeenten then some .waterschappen else none
  | .provinciesWaterschappen => if o.provincies then some .provincies else if o.waterschappen then some .waterschappen else none
  | h => some h

/-- **Draagt in een regeling met gemeenten, provincies en waterschappen de provincie niets over, maar doen gemeenten en waterschappen dat samen, dan is er geen toezicht geregeld.** Niemand kan dan
ingrijpen of vernietigen, en ook de bevoegdheden van het dagelijks bestuur staan nergens. In hoofdstuk V, zonder provincie, is dezelfde overdracht wel geregeld. -/
theorem regime_gat : Hoofdstuk.alleDrie.regime ⟨true, false, true⟩ = none ∧ Hoofdstuk.gemeentenWaterschappen.regime ⟨true, false, true⟩ = some .gemeenten ∧
    ∀ g p w : Bool, (g || p || w) = true → (Hoofdstuk.alleDrie.regime ⟨g, p, w⟩ = none ↔ g = true ∧ p = false ∧ w = true) := by decide

/-- In de andere mengvormen is er steeds een regime, zodra een deelnemer iets overdraagt. -/
theorem regime_tabel : [⟨true, true, false⟩, ⟨false, true, false⟩, ⟨true, false, false⟩].map Hoofdstuk.gemeentenProvincies.regime = [some .provincies, some .provincies, some .gemeenten] ∧
    [⟨true, false, true⟩, ⟨true, false, false⟩, ⟨false, false, true⟩].map Hoofdstuk.gemeentenWaterschappen.regime = [some .gemeenten, some .gemeenten, some .waterschappen] ∧
    [⟨false, true, true⟩, ⟨false, true, false⟩, ⟨false, false, true⟩].map Hoofdstuk.provinciesWaterschappen.regime = [some .provincies, some .provincies, some .waterschappen] ∧
    [⟨true, true, true⟩, ⟨true, false, false⟩, ⟨false, false, true⟩, ⟨false, true, true⟩].map Hoofdstuk.alleDrie.regime = [some .provincies, some .gemeenten, some .waterschappen, some .provincies] ∧
    ∀ o, [Hoofdstuk.gemeenten, .provincies, .waterschappen].map (·.regime o) = [some .gemeenten, some .provincies, some .waterschappen] := by
  refine ⟨by decide, by decide, by decide, by decide, fun _ => rfl⟩

/-- Art. 33b, 46b, 50eb en 57b lid 1: wat het dagelijks bestuur "in ieder geval" kan, met de letters van art. 160 lid 1 Gemeentewet. Bij waterschappen alleen a en b. In hoofdstuk IV staat de volle lijst
in art. 57b zelf, dus zonder onderscheid naar wie overdroeg. -/
@[artikel "33b" 1, artikel "46b" 1, artikel "50eb" 1, artikel "57b" 1, artikel "66b" 1, artikel "66b" 2, artikel "79b" 1, artikel "79b" 2, artikel "89b" 1, artikel "89b" 2]
def dagelijksBestuurBevoegd (h : Hoofdstuk) (o : Overdragers) (x : Gemeentewet.Art160_Onderdeel) : Bool :=
  match if h == .gemeentenProvincies then some .provincies else h.regime o with
  | some .waterschappen => [.a, .b].contains x
  | some _ => [.a, .b, .c, .d, .e].contains x
  | none => false

/-- **Het dagelijks bestuur kan wat een college kan, op twee dingen na: de civiele verdediging en de markten.** Bij waterschappen zegt de wet niets over personeel, contracten en procedures. -/
theorem dagelijksBestuur_alsCollege (o : Overdragers) : Gemeentewet.art160_lid1_onderdelen.filter (!dagelijksBestuurBevoegd .gemeenten o ·) = [.f, .g] ∧
    Gemeentewet.art160_lid1_onderdelen.filter (dagelijksBestuurBevoegd .waterschappen o) = [.a, .b] ∧ Gemeentewet.art160_lid1_onderdelen.filter (dagelijksBestuurBevoegd .provincies o) = [.a, .b, .c, .d, .e] ∧
    Gemeentewet.art160_lid1_onderdelen.filter (dagelijksBestuurBevoegd .gemeentenProvincies o) = [.a, .b, .c, .d, .e] := by
  rcases o with ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> decide

/-- Ook in de mengvormen volgt de lijst wie er overdroeg; in het gat van hoofdstuk VI is er geen. -/
theorem dagelijksBestuur_mengvorm : let n (h : Hoofdstuk) (o : Overdragers) := (Gemeentewet.art160_lid1_onderdelen.filter (dagelijksBestuurBevoegd h o)).length
    [n .gemeentenWaterschappen ⟨true, false, true⟩, n .gemeentenWaterschappen ⟨false, false, true⟩, n .provinciesWaterschappen ⟨false, true, true⟩, n .provinciesWaterschappen ⟨false, false, true⟩,
      n .alleDrie ⟨true, false, false⟩, n .alleDrie ⟨true, false, true⟩] = [5, 2, 5, 2, 5, 0] := by decide

/-- Art. 33b lid 1 onder d: het dagelijks bestuur besluit niet zelf over de oprichting van een vennootschap (art. 31a). -/
@[artikel "33b" 1, artikel "46b" 1, artikel "57b" 1]
def magPrivaatrechtelijkBesluiten (door : Bestuur) (oprichtingOfDeelneming : Bool) : Bool := if oprichtingOfDeelneming then door == .algemeen || door == .vanOrganisatie else door == .dagelijks || door == .vanOrganisatie

/-- Contracten zijn voor het dagelijks bestuur, vennootschappen voor het algemeen bestuur. -/
theorem privaatrechtelijk_verdeling : [Bestuur.algemeen, .dagelijks].map (magPrivaatrechtelijkBesluiten · true) = [true, false] ∧ [Bestuur.algemeen, .dagelijks].map (magPrivaatrechtelijkBesluiten · false) = [false, true] ∧
    [true, false].map (magPrivaatrechtelijkBesluiten .vanOrganisatie) = [true, true] ∧ [true, false].map (magPrivaatrechtelijkBesluiten .voorzitter) = [false, false] := by decide

/-- Art. 33b lid 1 onder e: het dagelijks bestuur besluit te procederen, tenzij het algemeen bestuur in een zaak die het zelf aangaat anders beslist. Zo gaat het ook bij college en raad. -/
@[artikel "33b" 1, artikel "46b" 1, artikel "57b" 1]
def magProcederen (gaatAlgemeenBestuurAan beslistAnders : Bool) : Bool := Gemeentewet.art160_lid1_e_magProcederen gaatAlgemeenBestuurAan beslistAnders

/-- Art. 33b lid 2, 46b lid 2, 50eb lid 2 en 57b lid 2: beslag leggen en verjaring stuiten doet het dagelijks bestuur ook zonder besluit om te procederen. -/
@[artikel "33b" 2, artikel "46b" 2, artikel "50eb" 2, artikel "57b" 2]
def magBewaren (b : Gemeentewet.Bewaring) (procesbesluitGenomen : Bool) : Bool := procesbesluitGenomen || b.zonderProcesbesluit

/-- Ook als het algemeen bestuur niet wil procederen, blijft een vordering veiliggesteld. -/
theorem bewaren_altijd (b : Gemeentewet.Bewaring) (p : Bool) : magProcederen true true = false ∧ magProcederen false true = true ∧ magProcederen true false = true ∧ magBewaren b p = true := by
  refine ⟨rfl, rfl, rfl, by simp [magBewaren, Gemeentewet.Bewaring.zonderProcesbesluit]⟩

/-- Art. 33c, 46c, 50ec, 57c, 66c, 79c en 89c: het dagelijks bestuur machtigt een of meer eigen leden, "tenzij de regeling waarop de bevoegdheid steunt zich daartegen verzet". -/
@[artikel "33c", artikel "46c", artikel "50ec", artikel "57c", artikel "66c", artikel "79c", artikel "89c"]
def machtigingMogelijk {L : Type} [BEq L] (dagelijksBestuur gemachtigden : List L) (regelingVerzetZich : Bool) : Bool :=
  !gemachtigden.isEmpty && gemachtigden.all (dagelijksBestuur.contains ·) && !regelingVerzetZich

/-- Een lid van alleen het algemeen bestuur kan niet worden gemachtigd. -/
theorem machtiging : machtigingMogelijk [1, 2, 3] [2] false = true ∧ machtigingMogelijk [1, 2, 3] [2, 4] false = false ∧ machtigingMogelijk [1, 2, 3] [2] true = false ∧ machtigingMogelijk [1, 2, 3] [] false = false := by decide

/-- Art. 33d, 46d, 50ed, 57d, 66d, 79d en 89d: kan deze persoon het openbaar lichaam vertegenwoordigen? De voorzitter altijd, een ander als hij hem aanwijst. Bij waterschappen moet het dagelijks bestuur
daarmee instemmen. -/
@[artikel "33d" 1, artikel "33d" 2, artikel "46d" 1, artikel "46d" 2, artikel "50ed", artikel "57d" 1, artikel "57d" 2, artikel "66d" 1, artikel "66d" 2, artikel "79d" 1, artikel "79d" 2, artikel "89d" 1,
  artikel "89d" 2]
def magVertegenwoordigen (h : Hoofdstuk) (isVoorzitter aangewezen instemmingDagelijksBestuur : Bool) : Bool := isVoorzitter || (aangewezen && (h != .waterschappen || instemmingDagelijksBestuur))

/-- **Alleen bij waterschappen kan de voorzitter niet op eigen houtje een advocaat sturen.** -/
theorem vertegenwoordigen (h : Hoofdstuk) (a i : Bool) : magVertegenwoordigen h true a i = true ∧ magVertegenwoordigen h false false i = false ∧ magVertegenwoordigen h false true true = true ∧
    (magVertegenwoordigen h false true false = false ↔ h = .waterschappen) := by cases h <;> cases a <;> cases i <;> decide

end Wetgeving.WetGemeenschappelijkeRegelingen
