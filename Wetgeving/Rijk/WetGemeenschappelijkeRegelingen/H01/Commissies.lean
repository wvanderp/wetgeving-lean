import Wetgeving.Rijk.Gemeentewet.H05.Commissies
import Wetgeving.Rijk.Gemeentewet.H06.Vergoedingen
import Wetgeving.Rijk.Waterschapswet.H04.Vergadering
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Bevoegdheden
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Vergadering

/-!
# Wet gemeenschappelijke regelingen, art. 24–25: commissies

Bron: BWBR0003740, toestand van 12 februari 2025.
<https://wetten.overheid.nl/BWBR0003740/2025-02-12>

Alleen een openbaar lichaam heeft deze commissies. Bestuurscommissies (art. 25) zijn er niet in hoofdstuk III, want art. 50a noemt dat artikel niet, en in Caribisch Nederland is er geen van de drie
(art. 126).
-/

namespace Wetgeving.WetGemeenschappelijkeRegelingen

/-- De commissies bij een openbaar lichaam. -/
@[artikel "24" 1, artikel "24" 2, artikel "24" 3, artikel "24a" 1, artikel "25" 1]
inductive Commissie where
  /-- Art. 24 lid 1: advies aan het algemeen bestuur. -/
  | adviesAlgemeenBestuur
  /-- Art. 24 lid 2 en 3: advies aan het dagelijks bestuur of de voorzitter; `vast`: een vaste commissie. -/
  | adviesAnder (aan : Bestuur) (vast : Bool)
  /-- Art. 24a: de raden samen. -/
  | gemeenschappelijkeAdviescommissie
  /-- Art. 25: behartigt bepaalde belangen, en kan bevoegdheden krijgen. -/
  | bestuurscommissie
  deriving DecidableEq, Repr

/-- In welk hoofdstuk een commissie kan bestaan. -/
@[artikel "24" 1, artikel "24a" 1, artikel "25" 1, artikel "41" 1, artikel "50a" 1, artikel "52" 1, artikel "62", artikel "74" 1, artikel "84" 1, artikel "126"]
def Commissie.bestaatIn (c : Commissie) (h : Hoofdstuk) : Bool := h != .caribisch && (c != .bestuurscommissie || h != .waterschappen)

/-- **Waterschappen kunnen onderling geen bestuurscommissie instellen, met een gemeente of provincie erbij wel.** -/
theorem bestuurscommissie_waar : Hoofdstuk.europees.filter (!Commissie.bestuurscommissie.bestaatIn ·) = [.waterschappen] ∧
    (∀ h ∈ Hoofdstuk.europees, Commissie.gemeenschappelijkeAdviescommissie.bestaatIn h = true) ∧ ∀ c : Commissie, c.bestaatIn .caribisch = false := by
  refine ⟨by decide, by decide, fun c => rfl⟩

/-- Wat aan de instelling voorafging (art. 24 lid 2, 24a lid 1 en 2 en 25 lid 1 en 2). -/
@[artikel "24" 2, artikel "24a" 1, artikel "24a" 2, artikel "25" 1, artikel "25" 2]
structure Instelling where
  door : Bestuur
  /-- Art. 24 lid 2: een voorstel van het orgaan dat het advies krijgt. -/
  voorstelVanGeadviseerde : Bool := false
  /-- Art. 24a lid 1: een voorstel van de raden van de deelnemers gezamenlijk. -/
  voorstelAlleRaden : Bool := false
  /-- Art. 25 lid 1: de regeling voorziet in bestuurscommissies. -/
  inRegeling : Bool := false
  /-- Art. 24a lid 2 en 25 lid 2: de raden zijn op de hoogte en konden hun wensen en bedenkingen geven. -/
  radenGehoord : Bool := false
  deriving DecidableEq, Repr

/-- Art. 24, 24a en 25: is de commissie goed ingesteld? -/
@[artikel "24" 1, artikel "24" 2, artikel "24" 3, artikel "24a" 1, artikel "24a" 2, artikel "25" 1, artikel "25" 2]
def Commissie.goedIngesteld (c : Commissie) (i : Instelling) : Bool :=
  match c with
  | .adviesAlgemeenBestuur => i.door == .algemeen
  | .adviesAnder aan true => (aan == .dagelijks || aan == .voorzitter) && i.door == .algemeen && i.voorstelVanGeadviseerde
  | .adviesAnder aan false => (aan == .dagelijks || aan == .voorzitter) && i.door == aan
  | .gemeenschappelijkeAdviescommissie => i.door == .algemeen && i.voorstelAlleRaden && i.radenGehoord
  | .bestuurscommissie => i.door == .algemeen && i.inRegeling && i.radenGehoord

/-- Elke eis telt. **De gemeenschappelijke adviescommissie komt er alleen als alle raden haar samen voorstellen**, een bestuurscommissie alleen als de regeling haar toelaat en de raden zijn gehoord. -/
theorem instelling_elkeEis (g r i h : Bool) : let x (d : Bestuur) : Instelling := ⟨d, g, r, i, h⟩
    Commissie.gemeenschappelijkeAdviescommissie.goedIngesteld (x .algemeen) = (r && h) ∧ Commissie.gemeenschappelijkeAdviescommissie.goedIngesteld (x .dagelijks) = false ∧
    Commissie.bestuurscommissie.goedIngesteld (x .algemeen) = (i && h) ∧ Commissie.bestuurscommissie.goedIngesteld (x .dagelijks) = false ∧
    (Commissie.adviesAnder .dagelijks true).goedIngesteld (x .algemeen) = g ∧ (Commissie.adviesAnder .dagelijks true).goedIngesteld (x .dagelijks) = false ∧
    (Commissie.adviesAnder .voorzitter false).goedIngesteld (x .voorzitter) = true ∧ (Commissie.adviesAnder .voorzitter false).goedIngesteld (x .algemeen) = false ∧
    Commissie.adviesAlgemeenBestuur.goedIngesteld (x .algemeen) = true ∧ Commissie.adviesAlgemeenBestuur.goedIngesteld (x .voorzitter) = false ∧
    (Commissie.adviesAnder .algemeen false).goedIngesteld (x .algemeen) = false := by cases g <;> cases r <;> cases i <;> cases h <;> decide

/-- Een vaste commissie voor de voorzitter stelt het algemeen bestuur in, op zijn voorstel; een tijdelijke stelt het dagelijks bestuur of de voorzitter voor zichzelf in, niet voor een ander. -/
theorem instelling_voorAnder : let x (d : Bestuur) (v : Bool) : Instelling := { door := d, voorstelVanGeadviseerde := v }
    (Commissie.adviesAnder .voorzitter true).goedIngesteld (x .algemeen true) = true ∧ (Commissie.adviesAnder .voorzitter true).goedIngesteld (x .algemeen false) = false ∧
    (Commissie.adviesAnder .algemeen true).goedIngesteld (x .algemeen true) = false ∧ (Commissie.adviesAnder .dagelijks false).goedIngesteld (x .dagelijks false) = true ∧
    (Commissie.adviesAnder .dagelijks false).goedIngesteld (x .voorzitter false) = false := by decide

/-- Art. 24 lid 1, 24a lid 5 en 25 lid 1: wie in de commissie aan de beraadslaging deelneemt, is beschermd als in de raad (art. 22 Gemeentewet of Provinciewet). Bij een regeling van alleen waterschappen geldt art. 39 Waterschapswet (art. 50a lid 1 onder e en
f), dat niet tegen getuigen beschermt. Doen er ook gemeenten of provincies mee, dan blijft art. 22 daarnaast gelden. Voor de commissies van art. 24 lid 2 en 3 staat er niets. -/
@[artikel "24" 1, artikel "24a" 5, artikel "25" 1, artikel "50a" 1, artikel "62", artikel "74" 1, artikel "84" 1]
def Commissie.onschendbaar (c : Commissie) (h : Hoofdstuk) (neemtDeel : Bool) (a : Gemeentewet.Aanspraak) : Bool :=
  match c with
  | .adviesAnder _ _ => false
  | _ => if h == .waterschappen then Waterschapswet.onschendbaar neemtDeel .raad a else Gemeentewet.onschendbaar neemtDeel .raad a

/-- **In een commissie voor het dagelijks bestuur of de voorzitter spreekt men zonder bescherming.** In de andere commissies kan niemand worden vervolgd om wat hij daar zegt. -/
theorem commissie_onschendbaar (b : Bestuur) (v : Bool) (h : Hoofdstuk) (hh : h ≠ .waterschappen) (a : Gemeentewet.Aanspraak) : (Commissie.adviesAnder b v).onschendbaar h true a = false ∧ Commissie.adviesAlgemeenBestuur.onschendbaar h true a = true ∧
    Commissie.gemeenschappelijkeAdviescommissie.onschendbaar h true a = true ∧ Commissie.bestuurscommissie.onschendbaar h true a = true ∧ Commissie.bestuurscommissie.onschendbaar h false a = false := by
  cases h <;> first | exact absurd rfl hh | (cases a <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩)

/-- **Doen er alleen waterschappen mee, dan kan de rechter een commissielid dwingen te getuigen over het beraad.** Tegen vervolging en schadeclaims is hij wel beschermd. -/
theorem commissie_onschendbaar_waterschappen (a : Gemeentewet.Aanspraak) : Commissie.adviesAlgemeenBestuur.onschendbaar .waterschappen true a = (a != .getuigenis) ∧ Commissie.gemeenschappelijkeAdviescommissie.onschendbaar .waterschappen true a = (a != .getuigenis) ∧
    Commissie.gemeenschappelijkeAdviescommissie.onschendbaar .gemeentenWaterschappen true .getuigenis = true := by cases a <;> decide

/-- Art. 24 lid 4: krijgt een lid van een adviescommissie een vergoeding per vergadering? Niet als hij burgemeester, wethouder of raadslid is. Doet er een provincie mee, dan gelden art. 93–96 Provinciewet in plaats van
art. 96–99 Gemeentewet (art. 41, 52, 74 en 84 lid 1 onder h). Welke gemeenteklasse geldt, staat vast: 50.001 tot en met
100.000 inwoners. -/
@[artikel "24" 4]
def vergoedingAdviescommissie (h : Hoofdstuk) (lidRaadOfCollege : Bool) : List Provinciewet.Vergoeding :=
  if h.metProvincie then Provinciewet.recht false (.commissielid lidRaadOfCollege)
  else (Gemeentewet.Vergoedingsgerechtigde.recht false (.commissielid lidRaadOfCollege)).flatMap Provinciewet.vanGemeentewet

/-- Art. 24 lid 4: het inwonertal waarop de vergoeding wordt gebaseerd, hoeveel mensen er ook in het gebied wonen. -/
@[artikel "24" 4]
def vergoedingInwonertal (_werkelijk : Nat) : Nat × Nat := (50001, 100000)

/-- Een burger krijgt presentiegeld, een wethouder niet; een klein en een groot samenwerkingsverband betalen hetzelfde. -/
theorem vergoeding_adviescommissie (h : Hoofdstuk) (a b : Nat) : vergoedingAdviescommissie h true = [] ∧ vergoedingAdviescommissie h false = [.vergadering, .reisEnVerblijf] ∧
    vergoedingInwonertal a = vergoedingInwonertal b ∧ vergoedingInwonertal a = (50001, 100000) := by refine ⟨by cases h <;> decide, by cases h <;> decide, rfl, rfl⟩

/-! ## De gemeenschappelijke adviescommissie (art. 24a) -/

/-- Een lid van de gemeenschappelijke adviescommissie (art. 24a lid 3, 4 en 6). -/
@[artikel "24a" 3, artikel "24a" 4]
structure Adviescommissielid where
  aangewezenDoorRaad : Bool
  /-- Hij is op dit moment lid van die raad. -/
  raadslid : Bool
  deriving DecidableEq, Repr

/-- Art. 24a lid 3 en 4: hij zit in de commissie. Wie geen raadslid meer is, is van rechtswege weg. -/
@[artikel "24a" 3, artikel "24a" 4]
def Adviescommissielid.zit (l : Adviescommissielid) : Bool := l.aangewezenDoorRaad && l.raadslid

/-- Art. 24a lid 3, tweede zin: een raad kan besluiten niemand aan te wijzen. Dan telt zijn gemeente geen leden; de commissie bestaat toch. -/
@[artikel "24a" 3]
def ledenPerGemeente (aangewezen : List (Option Nat)) : List Nat := aangewezen.map (·.getD 0)

/-- Art. 24a lid 6: anders dan bij een gewone adviescommissie krijgen ook raadsleden een vergoeding; bij de hoogte telt mee wat zij als raadslid al krijgen. -/
@[artikel "24a" 6]
def vergoedingAdviescommissieRaden (_raadslid : Bool) : List Gemeentewet.Vergoeding := [.vergaderingEnReis]

vereist Provinciewet art "94" voor vergoedingAdviescommissieRaden omdat "statenleden in de commissie (art. 41, 52, 74 en 84 lid 1 onder i)"
vereist Waterschapswet art "32a" voor vergoedingAdviescommissieRaden omdat "leden uit het waterschap (art. 50a lid 1 onder f, 62 onder c, 74 en 84 lid 1 onder i)"

/-- **Raadsleden krijgen hier wel presentiegeld en in een gewone adviescommissie niet.** Een lid dat de raad verlaat, verlaat ook de commissie. -/
theorem adviescommissie_raden (h : Hoofdstuk) (a : Bool) : (vergoedingAdviescommissieRaden true).flatMap Provinciewet.vanGemeentewet ≠ vergoedingAdviescommissie h true ∧
    (vergoedingAdviescommissieRaden true).flatMap Provinciewet.vanGemeentewet = vergoedingAdviescommissie h false ∧ vergoedingAdviescommissieRaden a = [.vergaderingEnReis] ∧ (Adviescommissielid.mk a true).zit = a ∧ (Adviescommissielid.mk true false).zit = false ∧
    ledenPerGemeente [some 2, none, some 1] = [2, 0, 1] := by cases h <;> cases a <;> decide

/-! ## Bestuurscommissies (art. 25) -/

/-- Een overdracht van bevoegdheden aan een bestuurscommissie (art. 25 lid 3 en 4). -/
@[artikel "25" 3, artikel "25" 4]
structure Commissieoverdracht where
  bevoegdheid : AlgemeneBevoegdheid
  /-- Zij is van het dagelijks bestuur. -/
  vanDagelijksBestuur : Bool := false
  /-- Lid 4: op voorstel van het dagelijks bestuur. -/
  voorstelDagelijksBestuur : Bool := false
  aardVerzetZich : Bool := false
  deriving DecidableEq, Repr

/-- Art. 25 lid 3 en 4: kan het algemeen bestuur haar overdragen? Dezelfde drie bevoegdheden als in art. 33a lid 2 zijn uitgesloten, en het dagelijks bestuur moet zijn eigen bevoegdheden zelf aanbieden. -/
@[artikel "25" 3, artikel "25" 4]
def Commissieoverdracht.mag (o : Commissieoverdracht) : Bool := o.bevoegdheid.overdraagbaar o.aardVerzetZich && (!o.vanDagelijksBestuur || o.voorstelDagelijksBestuur)

/-- Elke eis telt; de begroting blijft altijd bij het algemeen bestuur. -/
theorem commissieoverdracht_elkeEis (d v a : Bool) : (Commissieoverdracht.mk .overig d v a).mag = (!a && (!d || v)) ∧ (Commissieoverdracht.mk .begrotingOfJaarrekening d v a).mag = false ∧
    (Commissieoverdracht.mk .rechtenHeffen d v a).mag = false ∧ (Commissieoverdracht.mk .gehandhaafdeVerordening d v a).mag = false := by cases d <;> cases v <;> cases a <;> decide

/-- Wat het algemeen bestuur over een bestuurscommissie regelt (art. 25 lid 5). -/
@[artikel "25" 5]
inductive Commissieonderwerp where
  /-- a -/
  | werkwijze
  /-- b -/
  | openbaarheid
  /-- c -/
  | besluiten
  /-- d -/
  | toezicht
  /-- e -/
  | verhouding
  /-- f -/
  | verantwoording
  deriving DecidableEq, Repr

/-- Art. 25 lid 5: wat er nog moet worden geregeld. `nodig`: aard en omvang van de bevoegdheden vragen dat (oordeel). -/
@[artikel "25" 5]
def nogTeRegelen (nodig geregeld : List Commissieonderwerp) : List Commissieonderwerp :=
  [.werkwijze, .openbaarheid, .besluiten, .toezicht, .verhouding, .verantwoording].filter fun o => nodig.contains o && !geregeld.contains o

/-- **Ook de verantwoording hoeft alleen te worden geregeld als dat nodig is**; bij een bestuurscommissie van de gemeente moet dat altijd (art. 85 lid 1 Gemeentewet). -/
theorem commissie_verantwoording : nogTeRegelen [] [] = [] ∧ Gemeentewet.art85_volledigGeregeld false true false = false ∧
    ∀ o : Commissieonderwerp, nogTeRegelen [o] [] = [o] ∧ nogTeRegelen [o] [o] = [] := by
  refine ⟨by decide, by decide, fun o => by cases o <;> decide⟩

/-- Art. 25 lid 6 met art. 22 lid 3–5: vergadert de commissie in beginsel in het openbaar? Als zij bevoegdheden van het algemeen bestuur heeft. Heeft zij alleen bevoegdheden van het dagelijks bestuur, dan
niet. -/
@[artikel "25" 6]
def commissieOpenbaar (metBevoegdhedenAlgemeenBestuur : Bool) (g : Getroffen) : Bool := metBevoegdhedenAlgemeenBestuur && inBeginselOpenbaar .openbaarLichaam g

/-- De openbaarheid gaat met de bevoegdheid mee. -/
theorem commissieOpenbaar_volgt (b : Bool) (g : Getroffen) : commissieOpenbaar b g = b := by cases b <;> cases g <;> rfl

/-- Art. 25 lid 7: heeft de commissie zich over het geheim tot het algemeen bestuur gericht, dan geldt de geheimhouding tot dat haar opheft. -/
@[artikel "25" 7]
def commissiegeheimGeldt (gericht opgehevenDoorAlgemeenBestuur opgehevenDoorCommissie : Bool) : Bool := if gericht then !opgehevenDoorAlgemeenBestuur else !opgehevenDoorCommissie

/-- Na een beroep op het algemeen bestuur kan de commissie haar eigen geheim niet meer prijsgeven. -/
theorem commissiegeheim (c a : Bool) : commissiegeheimGeldt true false c = true ∧ commissiegeheimGeldt true true c = false ∧ commissiegeheimGeldt false a true = false ∧ commissiegeheimGeldt false a false = true := ⟨rfl, rfl, rfl, rfl⟩

/-- Art. 25 lid 8: wie een beslissing van de bestuurscommissie kan vernietigen of schorsen: het algemeen bestuur; schorsen kan het aan het dagelijks bestuur overdragen. -/
@[artikel "25" 8]
def commissietoezicht (t : Gemeentewet.Commissietoezicht) (door : Bestuur) (schorsingOvergedragen : Bool) : Bool := door == .algemeen || (door == .dagelijks && t == .schorsen && schorsingOvergedragen)

/-- Art. 25 lid 8 met afdeling 10.2.2 Awb: is de beslissing op deze grond en dag te vernietigen? Ook als zij niet op schrift staat, mits zij op rechtsgevolg is gericht. -/
@[artikel "25" 8]
def commissiebeslissingVernietigbaar (door : Bestuur) (opRechtsgevolg : Bool) (b : Awb.TeVernietigen) (g : Awb.Vernietigingsgrond) (d : Dag) : Bool :=
  commissietoezicht .vernietigen door true && Gemeentewet.art85_lid2_vernietigbaar opRechtsgevolg b g d

/-- **Het dagelijks bestuur kan een commissiebesluit hooguit stilleggen**, het algemeen bestuur kan het vernietigen, zoals de raad bij zijn eigen commissies. -/
theorem commissietoezicht_wie (s : Bool) (d : Dag) : commissietoezicht .vernietigen .dagelijks s = false ∧ commissietoezicht .schorsen .dagelijks s = s ∧ commissietoezicht .schorsen .algemeen s = true ∧
    commissietoezicht .schorsen .voorzitter s = false ∧ commissiebeslissingVernietigbaar .algemeen true {} .algemeenBelang d = true ∧ commissiebeslissingVernietigbaar .algemeen false {} .algemeenBelang d = false ∧
    commissiebeslissingVernietigbaar .dagelijks true {} .algemeenBelang d = false := by cases s <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Wetgeving.WetGemeenschappelijkeRegelingen
