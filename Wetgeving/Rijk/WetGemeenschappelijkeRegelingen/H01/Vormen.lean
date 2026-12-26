import Wetgeving.Rijk.Gemeentewet.H01.Gemeentebestuur

/-!
# Wet gemeenschappelijke regelingen: wie doet er mee, en in welke vorm? (art. 1 lid 1, 8 en 12)

Bron: BWBR0003740, toestand van 12 februari 2025.
<https://wetten.overheid.nl/BWBR0003740/2025-02-12>

De wet regelt hetzelfde acht keer: voor gemeenten, provincies, waterschappen, vier mengvormen en Caribisch Nederland. Hier staat elke gedeelde regel één keer, met het
hoofdstuk (`Hoofdstuk`) als gegeven waar de tekst verschilt. Dit bestand steunt alleen op art. 6 Gemeentewet, zodat andere wetten het kunnen gebruiken.
-/

namespace Wetgeving.WetGemeenschappelijkeRegelingen

/-! ## Deelnemers en hoofdstukken -/

/-- De overheden waarvan de besturen een regeling treffen. -/
@[artikel "1" 1, artikel "40" 1, artikel "50" 1, artikel "124" 1]
inductive Overheid where
  | gemeente | provincie | waterschap
  /-- Bonaire, Sint Eustatius of Saba. -/
  | caribisch
  deriving DecidableEq, Repr

/-- De bestuursorganen die een regeling kunnen treffen, onder een gedeelde naam. -/
@[artikel "1" 1, artikel "40" 1, artikel "50" 1, artikel "124" 1]
inductive Orgaan where
  /-- Raad, provinciale staten, algemeen bestuur van een waterschap, eilandsraad. -/
  | vertegenwoordiging
  /-- College van burgemeester en wethouders, gedeputeerde staten, dagelijks bestuur, bestuurscollege. -/
  | college
  /-- Burgemeester, commissaris van de Koning, voorzitter, gezaghebber. -/
  | voorzitter
  deriving DecidableEq, Repr

/-- De organen van art. 6 Gemeentewet onder hun gedeelde naam. -/
@[artikel "1" 1]
def Orgaan.vanGemeente : Gemeentewet.Orgaan → Orgaan
  | .raad => .vertegenwoordiging
  | .college => .college
  | .burgemeester => .voorzitter

/-- Elk orgaan van de gemeente kan meedoen, en geen twee vallen samen. -/
theorem Orgaan.vanGemeente_volledig (o : Orgaan) : (Gemeentewet.art6_organen.filter (vanGemeente · == o)).length = 1 := by cases o <;> decide

/-- De hoofdstukken die elk een soort samenwerking regelen: I tot en met VII en XIa. -/
@[artikel "1" 1, artikel "40" 1, artikel "50" 1, artikel "51" 1, artikel "61" 1, artikel "73" 1, artikel "83" 1, artikel "124" 1]
inductive Hoofdstuk where
  /-- I. -/
  | gemeenten
  /-- II. -/
  | provincies
  /-- III. -/
  | waterschappen
  /-- IV. -/
  | gemeentenProvincies
  /-- V. -/
  | gemeentenWaterschappen
  /-- VI: gemeenten, provincies en waterschappen. -/
  | alleDrie
  /-- VII. -/
  | provinciesWaterschappen
  /-- XIa. -/
  | caribisch
  deriving DecidableEq, Repr

/-- De hoofdstukken I tot en met VII, in volgorde. -/
def Hoofdstuk.europees : List Hoofdstuk :=
  [.gemeenten, .provincies, .waterschappen, .gemeentenProvincies, .gemeentenWaterschappen, .alleDrie, .provinciesWaterschappen]

/-- Welke overheden in een hoofdstuk samenwerken. -/
@[artikel "1" 1, artikel "40" 1, artikel "50" 1, artikel "51" 1, artikel "61" 1, artikel "73" 1, artikel "83" 1, artikel "124" 1]
def Hoofdstuk.overheden : Hoofdstuk → List Overheid
  | .gemeenten => [.gemeente]
  | .provincies => [.provincie]
  | .waterschappen => [.waterschap]
  | .gemeentenProvincies => [.gemeente, .provincie]
  | .gemeentenWaterschappen => [.gemeente, .waterschap]
  | .alleDrie => [.gemeente, .provincie, .waterschap]
  | .provinciesWaterschappen => [.provincie, .waterschap]
  | .caribisch => [.caribisch]

/-- Doet er in dit hoofdstuk een provincie mee? -/
@[artikel "41" 1, artikel "52" 1, artikel "74" 1, artikel "84" 1]
def Hoofdstuk.metProvincie (h : Hoofdstuk) : Bool := h.overheden.contains .provincie

/-- Hoeveel overheden van elke soort meedoen. -/
@[artikel "1" 1, artikel "40" 1, artikel "50" 1, artikel "51" 1, artikel "61" 1, artikel "73" 1, artikel "83" 1, artikel "124" 1]
structure Deelnemers where
  gemeenten : Nat := 0
  provincies : Nat := 0
  waterschappen : Nat := 0
  caribisch : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 1, 40, 50, 51, 61, 73, 83 en 124, lid 1: het hoofdstuk dat geldt. Binnen één soort zijn er "twee of meer" nodig, bij een mengvorm van elke soort "een of meer". Caribisch
Nederland kan alleen onderling samenwerken. `none`: deze wet kent zo'n regeling niet, tenzij er andere rechtspersonen meedoen (art. 96). -/
@[artikel "1" 1, artikel "40" 1, artikel "50" 1, artikel "51" 1, artikel "61" 1, artikel "73" 1, artikel "83" 1, artikel "124" 1]
def Deelnemers.hoofdstuk (d : Deelnemers) : Option Hoofdstuk :=
  match decide (0 < d.gemeenten), decide (0 < d.provincies), decide (0 < d.waterschappen), decide (0 < d.caribisch) with
  | true, false, false, false => if 2 ≤ d.gemeenten then some .gemeenten else none
  | false, true, false, false => if 2 ≤ d.provincies then some .provincies else none
  | false, false, true, false => if 2 ≤ d.waterschappen then some .waterschappen else none
  | true, true, false, false => some .gemeentenProvincies
  | true, false, true, false => some .gemeentenWaterschappen
  | true, true, true, false => some .alleDrie
  | false, true, true, false => some .provinciesWaterschappen
  | false, false, false, true => if 2 ≤ d.caribisch then some .caribisch else none
  | _, _, _, _ => none

/-- **Samenwerken doe je niet alleen.** Eén overheid van elke soort heeft geen regeling; twee van dezelfde soort of één van twee soorten wel. -/
theorem hoofdstuk_tabel :
    ([⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩, ⟨0, 0, 0, 0⟩] : List Deelnemers).map (·.hoofdstuk) = [none, none, none, none, none] ∧
    ([⟨2, 0, 0, 0⟩, ⟨0, 2, 0, 0⟩, ⟨0, 0, 2, 0⟩, ⟨1, 1, 0, 0⟩, ⟨1, 0, 1, 0⟩, ⟨1, 1, 1, 0⟩, ⟨0, 1, 1, 0⟩, ⟨0, 0, 0, 2⟩] : List Deelnemers).map (·.hoofdstuk) =
      (Hoofdstuk.europees ++ [Hoofdstuk.caribisch]).map some := by decide

/-- **Bonaire kan met Rotterdam geen gemeenschappelijke regeling treffen**, met geen enkele Europees-Nederlandse overheid. -/
theorem caribisch_alleenOnderling (d : Deelnemers) (hc : 0 < d.caribisch) (h : 0 < d.gemeenten ∨ 0 < d.provincies ∨ 0 < d.waterschappen) : d.hoofdstuk = none := by
  unfold Deelnemers.hoofdstuk
  by_cases hg : 0 < d.gemeenten <;> by_cases hp : 0 < d.provincies <;> by_cases hw : 0 < d.waterschappen <;> simp_all

/-- Een nieuwe deelnemer van dezelfde soort verandert het hoofdstuk niet. -/
theorem hoofdstuk_groei (d : Deelnemers) (h : d.hoofdstuk = some .gemeenten) : { d with gemeenten := d.gemeenten + 1 }.hoofdstuk = some .gemeenten := by
  unfold Deelnemers.hoofdstuk at *
  by_cases hg : 0 < d.gemeenten <;> by_cases hp : 0 < d.provincies <;> by_cases hw : 0 < d.waterschappen <;> by_cases hb : 0 < d.caribisch <;> simp_all <;> omega

/-! ## Welke organen de regeling treffen -/

/-- Art. 1 lid 1: raden, colleges en burgemeesters treffen een regeling "afzonderlijk of tezamen". -/
@[artikel "1" 1, artikel "40" 1, artikel "50" 1, artikel "124" 1]
structure Organen where
  raad : Bool := false
  college : Bool := false
  voorzitter : Bool := false
  deriving DecidableEq, Repr

/-- De groepen die art. 13 en 16–19 onderscheiden. -/
@[artikel "13" 1, artikel "13" 6, artikel "13" 7, artikel "13" 10]
inductive Getroffen where
  | alleenRaden
  /-- Raden, samen met colleges, burgemeesters of beide. -/
  | medeRaden
  | alleenColleges | alleenBurgemeesters | collegesEnBurgemeesters
  deriving DecidableEq, Repr

/-- Door wie de regeling is getroffen. `none`: door niemand. -/
@[artikel "13" 1, artikel "13" 6, artikel "13" 7, artikel "13" 10]
def Organen.getroffen : Organen → Option Getroffen
  | ⟨true, false, false⟩ => some .alleenRaden
  | ⟨true, _, _⟩ => some .medeRaden
  | ⟨false, true, false⟩ => some .alleenColleges
  | ⟨false, false, true⟩ => some .alleenBurgemeesters
  | ⟨false, true, true⟩ => some .collegesEnBurgemeesters
  | ⟨false, false, false⟩ => none

/-- Elke combinatie van organen valt in precies één groep: de wet laat geen gat. -/
theorem getroffen_volledig (o : Organen) : o.getroffen = none ↔ o = {} := by rcases o with ⟨a, b, c⟩; cases a <;> cases b <;> cases c <;> decide

/-! ## De vormen (art. 8 en 125) -/

/-- Wat een regeling instelt. -/
@[artikel "8" 1, artikel "8" 2, artikel "8" 3, artikel "8" 4, artikel "125" 1, artikel "125" 2, artikel "125" 3]
inductive Vorm where
  /-- Lid 1; in Caribisch Nederland heet het samenwerkingslichaam. -/
  | openbaarLichaam
  /-- Lid 2. -/
  | gemeenschappelijkOrgaan
  /-- Lid 3. -/
  | bedrijfsvoeringsorganisatie
  /-- Lid 4: bevoegdheden worden gemandateerd aan een van de deelnemers, vaak een centrumgemeente. Bij Caribisch Nederland (art. 125 lid 3) oefent een van de deelnemers ze uit. -/
  | centrum
  /-- Alleen afspraken. -/
  | geen
  deriving DecidableEq, Repr

/-- Art. 8 lid 1 en 3 en 125 lid 1: het is rechtspersoon. Van het gemeenschappelijk orgaan zegt de wet dat niet. -/
@[artikel "8" 1, artikel "8" 3, artikel "125" 1]
def Vorm.rechtspersoon : Vorm → Bool
  | .openbaarLichaam | .bedrijfsvoeringsorganisatie => true
  | _ => false

/-- Art. 8 lid 1–3: er komt een nieuw bestuur, waaraan bevoegdheden kunnen worden overgedragen. -/
@[artikel "8" 1, artikel "8" 2, artikel "8" 3]
def Vorm.eigenBestuur : Vorm → Bool
  | .openbaarLichaam | .gemeenschappelijkOrgaan | .bedrijfsvoeringsorganisatie => true
  | _ => false

/-- Wat over de keuze van de vorm moet vaststaan (art. 8). -/
@[artikel "8" 2, artikel "8" 3, artikel "8" 4]
structure Vormkeuze where
  organen : Organen
  /-- Lid 2: een geval dat daarvoor "bijzonder in aanmerking" komt (oordeel). -/
  bijzonderGeval : Bool := false
  /-- Lid 3: de regeling dient "uitsluitend" de sturing en beheersing van ondersteunende processen en uitvoeringstaken. -/
  alleenBedrijfsvoering : Bool := false
  /-- Lid 4: de regeling waarop de bevoegdheid steunt, verzet zich tegen mandaat. -/
  mandaatUitgesloten : Bool := false
  deriving DecidableEq, Repr

/-- Art. 8 en 125: kan de regeling deze vorm kiezen? De bedrijfsvoeringsorganisatie is er alleen voor colleges, en niet in Caribisch Nederland. Art. 125 lid 3 noemt bij uitoefening door
een ander geen beperking door de onderliggende regeling. -/
@[artikel "8" 1, artikel "8" 2, artikel "8" 3, artikel "8" 4, artikel "125" 1, artikel "125" 2, artikel "125" 3]
def Vormkeuze.mogelijk (k : Vormkeuze) (h : Hoofdstuk) : Vorm → Bool
  | .openbaarLichaam | .geen => true
  | .gemeenschappelijkOrgaan => k.bijzonderGeval
  | .bedrijfsvoeringsorganisatie => h != .caribisch && k.organen.getroffen == some .alleenColleges && k.alleenBedrijfsvoering
  | .centrum => h == .caribisch || !k.mandaatUitgesloten

/-- **Zodra een raad of burgemeester meetekent, kan er geen bedrijfsvoeringsorganisatie komen.** Het openbaar lichaam kan altijd. -/
theorem bvo_alleenColleges (k : Vormkeuze) (h : Hoofdstuk) (hm : k.mogelijk h .bedrijfsvoeringsorganisatie = true) :
    k.organen = ⟨false, true, false⟩ ∧ k.alleenBedrijfsvoering = true ∧ h ≠ .caribisch ∧ k.mogelijk h .openbaarLichaam = true := by
  rcases k with ⟨⟨a, b, c⟩, bg, ab, mu⟩
  cases h <;> cases a <;> cases b <;> cases c <;> cases ab <;> simp_all [Vormkeuze.mogelijk, Organen.getroffen]

/-- Elke voorwaarde telt: een bijzonder geval voor het orgaan, uitsluitend bedrijfsvoering voor de organisatie, en geen verbod op mandaat. -/
theorem vormkeuze_elkeEis (b : Bool) : let k : Vormkeuze := ⟨⟨false, true, false⟩, b, b, b⟩
    [Vorm.openbaarLichaam, .gemeenschappelijkOrgaan, .bedrijfsvoeringsorganisatie, .centrum].map (k.mogelijk .gemeenten) = [true, b, b, !b] ∧
    [Vorm.openbaarLichaam, .gemeenschappelijkOrgaan, .bedrijfsvoeringsorganisatie, .centrum].map (k.mogelijk .caribisch) = [true, b, false, true] := by cases b <;> decide

/-- **Alleen het gemeenschappelijk orgaan heeft een eigen bestuur zonder rechtspersoon te zijn.** Het kan dus zelf geen contract sluiten of personeel aannemen. -/
theorem orgaan_zonderRechtspersoon (v : Vorm) : (v.eigenBestuur = true ∧ v.rechtspersoon = false) ↔ v = .gemeenschappelijkOrgaan := by cases v <;> decide

/-! ## Het bestuur van een openbaar lichaam (art. 12) -/

/-- Wie bij een samenwerkingsverband besluit (art. 12 lid 1). -/
@[artikel "12" 1]
inductive Bestuur where
  | algemeen | dagelijks | voorzitter
  /-- Het ongedeelde bestuur van een bedrijfsvoeringsorganisatie. -/
  | vanOrganisatie
  | gemeenschappelijkOrgaan
  deriving DecidableEq, Repr

/-- Art. 12 lid 1: welke bestuursorganen er zijn. -/
@[artikel "12" 1]
def Vorm.bestuursorganen : Vorm → List Bestuur
  | .openbaarLichaam => [.algemeen, .dagelijks, .voorzitter]
  | .bedrijfsvoeringsorganisatie => [.vanOrganisatie]
  | .gemeenschappelijkOrgaan => [.gemeenschappelijkOrgaan]
  | _ => []

/-- Art. 12 lid 2: wie aan het hoofd staat: bij een openbaar lichaam het algemeen bestuur. -/
@[artikel "12" 2]
def Vorm.hoofd : Vorm → Option Bestuur
  | .openbaarLichaam => some .algemeen
  | v => v.bestuursorganen.head?

/-- Wie de lopende zaken doet en de stukken verstuurt: steeds "het dagelijks bestuur van het openbaar lichaam, het bestuur van de bedrijfsvoeringsorganisatie of het gemeenschappelijk
orgaan". -/
@[artikel "34" 2, artikel "35" 1, artikel "19b" 1]
def Vorm.uitvoerder : Vorm → Option Bestuur
  | .openbaarLichaam => some .dagelijks
  | v => v.hoofd

/-- **Alleen bij een openbaar lichaam zijn besluiten en uitvoeren gescheiden.** Bij de andere vormen controleert het bestuur zichzelf. -/
theorem hoofd_uitvoerder (v : Vorm) : (v.hoofd ≠ v.uitvoerder ↔ v = .openbaarLichaam) ∧ (v.hoofd.isSome = v.eigenBestuur) ∧ v.hoofd.all (v.bestuursorganen.contains ·) = true ∧
    v.uitvoerder.all (v.bestuursorganen.contains ·) = true := by cases v <;> decide

/-- Een openbaar lichaam heeft drie organen, met het algemeen bestuur als hoofd en het dagelijks bestuur als uitvoerder. -/
theorem openbaarLichaam_organen : Vorm.openbaarLichaam.bestuursorganen = [.algemeen, .dagelijks, .voorzitter] ∧ Vorm.openbaarLichaam.hoofd = some .algemeen ∧
    Vorm.openbaarLichaam.uitvoerder = some .dagelijks := ⟨rfl, rfl, rfl⟩

end Wetgeving.WetGemeenschappelijkeRegelingen
