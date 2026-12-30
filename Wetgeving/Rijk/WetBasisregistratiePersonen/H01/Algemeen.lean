import Basis.Verwijzing
import Basis.Tijd
import Wetgeving.Rijk.Gemeentewet.H01.Gemeentebestuur

/-!
# Wet basisregistratie personen, hoofdstuk 1: algemene bepalingen (art. 1.1–1.15)

Bron: BWBR0033715, toestand 1 oktober 2026. <https://wetten.overheid.nl/BWBR0033715/2026-10-01>

Sinds 11 november 2025 (Stb. 2025, 304) staan ook de inwoners van Bonaire, Sint Eustatius en Saba in de basisregistratie. Er zijn dus drie
groepen ingeschrevenen: `Inschrijvingsvorm`.

Keuzes:
* Verwachtingen over verblijf ("naar redelijke verwachting gedurende een half jaar ten minste
  twee derde van de tijd") worden ingevoerd als een verwacht aantal dagen (of nachten) binnen
  een periode van een gegeven aantal dagen. De verwachting zelf is een oordeel van het college
  en daarom invoer (README, conventie 3).
* "Ten minste twee derde" is `3 · deel ≥ 2 · totaal`; "meestentijds" is `2 · deel > totaal`.
  Zo blijft alles in `Nat` en beslisbaar.
* Een half jaar is 183 dagen, drie maanden 91, een maand 30 en een jaar 365. De wet zegt niet
  hoe die perioden in dagen worden geteld; de waarden zijn parameters met een standaard.
-/

namespace Wetgeving.WetBasisregistratiePersonen

/-! ## Gedeelde maten -/

/-- "Ten minste twee derde": `3 · deel ≥ 2 · totaal`. -/
def tenMinsteTweeDerde (deel totaal : Nat) : Bool := decide (2 * totaal ≤ 3 * deel)

/-- "Meestentijds": meer dan de helft. -/
def meestentijds (deel totaal : Nat) : Bool := decide (totaal < 2 * deel)

/-- Lengte van de perioden in dagen (standaardwaarden, zie de keuzes hierboven). -/
structure Perioden where
  maand : Nat := 30
  drieMaanden : Nat := 91
  halfJaar : Nat := 183
  jaar : Nat := 365
  deriving DecidableEq, Repr

/-- Twee derde van een half jaar is ten minste 122 dagen. -/
theorem tweeDerdeHalfJaar :
    tenMinsteTweeDerde 122 ({} : Perioden).halfJaar = true ∧
    tenMinsteTweeDerde 121 ({} : Perioden).halfJaar = false := by decide

/-! ## Organen

De wet verdeelt taken tussen het college (bijhouding van ingezetenen) en Onze Minister
(niet-ingezetenen, centrale voorzieningen, systematische verstrekking). -/

/-- De organen die de wet taken of bevoegdheden geeft. -/
inductive Orgaan where
  /-- Een orgaan van de gemeente (college, burgemeester of raad). -/
  | gemeente (o : Gemeentewet.Orgaan)
  /-- Art. 1.1 onder a: de Minister van Binnenlandse Zaken en Koninkrijksrelaties. -/
  | onzeMinister
  /-- De Minister van Justitie en Veiligheid (art. 2.16, 2.17, 2.29, 2.30, 2.74). -/
  | ministerJenV
  | ambtenaarBurgerlijkeStand
  /-- Griffier van de rechtbank (art. 2.28, 2.29 lid 3, 2.32). -/
  | griffier
  | autoriteitPersoonsgegevens
  /-- Art. 2.62: een bestuursorgaan aangewezen op grond van art. 2.65. -/
  | aangewezenBestuursorgaan
  /-- Een willekeurig bestuursorgaan (art. 1.7, 2.34). -/
  | bestuursorgaan
  /-- Regelgeving bij algemene maatregel van bestuur of koninklijk besluit. -/
  | kroon
  deriving DecidableEq, Repr

/-- Kortere naam voor het college van burgemeester en wethouders. -/
abbrev college : Orgaan := .gemeente .college

/-! ## Art. 1.1: begrippen -/

/-- Wat de persoonslijst zegt over een ingeschrevene (art. 1.1 onder e en f). -/
structure Persoonslijststatus where
  /-- De ingeschrevene heeft zijn adres (onder q: woon- of briefadres) in een gemeente in
  Nederland. -/
  adresInNederlandseGemeente : Bool
  /-- Het gegeven van overlijden is als actueel gegeven opgenomen. -/
  overlijdenActueel : Bool := false
  /-- Het gegeven van vertrek uit Nederland is als actueel gegeven opgenomen. -/
  vertrekActueel : Bool := false
  /-- De ingeschrevene heeft zijn adres in Bonaire, Sint Eustatius of Saba. -/
  adresInOpenbaarLichaam : Bool := false
  /-- Het gegeven van vertrek uit een van de openbare lichamen is als actueel gegeven opgenomen. -/
  vertrekOpenbaarLichaamActueel : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1.1 onder f: de ingezetene is de ingeschrevene met een adres in een Nederlandse
gemeente, zonder actueel gegeven van overlijden of vertrek. -/
@[artikel "1.1"]
def art1_1_f_ingezetene (p : Persoonslijststatus) : Bool :=
  p.adresInNederlandseGemeente && !p.overlijdenActueel && !p.vertrekActueel

/-- Een overleden ingeschrevene is geen ingezetene, ook al staat zijn adres nog in een
Nederlandse gemeente. -/
theorem art1_1_f_overledenGeenIngezetene (p : Persoonslijststatus) (h : p.overlijdenActueel = true) :
    art1_1_f_ingezetene p = false := by
  simp [art1_1_f_ingezetene, h]

/-- Art. 1.1 onder ab: de ingezetene van een openbaar lichaam. -/
@[artikel "1.1"]
def art1_1_ab_ingezeteneOpenbaarLichaam (p : Persoonslijststatus) : Bool :=
  p.adresInOpenbaarLichaam && !p.overlijdenActueel && !p.vertrekOpenbaarLichaamActueel

/-- De drie groepen ingeschrevenen. Hoofdstuk 2 heeft voor elk een eigen afdeling. -/
@[artikel "1.1"]
inductive Inschrijvingsvorm where
  /-- Onder f; afdeling 1. -/
  | ingezetene
  /-- Onder ab; afdeling 3. -/
  | openbaarLichaam
  /-- Alle anderen; afdeling 2. De wet gebruikt "niet-ingezetene", maar omschrijft het niet. -/
  | nietIngezetene
  deriving DecidableEq, Repr

/-- De groep waartoe een ingeschrevene behoort. Iemand heeft hooguit één adres. -/
@[artikel "1.1"]
def Persoonslijststatus.vorm (p : Persoonslijststatus) : Inschrijvingsvorm :=
  if art1_1_f_ingezetene p then .ingezetene
  else if art1_1_ab_ingezeteneOpenbaarLichaam p then .openbaarLichaam
  else .nietIngezetene

/-- **Wie op Bonaire woont, is geen ingezetene in de zin van deze wet**, hoewel hij wel in de basisregistratie staat. Regels die van de "ingezetene"
spreken, zoals de aangifteplichten, gelden dus niet voor hem. -/
theorem art1_1_ab_geenIngezetene (p : Persoonslijststatus) (h : p.adresInNederlandseGemeente = false) :
    art1_1_f_ingezetene p = false ∧ p.vorm ≠ .ingezetene := by
  have : art1_1_f_ingezetene p = false := by simp [art1_1_f_ingezetene, h]
  refine ⟨this, ?_⟩
  cases hb : art1_1_ab_ingezeteneOpenbaarLichaam p <;> simp [Persoonslijststatus.vorm, this, hb]

/-- Art. 1.1 onder i: een vreemdeling bezit de Nederlandse nationaliteit niet en wordt niet op
grond van een wettelijke bepaling als Nederlander behandeld. -/
@[artikel "1.1"]
def art1_1_i_vreemdeling (nederlander behandeldAlsNederlander : Bool) : Bool :=
  !nederlander && !behandeldAlsNederlander

/-- **Een Molukker die als Nederlander wordt behandeld, is hier geen vreemdeling**, ook zonder Nederlands paspoort. -/
theorem art1_1_i_behandeldAlsNederlander (n : Bool) : art1_1_i_vreemdeling n true = false ∧ art1_1_i_vreemdeling true n = false ∧
    art1_1_i_vreemdeling false false = true := by cases n <;> decide

/-- Een mogelijk verblijfsadres met de verwachte overnachtingen. -/
structure Verblijfplaats (A : Type) where
  adres : A
  /-- Open norm: betrokkene "woont" op dit adres (onder o, 1°). -/
  woont : Bool
  /-- De woning bevindt zich in een voertuig of vaartuig. -/
  voertuigOfVaartuig : Bool := false
  /-- Het voertuig of vaartuig heeft een vaste stand- of ligplaats. -/
  vasteStandOfLigplaats : Bool := false
  /-- Verwachte overnachtingen in het komende half jaar. -/
  nachtenHalfJaar : Nat := 0
  /-- Verwachte overnachtingen in de komende drie maanden. -/
  nachtenDrieMaanden : Nat := 0
  /-- Verwachte overnachtingen in de komende maand (onder z). -/
  nachtenMaand : Nat := 0
  deriving Repr

/-- Onder o, 1°: telt het adres als een adres "waar betrokkene woont"? Een woning in een
voertuig of vaartuig telt alleen bij een vaste stand- of ligplaats. -/
def Verblijfplaats.woonadresKandidaat {A : Type} (v : Verblijfplaats A) : Bool :=
  v.woont && (!v.voertuigOfVaartuig || v.vasteStandOfLigplaats)

/-- Het eerste element met het hoogste aantal (bij gelijke stand het eerste). -/
def meesteNachten {A : Type} (f : Verblijfplaats A → Nat) :
    List (Verblijfplaats A) → Option (Verblijfplaats A)
  | [] => none
  | v :: vs =>
    match meesteNachten f vs with
    | none => some v
    | some w => if f w > f v then some w else some v

/-- Art. 1.1 onder o: het woonadres.

1°: het adres waar betrokkene woont; woont hij op meer dan één adres, dan het adres waar hij
naar redelijke verwachting gedurende een half jaar de meeste malen zal overnachten.
2°: bij het ontbreken daarvan, het adres waar hij naar redelijke verwachting gedurende drie
maanden ten minste twee derde van de tijd zal overnachten.

Bij gelijke stand onder 1° geeft de wet geen keuze; deze functie neemt het eerstgenoemde adres
(zie `art1_1_o_gelijkeStand`). -/
@[artikel "1.1"]
def art1_1_o_woonadres {A : Type} (p : Perioden) (plaatsen : List (Verblijfplaats A)) :
    Option A :=
  match plaatsen.filter Verblijfplaats.woonadresKandidaat with
  | [v] => some v.adres
  | [] =>
    (plaatsen.find? fun v =>
      tenMinsteTweeDerde v.nachtenDrieMaanden p.drieMaanden).map (·.adres)
  | vs => (meesteNachten (·.nachtenHalfJaar) vs).map (·.adres)

/-- Een woonboot zonder vaste ligplaats is geen woonadres onder 1°; wie er drie maanden lang
(bijna) elke nacht slaapt, krijgt het wel als woonadres onder 2°. De wet noemt dan wel "het
adres" van de boot, terwijl die geen vaste plaats heeft. -/
theorem art1_1_o_woonbootZonderLigplaats :
    let boot : Verblijfplaats String :=
      { adres := "boot", woont := true, voertuigOfVaartuig := true, nachtenDrieMaanden := 91 }
    art1_1_o_woonadres {} [boot] = some "boot" := by decide

/-- Bevinding: bij gelijk aantal overnachtingen op twee woonadressen bepaalt onder o, 1° niet
welk adres het woonadres is. De volgorde van invoer beslist dan. -/
theorem art1_1_o_gelijkeStand :
    let a : Verblijfplaats String := { adres := "A", woont := true, nachtenHalfJaar := 91 }
    let b : Verblijfplaats String := { adres := "B", woont := true, nachtenHalfJaar := 91 }
    art1_1_o_woonadres {} [a, b] = some "A" ∧ art1_1_o_woonadres {} [b, a] = some "B" := by
  decide

/-- Wie nergens woont en nergens twee derde van de tijd overnacht, heeft geen woonadres. -/
theorem art1_1_o_geenWoonadres :
    let a : Verblijfplaats String := { adres := "A", woont := false, nachtenDrieMaanden := 60 }
    art1_1_o_woonadres {} [a] = none := by decide

/-- Art. 1.1 onder q: het adres is het woonadres; bij het ontbreken daarvan, of als art. 2.40
(instelling) of art. 2.41 (veiligheid) wordt toegepast, het briefadres. -/
@[artikel "1.1"]
def art1_1_q_adres {A : Type} (woonadres briefadres : Option A) (art2_40of2_41 : Bool) :
    Option A :=
  match woonadres, art2_40of2_41 with
  | some w, false => some w
  | _, _ => briefadres

/-- Het adres in de basisregistratie is niet altijd een woonadres: het kan een briefadres zijn.
Inschrijving op een adres bewijst dus niet dat iemand daar woont (APV toelichting 3:8a). -/
theorem art1_1_q_adresNietAltijdWoonadres :
    art1_1_q_adres (some "woning") (some "postadres") true = some "postadres" := rfl

/-- Art. 1.1 onder z: het tijdelijk verblijfsadres is een adres in Nederland, geen woon- of
briefadres, waar betrokkene naar redelijke verwachting gedurende een maand meestentijds en
gedurende een half jaar minder dan twee derde van de tijd zal overnachten. -/
@[artikel "1.1"]
def art1_1_z_tijdelijkVerblijfsadres {A : Type} (p : Perioden) (v : Verblijfplaats A)
    (inNederland woonOfBriefadres : Bool) : Bool :=
  inNederland && !woonOfBriefadres && meestentijds v.nachtenMaand p.maand &&
    !tenMinsteTweeDerde v.nachtenHalfJaar p.halfJaar

/-- Art. 1.1 onder t: een overheidsorgaan is een orgaan van een publiekrechtelijke
rechtspersoon (1°) of een ander persoon of college met enig openbaar gezag (2°). -/
@[artikel "1.1"]
def art1_1_t_overheidsorgaan (orgaanPubliekrechtelijkeRechtspersoon openbaarGezag : Bool) :
    Bool :=
  orgaanPubliekrechtelijkeRechtspersoon || openbaarGezag

/-- Een (rechts)persoon zoals de wet die indeelt (onder t en u). -/
structure Ontvanger where
  natuurlijkPersoon : Bool
  /-- Een orgaan van een publiekrechtelijke rechtspersoon. -/
  orgaanPubliekrechtelijk : Bool := false
  /-- Een rechtspersoon die krachtens publiekrecht is ingesteld. -/
  publiekrechtelijkeRechtspersoon : Bool := false
  openbaarGezag : Bool := false
  /-- De ontvanger is de ingeschrevene zelf. -/
  isIngeschrevene : Bool := false
  deriving DecidableEq, Repr

def Ontvanger.overheidsorgaan (o : Ontvanger) : Bool :=
  art1_1_t_overheidsorgaan o.orgaanPubliekrechtelijk o.openbaarGezag

/-- Art. 1.1 onder u: een derde is een natuurlijk persoon die geen overheidsorgaan of de
ingeschrevene is, of een rechtspersoon die niet krachtens publiekrecht is ingesteld en geen
openbaar gezag heeft. -/
@[artikel "1.1"]
def art1_1_u_derde (o : Ontvanger) : Bool :=
  if o.natuurlijkPersoon then !o.overheidsorgaan && !o.isIngeschrevene
  else !o.publiekrechtelijkeRechtspersoon && !o.openbaarGezag

/-- Een derde met openbaar gezag bestaat niet: onder t en u sluiten elkaar daar uit. -/
theorem art1_1_derdeGeenOpenbaarGezag (o : Ontvanger) (h : o.openbaarGezag = true) :
    art1_1_u_derde o = false := by
  cases hn : o.natuurlijkPersoon <;>
    simp [art1_1_u_derde, Ontvanger.overheidsorgaan, art1_1_t_overheidsorgaan, h, hn]

/-- Bevinding: onder t noemt *organen*, onder u *rechtspersonen*. Een publiekrechtelijke
rechtspersoon zelf (de gemeente of de Staat als rechtspersoon, niet een orgaan ervan) is dus geen
derde (onder u sluit haar uit) en ook geen overheidsorgaan (zij is geen orgaan). Verstrekking aan
haar heeft in hoofdstuk 3 geen grondslag; in de praktijk wordt verstrekt aan het orgaan. -/
theorem art1_1_publiekrechtelijkeRechtspersoonNergens :
    let o : Ontvanger := { natuurlijkPersoon := false, publiekrechtelijkeRechtspersoon := true }
    art1_1_u_derde o = false ∧ o.overheidsorgaan = false := by decide

/-- Art. 1.1 onder v: de openbare lichamen. Samen met Aruba, Curaçao en Sint Maarten vormen
zij de Caribische delen van het Koninkrijk die de wet noemt (art. 2.5, 2.21, 2.38, 3.12). -/
@[artikel "1.1"]
inductive CaribischGebied where
  | aruba | curacao | sintMaarten
  | bonaire | sintEustatius | saba
  deriving DecidableEq, Repr

/-- Art. 1.1 onder ac: Nederland is het Europese deel van Nederland. `none` is dat Europese deel. -/
@[artikel "1.1"]
def art1_1_ac_nederland (gebied : Option CaribischGebied) : Bool := gebied.isNone

/-- **Een logeeradres op Saba is geen tijdelijk verblijfsadres**, hoe vaak iemand er ook slaapt: onder z vraagt een adres in Nederland. -/
theorem art1_1_z_nietCaribisch {A : Type} (p : Perioden) (v : Verblijfplaats A) (g : CaribischGebied) (b : Bool) :
    art1_1_z_tijdelijkVerblijfsadres p v (art1_1_ac_nederland (some g)) b = false := by
  simp [art1_1_z_tijdelijkVerblijfsadres, art1_1_ac_nederland]

/-- Onder v: Bonaire, Sint Eustatius en Saba zijn de openbare lichamen. -/
def CaribischGebied.openbaarLichaam : CaribischGebied → Bool
  | .bonaire | .sintEustatius | .saba => true
  | _ => false

/-! ## Art. 1.2–1.5: de basisregistratie, doel en verantwoordelijkheid -/

/-- Art. 1.2: over wie de basisregistratie gegevens bevat. Ingezetenen altijd, niet-ingezetenen en ingezetenen van een openbaar
lichaam voor zover de wet daarin voorziet. -/
@[artikel "1.2"]
def art1_2_bevatGegevensOver (v : Inschrijvingsvorm) (wetVoorzietErin : Bool) : Bool := v == .ingezetene || wetVoorzietErin

/-- Alleen van ingezetenen staan vanzelf gegevens in de registratie. -/
theorem art1_2_vanzelf (v : Inschrijvingsvorm) : art1_2_bevatGegevensOver v false = true ↔ v = .ingezetene := by cases v <;> decide

/-- Art. 1.3 lid 1: overheidsorganen krijgen gegevens voor zover noodzakelijk voor hun taak;
lid 2: derden alleen in bij of krachtens de wet aangewezen gevallen. -/
@[artikel "1.3" 1]
def art1_3_doel (o : Ontvanger) (noodzakelijkVoorTaak aangewezenGeval : Bool) : Bool :=
  (o.overheidsorgaan && noodzakelijkVoorTaak) || (art1_1_u_derde o && aangewezenGeval)

/-- **Een ambtenaar moet de gegevens nodig hebben, een buitenstaander moet in de wet staan.** Voor de een telt alleen de taak, voor de ander alleen de
aanwijzing. De ingeschrevene zelf is geen van beide: hij gebruikt zijn recht op inzage. -/
theorem art1_3_tweeWegen (n a : Bool) :
    art1_3_doel { natuurlijkPersoon := false, orgaanPubliekrechtelijk := true, publiekrechtelijkeRechtspersoon := true } n a = n ∧
    art1_3_doel { natuurlijkPersoon := true } n a = a ∧ art1_3_doel { natuurlijkPersoon := false } n a = a ∧
    art1_3_doel { natuurlijkPersoon := true, isIngeschrevene := true } n a = false := by cases n <;> cases a <;> decide

/-- Waar een taak onder de wet over gaat. -/
inductive Onderwerp where
  /-- Bijhouding volgens hoofdstuk 2, afdeling 1 (ingezetenen). -/
  | bijhoudingIngezetenen
  /-- Bijhouding volgens hoofdstuk 2, afdeling 2 (niet-ingezetenen). -/
  | bijhoudingNietIngezetenen
  /-- Bijhouding volgens hoofdstuk 2, afdeling 3 (ingezetenen van een openbaar lichaam). -/
  | bijhoudingOpenbaarLichaam
  | gemeentelijkeVoorziening
  | centraleVoorzieningen
  | berichtuitwisseling
  deriving DecidableEq, Repr

/-- Art. 1.4 en 1.9: wie verantwoordelijk is. -/
@[artikel "1.4"]
def art1_4_verantwoordelijke : Onderwerp → Orgaan
  | .bijhoudingIngezetenen => college          -- art. 1.4 lid 1
  | .bijhoudingNietIngezetenen | .bijhoudingOpenbaarLichaam => .onzeMinister -- art. 1.4 lid 2
  | .gemeentelijkeVoorziening => college       -- art. 1.9 lid 2
  | .centraleVoorzieningen => .onzeMinister    -- art. 1.9 lid 3
  | .berichtuitwisseling => .onzeMinister      -- art. 1.9 lid 4

/-- De bijhouding bij elke groep. -/
def Inschrijvingsvorm.bijhouding : Inschrijvingsvorm → Onderwerp
  | .ingezetene => .bijhoudingIngezetenen
  | .openbaarLichaam => .bijhoudingOpenbaarLichaam
  | .nietIngezetene => .bijhoudingNietIngezetenen

/-- **Het college houdt alleen ingezetenen bij.** Voor een inwoner van Bonaire doet Onze Minister dat, en niet het bestuurscollege daar. -/
theorem art1_4_college (v : Inschrijvingsvorm) : art1_4_verantwoordelijke v.bijhouding = college ↔ v = .ingezetene := by
  cases v <;> decide

/-- Art. 1.5: voor een verstrekking op grond van hoofdstuk 3 is verantwoordelijk wie haar doet: Onze Minister (lid 1) of het college
(lid 2). Een ander verstrekt niet uit de basisregistratie. -/
@[artikel "1.5"]
def art1_5_verantwoordelijke (verstrekker : Orgaan) : Option Orgaan :=
  if verstrekker = .onzeMinister || verstrekker = college then some verstrekker else none

/-- Art. 1.9 lid 1: de basisregistratie bestaat uit gemeentelijke en centrale voorzieningen. -/
@[artikel "1.9" 1]
inductive Voorziening where
  | gemeentelijk
  | centraal
  deriving DecidableEq, Repr

/-! ## Art. 1.6–1.8: verplicht gebruik van authentieke gegevens -/

/-- Art. 1.6: welke algemene gegevens authentiek zijn, bepaalt de AMvB (Besluit BRP). Invoer. -/
@[artikel "1.6"]
def art1_6_bevoegd : Orgaan := .kroon

/-- Feiten bij art. 1.7. -/
@[artikel "1.7"]
structure Art1_7_Feiten where
  /-- De informatie is als authentiek gegeven beschikbaar in de basisregistratie. -/
  authentiekBeschikbaar : Bool
  /-- Lid 2 onder a: bij het gegeven staat een aantekening (art. 2.26 of 2.76). -/
  aantekening : Bool := false
  /-- Lid 2 onder b: het bestuursorgaan meldt gerede twijfel (art. 2.34 lid 1 of 2.37b lid 1). -/
  terugmelding : Bool := false
  /-- Lid 2 onder c: een wettelijk voorschrift bepaalt anders. -/
  wettelijkAnders : Bool := false
  /-- Lid 2 onder d (open norm): onverkorte toepassing belet een goede taakvervulling. -/
  taakBelet : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1.7 lid 2: een van de uitzonderingen doet zich voor. -/
@[artikel "1.7" 2]
def Art1_7_Feiten.uitzondering (f : Art1_7_Feiten) : Bool :=
  f.aantekening || f.terugmelding || f.wettelijkAnders || f.taakBelet

/-- Art. 1.7 lid 1: het bestuursorgaan moet het authentieke gegeven gebruiken. -/
@[artikel "1.7" 1]
def art1_7_gebruiksplicht (f : Art1_7_Feiten) : Bool :=
  f.authentiekBeschikbaar && !f.uitzondering

/-- Art. 1.8: de ingeschrevene hoeft een gegeven waarvoor de gebruiksplicht geldt niet zelf te
verstrekken, behalve als het bestuursorgaan het nodig vindt voor een deugdelijke vaststelling
van zijn identiteit. -/
@[artikel "1.8"]
def art1_8_hoeftNietMeeTeDelen (f : Art1_7_Feiten) (nodigVoorIdentiteit : Bool) : Bool :=
  art1_7_gebruiksplicht f && !nodigVoorIdentiteit

/-- Wie een aantekening ziet, is niet aan het gegeven gebonden, en de burger moet het dan weer
zelf opgeven. -/
theorem art1_8_aantekening (f : Art1_7_Feiten) (h : f.aantekening = true) (b : Bool) :
    art1_8_hoeftNietMeeTeDelen f b = false := by
  simp [art1_8_hoeftNietMeeTeDelen, art1_7_gebruiksplicht, Art1_7_Feiten.uitzondering, h]

/-- **De burger hoeft niets twee keer te vertellen, tenzij het om zijn identiteit gaat.** Geldt een van de vier uitzonderingen van art. 1.7 lid 2, of
staat het gegeven niet in de registratie, dan mag het bestuursorgaan er wel om vragen. -/
theorem art1_8_nietTweeKeer (i : Bool) (f : Art1_7_Feiten) :
    art1_8_hoeftNietMeeTeDelen { authentiekBeschikbaar := true } i = !i ∧
    (art1_7_gebruiksplicht f = true ↔ f.authentiekBeschikbaar = true ∧ f.aantekening = false ∧ f.terugmelding = false ∧
      f.wettelijkAnders = false ∧ f.taakBelet = false) := by
  refine ⟨by cases i <;> decide, ?_⟩
  simp [art1_7_gebruiksplicht, Art1_7_Feiten.uitzondering, and_assoc]

/-! ## Art. 1.10–1.13: inrichting, werking en beveiliging -/

/-- Art. 1.11: wie zorgt dat welk deel volgens de regels van art. 1.10 werkt. Lid 3: de
ontvanger van systematische verstrekkingen voor zijn kant van de berichtuitwisseling. -/
@[artikel "1.11"]
inductive Art1_11_Partij where
  | orgaan (o : Orgaan)
  | ontvangerSystematisch
  deriving DecidableEq, Repr

@[artikel "1.11"]
def art1_11_zorgdrager : Voorziening ⊕ Unit → Art1_11_Partij
  | .inl .gemeentelijk => .orgaan college
  | .inl .centraal => .orgaan .onzeMinister
  | .inr () => .ontvangerSystematisch

/-- Art. 1.12 lid 1, 2 en 4: Onze Minister kan onderzoeken of een ontvanger van systematische
verstrekkingen de regels naleeft, behalve bij organen van gemeenten, provincies en hun
gemeenschappelijke regelingen. -/
@[artikel "1.12"]
def art1_12_onderzoekMogelijk (ontvangtSystematisch orgaanGemeenteProvincieOfGR : Bool) :
    Bool :=
  ontvangtSystematisch && !orgaanGemeenteProvincieOfGR

/-- **Een ministerie kan worden doorgelicht, een gemeente niet.** Wie maar af en toe gegevens krijgt, ook niet. -/
theorem art1_12_wie : art1_12_onderzoekMogelijk true false = true ∧ art1_12_onderzoekMogelijk true true = false ∧
    art1_12_onderzoekMogelijk false false = false := by decide

/-- Art. 1.13: art. 37 van de Uitvoeringswet AVG is van overeenkomstige toepassing. Het
artikelnummer; de inhoud van de UAVG is niet uitgewerkt. -/
@[artikel "1.13"]
def art1_13_uavgArtikel : Nat := 37

/-! ## Art. 1.14–1.15: kosten en overleg -/

/-- De grondslagen voor verstrekking die bij de wet in hoofdstuk 3 voorkomen. -/
inductive Verstrekkingsgrond where
  | art3_2 | art3_3 | art3_5 | art3_6 | art3_8 | art3_9 | art3_12 | art3_13 | art3_14
  deriving DecidableEq, Repr

/-- Art. 1.14 lid 1: gemeenten en ontvangers op grond van art. 3.2, 3.3, 3.13 of 3.14 dragen
bij in de kosten. -/
@[artikel "1.14" 1]
def art1_14_bijdrageplichtig : Verstrekkingsgrond → Bool
  | .art3_2 | .art3_3 | .art3_13 | .art3_14 => true
  | _ => false

/-- Art. 1.14 lid 1, tweede zin: zonder rechtspersoonlijkheid draagt de rechtspersoon waartoe
de ontvanger behoort de bijdrage. -/
@[artikel "1.14" 1]
def art1_14_draagtBijdrage {P : Type} (betrokkene : P) (rechtspersoonlijkheid : Bool)
    (rechtspersoon : P) : P :=
  if rechtspersoonlijkheid then betrokkene else rechtspersoon

/-- **Een ministerie betaalt niet zelf, de Staat wel.** Alleen wie rechtspersoon is, draagt zijn eigen bijdrage. -/
theorem art1_14_ministerie {P : Type} (ministerie staat : P) : art1_14_draagtBijdrage ministerie false staat = staat ∧
    art1_14_draagtBijdrage staat true ministerie = staat := ⟨rfl, rfl⟩

/-- Art. 1.15 lid 1: periodiek overleg met gemeenten, aangewezen bestuursorganen (art. 2.65) en
ontvangers op grond van art. 3.2, 3.3 of 3.13. Art. 3.14 hoort er, anders dan in art. 1.14, niet
bij. -/
@[artikel "1.15" 1]
def art1_15_overlegpartner : Verstrekkingsgrond → Bool
  | .art3_2 | .art3_3 | .art3_13 => true
  | _ => false

/-- Ontvangers op grond van art. 3.14 betalen mee (art. 1.14) maar zitten niet aan tafel
(art. 1.15). -/
theorem art1_14_art1_15_verschil :
    art1_14_bijdrageplichtig .art3_14 = true ∧ art1_15_overlegpartner .art3_14 = false := by
  decide

/-- Art. 1.15 lid 2: onderwerpen waarover in ieder geval wordt overlegd. -/
@[artikel "1.15" 2]
inductive Art1_15_Onderwerp where
  | wetswijziging
  | kwaliteitsbeleid
  | kostenArt1_14
  deriving DecidableEq, Repr

/-! ## Art. 1.9–1.10: voorzieningen en regels -/

/-- Art. 1.9 lid 2 en 3: wie verantwoordelijk is voor welke voorziening. -/
@[artikel "1.9"]
def art1_9_verantwoordelijke : Voorziening → Orgaan
  | .gemeentelijk => college
  | .centraal => .onzeMinister

/-- Art. 1.10: de onderwerpen waarover bij of krachtens AMvB regels worden gesteld. -/
@[artikel "1.10"]
inductive Art1_10_Onderwerp where
  /-- a: technische en administratieve inrichting, werking en beveiliging. -/
  | inrichtingEnBeveiliging
  /-- b: berichtuitwisseling tussen centrale en gemeentelijke voorzieningen en met ontvangers
  van systematische verstrekkingen. -/
  | berichtuitwisseling
  /-- c: berichtuitwisseling met de verstrekkingenvoorziening van art. 3a Wet basisadministraties persoonsgegevens BES. -/
  | berichtuitwisselingBES
  deriving DecidableEq, Repr

vereist WetBasisadministratiesPersoonsgegevensBES art "3a" lid 1 voor Art1_10_Onderwerp omdat "onder c: de verstrekkingenvoorziening"

@[artikel "1.10"]
def art1_10_regelgever : Orgaan := .kroon

/-- Art. 1.9 en 1.4 stemmen overeen: wie de bijhouding doet, beheert ook de voorziening daarvoor. -/
theorem art1_9_art1_4 :
    art1_9_verantwoordelijke .gemeentelijk = art1_4_verantwoordelijke .bijhoudingIngezetenen ∧
    art1_9_verantwoordelijke .centraal = art1_4_verantwoordelijke .bijhoudingNietIngezetenen ∧
    art1_9_verantwoordelijke .centraal = art1_4_verantwoordelijke .bijhoudingOpenbaarLichaam :=
  ⟨rfl, rfl, rfl⟩

/-- **Wie een voorziening beheert, zorgt ook dat zij volgens de regels werkt** (art. 1.9 en 1.11). -/
theorem art1_11_art1_9 (v : Voorziening) : art1_11_zorgdrager (.inl v) = .orgaan (art1_9_verantwoordelijke v) := by cases v <;> rfl

end Wetgeving.WetBasisregistratiePersonen
