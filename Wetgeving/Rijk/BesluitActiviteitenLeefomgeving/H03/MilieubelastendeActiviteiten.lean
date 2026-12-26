import Basis.Verwijzing
/-!
# Bal, hoofdstuk 3: aangewezen milieubelastende activiteiten

Bron: BWBR0041330, toestand van 18 december 2026. Alleen de aanwijzingen die een situatie van APV 4:6, 4:6a,
4:6b, 4:13, 5:32 of 5:34 kunnen raken. Iedere aanwijzing is een functie van de feiten; de overige
paragrafen van hoofdstuk 3 (industrie, energie, mijnbouw, defensie) zijn niet uitgewerkt.
-/

namespace Wetgeving.BesluitActiviteitenLeefomgeving

/-- § 3.9.1, art. 3.304: exploiteren van een terrein of gebouw voor sporten of recreëren met
gemotoriseerde voertuigen. -/
@[artikel "3.304"]
structure Art3_304_Feiten where
  /-- Iemand exploiteert het terrein of gebouw (biedt het daarvoor aan), anders dan dat er
  incidenteel iemand rijdt. -/
  exploiteertTerreinOfGebouw : Bool
  /-- Voor sporten of recreëren met gemotoriseerde voertuigen. -/
  sportenOfRecreerenGemotoriseerd : Bool
  /-- Art. 3.305: met een verbrandingsmotor … -/
  verbrandingsmotor : Bool := true
  /-- … in de buitenlucht. -/
  buitenlucht : Bool := true
  deriving DecidableEq, Repr

/-- Art. 3.304 lid 1. -/
@[artikel "3.304" 1]
def art3_304_aangewezen (f : Art3_304_Feiten) : Bool :=
  f.exploiteertTerreinOfGebouw && f.sportenOfRecreerenGemotoriseerd

/-- Art. 3.305 jo. art. 5.1 lid 2 onder b Ow: omgevingsvergunning vereist. -/
@[artikel "3.305"]
def art3_305_vergunningplicht (f : Art3_304_Feiten) : Bool :=
  art3_304_aangewezen f && f.verbrandingsmotor && f.buitenlucht

/-- Afvalstoffen die worden opgeslagen, verbrand of in de bodem gebracht. -/
inductive Afvalsoort where
  | bedrijfsafval | gevaarlijkAfval
  /-- Huishoudelijk afval dat nog niet is ingezameld of afgegeven. -/
  | huishoudelijkNietIngezameld
  /-- Dierlijke meststoffen. -/
  | dierlijkeMest
  deriving DecidableEq, Repr

/-- Art. 3.39 lid 1 onder a en b: opslag voorafgaand aan inzameling of afgifte, op een andere
locatie dan die van de productie. Hoeveelheid in ton (gevaarlijk afval) of m³ (bedrijfsafval).
Mengen, scheiden en verdichten (onder c–i) zijn niet uitgewerkt. -/
@[artikel "3.39" 1]
def art3_39_opslagAangewezen (soort : Afvalsoort) (opProductielocatie voorAfgifte : Bool)
    (hoeveelheid : Nat) : Bool :=
  !opProductielocatie && voorAfgifte && match soort with
    | .gevaarlijkAfval => decide (50 < hoeveelheid)
    | .bedrijfsafval => decide (45 < hoeveelheid)
    | _ => false

/-- Art. 3.40b lid 1 en 2 onder g: afvalstoffen op of in de bodem brengen. De overige
uitzonderingen (nuttige toepassing van mest, bouwstoffen en grond, stortplaatsen, lozen) zijn één
feit. -/
@[artikel "3.40b"]
def art3_40b_aangewezen (soort : Afvalsoort) (andereParagraafGeldt : Bool) : Bool :=
  (soort == .bedrijfsafval || soort == .gevaarlijkAfval) && !andereParagraafGeldt

/-- Art. 3.40d: bedrijfsafval of gevaarlijk afval verbranden buiten een installatie of in een
andere milieubelastende installatie, maar niet in een ippc-installatie. Niet ingezameld
huishoudelijk afval en dierlijke mest zijn uitgezonderd. -/
@[artikel "3.40d"]
def art3_40d_aangewezen (soort : Afvalsoort) (ippcInstallatie : Bool) : Bool :=
  (soort == .bedrijfsafval || soort == .gevaarlijkAfval) && !ippcInstallatie

/-- Een voertuig dat een afvalstof is (bijlage I: "autowrak" en "wrak van een tweewielig gemotoriseerd voertuig"). -/
inductive Wrak where
  /-- Autowrak onder 1°: bedrijfsauto, met het gewicht in kilogram. -/
  | bedrijfsauto (gewichtKg : Nat)
  /-- Onder 2°. -/
  | personenauto
  /-- Onder 3°: een bromfiets op drie of vier wielen, zoals een brommobiel. -/
  | bromfietsDrieOfVierWielen
  /-- Een bromfiets of motorfiets op twee wielen. -/
  | tweewieler
  | ander
  deriving DecidableEq, Repr

/-- Bijlage I: valt het wrak onder een van de twee begrippen? Een bedrijfsauto alleen tot en met 3.500 kg. -/
def Wrak.telt : Wrak → Bool
  | .bedrijfsauto kg => decide (kg ≤ 3500)
  | .personenauto | .bromfietsDrieOfVierWielen | .tweewieler => true
  | .ander => false

/-- Autowrakken en wrakken van tweewielers demonteren. -/
structure Wrakkendemontage where
  wrak : Wrak := .personenauto
  /-- De wrakken zijn ingezameld of afgegeven. -/
  ingezameldOfAfgegeven : Bool := true
  voorOefeningOfOpleiding : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3.152: ingezamelde of afgegeven autowrakken of wrakken van tweewielige gemotoriseerde voertuigen demonteren. Alleen hebben of opslaan is dat
niet. -/
@[artikel "3.152"]
def art3_152_aangewezen (w : Wrakkendemontage) : Bool :=
  w.wrak.telt && w.ingezameldOfAfgegeven && !w.voorOefeningOfOpleiding

/-- De grens ligt bij het gewicht: een bestelbus van 3.500 kg slopen valt eronder, een vrachtwagen niet. Een brommer slopen valt er ook onder. -/
theorem art3_152_grens :
    art3_152_aangewezen { wrak := .bedrijfsauto 3500 } = true ∧ art3_152_aangewezen { wrak := .bedrijfsauto 3501 } = false ∧
      art3_152_aangewezen { wrak := .tweewieler } = true := by decide

/-- Aantallen landbouwhuisdieren op een locatie. -/
structure Dieren where
  rundvee : Nat := 0
  varkens : Nat := 0
  kippen : Nat := 0
  overige : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 3.200 lid 1 onder b, 2 en 4: landbouwhuisdieren houden boven een van de grenzen, en niet
alleen voor natuurbeheer, educatie of onderzoek. Huisdieren zoals een hond of een hobbyhaan vallen
er dus niet onder. -/
@[artikel "3.200" 1]
def art3_200_aangewezen (d : Dieren) (natuurbeheerEducatieOfOnderzoek : Bool := false) : Bool :=
  !natuurbeheerEducatieOfOnderzoek &&
    (decide (10 < d.rundvee) || decide (15 < d.varkens) || decide (350 < d.kippen) ||
      decide (25 < d.overige))

/-- Art. 3.208 lid 1 en 3.211 lid 1: waar gewassen worden geteeld of behandeld. -/
@[artikel "3.208" 1]
inductive Teeltwijze where
  | openlucht
  /-- 3.208 lid 1 onder b: gewassen behandelen direct voor of na de teelt. -/
  | behandelenBijTeelt
  /-- 3.211: telen in een gebouw, anders dan een kas. -/
  | gebouwGeenKas
  deriving DecidableEq, Repr

/-- Art. 3.208 lid 3 en 3.211 lid 3: waarbij of waarvoor de teelt plaatsvindt. -/
@[artikel "3.208" 3]
inductive Teeltdoel where
  | bedrijf
  /-- Bij een huishouden of bij beroep of bedrijf aan huis. -/
  | huishouden
  | educatief | onderzoeksinstelling
  /-- Alleen in art. 3.208 uitgezonderd. -/
  | volkstuin
  deriving DecidableEq, Repr

/-- Art. 3.208: gewassen telen in de openlucht of behandelen bij de teelt, tenzij alleen bij een
huishouden of beroep aan huis, voor educatie of onderzoek, of bij volkstuinen. -/
@[artikel "3.208"]
def art3_208_aangewezen (wijze : Teeltwijze) (doel : Teeltdoel) : Bool :=
  (wijze == .openlucht || wijze == .behandelenBijTeelt) && doel == .bedrijf

/-- Art. 3.211: gewassen telen in een gebouw anders dan een kas. Volkstuinen zijn hier niet
uitgezonderd. -/
@[artikel "3.211"]
def art3_211_aangewezen (wijze : Teeltwijze) (doel : Teeltdoel) : Bool :=
  wijze == .gebouwGeenKas && (doel == .bedrijf || doel == .volkstuin)

/-- Art. 3.215 lid 1: activiteiten voor agrarisch loonwerk. -/
@[artikel "3.215" 1]
structure AgrarischLoonwerk where
  /-- Onder a: stoffen opslaan. -/
  opslaan : Bool := true
  /-- Onder b: voertuigen of werktuigen onderhouden, repareren of schoonmaken. -/
  onderhouden : Bool := false
  /-- Het gebeurt op de locatie van het loonwerk zelf (het land van de klant). -/
  opLocatieLoonwerk : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3.215 lid 1: op een andere locatie dan die van het loonwerk. -/
@[artikel "3.215" 1]
def art3_215_aangewezen (l : AgrarischLoonwerk) : Bool :=
  (l.opslaan || l.onderhouden) && !l.opLocatieLoonwerk

/-- Dierlijke meststoffen behandelen of plantaardig materiaal vergisten. -/
structure Mestbehandeling where
  /-- Behandelde dierlijke meststoffen, m³ per jaar. -/
  dierlijkeMestM3PerJaar : Nat := 0
  opProductielocatie : Bool := true
  vergistenPlantaardig : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3.90 (§ 3.3.14): meer dan 25.000 m³ dierlijke meststoffen per jaar behandelen, elders dan
waar zij zijn geproduceerd. -/
@[artikel "3.90"]
def art3_90_aangewezen (m : Mestbehandeling) : Bool :=
  decide (25000 < m.dierlijkeMestM3PerJaar) && !m.opProductielocatie

/-- Art. 3.225 lid 1 en 3: iedere andere mestbehandeling en het vergisten van plantaardig
materiaal. -/
@[artikel "3.225"]
def art3_225_aangewezen (m : Mestbehandeling) : Bool :=
  (decide (0 < m.dierlijkeMestM3PerJaar) || m.vergistenPlantaardig) && !art3_90_aangewezen m

/-- Een bedrijf met voertuigen. -/
structure Voertuigbedrijf where
  /-- Art. 3.265: autoberging en pechhulp, met opslaan of repareren elders dan bij de pech. -/
  autoberging : Bool := false
  /-- Art. 3.276: voor derden onderhouden, repareren, schoonmaken of ombouwen. -/
  voorDerdenOnderhoudOfReparatie : Bool := false
  /-- Art. 3.276: gelegenheid bieden om gemotoriseerde voertuigen schoon te maken. -/
  gelegenheidSchoonmaken : Bool := false
  /-- Art. 3.276 lid 3: alleen landbouwwerktuigen, autobussen of spoorvoertuigen, of elektrische
  tweewielers. -/
  alleenArt3_276Lid3 : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3.265 en 3.276. -/
@[artikel "3.265", artikel "3.276"]
def art3_265_3_276_aangewezen (v : Voertuigbedrijf) : Bool :=
  v.autoberging ||
    ((v.voorDerdenOnderhoudOfReparatie || v.gelegenheidSchoonmaken) && !v.alleenArt3_276Lid3)

/-- De feiten over een activiteit waarmee hoofdstuk 3 hier wordt getoetst. De meeste aanwijzingen
omvatten ook andere milieubelastende activiteiten op dezelfde locatie die de aangewezen activiteit
functioneel ondersteunen (lid 2 of 3). Vul daarom voor een ondersteunende activiteit, zoals de
mestopslag van een veehouderij, de feiten in van de activiteit die zij ondersteunt. -/
structure MbaFeiten where
  motorsport : Option Art3_304_Feiten := none
  /-- Art. 3.308: jachthaven met pleziervaartuigen; aantal ligplaatsen en of er gewoonlijk
  zeegaande pleziervaartuigen afmeren. -/
  jachthaven : Option (Nat × Bool) := none
  /-- Art. 3.311: schietbaan met vuurwapens, niet zijnde traditioneel schieten of defensie. -/
  schietbaan : Bool := false
  /-- Art. 3.314: sneeuw- of ijsbaan met een koelinstallatie. -/
  ijsbaanMetKoeling : Bool := false
  /-- Art. 3.317: exploiteren van een openbaar zwembad. -/
  openbaarZwembad : Bool := false
  dieren : Dieren := {}
  /-- Art. 3.39: soort, op productielocatie, vóór inzameling of afgifte, hoeveelheid. -/
  afvalopslag : Option (Afvalsoort × Bool × Bool × Nat) := none
  /-- Art. 3.40d: soort en ippc-installatie. -/
  afvalverbranding : Option (Afvalsoort × Bool) := none
  wrakken : Option Wrakkendemontage := none
  voertuigbedrijf : Option Voertuigbedrijf := none
  teelt : Option (Teeltwijze × Teeltdoel) := none
  loonwerk : Option AgrarischLoonwerk := none
  mestbehandeling : Option Mestbehandeling := none
  deriving DecidableEq, Repr

/-- Art. 3.308 lid 1 en 3. -/
@[artikel "3.308"]
def art3_308_aangewezen (ligplaatsen : Nat) (zeegaand : Bool) : Bool :=
  decide (50 < ligplaatsen) || zeegaand

/-- Afdeling 3.9 (sport en recreatie). -/
def afd3_9_aangewezen (f : MbaFeiten) : Bool :=
  f.motorsport.any art3_304_aangewezen || f.jachthaven.any (fun j => art3_308_aangewezen j.1 j.2) ||
    f.schietbaan || f.ijsbaanMetKoeling || f.openbaarZwembad

/-- Art. 2.1: de activiteit is een in (het uitgewerkte deel van) hoofdstuk 3 aangewezen
milieubelastende activiteit. -/
@[artikel "2.1"]
def art2_1_aangewezen (f : MbaFeiten) : Bool :=
  afd3_9_aangewezen f || art3_200_aangewezen f.dieren ||
    f.afvalopslag.any (fun (s, p, v, n) => art3_39_opslagAangewezen s p v n) ||
    f.afvalverbranding.any (fun (s, i) => art3_40d_aangewezen s i) ||
    f.wrakken.any art3_152_aangewezen || f.voertuigbedrijf.any art3_265_3_276_aangewezen ||
    f.teelt.any (fun t => art3_208_aangewezen t.1 t.2 || art3_211_aangewezen t.1 t.2) ||
    f.loonwerk.any art3_215_aangewezen ||
    f.mestbehandeling.any (fun m => art3_90_aangewezen m || art3_225_aangewezen m)

/-- De aanwijzingen die art. 22.240 lid 2 onder b van de bruidsschat noemt voor vaste mest:
art. 3.90, 3.200, 3.208, 3.211, 3.215 en 3.225. -/
def omvatOpslagVasteMest (f : MbaFeiten) : Bool :=
  art3_200_aangewezen f.dieren || f.loonwerk.any art3_215_aangewezen ||
    f.teelt.any (fun t => art3_208_aangewezen t.1 t.2 || art3_211_aangewezen t.1 t.2) ||
    f.mestbehandeling.any (fun m => art3_90_aangewezen m || art3_225_aangewezen m)

/-- De aanwijzingen die art. 22.246 lid 2 noemt voor kuilvoer en vaste bijvoedermiddelen: alleen
art. 3.200 en 3.215. -/
def omvatOpslagKuilvoer (f : MbaFeiten) : Bool :=
  art3_200_aangewezen f.dieren || f.loonwerk.any art3_215_aangewezen

/-- Wat voor kuilvoer telt, telt ook voor mest, en beide zijn aangewezen in de zin van art. 2.1. -/
theorem omvatOpslag_aangewezen (f : MbaFeiten) :
    (omvatOpslagKuilvoer f = true → omvatOpslagVasteMest f = true) ∧
    (omvatOpslagVasteMest f = true → art2_1_aangewezen f = true) := by
  simp only [omvatOpslagKuilvoer, omvatOpslagVasteMest, art2_1_aangewezen, Bool.or_eq_true]
  constructor
  · rintro (h | h)
    · exact .inl (.inl (.inl h))
    · exact .inl (.inl (.inr h))
  · rintro (((h | h) | h) | h) <;> simp only [h, or_true, true_or]

/-- Tien koeien houden is niet aangewezen, elf wel; een moestuin of volkstuin niet, een akker wel.
Hooi op het land van de klant valt niet onder de regels voor loonwerkbedrijven. -/
example :
    omvatOpslagVasteMest { dieren := { rundvee := 10 } } = false ∧
    omvatOpslagVasteMest { dieren := { rundvee := 11 } } = true ∧
    omvatOpslagVasteMest { teelt := some (.openlucht, .volkstuin) } = false ∧
    omvatOpslagVasteMest { teelt := some (.openlucht, .bedrijf) } = true ∧
    omvatOpslagKuilvoer { teelt := some (.openlucht, .bedrijf) } = false ∧
    omvatOpslagKuilvoer { loonwerk := some { opLocatieLoonwerk := true } } = false ∧
    omvatOpslagKuilvoer { loonwerk := some {} } = true := by decide

/-- Een crossterrein in de buitenlucht met verbrandingsmotoren heeft een vergunning nodig en valt dus ook onder de regels van dit besluit. Met alleen
elektrische motoren is er geen vergunning nodig, maar gelden die regels ook. -/
theorem art3_305_binnenAanwijzing (m : Art3_304_Feiten) :
    (art3_305_vergunningplicht m = true → art2_1_aangewezen { motorsport := some m } = true) ∧
      art3_305_vergunningplicht { m with verbrandingsmotor := false } = false := by
  constructor
  · intro h
    simp only [art3_305_vergunningplicht, Bool.and_eq_true] at h
    simp [art2_1_aangewezen, afd3_9_aangewezen, h.1.1]
  · simp [art3_305_vergunningplicht]

/-- Bedrijfsafval begraven of verbranden is steeds aangewezen; mest en eigen huisvuil zijn dat niet, wat men er ook mee doet. -/
theorem art3_40_soorten (s : Afvalsoort) (hs : s = .dierlijkeMest ∨ s = .huishoudelijkNietIngezameld) (b : Bool) :
    art3_40b_aangewezen s b = false ∧ art3_40d_aangewezen s b = false ∧
      art3_40b_aangewezen .bedrijfsafval false = true ∧ art3_40d_aangewezen .bedrijfsafval false = true := by
  rcases hs with rfl | rfl <;> cases b <;> decide

/-- Ook na de drempel van art. 3.90 blijft mestbehandeling aangewezen, dan door art. 3.90 zelf. -/
theorem mestbehandeling_aangewezen (m : Mestbehandeling) (h : 0 < m.dierlijkeMestM3PerJaar) :
    (art3_90_aangewezen m || art3_225_aangewezen m) = true := by
  cases h9 : art3_90_aangewezen m <;> simp [art3_225_aangewezen, h9, h]

end Wetgeving.BesluitActiviteitenLeefomgeving
