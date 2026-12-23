/-!
# Bal, hoofdstuk 3: aangewezen milieubelastende activiteiten

Toestand `BWBR0041330_2024-01-01_1`. Alleen de aanwijzingen die een situatie van APV 4:6, 4:6a,
4:6b, 4:13, 5:32 of 5:34 kunnen raken. Iedere aanwijzing is een functie van de feiten; de overige
paragrafen van hoofdstuk 3 (industrie, energie, mijnbouw, defensie) zijn niet uitgewerkt.
-/

namespace Wetgeving.BesluitActiviteitenLeefomgeving

/-- § 3.9.1, art. 3.304: exploiteren van een terrein of gebouw voor sporten of recreëren met
gemotoriseerde voertuigen. -/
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
def art3_304_aangewezen (f : Art3_304_Feiten) : Bool :=
  f.exploiteertTerreinOfGebouw && f.sportenOfRecreerenGemotoriseerd

/-- Art. 3.305 jo. art. 5.1 lid 2 onder b Ow: omgevingsvergunning vereist. -/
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
def art3_39_opslagAangewezen (soort : Afvalsoort) (opProductielocatie voorAfgifte : Bool)
    (hoeveelheid : Nat) : Bool :=
  !opProductielocatie && voorAfgifte && match soort with
    | .gevaarlijkAfval => decide (50 < hoeveelheid)
    | .bedrijfsafval => decide (45 < hoeveelheid)
    | _ => false

/-- Art. 3.40b lid 1 en 2 onder g: afvalstoffen op of in de bodem brengen. De overige
uitzonderingen (nuttige toepassing van mest, bouwstoffen en grond, stortplaatsen, lozen) zijn één
feit. -/
def art3_40b_aangewezen (soort : Afvalsoort) (andereParagraafGeldt : Bool) : Bool :=
  (soort == .bedrijfsafval || soort == .gevaarlijkAfval) && !andereParagraafGeldt

/-- Art. 3.40d: bedrijfsafval of gevaarlijk afval verbranden buiten een installatie of in een
andere milieubelastende installatie, maar niet in een ippc-installatie. Niet ingezameld
huishoudelijk afval en dierlijke mest zijn uitgezonderd. -/
def art3_40d_aangewezen (soort : Afvalsoort) (ippcInstallatie : Bool) : Bool :=
  (soort == .bedrijfsafval || soort == .gevaarlijkAfval) && !ippcInstallatie

/-- Art. 3.152: ingezamelde of afgegeven autowrakken demonteren. Alleen hebben of opslaan is dat
niet. -/
def art3_152_aangewezen (demonteertIngezameldeWrakken voorOefeningOfOpleiding : Bool) : Bool :=
  demonteertIngezameldeWrakken && !voorOefeningOfOpleiding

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
def art3_200_aangewezen (d : Dieren) (natuurbeheerEducatieOfOnderzoek : Bool := false) : Bool :=
  !natuurbeheerEducatieOfOnderzoek &&
    (decide (10 < d.rundvee) || decide (15 < d.varkens) || decide (350 < d.kippen) ||
      decide (25 < d.overige))

/-- Art. 3.208: gewassen telen in de openlucht, tenzij alleen bij een huishouden of beroep aan
huis, voor educatie of onderzoek, of bij volkstuinen. -/
def art3_208_aangewezen (teeltInOpenlucht alleenHuishoudenEducatieOnderzoekOfVolkstuin : Bool) :
    Bool :=
  teeltInOpenlucht && !alleenHuishoudenEducatieOnderzoekOfVolkstuin

/-- Art. 3.265 en 3.276: autoberging en pechhulp (opslaan of repareren elders dan bij de pech), en
voor derden onderhouden, repareren, schoonmaken of ombouwen van gemotoriseerde voertuigen, of
gelegenheid bieden om ze schoon te maken. `alleenArt3_276Lid3`: alleen landbouwwerktuigen, autobussen
of spoorvoertuigen, of elektrische tweewielers (art. 3.276 lid 3). -/
def art3_265_3_276_aangewezen (autoberging voorDerdenOnderhoudOfReparatie
    gelegenheidSchoonmaken alleenArt3_276Lid3 : Bool) : Bool :=
  autoberging || ((voorDerdenOnderhoudOfReparatie || gelegenheidSchoonmaken) && !alleenArt3_276Lid3)

/-- De feiten over een activiteit waarmee hoofdstuk 3 hier wordt getoetst. -/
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
  demontageWrakken : Bool := false
  autobergingOfGarage : Bool := false
  teeltOpenlucht : Bool := false
  /-- Lid 2 (of 3) van de meeste aanwijzingen: een andere milieubelastende activiteit op dezelfde
  locatie die een aangewezen activiteit functioneel ondersteunt. -/
  ondersteunendAanAangewezen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3.308 lid 1 en 3. -/
def art3_308_aangewezen (ligplaatsen : Nat) (zeegaand : Bool) : Bool :=
  decide (50 < ligplaatsen) || zeegaand

/-- Afdeling 3.9 (sport en recreatie). -/
def afd3_9_aangewezen (f : MbaFeiten) : Bool :=
  f.motorsport.any art3_304_aangewezen || f.jachthaven.any (fun j => art3_308_aangewezen j.1 j.2) ||
    f.schietbaan || f.ijsbaanMetKoeling || f.openbaarZwembad

/-- Art. 2.1: de activiteit is een in (het uitgewerkte deel van) hoofdstuk 3 aangewezen
milieubelastende activiteit. -/
def art2_1_aangewezen (f : MbaFeiten) : Bool :=
  afd3_9_aangewezen f || art3_200_aangewezen f.dieren ||
    f.afvalopslag.any (fun (s, p, v, n) => art3_39_opslagAangewezen s p v n) ||
    f.afvalverbranding.any (fun (s, i) => art3_40d_aangewezen s i) ||
    f.demontageWrakken || f.autobergingOfGarage || f.teeltOpenlucht || f.ondersteunendAanAangewezen

end Wetgeving.BesluitActiviteitenLeefomgeving
