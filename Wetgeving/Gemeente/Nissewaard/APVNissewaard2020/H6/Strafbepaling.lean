import Basis.VerkeerdeVerwijzing
import Basis.Verwijzing
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H6.Gedragsnormen
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H1.Vergunning
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Straffen
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek3.Overtredingen
import Wetgeving.Rijk.Gemeentewet.H09.Raad
import Wetgeving.Rijk.Omgevingsbesluit.H02.GemeentelijkeRegels
import Wetgeving.Rijk.WetEconomischeDelicten.H02.Straffen

/-!
# Hoofdstuk 6 — Art. 6:1 Strafbepaling

Brontekst: `bron/tekst/H6.md`.

Art. 6:1 noemt artikelen **bij nummer**. We leggen die opsomming vast als data
(`art6_1_lid1`, `art6_1_lid2`, `art6_1_lid3`) en toetsen ze tegen de artikellijst
(`Artikellijst.lean`). Alle controles zijn `decide`-bewijzen; ze breken zodra de data
verandert, zodat een nieuwe APV-versie direct laat zien welke verwijzingen verschuiven.

De toets volgt de vermelde artikelnummers en bewaart de omschrijvingen voor broncontrole.
Zie de interpretatiekeuzes in `BEVINDINGEN_H6.md`.
-/

namespace Wetgeving.APVNissewaard2020.H6

/-- Een vermelding in de opsomming van APV 6:1 lid 1 of lid 2: artikelnummer plus de
omschrijving die er tussen haakjes achter staat. -/
structure Vermelding where
  id : ArtId
  omschrijving : String

/-- APV 6:1 lid 1: overtreding van het bij of krachtens deze artikelen bepaalde (en de
voorschriften en beperkingen op grond van art. 1:4) wordt gestraft met hechtenis van ten
hoogste drie maanden of geldboete van de tweede categorie. Volgorde en omschrijvingen zoals in
de tekst. -/
@[artikel "6:1" 1]
def art6_1_lid1 : List Vermelding := [
  ⟨⟨2, 1, .geen⟩, "samenscholing en ongeregeldheden"⟩,
  ⟨⟨2, 9, .geen⟩, "straatartiest"⟩,
  ⟨⟨2, 10, .geen⟩, "voorwerpen op of aan de weg"⟩,
  ⟨⟨2, 14, .geen⟩, "winkelwagentjes"⟩,
  ⟨⟨2, 16, .geen⟩, "openen straatkolken e.d."⟩,
  ⟨⟨2, 19, .geen⟩, "gevaarlijk of hinderlijk voorwerp"⟩,
  ⟨⟨2, 21, .geen⟩, "voorzieningen voor verkeer en verlichting"⟩,
  ⟨⟨2, 23, .geen⟩, "veiligheid op het ijs"⟩,
  ⟨⟨2, 25, .geen⟩, "evenement"⟩,
  ⟨⟨2, 26, .geen⟩, "ordeverstoring"⟩,
  ⟨⟨2, 28, .geen⟩, "exploitatie openbare inrichting"⟩,
  ⟨⟨2, 29, .geen⟩, "sluitingstijd"⟩,
  ⟨⟨2, 31, .geen⟩, "verboden gedragingen"⟩,
  ⟨⟨2, 32, .geen⟩, "handel binnen openbare inrichtingen"⟩,
  ⟨⟨2, 33, .geen⟩, "ordeverstoring"⟩,
  ⟨⟨2, 36, .geen⟩, "kennisgeving exploitatie"⟩,
  ⟨⟨2, 36, .a⟩, "verschaffing gegevens nachtregister"⟩,
  ⟨⟨2, 37, .b⟩, "exploitatie kamerverhuurbedrijf"⟩,  -- in de tekst met een punt: "2.37b"
  ⟨⟨2, 38, .geen⟩, "Sluiting voor publiek toegankelijke gebouwen"⟩,
  ⟨⟨2, 38, .a⟩, "Tegengaan onveilig, niet leefbaar en malafide ondernemersklimaat"⟩,
  ⟨⟨2, 39, .geen⟩, "speelgelegenheden"⟩,
  ⟨⟨2, 41, .geen⟩, "betreden gesloten woning of lokaal"⟩,
  ⟨⟨2, 41, .a⟩, "sluiting voor publiek toegankelijke gebouwen"⟩,
  ⟨⟨2, 42, .geen⟩, "plakken en kladden"⟩,
  ⟨⟨2, 44, .geen⟩, "vervoer inbrekerswerktuigen"⟩,
  ⟨⟨2, 44, .a⟩, "vervoer geprepareerde voorwerpen"⟩,
  ⟨⟨2, 48, .geen⟩, "verboden drankgebruik"⟩,
  ⟨⟨2, 48, .a⟩, "verboden lachgasgebruik"⟩,
  ⟨⟨2, 50, .a⟩, "messen en andere voorwerpen als wapen"⟩,
  ⟨⟨2, 59, .geen⟩, "gevaarlijke honden"⟩,
  ⟨⟨2, 72, .geen⟩, "ter beschikking stellen van consumentenvuurwerk tijdens de verkoopdagen"⟩,
  ⟨⟨2, 73, .geen⟩, "gebruik van consumentenvuurwerk tijdens de jaarwisseling"⟩,
  ⟨⟨2, 73, .a⟩, "carbidschieten in de open lucht"⟩,
  ⟨⟨2, 73, .b⟩, "bij zich hebben van carbid"⟩,
  ⟨⟨2, 74, .geen⟩, "drugshandel op straat"⟩,
  ⟨⟨2, 74, .a⟩, "openlijk drugsgebruik"⟩,
  ⟨⟨2, 78, .geen⟩, "gebiedsontzeggingen"⟩,
  ⟨⟨3, 3, .geen⟩, "vergunning"⟩,
  ⟨⟨3, 12, .geen⟩, "sluitingstijden seksinrichtingen; aanwezigheid; toegang"⟩,
  ⟨⟨3, 13, .geen⟩, "adverteren"⟩,
  ⟨⟨3, 14, .geen⟩, "leeftijd en verblijfstitel prostituees"⟩,
  ⟨⟨3, 18, .geen⟩, "raamprostitutie"⟩,
  ⟨⟨3, 19, .geen⟩, "straatprostitutie"⟩,
  ⟨⟨3, 21, .geen⟩, "verbodsbepalingen klanten"⟩,
  ⟨⟨3, 22, .geen⟩, "tentoonstellen, aanbieden en aanbrengen van erotisch - pornografische goederen, afbeeldingen en dergelijke"⟩,
  ⟨⟨4, 13, .geen⟩, "opslag voertuigen, vaartuigen, mest, afvalstoffen enz."⟩,
  ⟨⟨4, 15, .geen⟩, "verbod hinderlijke of gevaarlijke reclame"⟩,
  ⟨⟨5, 2, .geen⟩, "parkeren van voertuigen van autobedrijf e.d."⟩,
  ⟨⟨5, 3, .geen⟩, "te koop aanbieden van voertuigen"⟩,
  ⟨⟨5, 4, .geen⟩, "defecte voertuigen"⟩,
  ⟨⟨5, 5, .geen⟩, "voertuigwrakken"⟩,
  ⟨⟨5, 6, .geen⟩, "kampeermiddelen e.a."⟩,
  ⟨⟨5, 7, .geen⟩, "parkeren van reclamevoertuigen"⟩,
  ⟨⟨5, 8, .geen⟩, "parkeren van grote voertuigen"⟩,
  ⟨⟨5, 8, .a⟩, "verboden te slapen in grote voertuigen"⟩,
  ⟨⟨5, 9, .geen⟩, "parkeren van uitzichtbelemmerende voertuigen"⟩,
  ⟨⟨5, 15, .geen⟩, "ventverbod"⟩,
  ⟨⟨5, 17, .geen⟩, "standplaatsvergunning, intrekking en weigeringsgronden"⟩,
  ⟨⟨5, 18, .geen⟩, "nadere bepalingen standplaatsen"⟩,
  ⟨⟨5, 23, .geen⟩, "organiseren van een snuffelmarkt"⟩,
  ⟨⟨5, 24, .geen⟩, "voorwerpen op, in of boven openbaar water"⟩,
  ⟨⟨5, 25, .geen⟩, "ligplaats woonschepen en overige vaartuigen"⟩,
  ⟨⟨5, 26, .geen⟩, "aanwijzingen ligplaats"⟩,
  ⟨⟨5, 27, .geen⟩, "verbod innemen ligplaats"⟩,
  ⟨⟨5, 28, .geen⟩, "beschadigen van waterstaatswerken"⟩,
  ⟨⟨5, 29, .geen⟩, "reddingsmiddelen"⟩,
  ⟨⟨5, 32, .geen⟩, "crossterreinen"⟩,
  ⟨⟨5, 33, .geen⟩, "beperking verkeer in natuurgebieden"⟩,
  ⟨⟨5, 34, .geen⟩, "verbod afvalstoffen te verbranden buiten inrichtingen of anderszins vuur te stoken"⟩
]

/-- APV 6:1 lid 2: overtreding van het bij of krachtens deze artikelen bepaalde (en de
voorschriften en beperkingen op grond van art. 1:4) wordt gestraft met geldboete van de eerste
categorie. Volgorde en omschrijvingen zoals in de tekst. -/
@[artikel "6:1" 2]
def art6_1_lid2 : List Vermelding := [
  ⟨⟨2, 6, .geen⟩, "beperking aanbieden e.d. van geschreven of gedrukte stukken of afbeeldingen"⟩,
  ⟨⟨2, 15, .geen⟩, "hinderlijke beplanting of gevaarlijk voorwerp"⟩,
  ⟨⟨2, 43, .geen⟩, "vervoer plakgereedschap e.d."⟩,
  ⟨⟨2, 45, .geen⟩, "betreden van plantsoenen e.d."⟩,
  ⟨⟨2, 46, .geen⟩, "rijden over bermen e.d."⟩,
  ⟨⟨2, 47, .geen⟩, "hinderlijk gedrag op openbare plaatsen"⟩,
  ⟨⟨2, 48, .geen⟩, "verboden drankgebruik"⟩,
  ⟨⟨2, 49, .geen⟩, "verboden gedrag bij of in gebouwen"⟩,
  ⟨⟨2, 50, .geen⟩, "hinderlijk gedrag in voor publiek toegankelijke ruimten"⟩,
  ⟨⟨2, 51, .geen⟩, "neerzetten van fietsen e.d."⟩,
  ⟨⟨2, 52, .geen⟩, "overlast van fiets of bromfiets op markt en kermisterrein e.d."⟩,
  ⟨⟨2, 57, .geen⟩, "loslopende honden"⟩,
  ⟨⟨2, 58, .geen⟩, "verontreiniging door honden"⟩,
  ⟨⟨2, 60, .geen⟩, "houden hinderlijke of schadelijke dieren"⟩,
  ⟨⟨2, 62, .geen⟩, "loslopend vee"⟩,
  ⟨⟨2, 63, .geen⟩, "duiven"⟩,
  ⟨⟨2, 64, .geen⟩, "bijen"⟩,
  ⟨⟨4, 3, .geen⟩, "kennisgeving incidentele festiviteiten"⟩,
  ⟨⟨4, 6, .geen⟩, "overige geluidhinder"⟩,
  ⟨⟨4, 6, .b⟩, "(geluid)hinder door dieren"⟩,
  ⟨⟨4, 6, .c⟩, "(geluid)hinder door bromfietsen e.d."⟩,
  ⟨⟨4, 6, .d⟩, "(geluid)hinder door vrachtauto's"⟩,
  ⟨⟨4, 6, .f⟩, "[vervallen]"⟩,  -- 4:6f bestaat niet in de tekst
  ⟨⟨4, 7, .geen⟩, "straatvegen"⟩,
  ⟨⟨4, 8, .geen⟩, "natuurlijke behoefte doen"⟩,
  ⟨⟨4, 9, .b⟩, "Verbod oplaten ballonnen"⟩,
  ⟨⟨4, 18, .geen⟩, "recreatief nachtverblijf buiten kampeerterreinen"⟩,
  ⟨⟨5, 11, .geen⟩, "aantasting groenvoorzieningen door voertuigen"⟩,
  ⟨⟨5, 12, .geen⟩, "overlast van fiets of bromfiets"⟩,
  ⟨⟨5, 13, .geen⟩, "inzameling van geld of goederen"⟩,
  ⟨⟨5, 30, .geen⟩, "veiligheid op het water"⟩,
  ⟨⟨5, 31, .geen⟩, "overlast van vaartuigen"⟩,
  ⟨⟨5, 36, .geen⟩, "verboden plaatsen"⟩,
  ⟨⟨5, 37, .geen⟩, "hinder of overlast"⟩
]

/-- APV 6:1 lid 3: "In afwijking van het eerste en tweede lid is artikel 1a van de Wet op de
economische delicten van toepassing op overtreding van het bepaalde bij of krachtens de
artikelen 2:10, tweede lid, sub d, 2:11, tweede lid, 2:12." -/
@[artikel "6:1" 3]
def art6_1_lid3 : List Verwijzing := [
  ⟨⟨2, 10, .geen⟩, some 2, some .d⟩,
  ⟨⟨2, 11, .geen⟩, some 2, none⟩,
  ⟨⟨2, 12, .geen⟩, none, none⟩
]

/-! ## Strafmaxima -/

/-- Een strafmaximum: hechtenis in maanden (`0` = geen hechtenis) en de categorie van de
geldboete (art. 23 Sr). -/
structure Strafmaximum where
  hechtenisMaanden : Nat
  boeteCategorie : Nat
  deriving DecidableEq, Repr

/-- APV 6:1 lid 1: hechtenis van ten hoogste drie maanden of geldboete van de tweede categorie. -/
@[artikel "6:1" 1]
def art6_1_lid1_maximum : Strafmaximum := ⟨3, 2⟩

/-- APV 6:1 lid 2: (alleen) geldboete van de eerste categorie. -/
@[artikel "6:1" 2]
def art6_1_lid2_maximum : Strafmaximum := ⟨0, 1⟩

/-- De bedragen van de boetecategorieën staan in art. 23 Sr en worden periodiek geïndexeerd.
Ze zijn dus geen deel van de APV en worden een **parameter**. Het enige wat we aannemen is
dat een hogere categorie niet lager is (art. 23 lid 4 Sr). -/
structure Boetecategorieen where
  bedrag : Nat → Nat
  monotoon : ∀ c, bedrag c ≤ bedrag (c + 1)

/-- Staat het artikel in de opsomming van lid 1? -/
@[artikel "6:1"]
def art6_1_inLid1 (a : ArtId) : Bool := art6_1_lid1.any (·.id == a)

/-- Staat het artikel in de opsomming van lid 2? -/
@[artikel "6:1"]
def art6_1_inLid2 (a : ArtId) : Bool := art6_1_lid2.any (·.id == a)

/-- Wordt het artikel (geheel of gedeeltelijk) in lid 3 genoemd? -/
@[artikel "6:1"]
def art6_1_inLid3 (a : ArtId) : Bool := art6_1_lid3.any (·.art == a)

/-- APV 6:1: het artikel komt ergens in art. 6:1 voor. -/
@[artikel "6:1"]
def art6_1_genoemd (a : ArtId) : Bool := art6_1_inLid1 a || art6_1_inLid2 a || art6_1_inLid3 a

/-- APV 6:1 lid 1 en 2: alle strafmaxima die de tekst aan een artikel verbindt (0, 1 of 2). -/
@[artikel "6:1"]
def art6_1_strafmaxima (a : ArtId) : List Strafmaximum :=
  (if art6_1_inLid1 a then [art6_1_lid1_maximum] else []) ++
  (if art6_1_inLid2 a then [art6_1_lid2_maximum] else [])

/-- Of een verwijzing onder lid 3 valt: zelfde artikel, en lid en onderdeel passen
(`none` in lid 3 = het hele artikel resp. het hele lid). -/
def Verwijzing.valtOnder (v r : Verwijzing) : Bool :=
  v.art == r.art &&
  (match r.lid with | none => true | some l => v.lid == some l) &&
  (match r.sub with | none => true | some s => v.sub == some s)

/-- Uitkomst van de verwijzingstoets in APV 6:1. De strafmaxima beschrijven de
in het lid genoemde alternatieven voor hechtenis en geldboete. -/
inductive Regime where
  | apv (maximum : Strafmaximum)
  | dubbeleMaxima (lid1 lid2 : Strafmaximum)
  | wed
  | geen
  deriving DecidableEq, Repr

/-- De APV-maxima van 6:1 leden 1–2. Een dubbele vermelding laat beide maxima open. -/
@[artikel "6:1"]
def art6_1_apvRegime (a : ArtId) : Regime :=
  match art6_1_inLid1 a, art6_1_inLid2 a with
  | true, true => .dubbeleMaxima art6_1_lid1_maximum art6_1_lid2_maximum
  | true, false => .apv art6_1_lid1_maximum
  | false, true => .apv art6_1_lid2_maximum
  | false, false => .geen

/-- Letterlijke verwijzing in APV 6:1, vóór toetsing van de geldigheid van het doel
en de overtreding. De verwijzingen van lid 3 hebben tekstueel voorrang. -/
@[artikel "6:1"]
def art6_1_bronregime (v : Verwijzing) : Regime :=
  if art6_1_lid3.any v.valtOnder then .wed else art6_1_apvRegime v.art

/-- De strafroute die APV 6:1 aan een voorschrift verbindt, los van de vraag of het is overtreden. `v` noemt
het lid en onderdeel waar dat nodig is. Een verwijzing naar een vervallen of niet-bestaand artikel of
onderdeel levert niets op. -/
@[artikel "6:1"]
def art6_1_regimeVan (v : Verwijzing) : Regime :=
  let ontbrekendDoel : Verwijzing := ⟨⟨2, 10, .geen⟩, some 2, some .d⟩
  if geldend v.art && (v.lid.map (heeftLid v.art)).getD true && !v.valtOnder ontbrekendDoel then
    if art6_1_lid3.any (fun r => r.sub.isNone && v.valtOnder r) then .wed
    else art6_1_apvRegime v.art
  else .geen

/-- APV 6:1 voor een overtreding. De norm komt uit `Gedragsnorm`: het genoemde artikel beslist zelf of er een
overtreding `P` is. Dit is een toets van de APV-verwijzing. Zelfstandige toepasselijkheid van de WED en
strafbaarheid van een concrete persoon vergen een verdere toets. -/
@[artikel "6:1"]
def art6_1_regime {v : Verwijzing} {P : Prop} (_norm : Gedragsnorm v P) [Decidable P] : Regime :=
  if P then art6_1_regimeVan v else .geen

/-- Wat volgens zijn eigen artikel geen overtreding is, is onder 6:1 nooit strafbaar. -/
theorem art6_1_geenOvertreding {v : Verwijzing} {P : Prop} (n : Gedragsnorm v P) [Decidable P]
    (h : ¬ P) : art6_1_regime n = .geen := by simp [art6_1_regime, h]

/-- APV 6:1 leden 1–2 met APV 1:4. Een voorschrift of beperking is gekoppeld aan de genoemde
vergunning- of ontheffingsgrondslag. Het gaat om een bindend en op de houder toepasselijk
voorschrift. Wettelijke voorwaarden voor de WED worden afzonderlijk getoetst. -/
@[artikel "6:1"]
def art6_1_voorschriftGeschonden {P B : Type} (grondslag : ArtId) (v : H1.Vergunning P B)
    (bindend nageleefd : H1.Voorschrift B → Prop) (regime : Regime) : Prop :=
  geldend grondslag = true ∧ regime = art6_1_apvRegime grondslag ∧ regime ≠ .geen ∧
    H1.art1_4_lid2_inOvertreding v (fun vs => bindend vs → nageleefd vs)

/-! ## Eigenschappen van de strafmaxima -/

/-- Lid 2 is nooit zwaarder dan lid 1: geen hechtenis, en een boete die voor elke indexering
van art. 23 Sr niet hoger is. -/
theorem art6_1_lid2_lichter_dan_lid1 (b : Boetecategorieen) :
    art6_1_lid2_maximum.hechtenisMaanden < art6_1_lid1_maximum.hechtenisMaanden ∧
    b.bedrag art6_1_lid2_maximum.boeteCategorie ≤ b.bedrag art6_1_lid1_maximum.boeteCategorie :=
  ⟨by decide, b.monotoon 1⟩

/-! ## Aansluiting op het Wetboek van Strafrecht -/

/-- De bedragen van art. 23 lid 4 Sr op de peildatum (per 1 januari 2026) als
`Boetecategorieen`. -/
def boetecategorieen2026 : Boetecategorieen where
  bedrag := Wetgeving.WetboekVanStrafrecht.art23_lid4_bedragBijNummer
  monotoon := Wetgeving.WetboekVanStrafrecht.art23_lid4_bedragBijNummer_monotoon

/-- Een APV-strafmaximum als strafbedreiging in de zin van het Wetboek van Strafrecht.
Hechtenis `0` betekent: geen hechtenis. -/
def Strafmaximum.alsSr (m : Strafmaximum) : Wetgeving.WetboekVanStrafrecht.Strafbedreiging where
  hechtenis := if m.hechtenisMaanden = 0 then none else some (.maanden m.hechtenisMaanden)
  geldboete := match Wetgeving.WetboekVanStrafrecht.Boetecategorie.vanNummer m.boeteCategorie with
    | some c => .categorie c
    | none => .geen

/-- Beide APV-maxima noemen een bestaande categorie van art. 23 lid 4 Sr, en de hechtenis van
lid 1 blijft binnen art. 18 lid 1 Sr (ten hoogste een jaar). -/
theorem art6_1_binnen_sr :
    (Wetgeving.WetboekVanStrafrecht.Boetecategorie.vanNummer
      art6_1_lid1_maximum.boeteCategorie).isSome ∧
    (Wetgeving.WetboekVanStrafrecht.Boetecategorie.vanNummer
      art6_1_lid2_maximum.boeteCategorie).isSome ∧
    art6_1_lid1_maximum.hechtenisMaanden ≤ Wetgeving.WetboekVanStrafrecht.art18_lid1_maximumMaanden :=
  by decide

/-- APV 6:1 blijft binnen art. 154 lid 1 Gemeentewet: lid 1 gebruikt precies het maximum dat de
raad mag stellen (hechtenis van ten hoogste drie maanden of geldboete van de tweede categorie),
lid 2 blijft daaronder. De feiten zijn overtredingen (art. 154 lid 3). -/
theorem art6_1_binnen_art154 :
    Wetgeving.Gemeentewet.art154_lid1_toegestaan art6_1_lid1_maximum.alsSr = true ∧
    Wetgeving.Gemeentewet.art154_lid1_toegestaan art6_1_lid2_maximum.alsSr = true ∧
    art6_1_lid1_maximum.alsSr = Wetgeving.Gemeentewet.art154_lid1_maximum ∧
    Wetgeving.Gemeentewet.art154_lid3_feitsoort = .overtreding := by decide

/-- Op de peildatum bedraagt de maximale geldboete onder APV 6:1 lid 1
€ 5.500 en onder lid 2 € 550 (art. 23 lid 4 Sr). -/
theorem art6_1_bedragen_peildatum :
    art6_1_lid1_maximum.alsSr.maximumGeldboete .overtreding = 5500 ∧
    art6_1_lid2_maximum.alsSr.maximumGeldboete .overtreding = 550 ∧
    boetecategorieen2026.bedrag art6_1_lid1_maximum.boeteCategorie = 5500 ∧
    boetecategorieen2026.bedrag art6_1_lid2_maximum.boeteCategorie = 550 := by decide

/-- Art. 9 lid 2 Sr: voor de overtredingen van lid 1 (bedreigd met hechtenis) kan de rechter
een taakstraf opleggen; voor die van lid 2 (alleen geldboete) niet. -/
theorem art6_1_taakstraf :
    Wetgeving.WetboekVanStrafrecht.art9_lid2_taakstrafMogelijk .overtreding
      (art6_1_lid1_maximum.hechtenisMaanden != 0) true false = true ∧
    Wetgeving.WetboekVanStrafrecht.art9_lid2_taakstrafMogelijk .overtreding
      (art6_1_lid2_maximum.hechtenisMaanden != 0) true false = false := by decide

/-- APV 2:66–2:68 (heling) staan niet in APV 6:1. Voor de aangewezen handelaar volgt de straf
uit art. 437ter lid 1 Sr: dezelfde hechtenis als APV 6:1 lid 1 (drie maanden), maar een
geldboete van de derde in plaats van de tweede categorie. -/
theorem art6_1_heling_via_437ter :
    art6_1_genoemd ⟨2, 66, .geen⟩ = false ∧ art6_1_genoemd ⟨2, 67, .geen⟩ = false ∧
    art6_1_genoemd ⟨2, 68, .geen⟩ = false ∧
    Wetgeving.WetboekVanStrafrecht.art437ter_straf.hechtenis = art6_1_lid1_maximum.alsSr.hechtenis ∧
    art6_1_lid1_maximum.alsSr.maximumGeldboete .overtreding <
      Wetgeving.WetboekVanStrafrecht.art437ter_straf.maximumGeldboete .overtreding := by decide

/-! ## Controle van de opsomming tegen de artikellijst -/

/-- De opsomming telt 69 vermeldingen in lid 1 en 34 in lid 2. -/
theorem art6_1_aantallen : art6_1_lid1.length = 69 ∧ art6_1_lid2.length = 34 := by decide +kernel

/-- **Verwijzingen naar vervallen artikelen** (bevinding 3): 2:41a, 2:72, 2:73, 5:26 en 5:27 staan in
lid 1, maar zijn in de tekst vervallen. 2:72 en 2:73 (consumentenvuurwerk) vervielen op 19 december 2026 zonder
dat 6:1 is aangepast. Er is niets meer om te overtreden. -/
@[verkeerdeVerwijzing in "6:1" lid 1, staat "2:41a" en "2:72" en "2:73" en "5:26" en "5:27", bedoeld geen]
theorem art6_1_verwijst_naar_vervallen :
    ((art6_1_lid1 ++ art6_1_lid2).filter (fun v => nietGeldend v.id)).map (·.id) =
      [⟨2, 41, .a⟩, ⟨2, 72, .geen⟩, ⟨2, 73, .geen⟩, ⟨5, 26, .geen⟩, ⟨5, 27, .geen⟩] := by decide +kernel

/-- **Verwijzingen naar niet-bestaande artikelen** (bevinding 4): 4:6d en 4:6f bestaan niet
in de tekst (ook niet als vervallen artikel). -/
@[verkeerdeVerwijzing in "6:1" lid 2, staat "4:6d" en "4:6f", bedoeld onbekend]
theorem art6_1_verwijst_naar_onbestaand :
    ((art6_1_lid1 ++ art6_1_lid2).filter (fun v => !bestaat v.id)).map (·.id) =
      [⟨4, 6, .d⟩, ⟨4, 6, .f⟩] := by decide +kernel

/-- Alle overige vermeldingen wijzen naar een geldend artikel: 103 vermeldingen, waarvan
7 kapot (5 vervallen + 2 onbestaand), dus 96 naar een geldend artikel. -/
theorem art6_1_rest_geldend :
    ((art6_1_lid1 ++ art6_1_lid2).filter (fun v => geldend v.id)).length = 96 := by decide +kernel

/-- **Dubbel genoemd** (bevinding 2): alleen 2:48 staat in lid 1 én lid 2, met verschillende
strafmaxima. -/
theorem art6_1_dubbel_genoemd :
    (art6_1_lid1.filter (fun v => art6_1_inLid2 v.id)).map (·.id) = [⟨2, 48, .geen⟩] := by
  decide +kernel

/-- De twee maxima van 2:48 blijven naast elkaar zichtbaar. -/
theorem art6_1_2_48_twee_maxima :
    art6_1_strafmaxima ⟨2, 48, .geen⟩ = [art6_1_lid1_maximum, art6_1_lid2_maximum] ∧
    art6_1_apvRegime ⟨2, 48, .geen⟩ = .dubbeleMaxima art6_1_lid1_maximum art6_1_lid2_maximum := by decide +kernel

/-- Elk ander genoemd artikel heeft precies één maximum. -/
theorem art6_1_verder_eenduidig :
    (art6_1_lid1 ++ art6_1_lid2).all
      (fun v => v.id == ⟨2, 48, .geen⟩ || (art6_1_strafmaxima v.id).length == 1) = true := by
  decide +kernel

/-- **Hersteld** (bevinding 5): 6:1 lid 1 noemt 2:38a. Dat nummer stond tot 19 december 2026 twee keer in de
tekst. De definities van afdeling 7 heten nu 2:38b, zodat de verwijzing nog maar één artikel kan bedoelen. -/
theorem art6_1_2_38a_eenduidig :
    art6_1_inLid1 ⟨2, 38, .a⟩ = true ∧ aantalKeer ⟨2, 38, .a⟩ = 1 ∧ aantalKeer ⟨2, 38, .b⟩ = 1 := by
  decide +kernel

/-- De omschrijvingen in lid 2 zijn één letter verschoven. De nummers 4:6b en 4:6c
zijn vermeld; 4:6a over dieren ontbreekt in alle drie de leden. -/
theorem art6_1_4_6a_niet_genoemd :
    geldend ⟨4, 6, .a⟩ = true ∧ art6_1_genoemd ⟨4, 6, .a⟩ = false ∧
    art6_1_inLid2 ⟨4, 6, .b⟩ = true ∧ art6_1_inLid2 ⟨4, 6, .c⟩ = true := by decide +kernel

/-- De omschrijving die lid 2 bij 4:6b zet, is die van 4:6a. -/
example : (art6_1_lid2.find? (·.id == ⟨4, 6, .b⟩)).map (·.omschrijving) =
    some "(geluid)hinder door dieren" := by decide +kernel

/-- **Verschoven nummering 5:17–5:19** (bevinding 6). Lid 1 noemt 5:17
("standplaatsvergunning …"), maar 5:17 is de definitie van standplaats; de vergunningplicht
staat in 5:18. Het verbod van 5:19 (rechthebbende die een standplaats zonder vergunning
toestaat) wordt niet genoemd. -/
theorem art6_1_5_19_niet_genoemd :
    art6_1_inLid1 ⟨5, 17, .geen⟩ = true ∧ art6_1_inLid1 ⟨5, 18, .geen⟩ = true ∧
    geldend ⟨5, 19, .geen⟩ = true ∧ art6_1_genoemd ⟨5, 19, .geen⟩ = false := by decide +kernel

/-! ## Lid 3 (Wet op de economische delicten) -/

/-- De onderdelen van 2:10 lid 2 (weigeringsgronden): a, b en c. Met de hand overgenomen uit
`bron/tekst/H2.md`. -/
@[artikel "6:1"]
def art6_1_hulp_onderdelen_2_10_lid2 : List Suffix := [.a, .b, .c]

/-- **Kapotte verwijzing** (bevinding 7): 6:1 lid 3 noemt "2:10, tweede lid, sub d", maar
2:10 lid 2 heeft alleen de onderdelen a–c (en is bovendien een weigeringsgrond, geen
gedragsnorm). -/
theorem art6_1_lid3_2_10_lid2_sub_d_bestaat_niet :
    heeftLid ⟨2, 10, .geen⟩ 2 = true ∧ Suffix.d ∉ art6_1_hulp_onderdelen_2_10_lid2 := by
  decide +kernel

/-- De artikelen in lid 3 bestaan en zijn geldend, en 2:11 heeft een tweede lid. -/
theorem art6_1_lid3_artikelen_geldend :
    art6_1_lid3.all (fun v => geldend v.art) = true ∧ heeftLid ⟨2, 11, .geen⟩ 2 = true := by
  decide +kernel

/-- Het tweede lid van 2:11 is de uitzondering. Het eerste lid staat niet in de opsomming.
Voor de verbodsbepaling van 2:12 lid 1 is er wel een WED-verwijzing. -/
theorem art6_1_2_11_lid1_niet_genoemd :
    art6_1_bronregime ⟨⟨2, 11, .geen⟩, some 1, none⟩ = .geen ∧
    art6_1_bronregime ⟨⟨2, 11, .geen⟩, some 2, none⟩ = .wed ∧
    art6_1_regimeVan ⟨⟨2, 12, .geen⟩, some 1, none⟩ = .wed := by decide +kernel

/-- Overtreding van 2:10 lid 1 behoudt de APV-strafroute. De d-verwijzing uit lid 3
wordt alleen als brongegeven getoond. -/
theorem art6_1_2_10_regime :
    art6_1_regimeVan ⟨⟨2, 10, .geen⟩, some 1, none⟩ = .apv art6_1_lid1_maximum ∧
    art6_1_bronregime ⟨⟨2, 10, .geen⟩, some 2, some .d⟩ = .wed ∧
    art6_1_regimeVan ⟨⟨2, 10, .geen⟩, some 2, some .d⟩ = .geen := by decide +kernel

/-! ### Wanneer geldt art. 1a WED werkelijk?

Art. 1a WED noemt geen gemeentelijke verordening. Het artikel is alleen van toepassing als de APV-vergunning
volgens art. 22.8 Omgevingswet als omgevingsvergunning geldt. Dat hangt af van de activiteit (art. 2.1a
Omgevingsbesluit). APV 6:1 lid 3 kan daar niets aan toevoegen. -/

open Wetgeving.WetEconomischeDelicten (Art1a_Categorie Belang)

/-- De categorie van art. 1a WED voor handelen zonder de vergunning van dit artikel; `none` als de WED niet
geldt. `belangen`: de belangen waarmee het verbod is gesteld (een oordeel). -/
@[artikel "6:1" 3]
def art6_1_lid3_economischDelict (a : ArtId) (planologisch : Bool) (belangen : List Belang) :
    Option Art1a_Categorie :=
  Wetgeving.WetEconomischeDelicten.art1a_lokaleVergunning true
    (Wetgeving.Omgevingsbesluit.art2_1a_alleenInOmgevingsplan false true
      (lokaleActiviteit a planologisch)) belangen

/-- Een uitweg zonder vergunning (2:12) is altijd een economisch delict; bij het belang van de
verkeersveiligheid in de zwaarste categorie. -/
theorem art6_1_lid3_uitweg (p : Bool) (b : List Belang) :
    (art6_1_lid3_economischDelict ⟨2, 12, .geen⟩ p b).isSome = true ∧
    art6_1_lid3_economischDelict ⟨2, 12, .geen⟩ p [.veiligheid] = some .onder1 := by
  cases p <;> exact ⟨rfl, rfl⟩

/-- Voorwerpen op een openbare plaats zonder vergunning (2:10) zijn nooit een economisch delict, wat 6:1
lid 3 ook zegt. Daar geldt de straf van lid 1. -/
theorem art6_1_lid3_voorwerpen (p : Bool) (b : List Belang) :
    art6_1_lid3_economischDelict ⟨2, 10, .geen⟩ p b = none := by cases p <;> rfl

/-- **Gat in de strafbepaling.** Een weg opbreken zonder vergunning (2:11 lid 1) is alleen een economisch
delict als er ook een planologische vergunningplicht geldt. Zonder die plicht is er geen WED-straf, en
omdat 2:11 niet in lid 1 of lid 2 staat ook geen APV-straf. -/
theorem art6_1_2_11_zonderStraf (b : List Belang) :
    (art6_1_lid3_economischDelict ⟨2, 11, .geen⟩ true b).isSome = true ∧
    art6_1_lid3_economischDelict ⟨2, 11, .geen⟩ false b = none ∧
    art6_1_strafmaxima ⟨2, 11, .geen⟩ = [] := by
  exact ⟨rfl, rfl, by decide⟩

/-- Omgekeerd noemt 6:1 het kapverbod (4:11) nergens, maar kappen zonder omgevingsvergunning valt
rechtstreeks onder de WED. -/
theorem art6_1_kappen_rechtstreeksWed (p : Bool) (b : List Belang) :
    art6_1_genoemd ⟨4, 11, .geen⟩ = false ∧
    (art6_1_lid3_economischDelict ⟨4, 11, .geen⟩ p b).isSome = true := by
  refine ⟨by decide +kernel, ?_⟩
  cases p <;> rfl

/-- Verkeersgevaarlijk een uitweg maken, met opzet: een misdrijf met ten hoogste zes jaar
gevangenisstraf, tegen drie maanden hechtenis onder lid 1. -/
example : (art6_1_lid3_economischDelict ⟨2, 12, .geen⟩ false [.veiligheid]).map
    (Wetgeving.WetEconomischeDelicten.art6_lid1 · true false) =
      some ⟨.gevangenisstraf, 72, .vijfde⟩ := by decide

/-! ## Wat staat er níet in? -/

/-- Alle geldende artikelen uit H2–H5 die art. 6:1 nergens noemt (lid 1, 2 of 3). Berekend,
niet met de hand: als een APV-wijziging de lijst verandert, faalt de stelling hieronder. -/
@[artikel "6:1"]
def art6_1_nietGenoemdH2_5 : List ArtId :=
  ((artikelen.filter (fun x => 2 ≤ x.id.hoofdstuk && x.id.hoofdstuk ≤ 5 &&
      x.status == .geldend && !art6_1_genoemd x.id)).map (·.id))

/-- De 66 geldende artikelen in H2–H5 die 6:1 niet noemt. Veel zijn definities of
bevoegdheden; welke gedragsnormen bevatten staat in `art6_1_normenNietGenoemd`. -/
theorem art6_1_nietGenoemdH2_5_lijst : art6_1_nietGenoemdH2_5 = [
    ⟨2, 3, .geen⟩, ⟨2, 17, .geen⟩, ⟨2, 24, .geen⟩, ⟨2, 27, .geen⟩,
    ⟨2, 28, .a⟩, ⟨2, 28, .b⟩, ⟨2, 28, .c⟩, ⟨2, 28, .d⟩, ⟨2, 28, .e⟩, ⟨2, 28, .f⟩,
    ⟨2, 28, .g⟩, ⟨2, 28, .h⟩, ⟨2, 28, .i⟩, ⟨2, 30, .geen⟩,
    ⟨2, 34, .a⟩, ⟨2, 34, .b⟩, ⟨2, 34, .c⟩, ⟨2, 35, .geen⟩, ⟨2, 37, .a⟩, ⟨2, 37, .c⟩,
    ⟨2, 37, .d⟩, ⟨2, 38, .b⟩, ⟨2, 40, .geen⟩, ⟨2, 53, .geen⟩, ⟨2, 65, .geen⟩, ⟨2, 66, .geen⟩, ⟨2, 67, .geen⟩,
    ⟨2, 68, .geen⟩, ⟨2, 74, .b⟩, ⟨2, 74, .c⟩, ⟨2, 75, .geen⟩,
    ⟨2, 76, .geen⟩, ⟨2, 77, .geen⟩, ⟨2, 79, .geen⟩,
    ⟨3, 1, .geen⟩, ⟨3, 2, .geen⟩, ⟨3, 2, .a⟩, ⟨3, 4, .geen⟩, ⟨3, 5, .geen⟩,
    ⟨3, 6, .geen⟩, ⟨3, 7, .geen⟩, ⟨3, 8, .geen⟩, ⟨3, 8, .a⟩, ⟨3, 9, .geen⟩,
    ⟨3, 10, .geen⟩, ⟨3, 11, .geen⟩, ⟨3, 15, .geen⟩, ⟨3, 17, .geen⟩, ⟨3, 20, .geen⟩,
    ⟨4, 1, .geen⟩, ⟨4, 2, .geen⟩, ⟨4, 5, .geen⟩, ⟨4, 6, .a⟩, ⟨4, 9, .geen⟩,
    ⟨4, 9, .a⟩, ⟨4, 10, .geen⟩, ⟨4, 11, .geen⟩, ⟨4, 17, .geen⟩, ⟨4, 19, .geen⟩,
    ⟨5, 5, .a⟩, ⟨5, 10, .geen⟩, ⟨5, 14, .geen⟩, ⟨5, 19, .geen⟩, ⟨5, 20, .geen⟩, ⟨5, 22, .geen⟩,
    ⟨5, 35, .geen⟩
  ] := by decide +kernel

example : art6_1_nietGenoemdH2_5.length = 66 := by decide +kernel

/-- De artikelen die 6:1 leden 1 en 2 noemen, die gelden, maar geen gedragsnorm bevatten. -/
@[artikel "6:1"]
def art6_1_genoemdZonderNorm : List ArtId :=
  ((art6_1_lid1 ++ art6_1_lid2).map (·.id)).filter
    fun a => geldend a && !gedragsnormartikelen.contains a

/-- **Bevinding.** Twee genoemde artikelen kan niemand overtreden: 2:33 geeft de burgemeester een
bevoegdheid en 5:17 is een definitie. Elk ander genoemd geldend artikel heeft een norm in `Gedragsnorm`. -/
theorem art6_1_genoemdZonderNorm_lijst :
    art6_1_genoemdZonderNorm = [⟨2, 33, .geen⟩, ⟨5, 17, .geen⟩] := by decide +kernel

/-- De artikelen met een gedragsnorm die 6:1 nergens noemt, berekend uit `Gedragsnorm`. -/
@[artikel "6:1"]
def art6_1_normenNietGenoemd : List ArtId :=
  gedragsnormartikelen.filter (!art6_1_genoemd ·)

/-- **Interpretatie** (bevinding 8). Normen die 6:1 niet noemt maar die waarschijnlijk via een
andere wet strafbaar of handhaafbaar zijn: 2:3 (Wet openbare manifestaties), 2:34b
(Alcoholwet, via de WED), 2:40 (Wet op de kansspelen), 2:67/2:68 (art. 437/437ter Sr),
2:79 (art. 151d Gemeentewet: alleen bestuursdwang/dwangsom). -/
@[artikel "6:1"]
def art6_1_elderGeregeld : List ArtId := [
  ⟨2, 3, .geen⟩, ⟨2, 34, .b⟩, ⟨2, 40, .geen⟩, ⟨2, 67, .geen⟩, ⟨2, 68, .geen⟩, ⟨2, 79, .geen⟩
]

/-- **Bevinding** (bevinding 8). 31 artikelen bevatten een verbod of plicht voor burgers of bedrijven, maar
staan niet in 6:1. Zonder `art6_1_elderGeregeld` blijven er 25 over. Voor 4:11 geldt de WED rechtstreeks
(`art6_1_kappen_rechtstreeksWed`). -/
theorem art6_1_normenNietGenoemd_lijst :
    art6_1_normenNietGenoemd.length = 31 ∧
    art6_1_elderGeregeld.all (art6_1_normenNietGenoemd.contains ·) = true ∧
    art6_1_normenNietGenoemd.filter (!art6_1_elderGeregeld.contains ·) = [
      ⟨2, 17, .geen⟩,  -- kelderingangen mogen geen gevaar opleveren
      ⟨2, 28, .c⟩,     -- lid 3: vergunning en aanhangsel aanwezig
      ⟨2, 28, .e⟩,     -- verbod inrichting open zonder exploitant/leidinggevende
      ⟨2, 28, .g⟩,     -- verplichte melding wijziging inrichting
      ⟨2, 28, .i⟩,     -- melding beëindiging exploitatie
      ⟨2, 30, .geen⟩,  -- open tijdens een tijdelijke sluiting
      ⟨2, 37, .d⟩,     -- aanvraagplicht bestaande kamerverhuurbedrijven
      ⟨2, 53, .geen⟩,  -- verbod bespieden van personen
      ⟨2, 65, .geen⟩,  -- bedelen in een aangewezen gebied
      ⟨2, 74, .b⟩,     -- verbod deelname aan verzameling i.v.m. drugs
      ⟨2, 74, .c⟩,     -- verblijfsverbod drugsdealers (vgl. 2:78, dat wél genoemd wordt)
      ⟨3, 8, .geen⟩,   -- lid 2: vergunning zichtbaar aanwezig
      ⟨3, 8, .a⟩,      -- leden 3–5: gedogen van het afschrift, geen bezoekers in een gesloten inrichting
      ⟨3, 10, .geen⟩,  -- melding gewijzigde omstandigheden
      ⟨3, 15, .geen⟩,  -- bedrijfsplan prostitutiebedrijf
      ⟨3, 17, .geen⟩,  -- verplichtingen exploitant prostitutiebedrijf
      ⟨4, 2, .geen⟩,   -- lid 6: geluidsnorm bij collectieve festiviteiten
      ⟨4, 5, .geen⟩,   -- onversterkte muziek
      ⟨4, 6, .a⟩,      -- (geluid)hinder door dieren (zie bevinding 4)
      ⟨4, 9, .geen⟩,   -- toestand sloten, riolen, putten
      ⟨4, 9, .a⟩,      -- bestrijding woekerende planten
      ⟨4, 11, .geen⟩,  -- kapverbod zonder vergunning
      ⟨5, 5, .a⟩,      -- voertuig langer dan negentig dagen op de weg
      ⟨5, 10, .geen⟩,  -- parkeerverbod buiten de rijbaan
      ⟨5, 19, .geen⟩   -- rechthebbende die standplaats zonder vergunning toestaat
    ] := by decide +kernel

/-- **Bevinding.** De wijziging van 19 december 2026 voegde drie verboden toe: vechten (2:1), bedelen (2:65) en
weesvoertuigen (5:5a). Op vechten staat straf, omdat 6:1 artikel 2:1 al noemde. De twee nieuwe artikelen zijn
niet aan 6:1 toegevoegd: wie ze overtreedt, krijgt uit de APV geen straf. -/
theorem art6_1_nieuweVerbodenZonderStraf (b : List H2.Art2_65_Aanwijzing) (s : H2.Art2_65_Situatie)
    (l : H5.DagenLezing) (w : H5.Art5_5a_Situatie) (p : H1.Plaats) (h : H1.art1_1_openbarePlaats p) :
    art6_1_regime (.art2_65 b s) = .geen ∧ art6_1_regime (.art5_5a_lid1 l w) = .geen ∧
    art6_1_regime (.art2_1_lid1 { plaats := p, vechten := true }) = .apv art6_1_lid1_maximum := by
  have h65 : art6_1_regimeVan ⟨⟨2, 65, .geen⟩, none, none⟩ = .geen := by decide +kernel
  have h55 : art6_1_regimeVan ⟨⟨5, 5, .a⟩, some 1, none⟩ = .geen := by decide +kernel
  have h21 : art6_1_regimeVan ⟨⟨2, 1, .geen⟩, some 1, none⟩ = .apv art6_1_lid1_maximum := by decide +kernel
  exact ⟨by simp [art6_1_regime, h65], by simp [art6_1_regime, h55],
    by simp [art6_1_regime, h21, (H2.art2_1_lid1_vechten p).mpr h]⟩

/-- **Bevinding.** 's Nachts slapen in een vrachtauto op straat is sinds 19 december 2026 twee keer verboden: door
5:8a, waarvoor de hele gemeente is aangewezen, en door 2:47 lid 1 onder c. De straf verschilt: bij 5:8a hechtenis
of de tweede categorie, bij 2:47 alleen de eerste. -/
theorem art6_1_slapenInVrachtauto (w : Wetgeving.ParkeerexcessenGroteVoertuigenNissewaard.Weggedeelte) :
    let v : H1.Vervoermiddel := { rvv := Wetgeving.RVV1990.voorbeeldVrachtauto }
    let straat : H1.Plaats :=
      { openVoorPubliek := true, wegvak := { onderdeel := some .wegOfPad, openVoorOpenbaarVerkeer := true } }
    art6_1_regime (.art5_8a ⟨⟨⟨v, 600, 0⟩, straat⟩, w, peildatum.nr, true⟩) = .apv art6_1_lid1_maximum ∧
    art6_1_regime (.art2_47 { plaats := straat, slaapplaats := some (.voertuig v), nacht := true }) =
      .apv art6_1_lid2_maximum := by cases w <;> decide +kernel

/-- Elke gedragsnorm staat in een geldend artikel. -/
theorem art6_1_normen_geldend : gedragsnormartikelen.all geldend = true := by decide +kernel

/-! ## Voorbeelden -/

/-- Het artikel zelf beslist of er een overtreding is. Een container zonder melding overtreedt 2:10 en
is strafbaar volgens lid 1; dezelfde container met een tijdige melding niet. -/
example :
    let container (m : Option Dag) := { H2.art2_10_voorbeeldContainer with melding := m }
    art6_1_regime (.art2_10_lid1 (container none)) = .apv art6_1_lid1_maximum ∧
    art6_1_regime (.art2_10_lid1 (container (some (⟨2024, 2, 2⟩ : Datum).nr))) = .geen := by
  decide +kernel

/-- Een café dat op maandag om 01.30 uur open is, overtreedt 2:29 (lid 1: drie maanden of tweede
categorie). Is de burgemeester in de Nieuwjaarsnacht ruimer geweest (2:30), dan niet. -/
example :
    let cafe : H2.Art2_29_Inrichting := { ruimte := H2.art2_27_voorbeeldCafe }
    let nacht := { cafe with
      besluit := some (H2.art2_30_nieuwjaarEnKoningsnacht .letterlijk .elders) }
    art6_1_regime (.art2_29_lid1 cafe (.op ⟨2024, 1, 1⟩ 1 30)) = .apv ⟨3, 2⟩ ∧
    art6_1_regime (.art2_29_lid1 nacht (.op ⟨2024, 1, 1⟩ 1 30)) = .geen := by decide +kernel

/-- **Bevinding.** Wie open blijft tijdens een tijdelijke sluiting door de burgemeester, overtreedt 2:30.
Dat artikel staat niet in 6:1, dus de exploitant krijgt daarvoor geen straf uit de APV. -/
theorem art6_1_2_30_exploitantZonderStraf :
    let i : H2.Art2_29_Inrichting :=
      { ruimte := H2.art2_27_voorbeeldCafe
        besluit := some (.sluiting ⟨.inPeilweek .vrijdag 12 0, .inPeilweek .zaterdag 12 0⟩) }
    let t : Moment := .inPeilweek .vrijdag 15 0
    H2.art2_30_overtreding i t ∧ art6_1_regime (.art2_30_lid1 i t) = .geen := by decide +kernel

/-- Een loslopende hond: alleen een boete van de eerste categorie. Aangelijnd: geen overtreding. -/
example :
    art6_1_regime (.art2_57_lid1 [] H2.voorbeeldHond) = .apv ⟨0, 1⟩ ∧
    art6_1_regime (.art2_57_lid1 [] { H2.voorbeeldHond with aangelijnd := true }) = .geen := by
  decide +kernel

/-- Bespieden met een instrument is verboden (2:53), maar 6:1 stelt er geen straf op. -/
example :
    let s : H2.Art2_53_Situatie :=
      { verblijf := .gebouw H1.voorbeeldSchuur, bespiedtMetInstrument := true }
    H2.art2_53_overtreding s = true ∧ art6_1_regime (.art2_53 s) = .geen := by decide +kernel

/-- Huisvuil verbranden is strafbaar volgens lid 1; in een waterwingebied geldt 5:34 niet. -/
example :
    let afval : Wetgeving.WetMilieubeheer.Voorwerp := { ontdoet := true, uitHuishouden := true }
    art6_1_regime (.art5_34_lid1 { brandstof := afval }) = .apv art6_1_lid1_maximum ∧
    art6_1_regime (.art5_34_lid1 { brandstof := afval, grondwatergebied := some .waterwingebied }) =
      .geen := by decide +kernel

/-- Bier drinken in een aangewezen gebied (2:48): 6:1 noemt twee maxima. Buiten de gebieden is er geen
overtreding. -/
example :
    let s : H2.Art2_48_Situatie :=
      { leeftijd := 30, plaats := H1.voorbeeldPlantsoen, gebied := some .spijkenisseCentrum
        dag := voorbeelddag.nr, drank := { promille := 50 }, gebruikt := true }
    art6_1_regime (.art2_48 s) = .dubbeleMaxima art6_1_lid1_maximum art6_1_lid2_maximum ∧
    art6_1_regime (.art2_48 { s with gebied := none }) = .geen := by decide +kernel

/-- Een vervallen artikel levert geen straf op, ook al noemt lid 1 het. -/
example : art6_1_regimeVan { art := ⟨5, 26, .geen⟩ } = .geen := by decide +kernel

end Wetgeving.APVNissewaard2020.H6
