/-!
# Hoofdstuk 6 — hulpdata: de artikellijst van de APV

De lijst bevat alle artikelvermeldingen uit de vastgelegde CVDR639813 versie 9, met de
status uit `bron/artikelen.json` en de aanwezige lidnummers uit de XML. Bij 4:2 is het gedrukte nummer ‘3.3.’
als lid 3 opgenomen. Artikelen zonder genummerde leden krijgen een lege lijst.
-/

namespace Wetgeving.APVNissewaard2020.H6

/-- Letter-achtervoegsel van een artikelnummer (`2:10a`, `4:6f`). -/
inductive Suffix where
  | geen | a | b | c | d | e | f | g | h | i
  deriving DecidableEq, Repr

/-- Een artikelnummer `hoofdstuk:nummer[letter]`, bijvoorbeeld `⟨2, 38, .a⟩` voor 2:38a. -/
structure ArtId where
  hoofdstuk : Nat
  nummer : Nat
  suffix : Suffix := .geen
  deriving Repr

/-- Vergelijking met `Nat.beq`. De kernel rekent die direct uit, wat de controles over de hele lijst snel
maakt. -/
def ArtId.gelijk (a b : ArtId) : Bool :=
  Nat.beq a.nummer b.nummer &&
    (Nat.beq a.hoofdstuk b.hoofdstuk && Nat.beq a.suffix.ctorIdx b.suffix.ctorIdx)

theorem ArtId.gelijk_iff (a b : ArtId) : a.gelijk b = true ↔ a = b := by
  obtain ⟨h, n, s⟩ := a
  obtain ⟨h', n', s'⟩ := b
  simp only [ArtId.gelijk, Bool.and_eq_true, Nat.beq_eq, ArtId.mk.injEq]
  constructor
  · rintro ⟨rfl, rfl, hs⟩
    exact ⟨rfl, rfl, by cases s <;> cases s' <;> first | rfl | exact absurd hs (by decide)⟩
  · rintro ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩

instance : DecidableEq ArtId := fun a b => decidable_of_iff _ (ArtId.gelijk_iff a b)

/-- Status van een artikel in de geldende tekst (versie 9). -/
inductive Status where
  | geldend
  | vervallen
  | gereserveerd
  deriving DecidableEq, Repr

/-- Een artikel in de bron: nummer, status en aanwezige lidnummers. -/
structure ArtikelInfo where
  id : ArtId
  status : Status
  leden : List Nat
  deriving DecidableEq, Repr

/-- Alle artikelen van de APV Nissewaard 2020 (versie 9), in volgorde van de tekst.
De commentaren vermelden het nummer en de titel uit de extractie. -/
def artikelen : List ArtikelInfo := [
  ⟨⟨1, 1, .geen⟩, .geldend, []⟩, -- 1:1 Definities
  ⟨⟨1, 2, .geen⟩, .geldend, [1, 2, 3]⟩, -- 1:2 Beslistermijn
  ⟨⟨1, 3, .geen⟩, .vervallen, []⟩, -- 1:3 Indiening aanvraag (vervallen)
  ⟨⟨1, 4, .geen⟩, .geldend, [1, 2, 3]⟩, -- 1:4 Voorschriften en beperkingen
  ⟨⟨1, 5, .geen⟩, .geldend, [1, 2]⟩, -- 1:5 Persoonlijk karakter van vergunning of ontheffing
  ⟨⟨1, 6, .geen⟩, .geldend, [1, 2]⟩, -- 1:6 Intrekking of wijziging van vergunning of ontheffing
  ⟨⟨1, 7, .geen⟩, .geldend, [1, 2]⟩, -- 1:7 Termijnen
  ⟨⟨1, 8, .geen⟩, .geldend, [1, 2]⟩, -- 1:8 Weigeringsgronden
  ⟨⟨2, 1, .geen⟩, .geldend, [1, 2]⟩, -- 2:1 Samenscholing en ongeregeldheden
  ⟨⟨2, 2, .geen⟩, .vervallen, []⟩, -- 2:2 (vervallen)
  ⟨⟨2, 3, .geen⟩, .geldend, [1, 2, 3, 4, 5]⟩, -- 2:3 Kennisgeving betogingen op openbare plaatsen
  ⟨⟨2, 4, .geen⟩, .vervallen, []⟩, -- 2:4
  ⟨⟨2, 5, .geen⟩, .vervallen, []⟩, -- 2:5
  ⟨⟨2, 6, .geen⟩, .geldend, [1, 2, 3]⟩, -- 2:6 Beperking verspreiden geschreven of gedrukte stukken of afbeeldingen
  ⟨⟨2, 7, .geen⟩, .vervallen, []⟩, -- 2:7
  ⟨⟨2, 8, .geen⟩, .vervallen, []⟩, -- 2:8
  ⟨⟨2, 9, .geen⟩, .geldend, [1, 2]⟩, -- 2:9 Vertoningen op openbare plaatsen
  ⟨⟨2, 10, .geen⟩, .geldend, [1, 2, 3, 4, 5, 6, 7, 8]⟩, -- 2:10 Voorwerpen op of aan een openbare plaats
  ⟨⟨2, 10, .a⟩, .vervallen, []⟩, -- 2:10a Afbakeningsbepalingen en uitzonderingen
  ⟨⟨2, 10, .b⟩, .vervallen, []⟩, -- 2:10b Vrij te stellen categorieën
  ⟨⟨2, 11, .geen⟩, .geldend, [1, 2, 3]⟩, -- 2:11 (Omgevings-)vergunning voor het aanleggen, beschadigen en veranderen van een weg
  ⟨⟨2, 12, .geen⟩, .geldend, [1, 2, 3]⟩, -- 2:12 Maken, veranderen van een uitweg
  ⟨⟨2, 13, .geen⟩, .vervallen, []⟩, -- 2:13
  ⟨⟨2, 14, .geen⟩, .geldend, [1, 2, 3]⟩, -- 2:14 Winkelwagentjes
  ⟨⟨2, 15, .geen⟩, .geldend, []⟩, -- 2:15 Hinderlijke beplanting of gevaarlijk voorwerp
  ⟨⟨2, 16, .geen⟩, .geldend, []⟩, -- 2:16 Openen straatkolken en dergelijke
  ⟨⟨2, 17, .geen⟩, .geldend, [1, 2]⟩, -- 2:17 Kelderingangen en dergelijke
  ⟨⟨2, 18, .geen⟩, .vervallen, []⟩, -- 2:18 Rookverbod in bossen en natuurterreinen
  ⟨⟨2, 19, .geen⟩, .geldend, [1, 2, 3]⟩, -- 2:19 Gevaarlijk of hinderlijk voorwerp
  ⟨⟨2, 19, .a⟩, .vervallen, []⟩, -- 2:19a Gevaarlijke voorwerpen
  ⟨⟨2, 20, .geen⟩, .vervallen, []⟩, -- 2:20 Vallende voorwerpen
  ⟨⟨2, 21, .geen⟩, .geldend, [1, 2]⟩, -- 2:21 Voorzieningen voor verkeer en verlichting
  ⟨⟨2, 22, .geen⟩, .vervallen, []⟩, -- 2:22 Objecten onder hoogspanningslijn
  ⟨⟨2, 23, .geen⟩, .geldend, [1, 2]⟩, -- 2:23 Veiligheid op het ijs
  ⟨⟨2, 24, .geen⟩, .geldend, [1, 2, 3, 4]⟩, -- 2:24 Definities
  ⟨⟨2, 25, .geen⟩, .geldend, [1, 2, 3, 4, 5, 6, 7, 8, 9]⟩, -- 2:25 Evenementen
  ⟨⟨2, 26, .geen⟩, .geldend, []⟩, -- 2:26 Ordeverstoring
  ⟨⟨2, 27, .geen⟩, .geldend, [1, 2, 3, 4]⟩, -- 2:27 Definities
  ⟨⟨2, 28, .geen⟩, .geldend, [1, 2, 3, 4]⟩, -- 2:28 Exploitatie openbare inrichting
  ⟨⟨2, 28, .a⟩, .geldend, [1, 2, 3]⟩, -- 2:28a Indieningsvereisten exploitatievergunning openbare inrichting
  ⟨⟨2, 28, .b⟩, .geldend, [1, 2]⟩, -- 2:28b Weigeringsgronden
  ⟨⟨2, 28, .c⟩, .geldend, [1, 2, 3]⟩, -- 2:28c Inhoud exploitatievergunning en aanhangsel vergunning
  ⟨⟨2, 28, .d⟩, .geldend, []⟩, -- 2:28d Eisen aan exploitant en leidinggevenden
  ⟨⟨2, 28, .e⟩, .geldend, []⟩, -- 2:28e Aanwezigheid exploitant/ leidinggevende
  ⟨⟨2, 28, .f⟩, .geldend, [1, 2, 3]⟩, -- 2:28f Wijziging aanhangsel exploitatievergunning
  ⟨⟨2, 28, .g⟩, .geldend, [1, 2]⟩, -- 2:28g Wijziging exploitatievergunning openbare inrichting
  ⟨⟨2, 28, .h⟩, .geldend, []⟩, -- 2:28h Intrekkings-, wijzigings- en schorsingsgronden
  ⟨⟨2, 28, .i⟩, .geldend, [1, 2]⟩, -- 2:28i Beëindiging en overgang exploitatie
  ⟨⟨2, 29, .geen⟩, .geldend, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩, -- 2:29 Sluitingstijden
  ⟨⟨2, 30, .geen⟩, .geldend, [1, 2]⟩, -- 2:30 Afwijking sluitingstijd; tijdelijke sluiting
  ⟨⟨2, 31, .geen⟩, .geldend, []⟩, -- 2:31 Verboden gedragingen
  ⟨⟨2, 32, .geen⟩, .geldend, []⟩, -- 2:32 Handel binnen openbare inrichtingen
  ⟨⟨2, 33, .geen⟩, .geldend, []⟩, -- 2:33 het college als bevoegd bestuursorgaan
  ⟨⟨2, 34, .a⟩, .geldend, []⟩, -- 2:34a Definities
  ⟨⟨2, 34, .b⟩, .geldend, [1, 2, 3, 4, 5, 6, 7]⟩, -- 2:34b Regulering paracommerciële rechtspersonen
  ⟨⟨2, 34, .c⟩, .geldend, []⟩, -- 2:34c Beperkingen voor horecabedrijven en slijtersbedrijven
  ⟨⟨2, 35, .geen⟩, .geldend, []⟩, -- 2:35 Definities
  ⟨⟨2, 36, .geen⟩, .geldend, []⟩, -- 2:36 Kennisgeving exploitatie
  ⟨⟨2, 36, .a⟩, .geldend, []⟩, -- 2:36a Verschaffing gegevens nachtregister
  ⟨⟨2, 37, .a⟩, .geldend, []⟩, -- 2:37a Begripsbepalingen
  ⟨⟨2, 37, .b⟩, .geldend, [1, 2, 3, 4, 5]⟩, -- 2:37b Exploitatie kamerverhuurbedrijf
  ⟨⟨2, 37, .c⟩, .geldend, []⟩, -- 2:37c Intrekking van de vergunning
  ⟨⟨2, 37, .d⟩, .geldend, []⟩, -- 2:37d Overgangsbepaling
  ⟨⟨2, 38, .geen⟩, .geldend, [1, 2, 3, 4, 5, 6]⟩, -- 2:38 Sluiting voor publiek toegankelijke gebouwen
  ⟨⟨2, 38, .a⟩, .geldend, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]⟩, -- 2:38a Tegengaan onveilig, niet leefbaar en malafide ondernemersklimaat
  ⟨⟨2, 38, .b⟩, .geldend, [1, 2]⟩, -- 2:38b Definities
  ⟨⟨2, 39, .geen⟩, .geldend, [1, 2, 3, 4]⟩, -- 2:39 Speelgelegenheden
  ⟨⟨2, 40, .geen⟩, .geldend, [1, 2]⟩, -- 2:40 Kansspelautomaten
  ⟨⟨2, 41, .geen⟩, .geldend, [1, 2, 3]⟩, -- 2:41 Betreden gesloten woning of lokaal
  ⟨⟨2, 41, .a⟩, .vervallen, []⟩, -- 2:41a
  ⟨⟨2, 42, .geen⟩, .geldend, [1, 2, 3, 4, 5, 6, 7]⟩, -- 2:42 Plakken en kladden
  ⟨⟨2, 43, .geen⟩, .geldend, [1, 2]⟩, -- 2:43 Vervoer plakgereedschap en dergelijke
  ⟨⟨2, 44, .geen⟩, .geldend, [1, 2]⟩, -- 2:44 Vervoer inbrekerswerktuigen
  ⟨⟨2, 44, .a⟩, .geldend, [1, 2]⟩, -- 2:44a Vervoer geprepareerde voorwerpen
  ⟨⟨2, 45, .geen⟩, .geldend, [1, 2]⟩, -- 2:45 Betreden van plantsoenen en dergelijke
  ⟨⟨2, 46, .geen⟩, .geldend, [1, 2]⟩, -- 2:46 Rijden over bermen en dergelijke
  ⟨⟨2, 47, .geen⟩, .geldend, [1, 2]⟩, -- 2:47 Hinderlijk gedrag op openbare plaatsen
  ⟨⟨2, 48, .geen⟩, .geldend, [1, 2]⟩, -- 2:48 Verboden drankgebruik
  ⟨⟨2, 48, .a⟩, .geldend, [1, 2, 3]⟩, -- 2:48a Verboden lachgasgebruik
  ⟨⟨2, 49, .geen⟩, .geldend, [1, 2]⟩, -- 2:49 Verboden gedrag bij of in gebouwen
  ⟨⟨2, 50, .geen⟩, .geldend, []⟩, -- 2:50 Hinderlijk gedrag in voor het publiek toegankelijke ruimten
  ⟨⟨2, 50, .a⟩, .geldend, [1, 2, 3]⟩, -- 2:50a Messen en andere voorwerpen als wapen
  ⟨⟨2, 51, .geen⟩, .geldend, []⟩, -- 2:51 Neerzetten van fietsen of bromfietsen
  ⟨⟨2, 52, .geen⟩, .geldend, []⟩, -- 2:52 Overlast van fiets of bromfiets op markt en kermisterrein en dergelijke
  ⟨⟨2, 53, .geen⟩, .geldend, [1, 2]⟩, -- 2:53 Bespieden van personen
  ⟨⟨2, 54, .geen⟩, .vervallen, []⟩, -- 2:54
  ⟨⟨2, 55, .geen⟩, .vervallen, []⟩, -- 2:55
  ⟨⟨2, 56, .geen⟩, .vervallen, []⟩, -- 2:56
  ⟨⟨2, 57, .geen⟩, .geldend, [1, 2, 3]⟩, -- 2:57 Loslopende honden
  ⟨⟨2, 58, .geen⟩, .geldend, [1, 2, 3]⟩, -- 2:58 Verontreiniging door honden
  ⟨⟨2, 59, .geen⟩, .geldend, [1, 2, 3, 4]⟩, -- 2:59 Gevaarlijke honden
  ⟨⟨2, 60, .geen⟩, .geldend, [1, 2]⟩, -- 2:60 Houden of voeren van hinderlijke of schadelijke dieren
  ⟨⟨2, 61, .geen⟩, .vervallen, []⟩, -- 2:61
  ⟨⟨2, 62, .geen⟩, .geldend, []⟩, -- 2:62 Loslopend vee
  ⟨⟨2, 63, .geen⟩, .geldend, []⟩, -- 2:63 Duiven
  ⟨⟨2, 64, .geen⟩, .geldend, [1, 2, 3, 4, 5, 6]⟩, -- 2:64 Bijen
  ⟨⟨2, 65, .geen⟩, .geldend, []⟩, -- 2:65 Bedelarij
  ⟨⟨2, 66, .geen⟩, .geldend, []⟩, -- 2:66 Definitie
  ⟨⟨2, 67, .geen⟩, .geldend, [1, 2, 3]⟩, -- 2:67 Verplichtingen met betrekking tot het verkoopregister
  ⟨⟨2, 68, .geen⟩, .geldend, []⟩, -- 2:68 Voorschriften als bedoeld in artikel 437ter van het Wetboek van Strafrecht
  ⟨⟨2, 69, .geen⟩, .vervallen, []⟩, -- 2:69
  ⟨⟨2, 70, .geen⟩, .vervallen, []⟩, -- 2:70
  ⟨⟨2, 71, .geen⟩, .vervallen, []⟩, -- 2:71
  ⟨⟨2, 72, .geen⟩, .vervallen, []⟩, -- 2:72
  ⟨⟨2, 73, .geen⟩, .vervallen, []⟩, -- 2:73
  ⟨⟨2, 73, .a⟩, .geldend, [1, 2, 3, 4, 5]⟩, -- 2:73a Carbidschieten
  ⟨⟨2, 73, .b⟩, .geldend, [1, 2, 3]⟩, -- 2:73b Vervoeren of bij zich hebben van carbid of soortgelijke stoffen
  ⟨⟨2, 74, .geen⟩, .geldend, []⟩, -- 2:74 Drugshandel op straat
  ⟨⟨2, 74, .a⟩, .geldend, []⟩, -- 2:74a Openlijk drugsgebruik
  ⟨⟨2, 74, .b⟩, .geldend, [1, 2, 3]⟩, -- 2:74b Verzamelingen van personen in verband met drugs
  ⟨⟨2, 74, .c⟩, .geldend, [1, 2, 3]⟩, -- 2:74c verblijfsverbod drugsdealers.
  ⟨⟨2, 75, .geen⟩, .geldend, []⟩, -- 2:75 Bestuurlijke ophouding
  ⟨⟨2, 76, .geen⟩, .geldend, []⟩, -- 2:76 Veiligheidsrisicogebieden
  ⟨⟨2, 77, .geen⟩, .geldend, [1, 2]⟩, -- 2:77 Cameratoezicht op openbare plaatsen
  ⟨⟨2, 78, .geen⟩, .geldend, [1, 2, 3, 4, 5, 6]⟩, -- 2:78 Gebiedsontzeggingen
  ⟨⟨2, 79, .geen⟩, .geldend, [1, 2, 3, 4, 5]⟩, -- 2:79 Gedragsaanwijzing bij woonoverlast
  ⟨⟨3, 1, .geen⟩, .geldend, []⟩, -- 3:1 Afbakening
  ⟨⟨3, 2, .geen⟩, .geldend, []⟩, -- 3:2 Definities
  ⟨⟨3, 2, .a⟩, .geldend, []⟩, -- 3:2a Nadere regels
  ⟨⟨3, 3, .geen⟩, .geldend, [1, 2, 3, 4, 5, 6, 7, 8]⟩, -- 3:3 Vergunning
  ⟨⟨3, 4, .geen⟩, .geldend, []⟩, -- 3:4 Concentratie seksinrichtingen
  ⟨⟨3, 5, .geen⟩, .geldend, [1, 2, 3]⟩, -- 3:5 Maximum aantal vergunningen
  ⟨⟨3, 6, .geen⟩, .geldend, [1, 2, 3, 4]⟩, -- 3:6 Aanvraag
  ⟨⟨3, 7, .geen⟩, .geldend, [1, 2, 3, 4, 5]⟩, -- 3:7 Weigeringsgronden
  ⟨⟨3, 8, .geen⟩, .geldend, [1, 2]⟩, -- 3:8 Eisen met betrekking tot de vergunning
  ⟨⟨3, 8, .a⟩, .geldend, [1, 2, 3, 4, 5, 6]⟩, -- 3:8a Sluiten van een seksinrichting
  ⟨⟨3, 9, .geen⟩, .geldend, [1, 2]⟩, -- 3:9 Intrekkingsgronden
  ⟨⟨3, 10, .geen⟩, .geldend, []⟩, -- 3:10 Melding gewijzigde omstandigheden
  ⟨⟨3, 11, .geen⟩, .geldend, [1, 2]⟩, -- 3:11 Verlenging vergunning
  ⟨⟨3, 12, .geen⟩, .geldend, [1, 2, 3]⟩, -- 3:12 Sluitingstijden seksinrichtingen; aanwezigheid; toegang
  ⟨⟨3, 13, .geen⟩, .geldend, []⟩, -- 3:13 Adverteren
  ⟨⟨3, 14, .geen⟩, .geldend, [1, 2]⟩, -- 3:14 Leeftijd en verblijfstitel prostituees
  ⟨⟨3, 15, .geen⟩, .geldend, [1, 2, 3, 4, 5, 6]⟩, -- 3:15 Bedrijfsplan
  ⟨⟨3, 16, .geen⟩, .gereserveerd, []⟩, -- 3:16 Minimale verhuurperiode werkruimte
  ⟨⟨3, 17, .geen⟩, .geldend, [1, 2]⟩, -- 3:17 Verdere verplichtingen van de exploitant en beheerder prostitutiebedrijf
  ⟨⟨3, 18, .geen⟩, .geldend, []⟩, -- 3:18 Raamprostitutie
  ⟨⟨3, 19, .geen⟩, .geldend, []⟩, -- 3:19 Straatprostitutie
  ⟨⟨3, 20, .geen⟩, .geldend, []⟩, -- 3:20 Handhaving straatprostitutie
  ⟨⟨3, 21, .geen⟩, .geldend, [1, 2, 3]⟩, -- 3:21 Verbodsbepalingen klanten
  ⟨⟨3, 22, .geen⟩, .geldend, [1, 2]⟩, -- 3:22 Tentoonstellen, aanbieden en aanbrengen van erotisch – pornografische goederen, afbeeldingen en dergelijke
  ⟨⟨4, 1, .geen⟩, .geldend, []⟩, -- 4:1 Definities
  ⟨⟨4, 2, .geen⟩, .geldend, [1, 2, 3, 4, 5, 6, 7]⟩, -- 4:2 Aanwijzing collectieve festiviteiten
  ⟨⟨4, 3, .geen⟩, .geldend, [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]⟩, -- 4:3 Melding incidentele activiteiten
  ⟨⟨4, 4, .geen⟩, .vervallen, []⟩, -- 4:4 Verboden incidentele festiviteiten
  ⟨⟨4, 5, .geen⟩, .geldend, [1, 2, 3, 5]⟩, -- 4:5 Onversterkte muziek
  ⟨⟨4, 6, .geen⟩, .geldend, [1, 2, 3]⟩, -- 4:6 Overige geluidhinder
  ⟨⟨4, 6, .a⟩, .geldend, [1, 2]⟩, -- 4:6a (Geluid)hinder door dieren
  ⟨⟨4, 6, .b⟩, .geldend, [1, 2]⟩, -- 4:6b (Geluid)hinder door bromfietsen en dergelijke
  ⟨⟨4, 6, .c⟩, .geldend, [1, 2]⟩, -- 4:6c (Geluid)hinder door vrachtauto’s
  ⟨⟨4, 7, .geen⟩, .geldend, []⟩, -- 4:7 Straatvegen
  ⟨⟨4, 8, .geen⟩, .geldend, []⟩, -- 4:8 Natuurlijke behoefte doen
  ⟨⟨4, 9, .geen⟩, .geldend, []⟩, -- 4:9 Toestand van sloten en andere wateren en niet openbare riolen en putten buiten gebouwen
  ⟨⟨4, 9, .a⟩, .geldend, []⟩, -- 4:9a bestrijding groep en verspreiding planten
  ⟨⟨4, 9, .b⟩, .geldend, [1, 2, 3]⟩, -- 4:9b Verbod oplaten ballonnen
  ⟨⟨4, 10, .geen⟩, .geldend, [1, 2, 3]⟩, -- 4:10 Definities
  ⟨⟨4, 11, .geen⟩, .geldend, [1, 2, 3, 4]⟩, -- 4:11 Kappen houtopstand
  ⟨⟨4, 12, .geen⟩, .vervallen, []⟩, -- 4:12 Vergunning van rechtswege
  ⟨⟨4, 13, .geen⟩, .geldend, [1, 2, 3]⟩, -- 4:13 Opslag voertuigen, vaartuigen, mest, afvalstoffen en dergelijke
  ⟨⟨4, 14, .geen⟩, .vervallen, []⟩, -- 4:14 Stankoverlast door gebruik van meststoffen
  ⟨⟨4, 15, .geen⟩, .geldend, [1, 2]⟩, -- 4:15 Verbod hinderlijke of gevaarlijke reclame
  ⟨⟨4, 16, .geen⟩, .vervallen, []⟩, -- 4:16 Vergunningsplicht lichtreclame
  ⟨⟨4, 17, .geen⟩, .geldend, []⟩, -- 4:17 Definitie
  ⟨⟨4, 18, .geen⟩, .geldend, [1, 2, 3, 4]⟩, -- 4:18 Recreatief nachtverblijf buiten kampeerterreinen
  ⟨⟨4, 19, .geen⟩, .geldend, [1, 2]⟩, -- 4:19 Aanwijzing kampeerplaatsen
  ⟨⟨5, 1, .geen⟩, .vervallen, []⟩, -- 5:1 Definities
  ⟨⟨5, 2, .geen⟩, .geldend, [1, 2, 3, 4, 5]⟩, -- 5:2 Voertuigen van autobedrijf en dergelijke
  ⟨⟨5, 3, .geen⟩, .geldend, [1, 2, 3]⟩, -- 5:3 Te koop aanbieden van voertuigen
  ⟨⟨5, 4, .geen⟩, .geldend, []⟩, -- 5:4 Defecte voertuigen
  ⟨⟨5, 5, .geen⟩, .geldend, [1, 2]⟩, -- 5:5 Voertuigwrakken
  ⟨⟨5, 5, .a⟩, .geldend, [1, 2, 3]⟩, -- 5:5a Weesvoertuigen
  ⟨⟨5, 6, .geen⟩, .geldend, [1, 2, 3, 4]⟩, -- 5:6 Kampeermiddelen en andere vaartuigen
  ⟨⟨5, 7, .geen⟩, .geldend, [1, 2, 3]⟩, -- 5:7 Reclamevoertuigen
  ⟨⟨5, 8, .geen⟩, .geldend, [1, 2, 3, 4, 5]⟩, -- 5:8 Grote voertuigen
  ⟨⟨5, 8, .a⟩, .geldend, []⟩, -- 5:8a Verboden te slapen in grote voertuigen
  ⟨⟨5, 9, .geen⟩, .geldend, [1, 2]⟩, -- 5:9 Uitzichtbelemmerende voertuigen
  ⟨⟨5, 10, .geen⟩, .geldend, [1, 2]⟩, -- 5:10 Parkeren of laten stilstaan van voertuigen anders dan op de rijbaan
  ⟨⟨5, 11, .geen⟩, .geldend, [1, 2, 3]⟩, -- 5:11 Aantasting groenvoorzieningen door voertuigen
  ⟨⟨5, 12, .geen⟩, .geldend, [1, 2]⟩, -- 5:12 Overlast van fiets of bromfiets
  ⟨⟨5, 13, .geen⟩, .geldend, [1, 2, 3, 4, 5]⟩, -- 5:13 Inzameling van geld of goederen of leden of donateur werving
  ⟨⟨5, 14, .geen⟩, .geldend, [1, 2]⟩, -- 5:14 Definitie
  ⟨⟨5, 15, .geen⟩, .geldend, [1, 2, 3]⟩, -- 5:15 Ventverbod
  ⟨⟨5, 16, .geen⟩, .vervallen, []⟩, -- 5:16
  ⟨⟨5, 17, .geen⟩, .geldend, [1, 2]⟩, -- 5:17 Definitie
  ⟨⟨5, 18, .geen⟩, .geldend, [1, 2, 3, 4, 5, 6]⟩, -- 5:18 Standplaatsvergunning en weigeringsgronden
  ⟨⟨5, 18, .a⟩, .vervallen, []⟩, -- 5:18a
  ⟨⟨5, 19, .geen⟩, .geldend, []⟩, -- 5:19 Toestemming rechthebbende
  ⟨⟨5, 20, .geen⟩, .geldend, [1, 2]⟩, -- 5:20 Afbakeningsbepalingen
  ⟨⟨5, 21, .geen⟩, .vervallen, []⟩, -- 5:21
  ⟨⟨5, 22, .geen⟩, .geldend, [1, 2]⟩, -- 5:22 Definitie
  ⟨⟨5, 23, .geen⟩, .geldend, [1, 2, 3]⟩, -- 5:23 Organiseren van een snuffelmarkt
  ⟨⟨5, 24, .geen⟩, .geldend, [1, 2, 3, 4]⟩, -- 5:24 Voorwerpen op, in of boven openbaar water
  ⟨⟨5, 25, .geen⟩, .geldend, [1, 2, 3, 4, 5]⟩, -- 5:25 Ligplaats vaartuigen
  ⟨⟨5, 26, .geen⟩, .vervallen, []⟩, -- 5:26
  ⟨⟨5, 27, .geen⟩, .vervallen, []⟩, -- 5:27
  ⟨⟨5, 28, .geen⟩, .geldend, [1, 2]⟩, -- 5:28 Beschadigen van waterstaatswerken
  ⟨⟨5, 29, .geen⟩, .geldend, []⟩, -- 5:29 Reddingsmiddelen
  ⟨⟨5, 30, .geen⟩, .geldend, [1, 2]⟩, -- 5:30 Veiligheid op het water
  ⟨⟨5, 31, .geen⟩, .geldend, [1, 2]⟩, -- 5:31 Overlast van vaartuigen
  ⟨⟨5, 31, .a⟩, .vervallen, []⟩, -- 5:31a
  ⟨⟨5, 32, .geen⟩, .geldend, [1, 2, 3]⟩, -- 5:32 Crossterreinen
  ⟨⟨5, 33, .geen⟩, .geldend, [1, 2, 3, 4, 5]⟩, -- 5:33 Beperking verkeer in natuurgebieden
  ⟨⟨5, 34, .geen⟩, .geldend, [1, 2, 3, 4, 5]⟩, -- 5:34 Verbod afvalstoffen te verbranden buiten inrichtingen of anderszins vuur te stoken
  ⟨⟨5, 35, .geen⟩, .geldend, []⟩, -- 5:35 Definitie
  ⟨⟨5, 36, .geen⟩, .geldend, [1, 2, 3, 4]⟩, -- 5:36 Verboden plaatsen
  ⟨⟨5, 37, .geen⟩, .geldend, []⟩, -- 5:37 Hinder of overlast
  ⟨⟨6, 1, .geen⟩, .geldend, [1, 2, 3]⟩, -- 6:1 Strafbepaling
  ⟨⟨6, 2, .geen⟩, .geldend, [1, 2]⟩, -- 6:2 Toezichthouders
  ⟨⟨6, 3, .geen⟩, .geldend, []⟩, -- 6:3 Binnentreden woningen
  ⟨⟨6, 4, .geen⟩, .geldend, []⟩, -- 6:4 Intrekking oude verordening
  ⟨⟨6, 5, .geen⟩, .geldend, [1, 2, 3, 4, 5, 6, 7, 8, 9]⟩, -- 6:5 Overgangsbepaling
  ⟨⟨6, 6, .geen⟩, .geldend, []⟩, -- 6:6 Inwerkingtreding
  ⟨⟨6, 7, .geen⟩, .geldend, []⟩, -- 6:7 Citeertitel
]

/-- Het artikel bestaat (in welke status dan ook) in de tekst. -/
def bestaat (a : ArtId) : Bool := artikelen.any (·.id == a)

/-- Het artikel bestaat en is geldend. -/
def geldend (a : ArtId) : Bool := artikelen.any (fun x => x.id == a && x.status == .geldend)

/-- Het artikel staat in de tekst als vervallen of gereserveerd. -/
def nietGeldend (a : ArtId) : Bool := artikelen.any (fun x => x.id == a && x.status != .geldend)

/-- Hoe vaak het nummer in de tekst voorkomt (normaal 1). -/
def aantalKeer (a : ArtId) : Nat := (artikelen.filter (·.id == a)).length

/-- Het artikel bestaat, is geldend en heeft (ten minste) lid `l`. -/
def heeftLid (a : ArtId) (l : Nat) : Bool :=
  artikelen.any (fun x => x.id == a && x.status == .geldend && x.leden.contains l)

/-- De artikelen van één hoofdstuk. -/
def vanHoofdstuk (h : Nat) : List ArtikelInfo := artikelen.filter (·.id.hoofdstuk == h)

/-! ## Sanity checks op de data -/

theorem artikelen_aantal : artikelen.length = 212 := by decide +kernel
example : (vanHoofdstuk 6).length = 7 := by decide +kernel
example : heeftLid ⟨4, 5, .geen⟩ 4 = false ∧ heeftLid ⟨4, 5, .geen⟩ 5 = true := by decide +kernel
/-- **In elk artikel zijn de leden doorgenummerd, op één na**: 4:5 springt van lid 3 naar lid 5. -/
theorem artikelen_ledenDoorgenummerd :
    (artikelen.filter fun x => x.leden != (List.range x.leden.length).map (· + 1)) = [⟨⟨4, 5, .geen⟩, .geldend, [1, 2, 3, 5]⟩] := by
  decide +kernel

/-- Elk nummer komt precies één keer voor, sinds 19 december 2026 ook 2:38a. -/
theorem artikelen_uniek : artikelen.all (fun x => aantalKeer x.id == 1) = true := by decide +kernel

end Wetgeving.APVNissewaard2020.H6
