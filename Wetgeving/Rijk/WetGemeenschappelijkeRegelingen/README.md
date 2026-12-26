# Wet gemeenschappelijke regelingen

BWBR0003740, toestand van 2025-02-12, [brontekst](https://wetten.overheid.nl/BWBR0003740/2025-02-12). Op 26 december 2026 is dat de geldende tekst.

Elk geldend artikel met een norm heeft een regel. Zonder regel zijn alleen art. 140 (citeertitel) en 141 (inwerkingtreding). Hoofdstuk XI (plusregio's) is vervallen. Wat in de tekst niet klopt of opvalt, staat in
[BEVINDINGEN.md](BEVINDINGEN.md).

## Hoe de acht hoofdstukken één keer zijn beschreven

De wet regelt hetzelfde acht keer: voor gemeenten (I), provincies (II), waterschappen (III), vier mengvormen (IV–VII) en Caribisch Nederland (XIa). Elke gedeelde regel staat hier één keer in `H01`, met alle artikelnummers erbij. Waar de
tekst verschilt, hangt de regel af van `Hoofdstuk`. Bij elk verschil staat een stelling met de uitkomst per hoofdstuk, zoals `heffing_tabel` en `toezicht_tabel`; zij is naast de tekst van elk hoofdstuk gelegd.

In de mengvormen beslist wie de bevoegdheden overdroeg, welk toezicht geldt. Dat staat in één regel, `Hoofdstuk.regime`.

| Bestand | Artikelen van hoofdstuk I | Inhoud |
|---|---|---|
| [`H01/Vormen.lean`](H01/Vormen.lean) | 1 lid 1, 8, 12 | wie meedoet, welk hoofdstuk geldt, welke vorm; ook voor andere wetten |
| [`H01/Treffen.lean`](H01/Treffen.lean) | 1 lid 2–5, 10–11 | ontwerp, zienswijze en toestemming van de raad; medewerking |
| [`H01/Inhoud.lean`](H01/Inhoud.lean) | 9, 10, 11a, 13, 16–19, 30 lid 2 | wat een regeling moet bevatten |
| [`H01/Bestuur.lean`](H01/Bestuur.lean) | 12–15 | algemeen en dagelijks bestuur |
| [`H01/Toezicht.lean`](H01/Toezicht.lean) | 19b, 28, 29 | wie toezicht houdt, en geschillen |
| [`H01/Verantwoording.lean`](H01/Verantwoording.lean) | 16–21 | verantwoording, verboden handelingen, vergoedingen |
| [`H01/Vergadering.lean`](H01/Vergadering.lean) | 22, 23 | vergaderen, stemmen en geheimhouden |
| [`H01/Commissies.lean`](H01/Commissies.lean) | 24–25 | commissies |
| [`H01/Bekendmaking.lean`](H01/Bekendmaking.lean) | 26 | bekendmaking, inwerkingtreding, overgangsrecht |
| [`H01/Bevoegdheden.lean`](H01/Bevoegdheden.lean) | 30–33d | belastingen, overdracht, privaatrecht, dagelijks bestuur en voorzitter |
| [`H01/Indeplaatsstelling.lean`](H01/Indeplaatsstelling.lean) | 32a–32j | taakverwaarlozing |
| [`H01/Financien.lean`](H01/Financien.lean) | 34–35 | begroting en jaarrekening |
| [`H01/Vernietiging.lean`](H01/Vernietiging.lean) | 36–39f | schorsing en vernietiging |
| [`H08/AndereDeelnemers.lean`](H08/AndereDeelnemers.lean) | 93–98 | andere rechtspersonen en het Rijk |
| [`H10/Verplicht.lean`](H10/Verplicht.lean) | 99–103f | verplichte samenwerking |
| [`H11a/Caribisch.lean`](H11a/Caribisch.lean) | 124–135 | wat alleen in Caribisch Nederland geldt |
| [`H12/Slot.lean`](H12/Slot.lean) | 136, 137, 139 | register en slotbepalingen |
| [`Samenhang/`](Samenhang) | | [Grondwet](Samenhang/Grondwet.lean), [raad en Gemeentewet](Samenhang/Gemeentewet.lean), [Provinciewet](Samenhang/Provinciewet.lean), [rechtsbescherming volgens de Awb](Samenhang/Rechtsbescherming.lean) |
| [`Scenarios/RecreatieschapVoornePutten.lean`](Scenarios/RecreatieschapVoornePutten.lean) | | de regeling van Nissewaard en Voorne aan Zee uit 2024, naast de wet gelegd |

## Koppelingen

- [Gemeentewet](../Gemeentewet/README.md): vergaderen (art. 17–32), geheimhouding (87–89), vergoedingen (96–99), verboden handelingen (15), taakverwaarlozing (124–124h), begroting (186–191) en vernietiging (268–281a). Andersom rekent de
  Gemeentewet met de vormen en hoofdstukken van deze wet, voor de rekenkamer, het onderzoek door raden samen en de belastingambtenaar.
- [Provinciewet](../Provinciewet/README.md): doet er een provincie mee (hoofdstuk II, IV, VI en VII), dan wordt voor vergaderen, geheimhouding, vergoedingen, begroting en belastingen met die wet gerekend. Wat dat voor een provincie betekent, staat in
  [`Samenhang/Provinciewet.lean`](Samenhang/Provinciewet.lean).
- [Waterschapswet](../Waterschapswet/README.md): doet er een waterschap mee (hoofdstuk III, V, VI en VII), dan wordt voor de begroting, de belastingen en de onschendbaarheid met die wet gerekend; zie ook
  [`Samenhang/Waterschapswet.lean`](Samenhang/Waterschapswet.lean).
- [Awb](../AlgemeneWetBestuursrecht/README.md): mandaat, inspraak, vernietiging en de bevoegde rechter. [Bekendmakingswet](../Bekendmakingswet/README.md): in welk blad. [Wet open overheid](../WetOpenOverheid/README.md): de belangen
  voor geheimhouding. [Kieswet](../Kieswet/README.md): vervallenverklaring. [Grondwet](../Grondwet/README.md): art. 112 en 134–136.
- [Burgerlijk Wetboek](../BurgerlijkWetboek/README.md) art. 1:16: een ambtenaar van de burgerlijke stand kan bij een samenwerkingsverband met rechtspersoonlijkheid in dienst zijn.
- Nog niet uitgewerkte bepalingen staan als `vereist` bij de regel; `lake exe wetgeving nodig WetGemeenschappelijkeRegelingen` toont ze. Het zijn vooral de twee wetten voor Bonaire, Sint Eustatius en Saba.

## Gekozen lezingen

- **Stemmen met meervoudig stemrecht.** De opkomst telt in leden, de meerderheid in uitgebrachte stemmen. De wet zegt dat niet; zie `Stemming.aangenomen`.
- **"Getroffen of mede getroffen door de vertegenwoordigende organen" (lid 2).** Letterlijk gelezen: "en" in hoofdstuk IV, "of" in V, VI en VII.
- **Leden van buiten in het dagelijks bestuur (art. 14 lid 3).** Voor de vraag of het dagelijks bestuur de meerderheid van het algemeen bestuur vormt, tellen alleen bestuurders die in beide zitten.
- **Acht weken voor een zienswijze.** Zij lopen ook in de andere hoofdstukken vanaf de ontvangst.
- **Afvalstoffenheffing.** Zij telt niet als "recht krachtens een bijzondere wet", omdat art. 30 haar daarnaast noemt.
- **Reglementen van waterschappen.** Doen er alleen waterschappen mee, dan komen de regels over vergaderen en vergoeden uit hun reglementen (art. 50a). Die staan niet in Lean; `anderVoordeelMag` geeft dan `none`.

## Overgangsrecht

Uitgewerkt. De wijziging van 1 juli 2022 (Stb. 2022, 18, art. V) gaf tot 1 juli 2024 om bestaande regelingen aan te passen; zie `overgang_voorbij`. De overgangsregels van 2015 (Stb. 2014, 306, art. VIII–XI) liepen na een jaar af.

## Komt eraan

Op 1 januari 2027 kan het algemeen bestuur in bijzondere omstandigheden digitaal vergaderen (Stb. 2026, 409 en 475). `magElektronisch` rekent daar al mee; de nieuwe tekst van art. 22 bevat een fout, zie de bevindingen.

## Wat ontbreekt

- De nadere regels op grond van art. 21, 32j, 45b, 133 lid 3 en 136 lid 3 zijn niet opgezocht.
- Welke van de twee beslissers van art. 129 lid 1 voorgaat, is niet beslist.
- Over het overgangsrecht van vóór 2015 staat hier niets.
