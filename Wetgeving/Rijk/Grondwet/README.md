# Grondwet

BWBR0001840, toestand van 2023-02-22, [brontekst](https://wetten.overheid.nl/BWBR0001840/2024-02-09).

Elk geldend artikel met een norm heeft een regel. Wat de tekst openlaat of tegenspreekt, staat in [BEVINDINGEN.md](BEVINDINGEN.md).

## Indeling

| Bestand | Artikelen | Inhoud |
|---|---|---|
| `H01/Grondslag.lean` | | wie mag regelen of beperken: `Grondslag`, `Wetsterm` en `Opdracht` |
| `H01/Gelijkheid.lean` | 1–5 | gelijke behandeling, Nederlanderschap, openbare dienst, petitie |
| `H01/Grondrechten.lean` | 6–9, 11, 12 | godsdienst, uitingsvrijheid, vereniging, betoging, lichaam, huisrecht |
| `H01/Persoon.lean` | 10, 13–15 | privacy, communicatiegeheim, onteigening, vrijheidsontneming |
| `H01/Proces.lean` | 16–18 | strafbaarheid, toegang tot de rechter, rechtsbijstand |
| `H01/SocialeGrondrechten.lean` | 19–23 | arbeid, bestaanszekerheid, milieu, gezondheid, onderwijs |
| `H02/Erfopvolging.lean` | 24–31 | troonopvolging, met de volgorde van 2024 |
| `H02/KoninklijkGezag.lean` | 32–41, 49, 60 | eden, regentschap, uitkeringen, koninklijk huis |
| `H02/Ministers.lean` | 42–48 | regering, ministerraad, ondertekening |
| `H03/Samenstelling.lean` | 51–64 | zetels, kiesrecht, onverenigbaarheden, ontbinding |
| `H03/Werkwijze.lean` | 65–72 | quorum, meerderheden, inlichtingen, enquête (en 129 lid 6) |
| `H04/Colleges.lean` | 73–80, 117, 118 lid 1 | Raad van State, Rekenkamer, ombudsman, benoeming en ontslag |
| `H05/Wetgeving.lean` | 81–89 | de weg van voorstel naar wet |
| `H05/Buitenland.lean` | 90–100, 120 | verdragen, toetsing, oorlog, krijgsmacht |
| `H05/Bestuur.lean` | 103–107, 109–111 | uitzonderingstoestand, belasting, begroting, codificatie |
| `H06/Rechtspraak.lean` | 112 lid 1 | berechting door de rechterlijke macht |
| `H06/RechterlijkeMacht.lean` | 112–116, 118, 119, 121, 122 | straf en beroep, ambtsmisdrijven, openbaarheid, gratie |
| `H07/Decentraal.lean` | 123–136 | provincies, gemeenten, Caribisch Nederland, waterschappen |
| `H08/Herziening.lean` | 137–142 | grondwetswijziging in twee lezingen |
| `Additioneel/AdditioneleArtikelen.lean` | V, IX, XIX | overgangsrecht |
| `Samenhang/Arbeid.lean` | 19 | wie arbeid verricht, en wie een arbeidsovereenkomst heeft |
| `Samenhang/Delegatie.lean` | | waar de wetgever niet mag delegeren |
| `Samenhang/Meerderheden.lean` | | waar twee derden nodig zijn, en wanneer de Eerste Kamer kan tegenhouden |
| `Samenhang/Persoonsgegevens.lean` | 10 | wat inzage en bewaren volgens de AVG van art. 10 lid 2 en 3 dekken |
| `Samenhang/Wetboeken.lean` | 107 | de vier wetboeken en de Algemene wet bestuursrecht |

## Gekozen lezingen

- **Delegatie.** "Regelen", "regels" en "regeling" laten delegatie toe, net als "krachtens". De letterlijke lezing, waarin alleen "krachtens" dat doet, staat ernaast (`Wetsterm.toegestaanLetterlijk`).
- **Drukpers.** Art. 7 lid 1 is letterlijk gemodelleerd. De verspreidingsregel uit de rechtspraak staat apart (`art7_lid1_verspreidingsregelToegestaan`).
- **Strafbepaling.** "Wettelijke strafbepaling" in art. 16 omvat ook verordeningen. In de engere lezing telt alleen de formele wet.
- **Uitgebrachte stemmen.** Alleen stemmen voor en tegen tellen; blanco stemmen niet.
- **Uitsluiting van het kiesrecht.** In art. 56 gaat het om ontzetting door de rechter (art. 54 lid 2), niet om wie als niet-ingezetene niet mag stemmen.
- **Uitsluiting van de troon.** Een wet volgens art. 29 werkt alleen tegen de genoemde persoon, niet tegen de nakomelingen.
- **Toetsingsverbod.** "Wetten" in art. 120 zijn formele wetten. Een verordening mag de rechter dus aan de Grondwet toetsen.
- **Bekendmaking.** Een wet kan in werking treden op de dag van bekendmaking zelf (art. 88 en 139).
- **Tweede lezing.** De zittingstijd van de Tweede Kamer wordt gerekend tussen twee verkiezingsdagen, niet tussen de dagen van samenkomst.

Open normen en feiten zijn invoer: of een onderscheid gerechtvaardigd is, wat een woning is, of sprake is van uitzonderlijke omstandigheden.

## Koppelingen

- Art. 104 is gekoppeld aan art. 1 lid 2 van de [AWR](../AlgemeneWetInzakeRijksbelastingen/README.md):
  rijksbelastingen in de zin van de AWR hebben de grondslag uit de eerste volzin van art. 104.

- [Wom](../WetOpenbareManifestaties/README.md) art. 1 gebruikt `art6_lid2_gebouwOfBeslotenPlaats`; Wom art. 2 is gekoppeld aan de doelen van art. 6 lid 2 en 9 lid 2 (`art2_conform_grondwet`).
- [Kieswet](../Kieswet/README.md) art. Y 4 gebruikt `art56_kanLidZijn`.
- Art. 112 lid 1 dient de [zaak over consulaire bijstand in Gaza](../../../Rechtspraak/RechtbankDenHaag/ConsulaireBijstandGazaRb2026/README.md).
- Art. 120 dient de [zaak over de dwangsom in asielzaken](../../../Rechtspraak/RechtbankDenHaag/DwangsomAsielHaarlemRb2026/README.md).

## Zonder regel

- **Algemene bepaling** ("De Grondwet waarborgt de grondrechten en de democratische rechtsstaat"): heeft geen artikelnummer en geeft geen zelfstandig toetsbare norm.
- **Art. 50** ("De Staten-Generaal vertegenwoordigen het gehele Nederlandse volk"): een beginsel zonder voorwaarde of gevolg. De uitwerking staat in art. 51 en verder.
- **Add. art. IV**: wijzigt het Statuut en hoort daar thuis.
- **Vervallen** op 9 februari 2024: art. 101, 102 en 108, en de add. art. I–III, VI–VIII, X–XVIII en XX–XXX.

## Niet uitgewerkt

- Koppel APV 6:3 aan art. 149a Gemeentewet en de Awbi (de wettelijke uitzonderingen van art. 12 lid 2 en de regels voor uitstel van het verslag). Volg waar relevant de doorwerking van art. 8 EVRM.
