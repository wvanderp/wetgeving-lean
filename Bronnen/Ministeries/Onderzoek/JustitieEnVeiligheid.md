# Onderzoek: Justitie en Veiligheid

> Verslag van één zoektocht op 27 december 2026. Wat er daarna mee is gedaan, staat in [NOG_UIT_TE_ZOEKEN.md](../NOG_UIT_TE_ZOEKEN.md).

Stand van 27 december 2026. De volledige build (`lake build`, `controleer`) moet nog.

## Gevonden en uitgewerkt

| Besluit | Wat | Gelezen in |
|---|---|---|
| 1 juni 1866, Stb. 85 | zaken van de Hervormde en andere Eerediensten van (volgens 1862) Justitie naar Financiën | [Staatscourant](https://resolver.kb.nl/resolve?urn=ddd:010782344:mpeg21:a0001) |
| 2 januari 1868, Stb. 1 | Departement voor die erediensten weer ingesteld per 15 januari | [Staatscourant](https://resolver.kb.nl/resolve?urn=ddd:010782376:mpeg21:a0001) |
| 29 oktober 1870, Stb. 173 | per 1871 verdeeld over Justitie, Financiën en Koloniën | [Staatscourant](https://resolver.kb.nl/resolve?urn=MMKB08:000148640:mpeg21:a0001) |

## Bevindingen (niet in Lean)

- **Opheffing 1868.** KB van 29 juli 1868, nr. 6 (Stb. 115): departement opgeheven per 1 september, beheer naar Financiën. Kranten drukken het af, onder meer de
  [Rotterdamse krant van 11 augustus](https://resolver.kb.nl/resolve?urn=ddd:010116586:mpeg21:a0004). Nummer van het KB volgens de
  [inventaris 2.07.01.03](https://www.nationaalarchief.nl/onderzoeken/archief/2.07.01.03) van het Nationaal Archief. Stb. 1870, 173 noemt datum en nummer, maar niet de inhoud. Volgens de thread Buitenlandse Zaken staat het nummer ook in [Kamerstuk 0000422142](https://zoek.officielebekendmakingen.nl/0000422142); in de herkende tekst daarvan vond ik het niet terug.
- **1843 is geen instelling.** Volgens dezelfde inventaris bestond het departement sinds 1815 (commissaris, daarna generale directie) en kreeg het hoofd bij
  KB van 18 oktober 1843, nr. 32, voor het eerst de titel van minister. Het besluit zelf is niet gezocht in het archief en niet in de Staatscourant gevonden.
  Het bericht van [20 september 1815](https://resolver.kb.nl/resolve?urn=ddd:000023185:mpeg21:a0001) noemt al de "portefeuille van Hervormde en andere Eerediensten".
- **Justitie, 1813.** Volgens de [inventaris 2.09.01](https://www.nationaalarchief.nl/onderzoeken/archief/2.09.01): besluit van 1 december 1813, nr. 26, art. 6
  (justitiewezen blijft voorlopig) en van 7 december 1813, nr. 13 (voordrachten door de eerste president van het Hooge Gerechtshof). Niet in de Staatscourant gevonden.
- **Justitie, 1814, alleen Belgische provinciën.** Besluit van 12 augustus 1814 stelt daar vier departementen in, waaronder Justitie.
  [Staatscourant van 19 augustus 1814](https://resolver.kb.nl/resolve?urn=ddd:000023524:mpeg21:a0009), overgenomen uit het Journal de la Belgique; slecht herkend.
  Niet uitgewerkt, omdat het niet het departement voor het hele land is.
- **Justitie, 1815.** KB van 16 september 1815, nr. 61 (La. H.), volgens inventaris 2.09.01. De
  [Staatscourant van 20 september](https://resolver.kb.nl/resolve?urn=ddd:000023185:mpeg21:a0001) meldt alleen dat Van Maanen minister "voor het departement Justitie" is.
  Dat is een benoeming, geen instelling.

## Niet gevonden: waar gezocht

- **Stb. 1868, 115, officiële tekst.** Delpher, Staatscourant: de nummers van augustus 1868 komen in geen zoekvraag voor. Gezocht op "eeredienst", "eerediensten",
  "koning", "29 Julij 1868 115", en op latere vermeldingen en begrotingswetten (september 1868 tot 1875). Staten-Generaal Digitaal (tekst en titel, 1868-1875):
  niets. archive.org: niets. Google Books: daglimiet bereikt, dus niet doorzocht.
- **1843.** Staatscourant, oktober 1841 tot 1844, op "eeredienst(en)" met "minister", "benoemd", "besluit", "departement"; niet elke treffer is geopend.
- **Instelling Justitie.** Staatscourant, november 1813 tot en met 1815, op "justitie" met "departement", "commissaris generaal", "secretaris van staat",
  "minister benoemd", "ingesteld"; niet elke treffer is geopend. Het papieren Staatsblad en het Nationaal Archief zijn niet geraadpleegd.

## Voor de gedeelde bestanden

- **`Basis/Ministerie.lean`.** Nieuw ministerie `kolonien` ("Koloniën"). Nieuwe taken: `eredienstHervormd` ("zaken van de Hervormde en andere
  Eerediensten"), `toezichtKerkgenootschappen` ("kerkgenootschappen volgens hoofdstuk 6 van de Grondwet"), `geldzakenEerediensten` ("geldmiddelen voor de
  kerkgenootschappen"), `eerediensteninKolonien` ("erediensten in de koloniën").
- **`besluiten`.** `OvergangHervormdeEerediensten1866` en `OvergangEerediensten1870` na de twee besluiten van 1862 en vóór `InstellingWaterstaat1877`.
  `InstellingHervormdeEerediensten1868` ertussen, maar let op: zonder Stb. 1868, 115 blijft het departement in `standNu` bestaan. Neem het pas op als dat gat
  is opgelost, of noem het gat in de stelling over wat er nu bestaat.
- **Koloniën** blijft na Stb. 1870, 173 in `standNu` staan zolang geen besluit is gelezen dat haar beëindigt. Ook dat moet in de stelling.
- **`NOG_UIT_TE_ZOEKEN.md`.** "1868: van 1 januari tot 30 augustus" wordt: besluit van 2 januari, werkend van 15 januari tot 1 september; instelling gelezen,
  opheffing (Stb. 115) niet. "1843: ... de twee ministeries van eredienst" is alleen een nieuwe titel voor het hoofd.
- **`BEVINDINGEN.md`.** De bevindingen hierboven.

## Voor Buitenlandse Zaken (Rooms-Katholieke Eeredienst)

- 1 juni 1866, Stb. 86: beheer opgedragen aan de minister van **Justitie**
  ([zelfde nummer als Stb. 85](https://resolver.kb.nl/resolve?urn=ddd:010782344:mpeg21:a0001)). Dit raakt ook de stamboom van Justitie.
- 2 januari 1868, Stb. 2: departement weer ingesteld per 15 januari ([Staatscourant](https://resolver.kb.nl/resolve?urn=ddd:010782376:mpeg21:a0001)).
- 29 juli 1868, Stb. 116: opgeheven per 1 september, beheer naar Justitie; alleen in een [krant](https://resolver.kb.nl/resolve?urn=ddd:000020882:mpeg21:a0008) gelezen.
- Stb. 1870, 173 trekt Stb. 116 in.
