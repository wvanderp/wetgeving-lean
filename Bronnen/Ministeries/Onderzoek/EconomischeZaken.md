# Onderzoek: Economische Zaken, 1937 en 1945–1946

> Verslag van één zoektocht op 27 december 2026. Wat er daarna mee is gedaan, staat in [NOG_UIT_TE_ZOEKEN.md](../NOG_UIT_TE_ZOEKEN.md).

Stand van 27 december 2026. Gezocht in Delpher (Staatscourant en kranten), de Kamerstukken 1814–1995, officielebekendmakingen.nl en het Basiswettenbestand.
De krantentekst en Kamerstukken zijn automatisch herkende tekst.

## Gevonden

### 1937: Stb. 1937, 141

Besluit van 9 juli 1937, in werking op 15 juli 1937. De [Staatscourant van 13 juli 1937](https://resolver.kb.nl/resolve?urn=MMKB08:000182195:mpeg21:a0002) noemt nummer,
titel en ingangsdag. Uitgewerkt als [vermelding](../../../Bekendmakingen/Staatsblad/VermeldingEconomischeZaken1937/README.md). De volledige tekst is niet gevonden.

Wat alleen in Kamerstukken en kranten staat (bevinding, niet in Lean):

- De zorg voor de zaken van Landbouw en Visserij ging naar Handel, Nijverheid en Scheepvaart, dat Economische Zaken ging heten. De rentambten gingen naar Financiën.
- De volkshuisvesting ging van Sociale Zaken naar Binnenlandsche Zaken.
- De binnenscheepvaart ging van Handel, Nijverheid en Scheepvaart naar Waterstaat (onderdeel V van het besluit).

Bronnen: het [wetsontwerp over de gevolgen](https://zoek.officielebekendmakingen.nl/0000067661) met [memorie van toelichting](https://zoek.officielebekendmakingen.nl/0000067663),
de [nota van 9 maart 1938](https://zoek.officielebekendmakingen.nl/0000067665) (volkshuisvesting, landbouw) en een
[krant van 15 juli 1937](https://resolver.kb.nl/resolve?urn=ddd:010017306:mpeg21:a0004), die de inhoud uit het Staatsblad weergeeft.

De wet over de gevolgen is van 24 maart 1938. De Staatscourant van [14 april](https://resolver.kb.nl/resolve?urn=MMKB08:000168481:mpeg21:a0002) en
[26 april 1938](https://resolver.kb.nl/resolve?urn=MMKB08:000168487:mpeg21:a0002) noemt haar titel; het Staatsbladnummer is daar onleesbaar herkend
(800 en 617, mogelijk twee wetten). De aangenomen tekst is niet gelezen.

### 1945: Stb. F 113

Besluit van 23 juni 1945, "houdende instelling, wijziging en opheffing van ministerieele Departementen", uitgegeven op 23 juni 1945
([Staatscourant van 24 juli 1945](https://resolver.kb.nl/resolve?urn=MMKB08:000182310:mpeg21:a0002)). De titel noemt geen departement, dus er is niets in Lean gezet.

Dat dit besluit Handel en Nijverheid instelde, is **niet bewezen**. Aanwijzing: op [22 juni 1945](https://resolver.kb.nl/resolve?urn=MMKB08:000182291:mpeg21:a0003) tekent nog de
Minister van Handel, Nijverheid en Landbouw; later in 1945 is er het Departement van Handel en Nijverheid.

### 1946: Stb. G 186

Besluit van 18 juli 1946, "houdende opheffing en wijziging in de taakverdeeling van eenige ministerieele departementen", uitgegeven op 26 juli 1946
([Staatscourant](https://resolver.kb.nl/resolve?urn=MMKB08:000167068:mpeg21:a0002)). Ook deze titel noemt geen departement; er is niets in Lean gezet.

Wat het deed, staat in kranten en Kamerstukken (bevinding). Met ingang van 3 juli 1946:

- Algemeene Oorlogvoering van het Koninkrijk en Scheepvaart opgeheven;
- Verkeer en Energie wordt Verkeer;
- Handel en Nijverheid wordt Economische Zaken;
- PTT van Binnenlandsche Zaken naar Verkeer; scheepvaart naar Verkeer;
- mijnwezen en energievoorziening naar Economische Zaken (onder VII).

Bronnen: [krant van 27 juli 1946](https://resolver.kb.nl/resolve?urn=ABCDDD:010936755:mpeg21:a0008), [krant van 26 juli 1946](https://resolver.kb.nl/resolve?urn=ddd:010884931:mpeg21:a0016),
nota's van wijzigingen bij de begroting 1946 voor [Handel en Nijverheid](https://zoek.officielebekendmakingen.nl/0000077456) en
[Verkeer en Energie](https://zoek.officielebekendmakingen.nl/0000077447). Die nota's noemen datum en nummer.

## Niet gevonden

- **De tekst van Stb. 1937, 141, F 113 en G 186.** Gezocht: Staatscourant op datum, titel, nummer en woorden uit de inhoud (1937; 1945–1947); latere
  stukken die het nummer of de datum aanhalen (Delpher, officielebekendmakingen.nl, Kamerstukken); het Basiswettenbestand op titel (1937 en 1946).
- **Een stuk in Staatsblad of Staatscourant dat zegt wat F 113 of G 186 deed.** Dezelfde routes. Een Kamerbesluit over veerdiensten
  ([1950](https://zoek.officielebekendmakingen.nl/0000083181)) haalt F 113 en F 151 aan, zonder de inhoud.
- **Hoe Economische Zaken tussen 1937 en 1945 Handel, Nijverheid en Landbouw werd.** Niet gezocht.

Niet bekeken: gescande Staatsbladen bij Google Books, HathiTrust en archive.org.

## Voor de gedeelde bestanden

- `Basis/Ministerie.lean`: nieuwe naam `handelNijverheidScheepvaart`, "Handel, Nijverheid en Scheepvaart".
- `Bronnen/Ministeries/H01/Geschiedenis.lean`: importeer en zet `VermeldingEconomischeZaken1937.besluit` in `besluiten` op zijn plaats naar datum (15 juli 1937).
- `Bewijzen.lean`: `herkomst_openEinden` verandert. Voor Economische Zaken (en wat daaruit volgt) komt Handel, Nijverheid en Scheepvaart als open einde.
- **Let op:** de stamboom trekt dan een rechte lijn van Economische Zaken nu naar de naamswijziging van 1937. De tussenstappen van 1945 en 1946 ontbreken.
  Zeg dat in de README of in een stelling.
- **Let op:** de vermelding heft Landbouw en Visserij op zonder te zeggen waar de taken heen gingen. Wil de beheerder de Kamerstukken als bron toelaten, dan is de regel
  `.taken [.landbouw] [.landbouwVisserij] (.bij .economischeZaken)`. Controleer dan ook of dit een breuk geeft met latere besluiten.
- `NOG_UIT_TE_ZOEKEN.md`: 1937 heeft nu nummer en datum (Stb. 141, 9 juli). Voeg F 113 en G 186 toe bij "Nummer bekend, tekst niet gevonden".

De volledige build, `lake exe wetgeving sync` en `controleer` moeten nog.

## Toevallig gezien, voor andere threads

Uit de rubriek "Staatsbladen" van de Staatscourant in 1945; alleen de titels gelezen.

| Datum | Staatsblad | Titel (kort) | Staatscourant |
|---|---|---|---|
| 29 maart 1945 | F 81 | Mijnwezen bij Sociale Zaken | [14 juni](https://resolver.kb.nl/resolve?urn=MMKB08:000182283:mpeg21:a0002) |
| 7 mei 1945 | F 66 | naam van Waterstaat | [8 juni](https://resolver.kb.nl/resolve?urn=MMKB08:000182282:mpeg21:a0002) |
| 16 augustus 1945 | F 151 | naam van Openbare Werken | [3 september](https://resolver.kb.nl/resolve?urn=MMKB08:000182344:mpeg21:a0002) |
| 6 september 1945 | F 167 | taken van Openbare Werken en Wederopbouw | [18 september](https://resolver.kb.nl/resolve?urn=MMKB08:000182360:mpeg21:a0003) |
| 6 oktober 1945 | F 218 | naam van Voedselvoorziening, Landbouw en Visscherij | [22 oktober](https://resolver.kb.nl/resolve?urn=MMKB08:000182401:mpeg21:a0002) |

Over 1931, 1933 en 1935 is niets gezien.
