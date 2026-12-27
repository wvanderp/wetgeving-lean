# Onderzoek: Defensie, Oorlog en Marine

> Verslag van één zoektocht op 27 december 2026. Wat er daarna mee is gedaan, staat in [NOG_UIT_TE_ZOEKEN.md](../NOG_UIT_TE_ZOEKEN.md).

Stand van 27 december 2026. De volledige build moet nog. De vier `Besluit.lean`-bestanden zijn los gecontroleerd met `lean`, met bestaande namen op de plaats van
de twee nieuwe. De `Bekendmaking.lean`-bestanden zijn niet gecontroleerd.

## Gevonden en uitgewerkt

| Werkt vanaf | Map | Bron | Soort |
|---|---|---|---|
| 1 september 1928 | `Staatsblad/InstellingDefensie1920` | [Stb. 1920, 759](https://resolver.kb.nl/resolve?urn=MMKB08:000179145:mpeg21:a0003) | volledige tekst |
| 27 juli 1941 | `Staatscourant/VermeldingOorlog1941` | [Stcrt. 21 november 1945](https://resolver.kb.nl/resolve?urn=MMKB08:000182441:mpeg21:a0003) | vermelding |
| 10 augustus 1840 | `Staatscourant/VermeldingMarineKolonien1840` | [Stcrt. 23 juli 1840](https://resolver.kb.nl/resolve?urn=ddd:010066478:mpeg21:a0001) | bericht, nummer uit het besluit van 1841 |
| 1 januari 1842 | `Staatscourant/InstellingMarine1841` | [Stcrt. 27 oktober 1841](https://resolver.kb.nl/resolve?urn=ddd:010066978:mpeg21:a0001) | volledige tekst |

Het besluit van 1928 is dus een besluit van **27 september 1920**. Het wachtte bijna acht jaar op de wet over de gevolgen (20 februari 1928, Stb. 38). De dag
kwam met het besluit van 11 juni 1928 (Stb. 1928, 202). De Staatscourant geeft daarvan alleen de titel; de tekst staat in een
[krant](https://resolver.kb.nl/resolve?urn=ddd:010011609:mpeg21:a0012). De dag zelf staat in de Staatscourant van 13 augustus 1928
([KB 10 augustus 1928 nr. 17](https://resolver.kb.nl/resolve?urn=MMKB08:000180385:mpeg21:a0002)).

## Bevindingen: wel gezien, niet in Lean

| Wanneer | Wat | Waarom niet in Lean |
|---|---|---|
| 27 juli 1941 | Defensie gesplitst in Oorlog en Marine ([Kamerstuk](https://zoek.officielebekendmakingen.nl/0000268715), [communiqué](https://resolver.kb.nl/resolve?urn=ddd:010400914:mpeg21:a0023)) | voor Marine en voor het einde van Defensie geen stuk in Staatsblad of Staatscourant met datum en nummer |
| 25 november 1947 en later | de minister van Oorlog is tevens minister van Marine; bij KB van 12 oktober 1956 heet hij Minister voor Defensie ([Kamerstuk](https://zoek.officielebekendmakingen.nl/0000268715)) | ambten, niet de departementen; besluiten niet gezocht |
| 1814 | secretaris van staat voor de marine, commissaris-generaal van oorlog ([Stcrt. 9 april 1814](https://resolver.kb.nl/resolve?urn=ddd:000023395:mpeg21:a0001)) | bericht zonder nummer |
| 1815 | minister voor de Marine; Oorlog houdt een commissaris-generaal ([Stcrt. 20 september 1815](https://resolver.kb.nl/resolve?urn=ddd:000023185:mpeg21:a0001)) | bericht zonder nummer |
| april 1825 | de minister van Nationale Nijverheid en Koloniën neemt de Marine over en heet minister van Marine en Koloniën ([Stcrt. 11 april 1825](https://resolver.kb.nl/resolve?urn=ddd:010048530:mpeg21:a0001)) | bericht zonder nummer |
| 1 januari 1830 | zee- en landmacht onder prins Frederik, met een directeur-generaal voor Marine en een voor Oorlog ([besluit van 25 december 1829](https://resolver.kb.nl/resolve?urn=ddd:010053858:mpeg21:a0001), volledig afgedrukt) | verdeelt het beheer; stelt geen departement in en heft er geen op |
| 1 januari 1830 | Koloniën gaat met Waterstaat en Nationale Nijverheid in één ministerie ([Stcrt. 30 december 1829](https://resolver.kb.nl/resolve?urn=ddd:010053856:mpeg21:a0001)) | bericht zonder nummer |

## Niet gevonden

- **Besluit nr. 1 van 27 juli 1941** en zijn tegenhanger voor Marine. Gezocht in Delpher, Staatscourant en kranten, juli–december 1941 en 1944–1950, op
  "27 Juli 1941", "Departement van Oorlog", "Departement van Marine", "samenstelling" en "instelling"; in de Kamerstukken op dezelfde woorden.
- **De teksten van 1814, 1815, 1825 en de nummers daarvan.** Voor 1814–1815 alleen enkele zoekvragen op woorden in de Staatscourant; dit is niet uitgeput. Het
  oprichten van de eerste departementen in december 1813 is niet gezocht.
- **Wanneer de directeuren-generaal van Oorlog en Marine weer minister werden.** In april 1843 heet Oorlog nog directeur-generaal
  ([Stcrt. 29 april 1843](https://resolver.kb.nl/resolve?urn=ddd:010088568:mpeg21:a0001)). Gezocht in de Staatscourant van 1842 tot 1844 op "Minister van
  Oorlog", "Minister van Marine", "titel" en "Directeur-Generaal".

## Voor de gedeelde bestanden

**Namen** (`Basis/Ministerie.lean`): `Ministerie.marineKolonien` ("Marine en Koloniën") en `Ministerie.kolonien` ("Koloniën"). Zonder die twee geven de
bestanden van 1840 en 1841 een fout.

**`besluiten`** (`H01/Geschiedenis.lean`), op volgorde van werking:
`VermeldingMarineKolonien1840`, `InstellingMarine1841` (vóór 1862); `InstellingDefensie1920` (1 september 1928); `VermeldingOorlog1941` (27 juli 1941).

**Stellingen** (`H01/Bewijzen.lean`), niet uitgeprobeerd:
- `defensie1912_nooitIngegaan` klopt niet meer: Defensie bestaat vanaf 1 september 1928. De stelling moet zeggen dat het besluit van 1912 niet werkte en dat
  Defensie pas op 1 september 1928 begint (op 31 augustus 1928 nog niet).
- Het besluit van 1941 stelt alleen Oorlog in. In Lean blijft Defensie daarom naast Oorlog bestaan, en komt Marine niet terug. Dat gat hoort bij naam in een
  stelling en in `BEVINDINGEN.md`.
- `defensie_uitOorlogEnMarine` en `herkomst_openEinden` moeten opnieuw worden nagelopen. Na 1928 volgt `Stand.volg` voor `.marine` de opvolging naar
  Defensie, omdat geen gelezen besluit Marine opnieuw instelt. Controleer wat de samenvoeging van 1959 dan doet.

**`NOG_UIT_TE_ZOEKEN.md`**: 1928 is gevonden. 1941 half (Oorlog). Vóór 1912 zijn 1840 en 1841 gevonden; 1813–1830 en 1842–1843 staan hierboven.
