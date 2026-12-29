# Onderzoek: Buitenlandse Zaken

> Verslag van één zoektocht op 27 december 2026. Wat er daarna mee is gedaan, staat in [NOG_UIT_TE_ZOEKEN.md](../NOG_UIT_TE_ZOEKEN.md).

Stand van 27 december 2026. De volledige build moet nog: elk `H01/Besluit.lean` is alleen los gecontroleerd, met tijdelijk een bestaande naam op de plaats van de nieuwe. De drie
`Bekendmaking.lean` zijn niet gecontroleerd.

## Uitgewerkt

| Map | Wat | Bron |
|---|---|---|
| `Staatsblad/OvergangKatholiekeEeredienst1866` | 1 juni 1866, Stb. 86: de eredienst van Buitenlandse Zaken naar Justitie | [Staatscourant](https://resolver.kb.nl/resolve?urn=ddd:010782344:mpeg21:a0001) |
| `Staatsblad/InstellingKatholiekeEeredienst1868` | 2 januari 1868, Stb. 2: departement hersteld per 15 januari 1868 | [Staatscourant](https://resolver.kb.nl/resolve?urn=ddd:010782376:mpeg21:a0001) |
| `Staatsblad/NaamswijzigingUniezaken1949` | 24 december 1949: Uniezaken en Overzeese Rijksdelen, als vermelding | [Staatscourant](https://resolver.kb.nl/resolve?urn=MMKB08:000167697:mpeg21:a0001) |

Twee aannamen uit NOG_UIT_TE_ZOEKEN kloppen niet. De eredienst zat in 1868 niet meer bij Buitenlandse Zaken (sinds 1866 bij Justitie), en zij keerde
terug op 15 januari, niet op 1 januari. Zij verdween weer op 1 september, niet op 30 augustus.

## Bevindingen: wel gevonden, niet in Lean

- **29 juli 1868, Stb. 116**: departement Rooms-Katholieke Eeredienst opgeheven per 1 september, beheer naar Justitie. Genoemd in de
  [begroting voor 1869](https://zoek.officielebekendmakingen.nl/0000422142) (Kamerstuk) en in kranten. Stb. 115 doet hetzelfde voor de Hervormde en andere
  Erediensten, naar Financiën ([krant](https://resolver.kb.nl/resolve?urn=ddd:010116586:mpeg21:a0004)). De tekst in de Staatscourant is niet gevonden.
- **18 oktober 1843**: de directeuren van de twee departementen van eredienst heten voortaan minister.
  Alleen als [bericht](https://resolver.kb.nl/resolve?urn=ddd:010088769:mpeg21:a0001). Het departement bestond al eerder (in 1842 adverteert het).
- **16 september 1815**: baron Goubau benoemd tot directeur-generaal voor de Rooms-Katholieke Eeredienst
  ([bericht](https://resolver.kb.nl/resolve?urn=ddd:000023185:mpeg21:a0001)). Een instellingsbesluit is niet gevonden. Hetzelfde bericht noemt Van Nagell minister voor
  Buitenlandse Zaken, en draagt de Hervormde en andere Erediensten voorlopig op aan de commissaris-generaal voor Onderwijs, Kunsten en Wetenschappen (voor de thread Justitie).
- **6 december 1813**: G.K. van Hogendorp benoemd tot secretaris van staat voor de buitenlandse zaken, Van der Duyn van Maasdam neemt waar
  ([bericht](https://resolver.kb.nl/resolve?urn=ddd:010579859:mpeg21:a0005), [tweede](https://resolver.kb.nl/resolve?urn=ddd:000015768:mpeg21:a0005), dat 7 december zegt).
- **april 1814**: Van Nagell benoemd tot secretaris van staat voor de buitenlandse zaken
  ([bericht](https://resolver.kb.nl/resolve?urn=ddd:000023395:mpeg21:a0001)). Dit zijn benoemingen; het ambt bestond al vóór april 1814.
- **14 februari 1957, Stcrt. 33**: Overzeese Rijksdelen wordt Zaken Overzee. Ook de
  [memorie van toelichting](https://zoek.officielebekendmakingen.nl/0000273686) noemt het alleen. Niets toe te voegen: de wet van 1958 staat al in Lean.

## Niet gevonden

- **Instelling van Buitenlandse Zaken.** Gezocht in Delpher, alle kranten, november 1813 – april 1814 op "buitenlandsche zaken departement", "secretaris staat
  buitenlandsche" en "secretaris staat voordragten"; 1813–1815 op "departement buitenlandsche zaken organisatie". Alleen benoemingen. Het besluit van 1 december 1813
  dat het bericht van 6 december noemt (voordrachten over justitie, art. 6) is niet geopend; het kan de inrichting van het bestuur regelen.
- **Instelling van de Rooms-Katholieke Eeredienst.** Staatscourant 1815 (augustus–december) en 1840 – april 1844 op "eeredienst" met "roomsch", "departement",
  "besluit", "directeur". Niet gezocht: 1816–1839.
- **Stb. 116 van 1868.** Staatscourant juni 1868 – maart 1869 op "eeredienst opgeheven", "Staatsblad 116", "29 Julij 1868".
- **J 593 zelf.** Alleen de [titel](https://resolver.kb.nl/resolve?urn=MMKB08:000167691:mpeg21:a0001): "houdende wijziging van de naam van het Ministerie van Overzeese
  Gebiedsdelen".

## Voor de gedeelde bestanden

**Nieuwe namen** in `Basis/Ministerie.lean`:

- `Ministerie.overzeeseGebiedsdelen` => "Overzeese Gebiedsdelen";
- `Taak.eredienstRoomsKatholiek` => "de Zaken der Rooms-Katholieke Eeredienst".

**Plaats in `besluiten`:** 1866 en 1868 na `OpheffingKatholiekeEeredienst1862`; `NaamswijzigingUniezaken1949` na `InstellingAlgemeneZaken1947` en vóór 1951.

**Let op bij de eredienst:**

- De opheffing van 1862 draagt nu geen taak over (`.alles`). Voeg daar `.taken [.eredienstRoomsKatholiek] [.roomsKatholiekeEeredienst] (.bij .buitenlandseZaken)`
  vóór de opheffing toe, anders haalt 1866 een taak weg die er niet lag.
- Met 1868 erbij en zonder de opheffing van datzelfde jaar blijft het departement in het model voor altijd bestaan. Laat
  `InstellingKatholiekeEeredienst1868` uit `besluiten` tot Stb. 116 is gelezen. Het besluit van 1866 kan er wel in.
- `herkomst` van Buitenlandse Zaken en van Justitie in `Bewijzen.lean` verandert waarschijnlijk; welke stellingen precies, zegt pas de build.

**Uniezaken:** Overzeese Gebiedsdelen heeft nog geen begin. Het komt dus als nieuw open einde in de stamboom (vermoedelijk onder Koloniën, niet gezocht).

**NOG_UIT_TE_ZOEKEN:** de rij J 593 kan weg; "beide ministeries van eredienst keren terug" wordt 15 januari tot 1 september 1868, met Stb. 1 en 2 (gelezen) en
Stb. 115 en 116 (niet gelezen). Stb. 1 (Hervormde en andere Erediensten) staat in hetzelfde Staatscourantartikel als Stb. 2, voor de thread Justitie; Stb. 1866, 85
(die eredienst naar Financiën) staat bij Stb. 86, voor de threads Justitie en Financiën.
