# Onderzoek: Binnenlandse Zaken en Koninkrijksrelaties

> Verslag van één zoektocht op 27 december 2026. Wat er daarna mee is gedaan, staat in [NOG_UIT_TE_ZOEKEN.md](../NOG_UIT_TE_ZOEKEN.md).

Stand van 27 december 2026. **Niet gebouwd.** De vier nieuwe `H01/Besluit.lean` zijn los gecontroleerd, met de nieuwe namen vervangen door bestaande.
Met de echte namen geeft Lean nu fouten. `Bekendmaking.lean`, `lake build` en de controles moeten nog.

## Gevonden

| Besluit | Wat er is | Map |
|---|---|---|
| 25 september 1952, Stb. 480 | het besluit zelf, gelezen | [OmschrijvingBedrijfsorganisatie1952](../../../Bekendmakingen/Staatsblad/OmschrijvingBedrijfsorganisatie1952/README.md) |
| 24 november 1922, Stb. 606 | titel in de Staatscourant | [OpheffingLandbouwNijverheid1922](../../../Bekendmakingen/Staatsblad/OpheffingLandbouwNijverheid1922/README.md) |
| 8 december 1931, Stb. 501 | titel en ingangsdatum (1 mei 1932) in de Staatscourant | [NaamswijzigingEconomieArbeid1931](../../../Bekendmakingen/Staatsblad/NaamswijzigingEconomieArbeid1931/README.md) |
| 30 maart 1824, geen nummer | bericht in de Staatscourant | [OvergangOnderwijsBinnenlandseZaken1824](../../../Bekendmakingen/Staatscourant/OvergangOnderwijsBinnenlandseZaken1824/README.md) |

Stb. 1952, 480 ging niet over een ministerie maar over de taak van de Minister voor Publiekrechtelijke Bedrijfsorganisatie.

## Niet gevonden

- **De tekst van Stb. 1922, 606 en 1931, 501.** De Staatscourant drukt alleen de titels af. Gezocht in Delpher (november 1922 tot oktober 1923, december 1931
  tot juli 1932) en op officielebekendmakingen.nl op nummer en datum. Google Books, HathiTrust en archive.org zijn niet geprobeerd.
- **De ingangsdatum van 1922.** [Stb. 1922, 735](https://resolver.kb.nl/resolve?urn=MMKB08:000168292:mpeg21:a0002) stelde haar vast, maar alleen de titel is gezien.
- **De instelling van Binnenlandse Zaken, 1813-1814.** In Delpher gezocht van december 1813 tot mei 1814. Er is alleen een
  [bericht van 8 april 1814](https://resolver.kb.nl/resolve?urn=ddd:000023395:mpeg21:a0001) over de benoeming van W.F. Röell tot secretaris van staat voor de
  binnenlandsche zaken, en er zijn berichten uit december 1813 over een commissaris-generaal. Geen daarvan stelt het departement in.
- **Andere combinaties met Waterstaat en Onderwijs, 1815-1831.** In Delpher gezocht op "benaming", "voortaan", "vereenigd" en "afgescheiden" (1815-1832, deels
  tot 1842). Niet uitputtend: de herkende tekst is slecht. Hoe Binnenlandse Zaken en Waterstaat vóór 1824 ontstond en na 1824 uit elkaar ging, is niet gevonden.

Voor andere threads:

- Onderwijs, Cultuur en Wetenschap: een [bericht van 25 maart 1818](https://resolver.kb.nl/resolve?urn=ddd:010051427:mpeg21:a0001) meldt de instelling van het
  ministerie voor Onderwijs, Nationale Nijverheid en Koloniën onder Falck. De datum van het besluit is onleesbaar. Er is niets van in Lean gezet.
- Financiën: het bericht van 3 april 1824 beschrijft ook de veranderingen bij het departement der Ontvangsten.

## Voor de gedeelde bestanden

### `Basis/Ministerie.lean`

| `Ministerie` | naam |
|---|---|
| `binnenlandseZakenWaterstaat` | Binnenlandse Zaken en Waterstaat |
| `binnenlandseZakenOnderwijsWaterstaat` | Binnenlandse Zaken, Onderwijs en Waterstaat |
| `onderwijsNijverheidKolonien` | Publieke Onderwijs, Nationale Nijverheid en Koloniën |
| `nationaleNijverheidKolonien` | Nationale Nijverheid en Koloniën |
| `binnenlandseZakenLandbouw` | Binnenlandse Zaken en Landbouw |
| `arbeidHandelNijverheid` | Arbeid, Handel en Nijverheid |
| `economischeZakenArbeid` | Economische Zaken en Arbeid |

De thread van Economische Zaken heeft `economischeZakenArbeid` waarschijnlijk ook nodig (1933).

| `Taak` | naam |
|---|---|
| `productiviteit` | productiviteit van het bedrijfsleven |
| `visserij` | visserij |
| `statistiek` | statistiek |
| `werkloosheidsverzekering` | werkloosheidsverzekering |
| `arbeidsbemiddeling` | arbeidsbemiddeling |

`LosseMinister.publiekrechtelijkeBedrijfsorganisatie`: "Minister voor Publiekrechtelijke Bedrijfsorganisatie, zonder ministerie".

### `besluiten` in `Geschiedenis.lean`, met de import

- `VermeldingBinnenlandseZaken1824` vooraan.
- `OpheffingLandbouwNijverheid1922` en `NaamswijzigingEconomieArbeid1931` na `InstellingOnderwijsEnArbeid1918`, vóór `InstellingAlgemeneZaken1947`.
- `OmschrijvingBedrijfsorganisatie1952` op datum: na de besluiten van vóór 25 september 1952 en vóór `OvergangBuskruit1955`.

### `Bewijzen.lean` (verwacht, niet gecontroleerd)

- `zonderEinde`: `landbouwNijverheidHandel` en `arbeid` vervallen. Erbij komen `binnenlandseZakenOnderwijsWaterstaat`, `nationaleNijverheidKolonien` en, zolang het
  besluit van 1933 ontbreekt, `economischeZakenArbeid`.
- **`taken_bijBestaandMinisterie` gaat mislukken.** `handelEnNijverheid` en `landbouw` liggen sinds 1905 bij Landbouw, Nijverheid en Handel, dat in 1922 wordt
  opgeheven. De titel van 1922 zegt niet waar zij heen gingen.
- `taken_breuken`: erbij komt `(.landbouw, "NaamswijzigingEconomieArbeid1931")`, om dezelfde reden.
- `herkomst_openEinden` blijft gelijk. De stappen van Binnenlandse Zaken en Koninkrijksrelaties krijgen er de naamswijzigingen van 1922 en 1931 bij.

**Keuze voor wie samenvoegt.** Beide fouten verdwijnen met deze twee regels in het besluit van 1922:

```lean
.taken [.landbouw] [.landbouwNijverheidHandel] (.bij .binnenlandseZakenLandbouw),
.taken [.handelEnNijverheid] [.landbouwNijverheidHandel] (.bij .arbeidHandelNijverheid),
```

Ik heb ze niet toegevoegd, omdat de gelezen titel dit niet zegt. Het volgt wel uit de nieuwe namen, uit de titel van 1931 (Binnenlandse Zaken en Landbouw had de
landbouw) en uit het [ontwerp van de wet van 1922](https://zoek.officielebekendmakingen.nl/0000307065), dat de taken verdeelt over vijf ministers.

### `BEVINDINGEN.md` en `NOG_UIT_TE_ZOEKEN.md`

- De ingangsdatum van het besluit van 1922 ontbreekt; het telt nu vanaf 24 november 1922, waarschijnlijk was het 1 januari 1923.
- Na 1824 is van Binnenlandse Zaken, Onderwijs en Waterstaat geen einde gevonden.
- De regels van 24 november 1922 en 8 december 1931 kunnen uit "Nummer bekend, tekst niet gevonden"; de tekst zelf ontbreekt nog. De regel van 25 september 1952 kan weg.
