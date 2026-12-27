# Onderzoek: Onderwijs, Cultuur en Wetenschap

> Verslag van één zoektocht op 27 december 2026. Wat er daarna mee is gedaan, staat in [NOG_UIT_TE_ZOEKEN.md](../NOG_UIT_TE_ZOEKEN.md).

Stand van 27 december 2026. Gezocht: het besluit van 22 augustus 1994, nr. 94.006521, en onderwijs van 1813 tot 1831.

## 1. 22 augustus 1994

**De tekst van het besluit zelf is niet gevonden.** De zoekvragen van de thread Volksgezondheid zijn niet herhaald.

**Wel is duidelijker dat WVC een andere naam kreeg.** Twee stukken in het Staatsblad, geen van beide met het nummer:

| Stuk | Wat het zegt |
|---|---|
| [Stb. 1995, 340](https://zoek.officielebekendmakingen.nl/stb-1995-340.html), besluit van 8 juni 1995 | vervangt het opschrift "Ministerie van Welzijn, Volksgezondheid en Cultuur" door "Ministerie van Volksgezondheid, Welzijn en Sport"; de toelichting noemt dat "de naamswijziging van het departement alsmede de overheveling van het beleidsonderdeel cultuur naar het ministerie van Onderwijs en Wetenschappen" |
| [Stb. 1995, 13](https://zoek.officielebekendmakingen.nl/stb-1995-13.html), besluit van 29 december 1994 | "Gelet op het bepaalde in Ons Besluit van 22 augustus 1994", en spreekt over "het voormalige Ministerie van Welzijn, Volksgezondheid en Cultuur" naast het Ministerie van Volksgezondheid, Welzijn en Sport |

Hiervoor is geen nieuwe map gemaakt: zonder nummer zijn het geen vermeldingen van het besluit. Voorstel: noem Stb. 1995, 340 in de README van
`VermeldingVolksgezondheid1994` (branch `ministerie-volksgezondheid`) als tweede, officiële grond voor "naamswijziging".

Gezocht op officielebekendmakingen.nl, Staatsblad en Staatscourant van augustus 1994 tot 1999, op de zinnen "naam van het Ministerie", "naamswijziging",
"thans Volksgezondheid, Welzijn en Sport", "voorheen Welzijn, Volksgezondheid en Cultuur", "nr. 94.006521", "1994, 166" en "herindeling van departementale taken".

## 2. Onderwijs van 1813 tot 1831

Gevonden op de voorpagina van de Staatscourant, gelezen op de paginascan. **Geen van de berichten noemt een nummer van het besluit of drukt het af.**

| Besluit | Bericht | Wat | Uitgewerkt |
|---|---|---|---|
| 16 september 1815 | [Stcrt. 1815, 223](https://resolver.kb.nl/resolve?urn=ddd:000023185:mpeg21:a0001) | "het Commissariaat-Generaal voor het Onderwijs en voor de Kunsten en Wetenschappen is opgedragen aan" Repelaer van Driel, voorlopig ook met de erediensten behalve de rooms-katholieke | nee: een opdracht aan een persoon, geen instelling of overdracht |
| 19 maart 1818, per 1 april | [Stcrt. 1818, 71](https://resolver.kb.nl/resolve?urn=ddd:010051427:mpeg21:a0001) | nieuw Ministerie voor het Onderwijs, de Nationale Nijverheid en de Koloniën | [InstellingOnderwijsNijverheidKolonien1818](../../../Bekendmakingen/Staatscourant/InstellingOnderwijsNijverheidKolonien1818/README.md) |
| 30 maart 1824 | [Stcrt. 1824, 81](https://resolver.kb.nl/resolve?urn=ddd:010049010:mpeg21:a0001) | onderwijs, kunsten en wetenschappen naar Binnenlandse Zaken, Onderwijs en Waterstaat; de rest heet Nationale Nijverheid en Koloniën | [OvergangOnderwijsBinnenlandseZaken1824](../../../Bekendmakingen/Staatscourant/OvergangOnderwijsBinnenlandseZaken1824/README.md) |

De opdracht laat alleen stukken met datum en nummer als vermelding toe. Deze twee hebben alleen een datum. Wie dat te zwak vindt, haalt de mappen weg en laat de
tabel als bevinding staan.

Niet gevonden of niet gezocht:

- De instelling van het Commissariaat-Generaal, en onderwijs van 1813 tot september 1815.
- Het einde ervan. Het bericht van 1818 noemt Repelaer "tot dus verre Commissaris-Generaal", maar zegt niet dat het ambt vervalt.
- Wanneer "het Onderwijs" weer uit de naam van Binnenlandse Zaken verdween (na 1824). Dat hoort bij de lijst van Binnenlandse Zaken en is hier niet gezocht.
- Doorzocht in de Staatscourant: 1815 op losse woorden en de eerste drie artikelen van de nummers van ongeveer augustus tot oktober; 1818 de eerste drie artikelen
  van eind februari tot in april; 1824 op losse woorden van maart tot mei. Staatsblad en het archief van het Nationaal Archief zijn niet geraadpleegd.

## Nuttig voor andere threads

- [Stcrt. 1815, 223](https://resolver.kb.nl/resolve?urn=ddd:000023185:mpeg21:a0001): besluit van 16 september 1815 met de ministers van Justitie, Buitenlandse Zaken,
  Marine, Binnenlandse Zaken, Financiën en Waterstaat, en het Commissariaat-Generaal van Oorlog.
- [Stcrt. 1818, 71](https://resolver.kb.nl/resolve?urn=ddd:010051427:mpeg21:a0001): Politie opgeheven, Directeur-Generaal voor de Hervormde en andere Erediensten.
- [Stcrt. 1824, 81](https://resolver.kb.nl/resolve?urn=ddd:010049010:mpeg21:a0001): Financiën en het departement der Ontvangsten.

## Voor de gedeelde bestanden

**`Basis/Ministerie.lean`**, vier nieuwe namen in `Ministerie` en `naam`:

| Constructor | Naam |
|---|---|
| `onderwijsNijverheidKolonien` | Onderwijs, Nationale Nijverheid en Koloniën |
| `nationaleNijverheidKolonien` | Nationale Nijverheid en Koloniën |
| `binnenlandseZakenWaterstaat` | Binnenlandse Zaken en Waterstaat |
| `binnenlandseZakenOnderwijsWaterstaat` | Binnenlandse Zaken, Onderwijs en Waterstaat |

Geen nieuwe taken. Stem de namen af met de thread Binnenlandse Zaken.

**`Bronnen/Ministeries/H01/Geschiedenis.lean`**: importeer de twee besluiten en zet `InstellingOnderwijsNijverheidKolonien1818.besluit` en
`OvergangOnderwijsBinnenlandseZaken1824.besluit` vooraan in `besluiten`.

**`Bronnen/Ministeries/H01/Bewijzen.lean`** (verwacht, niet nagerekend)

- `zonderEinde`: erbij `.binnenlandseZakenOnderwijsWaterstaat` en `.nationaleNijverheidKolonien`, tenzij een andere thread hun einde vindt.
- `herkomst_openEinden`, `onderwijs_tot1918` en `taken_breuken` veranderen niet.
- Het kopje "van 1862 naar nu" begint dan in 1818.
- Zolang de terugkeer naar "Binnenlandse Zaken" ontbreekt, staat onderwijs van 1824 tot 1918 bij de lange naam en sluit 1824 niet aan op de stap van 1918.

**Teksten**: de telling in `Bronnen/Ministeries/README.md` en `Bekendmakingen/README.md`; `NOG_UIT_TE_ZOEKEN.md` onder "Vóór 1862"; ADR 0025 zegt dat een
vermelding één keer voorkomt en in het Staatsblad staat, en zegt niets over een bericht zonder nummer; `ministeries.json` en `STAMBOOM.md` opnieuw maken.

## Nog te doen

De volledige build en `controleer` zijn niet gedraaid. De twee `Besluit.lean` zijn alleen gecontroleerd in een kopie met bestaande namen in plaats van de vier
nieuwe; `Bekendmaking.lean` is niet gecontroleerd.
