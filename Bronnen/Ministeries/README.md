# Geschiedenis van de ministeries

Welke ministeries zijn uit welke ontstaan, en wie kreeg welke taak? Het antwoord volgt hier uit de besluiten zelf. De
[stamboom](STAMBOOM.md) en de [gegevens](ministeries.json) worden uit Lean gemaakt.

## Hoe het werkt

1. We nemen aan dat de twaalf ministeries van december 2026 bestaan (`ministeriesNu` in [Geschiedenis.lean](H01/Geschiedenis.lean)).
2. Elk gelezen besluit heeft een eigen map in [Bekendmakingen](../../Bekendmakingen/README.md), onder het Staatsblad of de Staatscourant.
3. `Stand.na` speelt de besluiten af van oud naar nieuw. `Herkomst.van` loopt vanaf een ministerie van nu terug. Het rekenwerk staat in
   [Basis/Ministerie.lean](../../Basis/Ministerie.lean).
4. [Bewijzen.lean](H01/Bewijzen.lean) bewijst wat daaruit volgt, en noemt elk gat.

Er staan 122 besluiten in, van 1862 tot 2026. Een taak is wat een besluit met zoveel woorden overdraagt; taken uit de wetten zelf staan er nog niet in.

## Hoe ver elk ministerie terug te volgen is

| Ministerie nu | Oudste gelezen stap | Oorsprong nog niet gevonden van |
|---|---|---|
| Algemene Zaken | ingesteld in 1947 | geen |
| Binnenlandse Zaken en Koninkrijksrelaties | 1956 | Binnenlandse Zaken |
| Buitenlandse Zaken | 1862, opname van de Rooms-Katholieke Eeredienst | Buitenlandse Zaken en die eredienst |
| Defensie | samengevoegd in 1959 | Oorlog en Marine |
| Economische Zaken en Klimaat | 2003, via Landbouw | Economische Zaken; Landbouw, Natuurbeheer en Visserij |
| Financiën | geen | Financiën |
| Infrastructuur en Waterstaat | 1956, via Volkshuisvesting | Verkeer en Waterstaat; Wederopbouw en Volkshuisvesting |
| Justitie en Veiligheid | 1862, opname van de Hervormde en andere Eerediensten | Justitie en die erediensten |
| Landbouw, Visserij, Voedselzekerheid en Natuur | 2003 | Economische Zaken; Landbouw, Natuurbeheer en Visserij |
| Onderwijs, Cultuur en Wetenschap | ingesteld in 1918, afgesplitst van Binnenlandse Zaken | Binnenlandse Zaken |
| Sociale Zaken en Werkgelegenheid | geen | Sociale Zaken en Werkgelegenheid |
| Volksgezondheid, Welzijn en Sport | geen | Volksgezondheid, Welzijn en Sport |

`herkomst_openEinden` bewijst de laatste kolom. De besluiten van 1877 tot 1982 over Arbeid, Landbouw, Waterstaat en Sociale Zaken staan er ook in,
maar sluiten nog niet aan op nu. Wat er per ministerie nog moet gebeuren, staat in [NOG_UIT_TE_ZOEKEN.md](NOG_UIT_TE_ZOEKEN.md).

## Bronnen

- Staatscourant en Staatsblad, voor zover digitaal op officielebekendmakingen.nl: gezocht op titel en deels op tekst. Een besluit met een andere titel kan ontbreken.
- Basiswettenbestand, voor besluiten die daar in de geldende tekst staan.
- Staatscourant van vóór 1950: Delpher. Tot ongeveer 1919 drukte zij Staatsbladbesluiten volledig af, daarna vooral de titel. De tekst is automatisch
  herkend en kan leesfouten bevatten. De zoektocht was niet volledig.
- Staten-Generaal Digitaal, alleen om te weten welk besluit er moet zijn: de Kamerstukken noemen datum en nummer, maar drukken het besluit niet af.
- Het [Actorenregister](https://actorenregister.nationaalarchief.nl) van het Nationaal Archief is alleen gebruikt om te weten wat er moet zijn. Wat alleen
  daar staat, is een [bevinding](BEVINDINGEN.md) en geen besluit in Lean.

## Gekozen lezingen

- Een ministerie is een naam. Of twee namen hetzelfde ministerie zijn, volgt uit de besluiten.
- Noemt een besluit geen ingangsdatum, dan telt de dag van ondertekening. Zie de [bevindingen](BEVINDINGEN.md).
- Terugwerkende kracht telt mee: de stand op een dag is die van nu gezien, niet wat men toen wist.
- Een taak die een andere minister dan het hoofd van een ministerie kreeg, staat bij het ministerie dat het besluit noemt. Noemt het er geen, dan staat zij
  bij die minister (`LosseMinister`).

## Een besluit toevoegen

Maak een map in `Bekendmakingen/Staatsblad/` of `Bekendmakingen/Staatscourant/`, zet het besluit op zijn plaats in `besluiten` en draai
`lake exe wetgeving ministeries --bijwerk`. Vult het een gat, dan mislukken de bewijzen die dat gat noemen; maak daar de lijst korter.
