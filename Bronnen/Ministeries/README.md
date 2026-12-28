# Geschiedenis van de ministeries

Welke ministeries zijn uit welke ontstaan, en wie kreeg welke taak? Het antwoord volgt hier uit de besluiten zelf. De
[stamboom](STAMBOOM.md) en de [gegevens](ministeries.json) worden uit Lean gemaakt.

## Hoe het werkt

1. We nemen aan dat de twaalf ministeries van december 2026 bestaan (`ministeriesNu` in [Geschiedenis.lean](H01/Geschiedenis.lean)).
2. Elk gelezen besluit heeft een eigen map in [Bekendmakingen](../../Bekendmakingen/README.md), onder het Staatsblad of de Staatscourant.
3. `Stand.na` speelt de besluiten af van oud naar nieuw. `Herkomst.van` loopt vanaf een ministerie van nu terug. Het rekenwerk staat in
   [Basis/Ministerie.lean](../../Basis/Ministerie.lean).
4. [Bewijzen.lean](H01/Bewijzen.lean) bewijst wat daaruit volgt, en noemt elk gat.

Er staan 149 besluiten in, van 1818 tot 2026. Een taak is wat een besluit met zoveel woorden overdraagt; taken uit de wetten zelf staan er nog niet in.

## Hoe ver elk ministerie terug te volgen is

De tabel met wat bewezen is en waar het spoor doodloopt, staat in [NOG_UIT_TE_ZOEKEN.md](NOG_UIT_TE_ZOEKEN.md). `herkomst_openEinden` bewijst waar elk spoor stopt.

## Bronnen

- Staatscourant en Staatsblad, voor zover digitaal op officielebekendmakingen.nl: gezocht op titel en deels op tekst. Een besluit met een andere titel kan ontbreken.
- Basiswettenbestand, voor besluiten die daar in de geldende tekst staan.
- Staatsblad 1813–2004: gescand in Delpher, bij de tijdschriften. Pas op 28 december 2026 gevonden en nog maar deels doorzocht.
- Staatscourant van vóór 1950: Delpher. Tot ongeveer 1919 drukte zij Staatsbladbesluiten volledig af, daarna vooral de titel. De tekst is automatisch
  herkend en kan leesfouten bevatten. De zoektocht was niet volledig.
- Staten-Generaal Digitaal, alleen om te weten welk besluit er moet zijn: de Kamerstukken noemen datum en nummer, maar drukken het besluit niet af.
- Het [Actorenregister](https://actorenregister.nationaalarchief.nl) van het Nationaal Archief is alleen gebruikt om te weten wat er moet zijn. Wat alleen
  daar staat, is een [bevinding](BEVINDINGEN.md) en geen besluit in Lean.

## Gekozen lezingen

- Een ministerie is een naam. Of twee namen hetzelfde ministerie zijn, volgt uit de besluiten.
- Verdwijnt een naam en komt zij later terug, dan stopt het spoor daar. Zo is het Economische Zaken van 2010 niet zonder meer dat van 1937.
- Tussen 1922 en 1945 is van veel besluiten alleen de titel gelezen. Noemt de titel de nieuwe naam niet, dan komt die uit een later stuk in de Staatscourant. Dat is
  onze gevolgtrekking; de README van dat besluit zegt waar de naam vandaan komt.
- Berichten in de Staatscourant zonder besluitnummer, zoals die van 1818 en 1824, tellen mee met een eigen label (`Grondslag.bericht`).
- Noemt een besluit geen ingangsdatum, dan telt de dag van ondertekening. Zie de [bevindingen](BEVINDINGEN.md).
- Terugwerkende kracht telt mee: de stand op een dag is die van nu gezien, niet wat men toen wist.
- Een taak die een andere minister dan het hoofd van een ministerie kreeg, staat bij het ministerie dat het besluit noemt. Noemt het er geen, dan staat zij
  bij die minister (`LosseMinister`).

## Een besluit toevoegen

Maak een map in `Bekendmakingen/Staatsblad/` of `Bekendmakingen/Staatscourant/`, zet het besluit op zijn plaats in `besluiten` en draai
`lake exe wetgeving ministeries --bijwerk`. Vult het een gat, dan mislukken de bewijzen die dat gat noemen; maak daar de lijst korter.
