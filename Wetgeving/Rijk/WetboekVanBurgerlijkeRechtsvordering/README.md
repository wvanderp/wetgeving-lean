# Wetboek van Burgerlijke Rechtsvordering

BWBR0001827, toestand van 2026-07-14, [brontekst](https://wetten.overheid.nl/BWBR0001827/2026-07-14).

Hoe verloopt een burgerlijke zaak? Uitgewerkt is wanneer een feit vaststaat, wie moet getuigen, wie stukken moet geven, hoe je tegen een vonnis
opkomt en hoe een dwangsom werkt.

## Uitgewerkt

| Bestand | Artikelen | Onderwerp |
|---|---|---|
| [Boek1/Uitspraak](Boek1/Uitspraak.lean) | 29a | mondelinge uitspraak |
| [Boek1/Verzet](Boek1/Verzet.lean) | 143, 145 | verzet tegen een verstekvonnis |
| [Boek1/Bewijs](Boek1/Bewijs.lean) | 149–152, 156–161a (niet 156a) | vaststaande feiten, bewijslast, akten, strafvonnis |
| [Boek1/Getuigen](Boek1/Getuigen.lean) | 163–165, 170–181, 184 | getuigen, verschoningsrecht, dwang, het verhoor |
| [Boek1/Inzage](Boek1/Inzage.lean) | 194–196, 200 | inzage in gegevens, voorlopig bewijs |
| [Boek1/KortGeding](Boek1/KortGeding.lean) | 254 lid 1, 257 | kort geding |
| [Boek1/Rechtsmiddelen](Boek1/Rechtsmiddelen.lean) | 332–335, 337, 339 lid 1–3, 340, 398–400, 401b lid 1, 402 lid 1 en 2 | hoger beroep en cassatie |
| [Boek2/Dwangsom](Boek2/Dwangsom.lean) | 611a–611h | de dwangsom |
| [Boek3/BuitenlandseBeslissing](Boek3/BuitenlandseBeslissing.lean) | 986 lid 2–4 | de stukken bij een buitenlandse beslissing: afschrift, uitvoerbaarheid, legalisatie, vertaling en aanvulling |

Een paar uitkomsten:

- Een oom moet getuigen in de zaak van zijn neef, maar hoeft geen vraag te beantwoorden die een van hen aan een strafzaak helpt (`art165_derdeGraad`).
- Een partij die als getuige zwijgt, wordt niet gegijzeld, maar kan de zaak wel verliezen (`art164_partijZwijgt`).
- Een getypte schuldbekentenis van een particulier bindt de rechter niet, een notariële wel (`art158_schuldbekentenis`).
- Een verstekvonnis dat alleen in de brievenbus lag, laat de verzettermijn niet beginnen (`art143_brievenbus`).
- Een hoge dwangsom opent geen hoger beroep (`art611h_kleineZaak`).
- Zolang de uitspraak niet is betekend, wordt er geen dwangsom verbeurd (`art611a_betekening`).

De regels over kort geding en termijnen zijn ook gebruikt in [het hoger beroep over consulaire bijstand in
Gaza](../../../Rechtspraak/GerechtshofDenHaag/ConsulaireBijstandGazaHof2026/README.md).

## Verhouding tot andere wetten

- [Algemene wet bestuursrecht](../AlgemeneWetBestuursrecht/Samenhang/Rechtsvordering.lean): welke regels over getuigen en dwangsom de bestuursrechter leent, en
  wat het uitmaakt dat hij de rest weglaat.
- [Wet open overheid](Samenhang/WetOpenOverheid.lean): alleen een overheid die geen partij is, kan inzage weigeren met een beroep op de Woo (art. 194 lid 3).
- [AVG](Samenhang/AVG.lean): inzage in de eigen persoonsgegevens loopt via art. 15 AVG (art. 194 lid 4).
- [Wetboek van Strafvordering](Samenhang/WetboekVanStrafvordering.lean): de eed vanaf zestien jaar, in beide soorten zaken.
- [Gemeentewet](../Gemeentewet/Samenhang/Rechtsvordering.lean): over het raadsdebat hoeft niemand te getuigen, over het collegeberaad wel.
- [Boek 1 BW](../BurgerlijkWetboek/Samenhang/OpheffingEnBeslag.lean): wat een echtgenoot kan doen die opheffing van de gemeenschap verzoekt (art. 768).
- [Algemene wet bestuursrecht](../AlgemeneWetBestuursrecht/Samenhang/UitspraakInnen.lean): de uitspraak van de bestuursrechter als executoriale titel (art. 430).
- [Burgerlijk Wetboek](../BurgerlijkWetboek/README.md): de akte van de burgerlijke stand (art. 1:22), het verzet over registergoederen (art. 3:29 en 3:301) en de verklaring over een buitenlandse
  akte (art. 1:26d) rekenen met art. 157, 143 en 986.

## Interpretatiekeuzes

- **Verzet na tenuitvoerlegging, art. 143 lid 3.** De termijn "vangt aan op de dag waarop" het vonnis is uitgevoerd; die dag telt dus mee, anders dan bij lid 2 ("na").
  De termijn is hier altijd vier weken, omdat lid 2 de acht weken alleen aan de betekening of de daad koppelt. In de andere lezing geldt ook hier acht weken voor
  wie alleen in het buitenland woont.
- **Gijzeling, art. 173.** Alleen van wie moet verklaren. Dat staat er niet met zoveel woorden, maar volgt uit "totdat hij aan zijn verplichting zal hebben voldaan".
- **Rechter in de woonplaats bij ziekte, art. 175.** Deze weg staat ook open voor een partij; de uitzondering van art. 174 lid 2 geldt alleen voor afstand.
- **Schorsing van de verjaring, art. 611g.** De geschorste dagen worden bij de zes maanden opgeteld.
- **Hoger beroep tegen een klein vonnis.** Art. 332 lid 1 "tenzij de wet anders bepaalt" is niet uitgewerkt.

## Niet uitgewerkt

- Van de artikelen hierboven: 164 lid 1, 170 lid 2, 174–176 over de procedure, 177 lid 1, 179 lid 2–4, 180 lid 4 en 6, 339 lid 4 en 5, 402 lid 3, 401b lid 2, 611f lid 2 en 611i. Of een verdrag of
  verordening iets anders bepaalt over een getuige in het buitenland (art. 176), is invoer.
- Art. 341 en 403: de termijn voor erfgenamen. Daarvoor is art. 4:185 Burgerlijk Wetboek nodig.
- Al het andere, zoals de dagvaarding, de verzoekschriftprocedure, beslag en executie, scheiding en arbitrage. Andere regelingen verwijzen vooral naar executie en beslag
  (art. 433–551) en familiezaken (art. 798–827).
