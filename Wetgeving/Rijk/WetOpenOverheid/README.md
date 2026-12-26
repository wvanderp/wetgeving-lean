# Wet open overheid

BWBR0045754, toestand van 2026-08-15, [brontekst](https://wetten.overheid.nl/BWBR0045754/2026-08-15).

Welke informatie van de overheid is openbaar, hoe vraag je haar op, en wanneer krijg je haar? De kern is `Passage.moetOpenbaar`: die rekent per
passage uit of een verzoek moet worden ingewilligd. Andere wetten rekenen daarmee.

## Uitgewerkt

| Bestand | Artikelen | Onderwerp |
|---|---|---|
| [H02/Reikwijdte](H02/Reikwijdte.lean) | 1.1, 2.1, 2.2, 2.4, 4.5 | welke organen, welke stukken, in welke vorm |
| [H03/Actief](H03/Actief.lean) | 3.1, 3.3–3.3b, 8.9, 10.2–10.3 | openbaar uit eigen beweging, wat al geldt, overgang |
| [H04/Verzoek](H04/Verzoek.lean) | 4.1–4.2, 4.3, 4.4 lid 6, 4.6, 8.5 | het verzoek, doorsturen, misbruik, op papier |
| [H04/Termijn](H04/Termijn.lean) | 4.2a, 4.4, 8.2, 8.4 | beslistermijn, dag van verstrekking, te laat |
| [H05/Uitzonderingen](H05/Uitzonderingen.lean) | 5.1, 5.3 | de gronden om te weigeren |
| [H05/Openbaarheid](H05/Openbaarheid.lean) | 3.4, 5.2, 5.4, 5.4a | beleidsopvattingen, en de uitkomst per passage |
| [H05/EigenVerstrekking](H05/EigenVerstrekking.lean) | 5.5–5.7, 8.1 | informatie voor één persoon, en de straf |
| [H07/Adviescollege](H07/Adviescollege.lean) | 6.1, 7.1–7.5, 10.2f | klachten en de bezwaartermijn |
| [H08/Bijlage](H08/Bijlage.lean) | 8.6, 8.8 en bijlage | kosten, en welke bepalingen voorgaan |

Een paar uitkomsten:

- Gegevens over uitstoot kunnen op geen enkele grond van art. 5.1 worden geweigerd (`art5_1_emissies`).
- Op de gronden van art. 5.1 lid 1 valt bij gewone informatie niets af te wegen, op die van lid 2 en 5 wel (`art5_1_lid1_absoluut`, `art5_1_lid2_5_relatief`).
- Een ambtenaar komt nooit zonder instemming met naam en mening naar buiten (`art5_2_naamAlleenMetInstemming`).
- Wie openbaarmaking wil tegenhouden, heeft aan bezwaar niet genoeg: de informatie komt eerder vrij dan de bezwaartermijn afloopt
  (`art4_4_lid5_bezwaarTeLaat`).
- Een te late overheid betaalt pas een dwangsom als de rechter die oplegt (`art8_2_alleenViaRechter`).

Scenario: [een omwonende vraagt de uitstoot van een fabriek op](Scenarios/VraagtUitstootVanFabriek.lean).

## Verhouding tot andere wetten

- [Algemene wet bestuursrecht](../AlgemeneWetBestuursrecht/Samenhang/WetOpenOverheid.lean): wat geheim mag blijven voor een adviseur, bij een ontwerpbesluit, in
  bezwaar, voor de rechter en bij de ombudsman. De termijnen van de Woo rekenen met de Awb.
- [Gemeentewet](../Gemeentewet/H05a/Geheimhouding.lean): geheimhouding steunt op een belang van art. 5.1 lid 1 of 2.
- [Grondwet](Samenhang/Grondwet.lean): art. 80 en 110.
- [Wet op de inlichtingen- en veiligheidsdiensten 2017](../WetInlichtingenEnVeiligheidsdiensten2017/Samenhang/WetOpenOverheid.lean): de Woo geldt daar niet; de eigen
  regeling is gelijk voor gewone informatie en strenger voor milieu-informatie.
- [Wetboek van Burgerlijke Rechtsvordering](../WetboekVanBurgerlijkeRechtsvordering/Samenhang/WetOpenOverheid.lean): inzage in een civiele zaak, bij een overheid die
  geen partij is.
- [Wet op de rechterlijke organisatie](../WetOpDeRechterlijkeOrganisatie/H02/Klachten.lean): het jaarverslag over klachten.

## Interpretatiekeuzes

- **Uitstoot en ernstige schade, art. 5.1 lid 6 en 7.** Lid 6 geldt niet voor uitstootgegevens. De letterlijke lezing staat in `art5_1_lid7_letterlijk`.
- **Beleidsopvattingen over het milieu, art. 5.2 lid 4.** Weegt openbaarheid zwaarder, dan moet de opvatting zonder namen worden gegeven. Het lid zegt "kan";
  in de andere lezing blijft er een keuze.
- **Vijf jaar, art. 5.3.** Gemeten op de dag van de beslissing. De wet noemt geen dag.
- **Vaag verzoek, art. 4.1 lid 6.** Buiten behandeling laten kan alleen als het bestuursorgaan zelf op tijd om precisering vroeg en hielp.
- **Klacht bij het adviescollege, art. 7.3 lid 2.** De dag van het bericht telt weer mee voor de bezwaartermijn, zoals bij art. 7:10 lid 2 Awb.
- **Zwaarwegend belang, art. 3.4.** Het artikel wijkt alleen af van art. 5.1 en 5.2. Geldt een bepaling uit de bijlage, dan beslist die.

De memorie van toelichting en rechtspraak zijn voor deze keuzes niet geraadpleegd.

## Niet uitgewerkt

- De inhoud van de onderdelen van art. 3.3 die nog niet gelden; de geconsolideerde tekst geeft die niet.
- Art. 2.5 (uitgangspunt), 3.5 (begroting), 4.7 (contactpersoon), 6.2 (meerjarenplan), 7.1 lid 3 en 4, 7.2 behalve lid 4, 8.7, 8.9 lid 2: opdrachten zonder toetsbare regel.
- Art. 9.1–9.74, 10.1, 10.2d en 10.2g: wijziging en intrekking. Art. 10.2c (DNB en AFM, tijdelijk) en 10.4 (naam).
- De tijdelijke regelingen op grond van art. 10.2 zijn niet opgezocht. Vanaf wanneer een plicht geldt, is daar invoer.
- Van de bijlage staat de tekst in Lean, maar niet per artikel een koppeling.
- Wat milieu-informatie is (art. 19.1a Wet milieubeheer) en wat bijzondere persoonsgegevens zijn (Uitvoeringswet AVG), is invoer.
- Belangenafwegingen zijn open normen en dus invoer.

Dit model is niet door een jurist gecontroleerd.
