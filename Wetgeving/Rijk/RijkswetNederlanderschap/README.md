# Rijkswet op het Nederlanderschap

BWBR0003738, toestand van 2026-10-01, [brontekst](https://wetten.overheid.nl/BWBR0003738/2026-10-01).

Wie is Nederlander, hoe word je het en hoe raak je het kwijt?

## Uitgewerkt

- [H01/Begrippen.lean](H01/Begrippen.lean): art. 1 en 2. `Bezit` legt vast in welke perioden iemand Nederlander was. Bewezen is dat verlies niets verandert aan de dagen ervoor (`art2_lid1_geenTerugwerking`).
- [H02/VanRechtswege.lean](H02/VanRechtswege.lean): art. 3–5c en 27: geboorte, vondelingen, de derde generatie, vaststelling van het ouderschap, erkenning en adoptie. `Rechtsgang.verkrijgingsdag` rekent uit op welke dag een uitspraak iemand Nederlander maakt, ook na hoger beroep en cassatie.
- [H03/Optie.lean](H03/Optie.lean): art. 6, 6a en 26: de zeventien optiegronden (a–q), weigering, beslistermijn en kinderen.
- [H04/Naturalisatie.lean](H04/Naturalisatie.lean): art. 7–12: de verblijfstermijnen, de afwijzingsgronden en de medeverlening aan kinderen.
- [H05/Verlies.lean](H05/Verlies.lean): art. 14–16A: intrekking, verlies door meerderjarigen en minderjarigen. `art15_lid1_c_verliesdag` rekent uit wanneer iemand die buiten de Unie woont het Nederlanderschap verliest, met paspoorten en tijdelijke terugkeer. Welk document de periode stuit, zegt `art15_lid4_stuit`.
- [H06/Vaststelling.lean](H06/Vaststelling.lean) en [H07/Rechtsbescherming.lean](H07/Rechtsbescherming.lean): art. 17–20 en 22–22d.
- [Samenhang/Vreemdelingenwet.lean](Samenhang/Vreemdelingenwet.lean): het beroep tegen een intrekking gaat ook over de ongewenstverklaring, en daarmee over het verblijf.
- [Samenhang/ErkenningBuitenland.lean](Samenhang/ErkenningBuitenland.lean): een buitenlands partnerschap of een buitenlandse adoptie telt alleen als Boek 10 BW haar erkent (art. 1 lid 2 en 5b).
- [Samenhang/Grondwet.lean](Samenhang/Grondwet.lean): art. 2 lid 1 Grondwet laat de wet kiezen wie Nederlander is; geboren worden in Nederland is daarvoor niet genoeg.
- [H08/Slotbepalingen.lean](H08/Slotbepalingen.lean): art. 23–25, 28 en 29.

Gekoppeld aan de [Wet vaststellingsprocedure staatloosheid](../WetVaststellingsprocedureStaatloosheid/README.md) (wie staatloos is), de [Algemene termijnenwet](../AlgemeneTermijnenwet/README.md), het [Burgerlijk Wetboek](../BurgerlijkWetboek/README.md) (minderjarigheid), de [Vreemdelingenwet 2000](../Vreemdelingenwet2000/README.md) (het begrip vreemdeling), de [Wet op de identificatieplicht](../WetOpDeIdentificatieplicht/README.md) (soorten reisdocumenten), het [Wetboek van Strafrecht](../WetboekVanStrafrecht/README.md) (art. 14 lid 2) en de [Awb](../AlgemeneWetBestuursrecht/README.md) (beroepstermijn).

## Versies

Sinds 1 oktober 2023 is alleen art. 15 lid 4 gewijzigd, op 1 oktober 2026 (Stb. 2026, 181): de identiteitskaart staat niet meer in de Paspoortwet. De
wijzigingswet heeft daarvoor geen overgangsrecht. Art. 14 luidt hetzelfde, maar treft sinds 15 mei 2025 ook het lekken van een staatsgeheim, omdat art. 98
van het Wetboek van Strafrecht toen acht jaar gevangenisstraf kreeg (`art14_lid2_staatsgeheim`).

## Interpretatiekeuzes

- **Identiteitskaarten van vóór 1 oktober 2026, art. 15 lid 4.** Zij tellen mee. Naar de letter telt alleen een kaart in de zin van de nieuwe wet.
- **Drie maanden na de uitspraak, art. 4, 5, 5a en 5b.** De Algemene termijnenwet verlengt deze periode als zij in een weekend of op een feestdag eindigt. Anders kan een kind op zondag Nederlander worden terwijl beroep op maandag nog op tijd is. Zonder die verlenging valt de verkrijging soms een paar dagen eerder.
- **Staatloos na bedrog, art. 8 lid 4.** "Tenzij het Nederlanderschap eerder is ingetrokken" slaat hier alleen op de staatloze. Naar de letter kan het ook op de samenwoner slaan.
- **Dienstverband, art. 15 lid 1 onder c.** Een dienstverband met het Koninkrijk begint de dertien jaar opnieuw, hoe kort het ook duurt. Lid 3 laat alleen een kort hoofdverblijf in het Koninkrijk of de Unie buiten beschouwing.
- **Na de inwerkingtreding, art. 27.** Wie op 1 januari 1985 of 1 april 2003 zelf is geboren, valt onder de nieuwe regel.
- **Vijf jaar bij een vondeling, art. 3 lid 2.** De dag van vinden telt mee.

## Niet uitgewerkt

- Art. 13 en 21 (alleen opdrachten voor lagere regels), art. 2 lid 2, art. 6 lid 6 en 12 lid 1 (vaststellen van de naam), art. 9 lid 5 en de adviezen van de Ministers in de andere landen.
- Het recht van voor 1985 en de oudere versies van deze wet. Daardoor volgt hier niet of iemand in 1985 al Nederlander was (art. 25), en ontbreekt de periode van tien jaar die tot 1 april 2022 gold.
- Het Haags Adoptieverdrag en de Toescheidingsovereenkomst met Suriname: of daaraan is voldaan, is invoer.
- De evenredigheidstoets van het Unierecht bij verlies. Art. 6 lid 1 onder p is wel uitgewerkt.
- De [Kieswet](../Kieswet/README.md) en de Vreemdelingenwet 2000 hebben het Nederlanderschap nog als invoer.
