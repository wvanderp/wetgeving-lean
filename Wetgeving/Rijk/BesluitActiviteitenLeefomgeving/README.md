# Besluit activiteiten leefomgeving

BWBR0041330, toestand van 2026-12-18, [brontekst](https://wetten.overheid.nl/BWBR0041330/2026-12-18).

## Uitgewerkt

- Gebouwd op de begrippen van de [Omgevingswet](../Omgevingswet/README.md).
- `H03/MilieubelastendeActiviteiten.lean`: aanwijzingen (art. 3.39, 3.40b, 3.40d, 3.90, 3.152, 3.200, 3.208, 3.211, 3.215, 3.225, 3.265, 3.276 en afdeling 3.9), samen in `MbaFeiten` en `art2_1_aangewezen`. `omvatOpslagVasteMest` en `omvatOpslagKuilvoer` bepalen of een aangewezen activiteit een opslag omvat (bruidsschat art. 22.240 en 22.246).
- `H02/Zorgplicht.lean`: art. 2.2 (oogmerken) en 2.11 (specifieke zorgplicht).
- `H06/Rijkswateren.lean` (`art6_1_regelsGesteld`) en `H08/Rijkswegen.lean` (`art8_1_regelsGesteld`): regels voor beperkingengebiedactiviteiten bij waterstaatswerken en wegen in beheer bij het Rijk. Voor woonschepen die er voor 1 juli 2026 al lagen, geldt art. 6.17a. Hoe lang een vergunning van rechtswege geldt, staat in het [Invoeringsbesluit](../InvoeringsbesluitOmgevingswet/README.md).
- `H11/Houtopstanden.lean`: afdeling 11.3 (meldplicht en herplantplicht), met de meldplicht zoals die tot 2 december 2026 luidde.
- `H18/Personenmobiliteit.lean`: afdeling 18.1, waarmee hoofdstuk 18 begint. Werkgevers met 250 of meer werknemers geven elk jaar door hoe hun werknemers reisden. De afdeling raakt de APV en onze andere regels niet.
- Alleen in de toelichting: 5:5 en 5:34 → vergelijk het historische regime met de peildatum, onder meer § 3.8.4 en de toepasselijke regels voor afvalverbranding.

## Overgangsrecht

- Stb. 2026, 476 (art. 3.39): voor overbrengingen van afval waarvoor voor 21 mei 2026 een ontvangstbevestiging is gegeven, blijft het oude recht gelden (art. VI). Voor de opslag van afval onder a en b, die wij hebben uitgewerkt, is de tekst gelijk gebleven.
- Stb. 2026, 381 (art. 18.11) werkt terug tot 1 januari 2026.
- Stb. 2026, 426 (art. 6.1, 6.58, 6.59 en 11.126) heeft voor deze artikelen geen overgangsrecht.

## Interpretatiekeuzes

- **Laatste rapportage van middelgrote werkgevers.** Volgens de toelichting bij Stb. 2026, 381 rapporteren werkgevers met 100 tot 250 werknemers nog over 2025. Zo rekent `art18_11_drempel`. De terugwerkende kracht laat ook een andere lezing toe, zie BEVINDINGEN.md.

## Niet uitgewerkt

Tussen 1 januari 2024 en 18 december 2026 zijn ruim vierhonderd artikelen gewijzigd en 44 toegevoegd. Alleen de artikelen hierboven zijn nagekeken. Niet nagekeken of uitgewerkt zijn:

- hoofdstuk 3: de paragrafen over industrie, energie, mijnbouw en defensie, en van art. 3.39 het mengen, scheiden en verdichten van afval;
- hoofdstuk 4 en 5: de inhoudelijke regels per activiteit (245 en 11 gewijzigde artikelen). Nieuw zijn onder meer regels over het rapporteren van metingen, bodembeschermende voorzieningen, staalslak (art. 4.1258a) en herstel van de bodem (art. 5.6a);
- hoofdstuk 6 en 7: de overige paragrafen over rijkswateren en de Noordzee;
- hoofdstuk 9, 10, 15 en 17, en de rest van hoofdstuk 11 (natuur);
- de bijlagen, behalve de begrippen autowrak en wrak van een tweewielig gemotoriseerd voertuig in bijlage I;
- de Omgevingsregeling, die de beperkingengebieden begrenst. Ligging binnen zo'n gebied is invoer.

Art. 4.595a en 4.595b (afgeven van afgedankte elektrische apparatuur) staan in de tekst, maar gelden pas vanaf 1 januari 2027. Zij zijn niet uitgewerkt.
