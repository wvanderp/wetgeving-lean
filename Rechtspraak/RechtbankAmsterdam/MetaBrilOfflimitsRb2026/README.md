# Rb. Amsterdam 24 december 2026, verkoopverbod Meta-bril

[ECLI:NL:RBAMS:2026:12601](https://uitspraken.rechtspraak.nl/details?id=ECLI:NL:RBAMS:2026:12601), kort geding

Twee stichtingen, Offlimits en Firewall, vragen de rechter om de slimme bril van Meta van de markt te halen. Er zit een camera en een microfoon in die omstanders nauwelijks zien. De rechter geeft hun grotendeels gelijk: het
bedrijf dat de bril in Nederland aanbiedt, moet daarmee stoppen, en Meta Ierland mag de beelden niet meer verwerken zonder grondslag. Het is een voorlopig oordeel. Volgens de media wil Meta in hoger beroep.

## Uitkomst

**De motivering draagt beide verboden** (`verbod_gedragen`, `verwerkingsverbod_waarvoor`).

| Stap | Rov. | Bewijs |
|---|---|---|
| De stichtingen mogen dit vragen zonder opdracht van wie is gefilmd, omdat zij geen geld vragen | 4.12–4.19 | `stichting_ontvankelijk` |
| Meta filmt niet zelf, dus maakt zelf geen inbreuk; voor de uitkomst maakt dat niet uit | 4.26 | `verbod_nodig` |
| Grootschalige inbreuken zijn te voorzien, komen uit het ontwerp en worden niet door waarborgen voorkomen | 4.33–4.42 | `aanbiedverbod_iff`, `verbod_nodig` |
| Alleen MPT Ltd biedt de bril aan; tegen Luxottica is te weinig aangevoerd | 4.46, 4.72 | `verbod_eenBedrijf` |
| Wie filmt en uploadt, is zelf verantwoordelijk; Meta Ierland voor wat daarna gebeurt en voor de AI-assistent | 4.55–4.61 | `verwerkingsverbod_waarvoor` |
| Meta legde geen verantwoording af, en moest dat wel | 4.62–4.69 | `zwijgen_isGenoeg` |

Wat Lean laat zien:

- **Het lampje was beslissend.** Had de rechter niets gezegd over de waarborgen, dan was de motivering onvolledig.
- **Wie de bril al heeft, mag hem houden en gebruiken.** Het verbod geldt voor één bedrijf. Of iemand met de bril mag filmen, zegt de gewone wet: zie
  [het scenario van de presentatie](../../../Wetgeving/Europa/AVG/Scenarios/PresentatieMetSlimmeBril.lean).
- **Het verbod is smaller dan het verwijt.** De rechter noemt een hele reeks geschonden regels van de AVG, maar verbiedt alleen verwerken zonder grondslag (`dictum_smaller`).
- **De dwangsom is op na honderd dagen**, op 27 april 2027 (`dwangsom_verloop`).

## Interpretatiekeuzes

- De uitleg van de zorgvuldigheidsnorm (rov. 4.27, 4.42) staat in `Kader.lean`, want zij komt van de rechter en niet uit de wet.
- "In het geheel geen verantwoording" (rov. 4.63) is gelezen als: over geen enkel beginsel van art. 5 AVG. Juistheid, opslag en beveiliging noemt de rechter niet apart.

## Opgevallen in de tekst

- Rov. 4.18 noemt "artikel 3:305 lid 3 BW"; bedoeld is art. 3:305a lid 3.
- Het vonnis toetst niet aan het strafrecht. Of een camera in een bril "aangebracht" is in de zin van art. 441b Sr, blijft dus open.

## Recht op de datum van de uitspraak

De gebruikte artikelen van het BW en Rv luidden op 24 december 2026 als in onze versie.

## Niet uitgewerkt

- De rechtsmacht (Brussel I-bis, art. 6 Rv, art. 79 AVG) en de keuze voor Nederlands recht (Rome II), rov. 4.6–4.10.
- De afgewezen eisen over oude brillen (rov. 4.48) en doorgifte buiten de EER (rov. 4.71), de proceskosten en de rente.
