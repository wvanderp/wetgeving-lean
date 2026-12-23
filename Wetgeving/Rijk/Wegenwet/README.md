# Wegenwet

BWBR0001948, toestand van 2024-01-01, [brontekst](https://wetten.overheid.nl/BWBR0001948/2024-02-09).

## Uitgewerkt

- Bron: BWB-toestand `2024-01-01_0` (geldend sinds 1 januari 2024), uit de BWB-repository.
- Art. 1–9 en 49 (`H02/Openbaarheid.lean`): wat een weg is (`art1_lid2_weg`), hoe een weg openbaar wordt (`art4_ontstaan`, `art5_geldig`) en ophoudt dat te zijn (`art7_opgehouden`), samen `openbareWeg`; wie een weg onttrekt (`art8_art9_onttrekker`).
- Art. 14–17 en 50 (`H04/Onderhoud.lean`): duldplicht voor verkeer en werken, onderhoudsplicht en zorgplicht (`art15_art17_onderhoudstaak`). Gemeente en waterschap hebben nooit beide de zorgplicht (`art16_art17_nietBeide`).
- Volg art. 4 lid 1 onder II uit de aangehaalde uitspraak over de strandovergang en vergelijk het begrip openbare weg met het wegbegrip van de [Wvw 1994](../Wegenverkeerswet1994/README.md). Uitgewerkt als voorbeeld bij `art7_onttrokken`. De begrippen overlappen maar vallen niet samen: `wvwWeg_nietOpenbaar` en `openbaar_geenWvwWeg`.
