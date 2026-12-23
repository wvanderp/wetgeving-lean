# Wegenwet

Toelichting bij APV 1:1, ‘weg’.

[Brondocument](https://wetten.overheid.nl/BWBR0001948/2024-02-09)

Bron: BWB-toestand `2024-01-01_0` (geldend sinds 1 januari 2024), uit de BWB-repository.

- [x] Art. 1–9 en 49 (`H02/Openbaarheid.lean`): wat een weg is (`art1_lid2_weg`), hoe een weg openbaar wordt (`art4_ontstaan`, `art5_geldig`) en ophoudt dat te zijn (`art7_opgehouden`), samen `openbareWeg`; wie een weg onttrekt (`art8_art9_onttrekker`).
- [x] Art. 14–17 en 50 (`H04/Onderhoud.lean`): duldplicht voor verkeer en werken, onderhoudsplicht en zorgplicht (`art15_art17_onderhoudstaak`). Gemeente en waterschap hebben nooit beide de zorgplicht (`art16_art17_nietBeide`).
- [ ] De rest (leggers art. 27–48, overdracht en verval van onderhoud art. 18–26, tol art. 52–54) is niet uitgewerkt; de APV gebruikt die niet. Of een onderhoudsplicht is vervallen (art. 23) is invoer via `Onderhoud.volgensLegger`.
- [x] Volg art. 4 lid 1 onder II uit de aangehaalde uitspraak over de strandovergang en vergelijk het begrip openbare weg met het wegbegrip van de [Wvw 1994](../Wegenverkeerswet1994/README.md). Uitgewerkt als voorbeeld bij `art7_onttrokken`. De begrippen overlappen maar vallen niet samen: `wvwWeg_nietOpenbaar` en `openbaar_geenWvwWeg`.

## Hoofdstuk 2

Verwijzingen uit APV Nissewaard CVDR639813 versie 8. De peildatum is 9 februari 2024, behalve voor uitdrukkelijk historische verwijzingen.

[Brondocument of versieoverzicht](https://wetten.overheid.nl/BWBR0001948/2024-02-09)

- [x] APV 2:11 lid 3 (en toelichting 2:11–2:12) → openbare wegen en onderhoud (art. 4 e.v., art. 14 e.v.). **Koppelpunt:** `art14_art17_voorziet` op een `Wegwerk` vervangt het deel "Wegenwet" van `andereRegeling` in `Apv.H2.art2_11_verboden`. APV 2:12 kent geen uitzondering voor de Wegenwet.
- [ ] Interpretatiekeuze: de Wegenwet kent geen verbod of vergunning voor wegwerk. "Voorzien" lezen we als: het werk aan een openbare weg valt onder de onderhouds- of zorgplicht (art. 15–17) of onder de duldplicht voor aansluitingen en verkeersvoorwerpen (art. 14 lid 3 onder II en III). Art. 14 lid 3 onder I ("alle werken tot onderhoud of verbetering") noemt geen uitvoerder; letterlijk gelezen mocht iedereen de weg zonder APV-vergunning verbeteren. Het koppelpunt eist daarom een onderhouder of zorgplichtige.
- [ ] Bevinding: APV 2:11 geldt voor de feitelijk openstaande weg (APV 1:1, Wvw 1994), de Wegenwet alleen voor de juridisch openbare weg (`voorziet_alleenOpenbaar`). Op een feitelijk openstaande particuliere weg geldt dus alleen de APV; daar bestaat ook geen duldplicht (`art14_alleenOpenbaar`, ABRvS 22 november 2017, ECLI:NL:RVS:2017:3221).
