# Invoeringsbesluit Omgevingswet

## Hoofdstuk 4

Verwijzingen uit APV Nissewaard CVDR639813 versie 8.

[Stb. 2020, 400](https://zoek.officielebekendmakingen.nl/stb-2020-400.html)

- [x] [Activiteit](H07/Activiteit.lean) (`art22_41_vanToepassing`, `art22_44_regelt`, `art22_18_regelt`, `art22_20_regelt`), [Geluid](H07/Geluid.lean) (`art22_63_waarde`, `art22_70_buitenBeschouwing`, `art22_73_waardenGeldenNiet`, `art22_239_overtreding`, `art8_2_2_blijftGelden`) en [Opslag](H07/Opslag.lean) (`art22_53_regelt`, `art22_240_art22_246_regelt`, `bruidsschat_voorziet`). APV 4:2–4:6 en 4:13 → via het tijdelijke omgevingsplan, art. 7.1 en bijlage II (bruidsschatregels voor geluid, festiviteiten, licht en zorgplicht). Vergelijk de op 9 februari 2024 doorwerkende regels met de historische verwijzingen in de APV.

Bronversie: BWBR0044923, toestand 2024-01-01. De wettenbank geeft bij art. 7.1 de planregels niet. Zij zijn samengesteld uit Stb. 2020, 400 met Stb. 2020, 557, Stb. 2021, 98, Stb. 2022, 172 en Stb. 2022, 181, en vergeleken met de plantekst van Nissewaard in [Gemeenteblad 2026, 333682](https://zoek.officielebekendmakingen.nl/gmb-2026-333682.pdf). De gemeente noemt de wijzigingen daarin uitsluitend technisch.

**Bevindingen**

- Afdeling 22.3 geldt niet in de openbare buitenruimte en niet bij wonen (art. 22.41 lid 2). Voor hinder op straat voorziet de bruidsschat dus nooit (`bruidsschat_openbare_ruimte`).
- Op een erf of terrein en in een bouwwerk is dat anders: art. 22.18 lid 2 en 22.20 lid 3 noemen overlast door geluid en dieren uitdrukkelijk. Telt dat als "voorzien", dan verliezen APV 4:6 en 4:6a daar hun werking. De toelichting noemt het een "kapstokartikel" voor wat niet elders is geregeld. De keuze is daarom een parameter, `kapstokTelt`.
- Onversterkte muziek telt alleen mee omdat de APV haar regelt (art. 22.70 lid 1 onder i en APV 4:5).
- APV 4:2, 4:3 en 4:5 verwijzen naar het Activiteitenbesluit van vóór 2024. Zij blijven gelden door art. 8.2.2; de normen waarvan zij afwijken staan nu in art. 22.63 en 22.239.
- Niet uitgewerkt: tankstations, agrarische activiteiten, windturbines, schietbanen, trillingen, geur, lozingen en de vergunningplicht voor bouwen (art. 22.26 e.v.).
