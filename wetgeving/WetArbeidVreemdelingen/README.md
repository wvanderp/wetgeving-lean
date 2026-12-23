# Wet arbeid vreemdelingen

## Hoofdstuk 2

Verwijzingen uit APV Nissewaard CVDR639813 versie 8. De peildatum is 9 februari 2024, behalve voor uitdrukkelijk historische verwijzingen.

[Brondocument of versieoverzicht](https://wetten.overheid.nl/BWBR0007149/2024-02-09)

- [x] Art. 1–4 en 18 in `H01/Verbod.lean` (de wet heeft geen hoofdstukken), bron toestand 1 januari 2024. Uitzonderingen in het [Besluit uitvoering Wav 2022](../BesluitUitvoeringWav2022/README.md).
- [x] APV 2:28a lid 2 c → `gerechtigdTotArbeid`; 2:28b lid 2 c → `art2_lid1_overtreding` en `werktInStrijdMetWavOfVw`.
- [x] Gekoppeld in `ApvNissewaard/H2`: 2:28a lid 2 c → `Art2_28a_Persoon.c`; 2:28b lid 2 c → `art2_28b_lid2c_illegaleArbeid`.
- [ ] Invoer: verdragsvrijstelling (art. 3 lid 1 a), waaronder het vrije verkeer van werknemers. Het VWEU is niet uitgewerkt.

## Hoofdstuk 3

- [x] APV 3:7 lid 1 i: alleen het negeren van een bevel tot staken (art. 17b lid 6) is strafbaar, via art. 1 onder 1° van de
  [WED](../WetEconomischeDelicten/README.md).

Verwijzingen uit APV Nissewaard CVDR639813 versie 8.

Zie de hierboven vermelde doelbron. Gebruik de versie op 9 februari 2024, behalve waar een historische bron staat.

- [x] APV 3:7 lid 1 g en 3:14 lid 1 b → `student_alleenWav`: wie rechtmatig verblijft maar zonder tewerkstellingsvergunning werkt, verblijft niet in strijd met de Vreemdelingenwet 2000. Beide APV-bepalingen noemen de Wav niet.
- [ ] Bevinding: voor seksuele handelingen met of voor derden bestaat geen tewerkstellingsvergunning (`seksueleHandelingen_geenVergunning`).
- [ ] Bevinding bij APV 3:7 lid 1 i: de Wav kent zelf alleen een bestuurlijke boete (art. 18 en 19d, `art18_voorziet`). De APV telt rechterlijke uitspraken en strafbeschikkingen, dus een gewone Wav-boete telt niet. Of een andere wet overtreding van de Wav strafbaar stelt, is niet onderzocht.
