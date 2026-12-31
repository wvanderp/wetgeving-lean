# Vreemdelingenwet 2000

BWBR0011823, toestand van 2026-12-17, [brontekst](https://wetten.overheid.nl/BWBR0011823/2026-12-17).

Op 12 juni 2026 is het asielrecht vervangen door het Europese Asiel- en migratiepact (Stb. 2026, 127). Veel regels staan nu in de
[Procedureverordening](../../Europa/Procedureverordening/README.md), en de wet verwijst daarnaar.

## Welk asielrecht geldt?

| Aanvraag | Beslistermijn | Verblijf tijdens procedure, beroep, uitspraaktermijn | Voornemenprocedure |
|---|---|---|---|
| vóór 12 juni 2026 | art. 42 en 43 (oud): 6 maanden, plus 9, plus 3 | oud recht (art. IX lid 6) | alleen als er toen al een voornemen was |
| vanaf 12 juni 2026 | art. 35 Procedureverordening: 6 maanden, plus 6; versneld 3 | nieuw recht | vervallen |

De datum van de aanvraag beslist, niet die van het besluit. De wet en de verordening trekken dezelfde grens (`overgang_zelfdeGrens`).
Een vergunning van art. 33 (onbepaalde tijd) wordt niet meer verleend, maar een bestaande houdt haar recht. Een vergunning voor bepaalde tijd die op 12 juni 2026
geldig was, heeft geen einddatum meer (`stb2026_127_artIX_lid8_blijft`).

## Uitgewerkt

- Art. 1 (vreemdeling, gemeenschapsonderdaan), 8 (rechtmatig verblijf, a–m), 9 (document) en 12 (vrije termijn) in `H03/Verblijf.lean`, art. 108 (strafbare feiten) in
  `H08/Strafbepaling.lean`. Of een vergunning terecht is verleend of geweigerd, wordt niet beoordeeld.
- Wat een inreisverbod (art. 66a lid 6 en 7) of ongewenstverklaring (art. 67 lid 3) van het rechtmatig verblijf overlaat, in `H03/Verblijf.lean`. Wanneer blijven dan een misdrijf of een overtreding is, staat in
  `Samenhang/Strafrecht.lean`. Of de minister het verbod mocht geven (art. 66a lid 1, 2 en 8, art. 67 lid 1), is niet uitgewerkt.
- Tijdelijke bescherming (art. 1 en 45 lid 6 en 7) in `H03/TijdelijkeBescherming.lean`, voor de
  [Tijdelijke wet opvang ontheemden Oekraïne](../TijdelijkeWetOpvangOntheemdenOekraine/README.md).
- De asielvergunning (art. 28, 29–29d, 32 lid 3, 44 lid 2 en 9 lid 3, 4 en 9) met de nareis in `H03/Asielvergunning.lean`.
- De beslistermijn in `H03/Beslistermijn.lean` (art. 43), `H03/BeslistermijnTot2026.lean` (art. 42 en 43 oud) en `H03/Overgangsrecht2026.lean` (art. IX). De vergelijking met het
  Europese recht staat in `Samenhang/Procedurerecht.lean`.
- Wie de verordening uitvoert (art. 27a) en veilige landen (art. 32a) in `H03/Uitvoering.lean`.
- De mvv (art. 1a, 2k, 2p, 2r lid 1 en 2s lid 3 en 4) in `H01a/Mvv.lean` en art. 72 lid 3 in `H07/Rechtsmiddelen.lean`, voor de
  [zaak over consulaire bijstand in Gaza](../../../Rechtspraak/RechtbankDenHaag/ConsulaireBijstandGazaRb2026/README.md). De minister kan geen ontheffing geven van de afgifte in persoon
  (`art2s_lid3_nietZonderVerschijnen`).
- De screening (art. 2ff–2ii) in `H01c/Screening.lean` en de toewijzing aan een gebied (art. 55.0a) in `H04/GeografischGebied.lean`.
- Beroep in asielzaken (art. 69 lid 1 en 2, 80, 82, 83ba, 83bb en 83bc) in `H07/Asielberoep.lean`, vrijheidsontneming (art. 94, 96 en 96a) in `H07/Bewaring.lean`, met art. 15 Grondwet in
  `Samenhang/Grondwet.lean`. Daar staat ook dat art. 8 de gesloten lijst is waarmee de wet de toelating regelt (art. 2 lid 2 Grondwet).
- Art. 71b en 71c in `H07/NietTijdig.lean`, met de versies en het overgangsrecht van Stb. 2026, 315, voor de
  [zaken over de dwangsom in asielzaken](../../../Rechtspraak/RechtbankDenHaag/DwangsomAsielHaarlemRb2026/README.md).
- Biometrie (art. 106aa en 107b) in `H08/Biometrie.lean`.
- **Nog niet in werking:** art. 2dd en 2ee (Etias) in `H01b/Etias.lean`. Er is nog geen ingangsdatum.

## Interpretatiekeuzes

- Art. IX lid 4 van Stb. 2026, 127 is gelezen als blijvend: voor art. 6 lid 1, 2 en 6 en art. 59 gelden de oude termijnen van art. 94 ook bij maatregelen van na 12 juni 2026. Lid 3 noemt wel een
  datum, lid 4 niet, en lid 4 wijkt van lid 3 af. De andere lezing is dat ook lid 4 alleen over oude maatregelen gaat.
- `asielvergunning` heeft als einde alleen een intrekking (art. 9 lid 9).
- **Inreisverbod en ongewenstverklaring.** Onder een uitzondering van art. 66a lid 6 of 7 of art. 67 lid 3 blijft alleen de grond over waar die uitzondering bij hoort: f bij een asielaanvraag, h bij een
  beslissing van de rechter. De tekst zegt "het rechtmatig verblijf van de vreemdeling die …", en kan ook zo worden gelezen dat dan elke grond van art. 8 weer geldt. Gelden een inreisverbod en een
  ongewenstverklaring allebei, dan moet een grond beide overleven.
- Een gebiedstoewijzing zonder schriftelijk bericht bindt niet (`Gebiedstoewijzing.bindt`).

## Niet uitgewerkt

- De regels van vóór 12 juni 2026 over beroep, schorsing en uitspraaktermijn, die voor oude aanvragen blijven gelden. Alleen de beslistermijn en het verblijf tijdens de procedure staan erin.
- Art. 42 (oud) lid 2, 3 en 7 en art. 43 (oud) lid 2. De uitleg dat een besluitmoratorium de termijn alleen opschort, komt van de rechter en staat bij
  [ABRvS 9 september 2026](../../../Rechtspraak/RaadVanState/MoratoriumSyrieRvS2026/README.md).
- Invoer: wie vluchteling is of subsidiair beschermd ([Kwalificatieverordening](../../Europa/Kwalificatieverordening/README.md)), verblijfsrecht op grond van het Unierecht (art. 8 e),
  uitzettingsbeletsel (art. 64), Associatiebesluit 1/80 en overdracht aan een andere lidstaat.
- De Wet terugkeer en vreemdelingenbewaring (Stb. 2026, 314). Deze wet verwijst er niet naar. Van die nieuwe wet gelden op 26 december 2026 alleen art. 99, 108 en 109; de regels over de uitvoering van
  de bewaring hebben in de bron nog de status "nog niet".
