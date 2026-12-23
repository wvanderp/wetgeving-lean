# Algemene wet inzake rijksbelastingen

Lean-model, BWB-toestand 2024-01-01_0:

- [x] [H09/Strafbeschikking.lean](H09/Strafbeschikking.lean): art. 76 leden 1–3. Koppelpunt
  `FiscaleStrafbeschikking.onherroepelijkOp`, via [Sv](../WetboekVanStrafvordering/README.md).
- [x] [H08/Administratie.lean](H08/Administratie.lean): art. 52 leden 1, 2 en 4, `art52_lid4_nageleefd` (zeven jaar).
- [x] Gekoppeld: APV 3:7 lid 2 b (`Apv.H3.Transactiegrond.bestaat` gebruikt `art76_onderdelenOp`) en 3:17 lid 2 c
  (`Apv.H3.art3_17_Stuk.bewaringNageleefd` gebruikt `art52_lid4_nageleefd`).
- Bevinding: APV 3:7 lid 2 b verwijst naar art. 76 lid 3 onder a. Dat onderdeel bestaat op de peildatum niet
  (`art76_lid3_geenOnderdeelA`): lid 3 gaat over het horen bij een geldboete boven € 2.000. Een fiscale strafbeschikking
  telt wel mee via 3:7 lid 1 i. De oude tekst, met de transactie in lid 3 onder a, gold
  tot 1 juli 2011 en blijft gelden voor voorwaarden van vóór die dag (`art76_onderdelenOp`).
- Wanneer de bewaartermijn van art. 52 lid 4 begint, zegt de wet niet. Het begin is invoer.

## Hoofdstuk 3

Verwijzingen uit APV Nissewaard CVDR639813 versie 8.

[AWR op de peildatum](https://wetten.overheid.nl/BWBR0002320/2024-02-09)

- [x] APV 3:7 lid 2 b → de tekst noemt art. 76 lid 3 a. Vergelijk de historische transactiegrondslag met art. 76 leden 1–3 op de peildatum (fiscale strafbeschikking); volg de wijziging via Wet OM-afdoening. 3:17 lid 2 c → art. 52 als mogelijke bewaarplicht voor fiscale administratie, per gegevenssoort vast te stellen.
