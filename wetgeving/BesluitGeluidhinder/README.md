# Besluit geluidhinder

- [x] Bron: toestand 1 juli 2022 (`BWBR0020445_2022-07-01_0.xml`), geldend op 31 december 2023. `H01/Begrippen.lean`: art. 1.1 lid 1 d (verblijfsruimten), art. 1.2 lid 1–3 (andere geluidsgevoelige gebouwen en terreinen), art. 1.3 (geen woning).
- [x] Koppelpunt APV 4:5 lid 1 c: `art1_1_lid1d_verblijfsruimte (g : Gebouw) (r : Ruimtesoort)` vervangt het veld `verblijfsruimte` van `Apv.H4.Meetlocatie.inpandigeWoning`.
- [ ] Bevinding: art. 1.1 lid 1 d wijst alleen ruimten aan in scholen, zorggebouwen en kinderdagverblijven. In een gewone woning voegt "verblijfsruimte" in APV 4:5 lid 1 c dus niets toe (`woning_geenVerblijfsruimte`).
- [ ] Bevinding: art. 1.1 lid 1 d onder 3° spreekt van "verzorgingshuizen", art. 1.2 lid 1 d van een "verzorgingstehuis". Gelezen als hetzelfde.
- [x] Art. 1.2 lid 5–8 zijn overgangsregels (drie jaar na inwerkingtreding, of voor de zone van een industrieterrein onder de Wabo). Niet gemodelleerd.

## Hoofdstuk 4

Verwijzingen uit APV Nissewaard CVDR639813 versie 8.

[Besluit geluidhinder op 31 december 2023](https://wetten.overheid.nl/BWBR0020445/2023-12-31)

- [x] APV 4:5 lid 1 c → art. 1.1 lid 1 d (verblijfsruimte en categorieën). Volg de definities waarnaar dit onderdeel verwijst.
