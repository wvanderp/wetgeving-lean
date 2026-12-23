# Bevindingen

Onduidelijkheden, inconsistenties en fouten in de brontekst die bij het formaliseren opvallen.
Bron: APV Nissewaard 2020, CVDR639813 versie 8 (geldend vanaf 09-02-2024).

Dit zijn de eerste, algemene bevindingen. De uitgebreide lijst staat per hoofdstuk: [hoofdstuk 1](ApvNissewaard/H1/BEVINDINGEN_H1.md), [hoofdstuk 2](ApvNissewaard/H2/BEVINDINGEN_H2.md), [hoofdstuk 3](ApvNissewaard/H3/BEVINDINGEN_H3.md), [hoofdstuk 4](ApvNissewaard/H4/BEVINDINGEN_H4.md), [hoofdstuk 5](ApvNissewaard/H5/BEVINDINGEN_H5.md), [hoofdstuk 6](ApvNissewaard/H6/BEVINDINGEN_H6.md).

| # | Artikel | Bevinding | Soort | Status |
|---|---|---|---|---|
| 1 | 2:38a | Het nummer 2:38a staat twee keer in de tekst: in afd. 6A ("Tegengaan onveilig … ondernemersklimaat") en in afd. 7 ("Definities"). | Nummering | open |
| 2 | 2:37d, 2:38 | Genummerd met een punt (`2.37d`, `2.38`) in plaats van een dubbele punt. | Nummering | open |
| 3 | 1:1 | "bevoegd gezag: bevoegd gezag: …" en "bouwwerk: bouwwerk: …": de term staat dubbel. | Redactioneel | open |
| 4 | 1:1 | Bij "weg": "hetgeen daaronder wordt **volstaan**" moet "verstaan" zijn. | Redactioneel | open |
| 5 | 2:29 lid 9 | "Het eerste en zesde lid zijn niet van toepassing": dit koppelt de tijden van de inrichting (lid 1) aan het verbod voor het terras (lid 6). Waarschijnlijk bedoeld: lid 1, 2, 5 en 6, of lid 1 en 5. | Verwijzing | open |
| 6 | 2:29 | "tussen 01.00 uur en 06.00 uur": niet gezegd of de grenzen meetellen. Gekozen: halfopen `[01:00, 06:00)` (`Basis/Tijd.lean`, `tussen`). | Interpretatie | gekozen |
| 7 | 2:29 lid 1/5, 2/6 | De tijden staan dubbel (vaststelling en verbod), in andere bewoording. **Bewezen** dat ze hetzelfde zeggen: `art2_29_lid1_iff_lid5`, `art2_29_lid2_iff_lid6`. | Consistentie | bewezen ✅ |
| 8 | 1:8 lid 2 | Te laat indienen (< 3 weken) is alleen een grond als behoorlijke behandeling daardoor niet mogelijk is. **Bewezen**: `art1_8_te_laat_alleen_onvoldoende`. | Interpretatie | bewezen ✅ |
| 9 | H5 | Twee afdelingen heten "5." (Snuffelmarkten en Openbaar water), en afdeling 6 ontbreekt. Ook staan 5:34–5:37 (vuur stoken, "Verboden plaatsen") onder afd. 7 Crossterreinen; mogelijk ontbreken daar kopjes. | Nummering | open |
