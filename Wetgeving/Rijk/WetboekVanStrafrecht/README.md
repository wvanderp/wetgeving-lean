# Wetboek van Strafrecht

BWBR0001854, toestand van 2024-01-01, [brontekst](https://wetten.overheid.nl/BWBR0001854/2024-02-09).

## Uitgewerkt

- [Boek2/GevaarEnVernieling.lean](Boek2/GevaarEnVernieling.lean): art. 157, 158, 161bis, 161ter, 161sexies, 161septies, 162, 163, 350, 351, 351bis en 352.
- [Boek2/GeweldZedenMensenhandel.lean](Boek2/GeweldZedenMensenhandel.lean): koppelpunt `BewezenMisdrijf.geweldZedenOfMensenhandel`.
- Boek 3 is aangevuld met art. 427 onder 4° en 5° en art. 429 onder 2° en 4°–6°.
- "Voorziet" telt alleen het voltooide feit. Poging en deelneming tellen niet mee.
- Formalisering: BWB-toestand `BWBR0001854_2024-01-01_0` (geldend van 1 januari 2024 tot 1 juli 2024, dus op de peildatum), uit de BWB-repository.
- Boek 1 (`Boek1/Straffen.lean`): art. 1 (legaliteit, gunstigste bepaling), 9 (hoofd- en bijkomende straffen, taakstraf), 18 (duur hechtenis), 23 (geldboete en de zes categorieën; bedragen per 1 januari 2024: € 515 tot € 1.030.000, met de verhouding van lid 9), 74 leden 1 en 2 onder a (transactie) en 91 (Boek 1 geldt ook voor verordeningen).
- Boek 3 (`Boek3/Overtredingen.lean`): art. 424, 426bis, 427 onder 1°, 2°, 3° en 6°, 429 onder 1° en 3°, 431, 437 (handelaar, gedragingen a–g, ongeregelde goederen), 437bis en 437ter, met hun strafbedreigingen. `Voorziening` legt vast in welke situatie het wetboek "voorziet".
- Art. 437 lid 1 verwijst naar het [Uitvoeringsbesluit ex artikel 437](../UitvoeringsbesluitArt437/README.md) (aanwijzing handelaar en regels voor de aantekening) en, onder c, naar art. 552 van het [Wetboek van Strafvordering](../WetboekVanStrafvordering/README.md) (opsporingsambtenaren).

## Interpretatiekeuzes

- het wetboek definieert "geweldsdelict" en "zedendelict" niet. Zedendelict = een strafbepaling uit Titel XIV. Geweldsdelict = art. 287–291, Titel XX, of een misdrijf waarvan de omschrijving geweld noemt; is geweld daar één van meer middelen, dan moet het bewezen zijn. Misdrijven buiten Boek 2 en oud recht zijn niet opgenomen.
- "voorzien door" = de delictsomschrijving is in de concrete situatie vervuld; bij art. 426bis hoort "met een of meer anderen" bij het opdringen en het volgen, niet bij het belemmeren.
