# Bevindingen: Waterwet

Gevonden bij het uitwerken van de toestand van 1 januari 2026. Tussen haakjes staat waar het in Lean is vastgelegd.

## Verwijzingen die niet kloppen

- **Het verkeerde lid voor de dijknormen.** Art. 7.23 lid 1 onder a en 7.24 lid 1 onder a geven recht op subsidie bij wijziging van "de krachtens artikel 2.15, derde lid, van de Omgevingswet" gestelde regels. Lid 3 gaat over de basisveiligheid in 2050 en laat geen regels stellen. De regels over de
  overstromingskans staan in lid 4 (`verkeerdLid`). Dat was al zo toen de Omgevingswet op 1 januari 2024 inging.
- **Een lid dat er niet is.** De formule van art. 7.24 lid 2 verwijst twee keer naar "artikel 7.22c, eerste lid, onder a of b". Art. 7.22c heeft geen leden (`lid_bestaatNiet`).
- **Een grondslag die is vervallen.** Volgens art. 10.3 berust een oude vergunning voor geo-engineering op zee op art. 6.3. Dat artikel verviel op 1 januari 2024 (`art10_3_grondslagVervallen`).
- **Bijlagen zonder artikel.** Bijlage I, IA, II en III horen volgens hun opschrift bij art. 1.3 en 2.2, die zijn vervallen (`oudeVerwijzingen_vervallen`). Bijlage III telt nog door art. 7.23 en 7.24; naar de andere drie verwijst geen geldend artikel.

## Bepalingen die onduidelijk zijn of een gat laten

- **Wie is "de beheerder"?** Het woord bepaalt wie vrij is van heffing en wie subsidie krijgt, maar de omschrijving is in 2024 uit art. 1.1 gehaald (`begrippen_ontbreken`). Is het de beheerder van het water, dan is elk waterschap dat op een rivier loost vrij zolang het niet meer loost, en betekent het
  halve tarief van art. 7.6 lid 2 bijna niets (`lezing_beheerder`).
- **Van het verkeerde lid afgeweken.** Art. 7.6 lid 4 stelt "in afwijking van het eerste lid" een lozing vrij waarvoor lid 2 het tarief geeft.
- **Hergebruik bij de buren.** Een bedrijf dat gezuiverd rioolwater hergebruikt, loost het vrij op water van hetzelfde waterschap en op rijkswater, maar niet op het water van een buurwaterschap (`tarief_hergebruik`).
- **Alles of niets.** Wordt hergebruikt water iets vuiler, dan vervalt de vrijstelling voor de hele lozing en niet alleen voor wat erbij kwam (`tarief_hergebruik`).
- **Wateroverlast.** Het deltafonds dient ook tegen wateroverlast (art. 7.22a), maar bij de uitgaven en subsidies in Nederland (art. 7.22d lid 1 en 2) ontbreekt het woord. Alleen het vangnet van lid 7 blijft over; voor maatregelen in het buitenland noemt lid 5 het wel (`wateroverlast_vangnet`).
- **Drie keringen in de verkeerde kolom.** Trajecten 205, 226 en 227 hebben in bijlage II en III een faalkans, terwijl het oude art. 2.2 ze niet bij de faalkansen noemde (`faalkans_verschil`).
- **Een dijk zonder plaats.** Traject 62-1 heeft normen in bijlage II en III, maar ontbreekt in de coördinaten van bijlage IA. Bijlage IA staat niet in Lean; dit is met een script vergeleken.
- **Geen volgend verslag.** De termijnen van art. 10.4 zijn voorbij, en een nieuwe is er niet (`art10_4_voorbij`).

## Verschillen met andere wetten die opvallen

- **Kwik in de rivier is niet belast.** Sinds 1 juli 2014 telt voor deze heffing alleen het zuurstofverbruik. Bij de zuiveringsheffing tellen metalen, zout en fosfor nog wel (`stof_naastZuiveringsheffing`).
- **Post op papier.** Bij het Rijk geldt art. 3a van de Algemene wet inzake rijksbelastingen, met de keuze tussen papier en digitaal; bij een waterschap is het uitgezet (`awr_naastWaterschapswet`).
- **De verhuurder of de gast.** Voor een vakantiehuis met een eigen lozing betaalt bij een waterschap de verhuurder, bij het Rijk de gebruiker (`heffingplichtige_rijkOfWaterschap`).
- **Een woonboot binnengaan.** Met toestemming van de bewoner mag een ambtenaar van het Rijk dat. De Waterschapswet kent die uitzondering niet (`controle_naastWaterschapswet`).
- **Aanslag in oktober.** Een lozer betaalt dan in één keer na twee maanden, bij de inkomstenbelasting gaat het in twee termijnen (`termijnen_eindeJaar`).
- **Geen rente, ook niet voor het Rijk.** Vroeg het Rijk te veel dijkbijdrage, dan betaalt het geen wettelijke rente, anders dan volgens de Awb (`slotwet_geenRente`).
- **Deltacommissaris in een waterschapsbestuur.** Alleen art. 3.6e verbiedt het; in de Waterschapswet staat een ambtenaar van het Rijk niet bij de onverenigbare betrekkingen (`deltacommissaris_waterschapsbestuur`).
