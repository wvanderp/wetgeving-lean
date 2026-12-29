# Stamboom van de ministeries

Gemaakt door `lake exe wetgeving ministeries --bijwerk`; bewerk dit bestand niet zelf.

Groen: bestaat nu. Oranje: volgens de gelezen besluiten nooit opgeheven of hernoemd, dus daar ontbreekt een besluit. Een gewone pijl is een
nieuwe naam, een dikke pijl een samenvoeging, een stippellijn een afsplitsing. Overdrachten van losse taken staan in
[ministeries.json](ministeries.json).

```mermaid
flowchart LR
  classDef nu fill:#d5e8d4,stroke:#2d6a2d,color:#000
  classDef los fill:#ffe6cc,stroke:#b36b00,color:#000
  binnenlandseZakenWaterstaat["Binnenlandse Zaken en Waterstaat<br/>begin niet gevonden"]
  binnenlandseZakenOnderwijsWaterstaat_1824["Binnenlandse Zaken, Onderwijs en Waterstaat<br/>sinds 1824"]:::los
  onderwijsNijverheidKolonien_1818["Onderwijs, Nationale Nijverheid en Koloniën<br/>sinds 1818"]
  nationaleNijverheidKolonien_1824["Nationale Nijverheid en Koloniën<br/>sinds 1824"]:::los
  marine["Marine<br/>begin niet gevonden"]
  marineKolonien_1840["Marine en Koloniën<br/>sinds 1840"]
  kolonien["Koloniën<br/>begin niet gevonden"]
  kolonien_1842["Koloniën<br/>sinds 1842"]
  hervormdeEerediensten["de Zaken der Hervormde en andere Eerediensten<br/>begin niet gevonden"]
  justitie["Justitie<br/>begin niet gevonden"]
  roomsKatholiekeEeredienst["de Zaken der Rooms-Katholieke Eeredienst<br/>begin niet gevonden"]
  buitenlandseZaken["Buitenlandse Zaken<br/>begin niet gevonden"]:::nu
  roomsKatholiekeEeredienst_1868["de Zaken der Rooms-Katholieke Eeredienst<br/>sinds 1868"]
  hervormdeEerediensten_1868["de Zaken der Hervormde en andere Eerediensten<br/>sinds 1868"]
  financien["Financiën<br/>begin niet gevonden"]:::nu
  waterstaatHandelNijverheid_1877["Waterstaat, Handel en Nijverheid<br/>sinds 1877"]
  landbouwNijverheidHandel_1905["Landbouw, Nijverheid en Handel<br/>sinds 1905"]
  binnenlandseZaken["Binnenlandse Zaken<br/>begin niet gevonden"]
  waterstaat_1906["Waterstaat<br/>sinds 1906"]
  onderwijsKunstenWetenschappen_1918["Onderwijs, Kunsten en Wetenschappen<br/>sinds 1918"]
  arbeid_1918["Arbeid<br/>sinds 1918"]
  binnenlandseZakenLandbouw_1923["Binnenlandse Zaken en Landbouw<br/>sinds 1923"]
  arbeidHandelNijverheid_1923["Arbeid, Handel en Nijverheid<br/>sinds 1923"]
  marine_1842["Marine<br/>sinds 1842"]
  defensie_1928["Defensie<br/>sinds 1928"]
  oorlog["Oorlog<br/>begin niet gevonden"]
  binnenlandseZaken_1932["Binnenlandse Zaken<br/>sinds 1932"]
  economischeZakenArbeid_1932["Economische Zaken en Arbeid<br/>sinds 1932"]
  socialeZaken_1933["Sociale Zaken<br/>sinds 1933"]
  economischeZaken_1933["Economische Zaken<br/>sinds 1933"]
  landbouwVisserij_1935["Landbouw en Visserij<br/>sinds 1935"]
  handelNijverheidScheepvaart_1935["Handel, Nijverheid en Scheepvaart<br/>sinds 1935"]
  handelNijverheidScheepvaart_na_1937["Handel, Nijverheid en Scheepvaart<br/>terug na 1937, niet gevonden hoe"]
  economischeZaken_1937["Economische Zaken<br/>sinds 1937"]
  landbouwVisserij_1940["Landbouw en Visserij<br/>sinds 1940"]
  handelNijverheidScheepvaart_1940["Handel, Nijverheid en Scheepvaart<br/>sinds 1940"]:::los
  overzeeseGebiedsdelen_1945["Overzeese Gebiedsdelen<br/>sinds 1945"]
  algemeneZaken_1937["Algemene Zaken<br/>sinds 1937"]
  waterstaatWederopbouw_1945["Waterstaat en Wederopbouw<br/>sinds 1945"]
  handelNijverheidLandbouw["Handel, Nijverheid en Landbouw<br/>begin niet gevonden"]
  voedselvoorzieningLandbouwVisserij_1945["Voedselvoorziening, Landbouw en Visserij<br/>sinds 1945"]
  scheepvaartVisserij["Scheepvaart en Visserij<br/>begin niet gevonden"]
  handelNijverheid_1945["Handel en Nijverheid<br/>sinds 1945"]
  scheepvaart_1945["Scheepvaart<br/>sinds 1945"]
  verkeerEnergie_1945["Verkeer en Energie<br/>sinds 1945"]
  openbareWerken_1945["Openbare Werken<br/>sinds 1945"]
  landbouwVisserijVoedselvoorziening_1945["Landbouw, Visserij en Voedselvoorziening<br/>sinds 1945"]
  openbareWerkenWederopbouw_1945["Openbare Werken en Wederopbouw<br/>sinds 1945"]
  verkeer_1946["Verkeer<br/>sinds 1946"]
  economischeZaken_1946["Economische Zaken<br/>sinds 1946"]
  verkeerWaterstaat_1947["Verkeer en Waterstaat<br/>sinds 1947"]
  wederopbouwVolkshuisvesting_1947["Wederopbouw en Volkshuisvesting<br/>sinds 1947"]
  uniezakenOverzeeseRijksdelen_1949["Uniezaken en Overzeese Rijksdelen<br/>sinds 1949"]
  socialeZakenVolksgezondheid_1951["Sociale Zaken en Volksgezondheid<br/>sinds 1951"]
  maatschappelijkWerk_1952["Maatschappelijk Werk<br/>sinds 1952"]
  overzeeseRijksdelen_1953["Overzeese Rijksdelen<br/>sinds 1953"]
  volkshuisvestingBouwnijverheid_1956["Volkshuisvesting en Bouwnijverheid<br/>sinds 1956"]
  binnenlandseZakenBezitsvormingPbo_1956["Binnenlandse Zaken, Bezitsvorming en Publiekrechtelijke Bedrijfsorganisatie<br/>sinds 1956"]
  zakenOverzee_1957["Zaken Overzee<br/>sinds 1957"]
  binnenlandseZaken_1959["Binnenlandse Zaken<br/>sinds 1959"]
  oorlog_1941["Oorlog<br/>sinds 1941"]
  defensie_1959["Defensie<br/>sinds 1959"]:::nu
  marine_na_1928["Marine<br/>terug na 1928, niet gevonden hoe"]
  landbouwVisserij_1959["Landbouw en Visserij<br/>sinds 1959"]:::los
  cultuurRecreatieMaatschappelijkWerk_1965["Cultuur, Recreatie en Maatschappelijk Werk<br/>sinds 1965"]
  onderwijsWetenschappen_1965["Onderwijs en Wetenschappen<br/>sinds 1965"]
  volkshuisvestingRuimtelijkeOrdening_1965["Volkshuisvesting en Ruimtelijke Ordening<br/>sinds 1965"]
  volksgezondheidMilieuhygiene_1971["Volksgezondheid en Milieuhygiëne<br/>sinds 1971"]
  socialeZaken_1971["Sociale Zaken<br/>sinds 1971"]:::los
  welzijnVolksgezondheidCultuur_1982["Welzijn, Volksgezondheid en Cultuur<br/>sinds 1982"]
  volkshuisvestingRuimtelijkeOrdeningMilieubeheer_1982["Volkshuisvesting, Ruimtelijke Ordening en Milieubeheer<br/>sinds 1982"]
  volksgezondheidWelzijnSport_1994["Volksgezondheid, Welzijn en Sport<br/>sinds 1994"]:::nu
  onderwijsCultuurWetenschappen_1994["Onderwijs, Cultuur en Wetenschappen<br/>sinds 1994"]
  binnenlandseZakenKoninkrijksrelaties_1998["Binnenlandse Zaken en Koninkrijksrelaties<br/>sinds 1998"]:::nu
  landbouwNatuurbeheerVisserij["Landbouw, Natuurbeheer en Visserij<br/>begin niet gevonden"]
  landbouwNatuurVoedselkwaliteit_2003["Landbouw, Natuur en Voedselkwaliteit<br/>sinds 2003"]
  onderwijsCultuurWetenschap_2003["Onderwijs, Cultuur en Wetenschap<br/>sinds 2003"]:::nu
  veiligheidJustitie_2010["Veiligheid en Justitie<br/>sinds 2010"]
  economischeZakenLandbouwInnovatie_2010["Economische Zaken, Landbouw en Innovatie<br/>sinds 2010"]
  infrastructuurMilieu_2010["Infrastructuur en Milieu<br/>sinds 2010"]
  economischeZaken_2012["Economische Zaken<br/>sinds 2012"]
  justitieVeiligheid_2017["Justitie en Veiligheid<br/>sinds 2017"]:::nu
  infrastructuurWaterstaat_2017["Infrastructuur en Waterstaat<br/>sinds 2017"]:::nu
  economischeZakenKlimaat_2017["Economische Zaken en Klimaat<br/>sinds 2017"]
  landbouwNatuurVoedselkwaliteit_2017["Landbouw, Natuur en Voedselkwaliteit<br/>sinds 2017"]
  economischeZaken_2024["Economische Zaken<br/>sinds 2024"]
  landbouwVisserijVoedselzekerheidNatuur_2024["Landbouw, Visserij, Voedselzekerheid en Natuur<br/>sinds 2024"]:::nu
  asielMigratie_2024["Asiel en Migratie<br/>sinds 2024"]
  volkshuisvestingRuimtelijkeOrdening_2024["Volkshuisvesting en Ruimtelijke Ordening<br/>sinds 2024"]
  klimaatGroeneGroei_2024["Klimaat en Groene Groei<br/>sinds 2024"]
  economischeZakenKlimaat_2026["Economische Zaken en Klimaat<br/>sinds 2026"]:::nu
  algemeneZaken_1947["Algemene Zaken<br/>sinds 1947"]:::nu
  socialeZakenWerkgelegenheid["Sociale Zaken en Werkgelegenheid<br/>begin niet gevonden"]:::nu
  binnenlandseZakenWaterstaat -->|1824| binnenlandseZakenOnderwijsWaterstaat_1824
  onderwijsNijverheidKolonien_1818 -->|1824| nationaleNijverheidKolonien_1824
  marine ==>|1840| marineKolonien_1840
  kolonien ==>|1840| marineKolonien_1840
  marineKolonien_1840 -->|1842| kolonien_1842
  hervormdeEerediensten ==>|1862| justitie
  roomsKatholiekeEeredienst ==>|1862| buitenlandseZaken
  justitie -.->|1868| roomsKatholiekeEeredienst_1868
  hervormdeEerediensten_1868 ==>|1868| financien
  roomsKatholiekeEeredienst_1868 ==>|1868| justitie
  waterstaatHandelNijverheid_1877 -.->|1905| landbouwNijverheidHandel_1905
  binnenlandseZaken -.->|1905| landbouwNijverheidHandel_1905
  waterstaatHandelNijverheid_1877 -->|1906| waterstaat_1906
  binnenlandseZaken -.->|1918| onderwijsKunstenWetenschappen_1918
  binnenlandseZaken -.->|1918| arbeid_1918
  binnenlandseZaken -->|1923| binnenlandseZakenLandbouw_1923
  arbeid_1918 -->|1923| arbeidHandelNijverheid_1923
  marine_1842 ==>|1928| defensie_1928
  oorlog ==>|1928| defensie_1928
  binnenlandseZakenLandbouw_1923 -->|1932| binnenlandseZaken_1932
  arbeidHandelNijverheid_1923 -->|1932| economischeZakenArbeid_1932
  binnenlandseZaken_1932 -.->|1933| socialeZaken_1933
  economischeZakenArbeid_1932 -.->|1933| socialeZaken_1933
  economischeZakenArbeid_1932 -->|1933| economischeZaken_1933
  economischeZaken_1933 -.->|1935| landbouwVisserij_1935
  economischeZaken_1933 -->|1935| handelNijverheidScheepvaart_1935
  landbouwVisserij_1935 ==>|1937| handelNijverheidScheepvaart_na_1937
  handelNijverheidScheepvaart_1935 -->|1937| economischeZaken_1937
  economischeZaken_1937 -.->|1940| landbouwVisserij_1940
  economischeZaken_1937 -->|1940| handelNijverheidScheepvaart_1940
  kolonien_1842 -->|1945| overzeeseGebiedsdelen_1945
  algemeneZaken_1937 ==>|1945| binnenlandseZaken_1932
  waterstaat_1906 -->|1945| waterstaatWederopbouw_1945
  handelNijverheidLandbouw -.->|1945| voedselvoorzieningLandbouwVisserij_1945
  scheepvaartVisserij -.->|1945| voedselvoorzieningLandbouwVisserij_1945
  handelNijverheidLandbouw -->|1945| handelNijverheid_1945
  scheepvaartVisserij -->|1945| scheepvaart_1945
  waterstaatWederopbouw_1945 -.->|1945| verkeerEnergie_1945
  socialeZaken_1933 -.->|1945| verkeerEnergie_1945
  waterstaatWederopbouw_1945 ==>|1945| openbareWerken_1945
  voedselvoorzieningLandbouwVisserij_1945 -->|1945| landbouwVisserijVoedselvoorziening_1945
  openbareWerken_1945 -->|1945| openbareWerkenWederopbouw_1945
  verkeerEnergie_1945 -->|1946| verkeer_1946
  handelNijverheid_1945 -->|1946| economischeZaken_1946
  verkeer_1946 -->|1947| verkeerWaterstaat_1947
  openbareWerkenWederopbouw_1945 -->|1947| wederopbouwVolkshuisvesting_1947
  overzeeseGebiedsdelen_1945 -->|1949| uniezakenOverzeeseRijksdelen_1949
  socialeZaken_1933 -->|1951| socialeZakenVolksgezondheid_1951
  binnenlandseZaken_1932 -.->|1952| maatschappelijkWerk_1952
  socialeZakenVolksgezondheid_1951 -.->|1952| maatschappelijkWerk_1952
  uniezakenOverzeeseRijksdelen_1949 -.->|1952| maatschappelijkWerk_1952
  uniezakenOverzeeseRijksdelen_1949 -->|1953| overzeeseRijksdelen_1953
  wederopbouwVolkshuisvesting_1947 -->|1956| volkshuisvestingBouwnijverheid_1956
  binnenlandseZaken_1932 -->|1956| binnenlandseZakenBezitsvormingPbo_1956
  overzeeseRijksdelen_1953 -->|1957| zakenOverzee_1957
  binnenlandseZakenBezitsvormingPbo_1956 -->|1959| binnenlandseZaken_1959
  oorlog_1941 ==>|1959| defensie_1959
  marine_na_1928 ==>|1959| defensie_1959
  landbouwVisserijVoedselvoorziening_1945 -->|1959| landbouwVisserij_1959
  maatschappelijkWerk_1952 ==>|1965| cultuurRecreatieMaatschappelijkWerk_1965
  onderwijsKunstenWetenschappen_1918 -.->|1965| cultuurRecreatieMaatschappelijkWerk_1965
  onderwijsKunstenWetenschappen_1918 -->|1965| onderwijsWetenschappen_1965
  volkshuisvestingBouwnijverheid_1956 -->|1965| volkshuisvestingRuimtelijkeOrdening_1965
  socialeZakenVolksgezondheid_1951 -.->|1971| volksgezondheidMilieuhygiene_1971
  socialeZakenVolksgezondheid_1951 -->|1971| socialeZaken_1971
  cultuurRecreatieMaatschappelijkWerk_1965 -->|1982| welzijnVolksgezondheidCultuur_1982
  volkshuisvestingRuimtelijkeOrdening_1965 -->|1982| volkshuisvestingRuimtelijkeOrdeningMilieubeheer_1982
  volksgezondheidMilieuhygiene_1971 ==>|1982| welzijnVolksgezondheidCultuur_1982
  welzijnVolksgezondheidCultuur_1982 -->|1994| volksgezondheidWelzijnSport_1994
  onderwijsWetenschappen_1965 -->|1994| onderwijsCultuurWetenschappen_1994
  binnenlandseZaken_1959 -->|1998| binnenlandseZakenKoninkrijksrelaties_1998
  landbouwNatuurbeheerVisserij -->|2003| landbouwNatuurVoedselkwaliteit_2003
  onderwijsCultuurWetenschappen_1994 -->|2003| onderwijsCultuurWetenschap_2003
  justitie -->|2010| veiligheidJustitie_2010
  economischeZaken_1946 ==>|2010| economischeZakenLandbouwInnovatie_2010
  landbouwNatuurVoedselkwaliteit_2003 ==>|2010| economischeZakenLandbouwInnovatie_2010
  verkeerWaterstaat_1947 ==>|2010| infrastructuurMilieu_2010
  volkshuisvestingRuimtelijkeOrdeningMilieubeheer_1982 ==>|2010| infrastructuurMilieu_2010
  economischeZakenLandbouwInnovatie_2010 -->|2012| economischeZaken_2012
  veiligheidJustitie_2010 -->|2017| justitieVeiligheid_2017
  infrastructuurMilieu_2010 -->|2017| infrastructuurWaterstaat_2017
  economischeZaken_2012 -->|2017| economischeZakenKlimaat_2017
  economischeZakenKlimaat_2017 -.->|2017| landbouwNatuurVoedselkwaliteit_2017
  economischeZakenKlimaat_2017 -->|2024| economischeZaken_2024
  landbouwNatuurVoedselkwaliteit_2017 -->|2024| landbouwVisserijVoedselzekerheidNatuur_2024
  justitieVeiligheid_2017 -.->|2024| asielMigratie_2024
  binnenlandseZakenKoninkrijksrelaties_1998 -.->|2024| volkshuisvestingRuimtelijkeOrdening_2024
  economischeZaken_2024 -.->|2024| klimaatGroeneGroei_2024
  economischeZaken_2024 -->|2026| economischeZakenKlimaat_2026
  asielMigratie_2024 ==>|2026| justitieVeiligheid_2017
  volkshuisvestingRuimtelijkeOrdening_2024 ==>|2026| binnenlandseZakenKoninkrijksrelaties_1998
  klimaatGroeneGroei_2024 ==>|2026| economischeZakenKlimaat_2026
```
