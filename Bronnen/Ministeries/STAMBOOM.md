# Stamboom van de ministeries

Gemaakt door `lake exe wetgeving ministeries --bijwerk`; bewerk dit bestand niet zelf.

Groen: bestaat nu. Oranje: volgens de gelezen besluiten nooit opgeheven of hernoemd, dus daar ontbreekt een besluit. Een gewone pijl is een
nieuwe naam, een dikke pijl een samenvoeging, een stippellijn een afsplitsing. Overdrachten van losse taken staan in
[ministeries.json](ministeries.json).

```mermaid
flowchart LR
  classDef nu fill:#d5e8d4,stroke:#2d6a2d,color:#000
  classDef los fill:#ffe6cc,stroke:#b36b00,color:#000
  hervormdeEerediensten["de Zaken der Hervormde en andere Eerediensten<br/>begin niet gevonden"]
  justitie["Justitie<br/>begin niet gevonden"]
  roomsKatholiekeEeredienst["de Zaken der Rooms-Katholieke Eeredienst<br/>begin niet gevonden"]
  buitenlandseZaken["Buitenlandse Zaken<br/>begin niet gevonden"]:::nu
  waterstaatHandelNijverheid_1877["Waterstaat, Handel en Nijverheid<br/>sinds 1877"]
  landbouwNijverheidHandel_1905["Landbouw, Nijverheid en Handel<br/>sinds 1905"]:::los
  binnenlandseZaken["Binnenlandse Zaken<br/>begin niet gevonden"]
  waterstaat_1906["Waterstaat<br/>sinds 1906"]:::los
  onderwijsKunstenWetenschappen_1918["Onderwijs, Kunsten en Wetenschappen<br/>sinds 1918"]
  arbeid_1918["Arbeid<br/>sinds 1918"]:::los
  socialeZaken["Sociale Zaken<br/>begin niet gevonden"]
  socialeZakenVolksgezondheid_1951["Sociale Zaken en Volksgezondheid<br/>sinds 1951"]
  maatschappelijkWerk_1952["Maatschappelijk Werk<br/>sinds 1952"]
  uniezakenOverzeeseRijksdelen["Uniezaken en Overzeese Rijksdelen<br/>begin niet gevonden"]
  overzeeseRijksdelen_1953["Overzeese Rijksdelen<br/>sinds 1953"]
  wederopbouwVolkshuisvesting["Wederopbouw en Volkshuisvesting<br/>begin niet gevonden"]
  volkshuisvestingBouwnijverheid_1956["Volkshuisvesting en Bouwnijverheid<br/>sinds 1956"]
  binnenlandseZakenBezitsvormingPbo_1956["Binnenlandse Zaken, Bezitsvorming en Publiekrechtelijke Bedrijfsorganisatie<br/>sinds 1956"]
  zakenOverzee_1957["Zaken Overzee<br/>sinds 1957"]
  binnenlandseZaken_1959["Binnenlandse Zaken<br/>sinds 1959"]
  oorlog["Oorlog<br/>begin niet gevonden"]
  defensie_1959["Defensie<br/>sinds 1959"]:::nu
  marine["Marine<br/>begin niet gevonden"]
  landbouwVisserijVoedselvoorziening["Landbouw, Visserij en Voedselvoorziening<br/>begin niet gevonden"]
  landbouwVisserij_1959["Landbouw en Visserij<br/>sinds 1959"]:::los
  cultuurRecreatieMaatschappelijkWerk_1965["Cultuur, Recreatie en Maatschappelijk Werk<br/>sinds 1965"]
  onderwijsWetenschappen_1965["Onderwijs en Wetenschappen<br/>sinds 1965"]
  volkshuisvestingRuimtelijkeOrdening_1965["Volkshuisvesting en Ruimtelijke Ordening<br/>sinds 1965"]
  volksgezondheidMilieuhygiene_1971["Volksgezondheid en Milieuhygiëne<br/>sinds 1971"]
  socialeZaken_1971["Sociale Zaken<br/>sinds 1971"]:::los
  welzijnVolksgezondheidCultuur_1982["Welzijn, Volksgezondheid en Cultuur<br/>sinds 1982"]:::los
  volkshuisvestingRuimtelijkeOrdeningMilieubeheer_1982["Volkshuisvesting, Ruimtelijke Ordening en Milieubeheer<br/>sinds 1982"]
  onderwijsCultuurWetenschappen_1994["Onderwijs, Cultuur en Wetenschappen<br/>sinds 1994"]
  binnenlandseZakenKoninkrijksrelaties_1998["Binnenlandse Zaken en Koninkrijksrelaties<br/>sinds 1998"]:::nu
  landbouwNatuurbeheerVisserij["Landbouw, Natuurbeheer en Visserij<br/>begin niet gevonden"]
  landbouwNatuurVoedselkwaliteit_2003["Landbouw, Natuur en Voedselkwaliteit<br/>sinds 2003"]
  onderwijsCultuurWetenschap_2003["Onderwijs, Cultuur en Wetenschap<br/>sinds 2003"]:::nu
  veiligheidJustitie_2010["Veiligheid en Justitie<br/>sinds 2010"]
  economischeZaken["Economische Zaken<br/>begin niet gevonden"]
  economischeZakenLandbouwInnovatie_2010["Economische Zaken, Landbouw en Innovatie<br/>sinds 2010"]
  verkeerWaterstaat["Verkeer en Waterstaat<br/>begin niet gevonden"]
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
  financien["Financiën<br/>begin niet gevonden"]:::nu
  socialeZakenWerkgelegenheid["Sociale Zaken en Werkgelegenheid<br/>begin niet gevonden"]:::nu
  volksgezondheidWelzijnSport["Volksgezondheid, Welzijn en Sport<br/>begin niet gevonden"]:::nu
  hervormdeEerediensten ==>|1862| justitie
  roomsKatholiekeEeredienst ==>|1862| buitenlandseZaken
  waterstaatHandelNijverheid_1877 -.->|1905| landbouwNijverheidHandel_1905
  binnenlandseZaken -.->|1905| landbouwNijverheidHandel_1905
  waterstaatHandelNijverheid_1877 -->|1906| waterstaat_1906
  binnenlandseZaken -.->|1918| onderwijsKunstenWetenschappen_1918
  binnenlandseZaken -.->|1918| arbeid_1918
  socialeZaken -->|1951| socialeZakenVolksgezondheid_1951
  binnenlandseZaken -.->|1952| maatschappelijkWerk_1952
  socialeZakenVolksgezondheid_1951 -.->|1952| maatschappelijkWerk_1952
  uniezakenOverzeeseRijksdelen -.->|1952| maatschappelijkWerk_1952
  uniezakenOverzeeseRijksdelen -->|1953| overzeeseRijksdelen_1953
  wederopbouwVolkshuisvesting -->|1956| volkshuisvestingBouwnijverheid_1956
  binnenlandseZaken -->|1956| binnenlandseZakenBezitsvormingPbo_1956
  overzeeseRijksdelen_1953 -->|1957| zakenOverzee_1957
  binnenlandseZakenBezitsvormingPbo_1956 -->|1959| binnenlandseZaken_1959
  oorlog ==>|1959| defensie_1959
  marine ==>|1959| defensie_1959
  landbouwVisserijVoedselvoorziening -->|1959| landbouwVisserij_1959
  maatschappelijkWerk_1952 ==>|1965| cultuurRecreatieMaatschappelijkWerk_1965
  onderwijsKunstenWetenschappen_1918 -.->|1965| cultuurRecreatieMaatschappelijkWerk_1965
  onderwijsKunstenWetenschappen_1918 -->|1965| onderwijsWetenschappen_1965
  volkshuisvestingBouwnijverheid_1956 -->|1965| volkshuisvestingRuimtelijkeOrdening_1965
  socialeZakenVolksgezondheid_1951 -.->|1971| volksgezondheidMilieuhygiene_1971
  socialeZakenVolksgezondheid_1951 -->|1971| socialeZaken_1971
  cultuurRecreatieMaatschappelijkWerk_1965 -->|1982| welzijnVolksgezondheidCultuur_1982
  volkshuisvestingRuimtelijkeOrdening_1965 -->|1982| volkshuisvestingRuimtelijkeOrdeningMilieubeheer_1982
  volksgezondheidMilieuhygiene_1971 ==>|1982| welzijnVolksgezondheidCultuur_1982
  onderwijsWetenschappen_1965 -->|1994| onderwijsCultuurWetenschappen_1994
  binnenlandseZaken_1959 -->|1998| binnenlandseZakenKoninkrijksrelaties_1998
  landbouwNatuurbeheerVisserij -->|2003| landbouwNatuurVoedselkwaliteit_2003
  onderwijsCultuurWetenschappen_1994 -->|2003| onderwijsCultuurWetenschap_2003
  justitie -->|2010| veiligheidJustitie_2010
  economischeZaken ==>|2010| economischeZakenLandbouwInnovatie_2010
  landbouwNatuurVoedselkwaliteit_2003 ==>|2010| economischeZakenLandbouwInnovatie_2010
  verkeerWaterstaat ==>|2010| infrastructuurMilieu_2010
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
