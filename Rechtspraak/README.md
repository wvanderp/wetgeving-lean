# Rechtspraak

Uitspraken in Lean. Een rechter past in Nederland het recht toe; hij maakt geen wetten. Daarom toetsen we een
uitspraak aan de wet, en niet andersom: een uitspraak gebruikt regelingen uit `Wetgeving/`, maar een regeling
mag nooit op een uitspraak steunen. `lake exe wetgeving controleer` bewaakt dat.

## Wat Lean wel en niet toetst

* **Wel:** of de beslissing volgt uit de wet en uit wat de rechter heeft vastgesteld, en welke stap ontbreekt
  als dat niet zo is.
* **Niet:** of een oordeel over een open norm juist is ("in redelijkheid", "spoedeisend"), en of de feiten kloppen.

Sommige normen staan niet in de wet. Art. 6:162 lid 2 BW verwijst zelf naar "ongeschreven recht", en wat dat
vraagt staat in rechtspraak. Zo'n uitleg staat bij de uitspraak die haar geeft, zodat zichtbaar blijft wat uit de
wet komt en wat van de rechter.

## Een uitspraak uitwerken

1. Maak `Rechtspraak/<Instantie>/<Sleutel>/` met een `Uitspraak.lean` (`def uitspraak`, met het ECLI-nummer) en een
   `README.md`.
2. Werk eerst de wetsartikelen uit die de rechter toepast, in `Wetgeving/`.
3. Schrijf het kader als functie van de oordelen die de rechter moet geven, en laat haar rekenen met die artikelen.
4. Leg vast wat de rechter zegt, als `Vaststelling`: `some true`, `some false`, of `none` als hij er niets over zegt.
   Zet er `@[overweging "5.12"]` bij. Vul niets in wat er niet staat.
5. Bereken met `draagkracht` (`Basis/Motivering.lean`) of de motivering de beslissing **draagt**, **onvolledig** is
   of haar **niet draagt**, en bewijs welke stap ontbreekt.
6. Neem geen namen van partijen over, ook niet als de media die noemen.

Een uitspraak past het recht toe van haar eigen datum. Controleer of de gebruikte artikelen toen hetzelfde
luidden als in de versie die wij hebben (`toestand` in `Regeling.lean`), en schrijf dat in de README.

De regeling zelf volgt het recht dat nu geldt. Gold voor de zaak een andere versie, zet die dan in een eigen bestand
bij de regeling, met het jaar in de naam en de versie als invoer (voorbeeld: `Vreemdelingenwet2000/H03/BeslistermijnTot2026.lean`).
Staat een artikel niet in de versie die wij hebben, zet het dan met een `+` in `bron/artikelen.txt`. Kijk ook naar het
overgangsrecht: dat bepaalt welke versie voor de zaak geldt.
