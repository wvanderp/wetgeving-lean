import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H03.Belangenafweging

/-!
# HR 26 juni 2020: wanneer moet de Staat zich inspannen voor mensen in het buitenland?

Bron: [ECLI:NL:HR:2020:1148](https://uitspraken.rechtspraak.nl/details?id=ECLI:NL:HR:2020:1148), over Nederlandse
vrouwen en hun kinderen in kampen in Noord-Syrië. Art. 6:162 lid 2 BW verwijst naar "ongeschreven recht"; de
Hoge Raad legt uit wat dat vraagt als de Staat geen rechtsmacht heeft. Hier staat die uitleg, niet de uitkomst
voor de vrouwen (de Staat hoefde hen niet te halen).
-/

namespace Rechtspraak.UitreizigstersSyrieHR2020

open Wetgeving Awb

/-- Rov. 3.4.1 en 3.4.2: wanneer iemand onder de rechtsmacht van een staat valt. Of een uitzondering zich
voordoet, hangt af van alle omstandigheden van het geval. -/
@[overweging "3.4.1", overweging "3.4.2"]
structure Rechtsmachtfeiten where
  /-- Hoofdregel: op het eigen grondgebied. -/
  opGrondgebied : Bool := false
  /-- Uitzondering: `effective control` over het gebied. -/
  effectieveControle : Bool := false
  /-- Uitzondering: vertegenwoordigers in het buitenland oefenen gezag uit over de persoon. -/
  gezagOverPersoon : Bool := false
  deriving DecidableEq, Repr

/-- Rov. 3.4.1 en 3.4.2. De beperkte rechtsmacht door een procedure of strafrechtelijk onderzoek (rov. 3.4.2,
slot) staat er niet in. -/
@[overweging "3.4.1", overweging "3.4.2"]
def rechtsmacht (f : Rechtsmachtfeiten) : Bool :=
  f.opGrondgebied || f.effectieveControle || f.gezagOverPersoon

/-- Rov. 3.10.2: zonder rechtsmacht heeft de Staat een bijzondere verantwoordelijkheid "tegenover in ieder
geval personen met de Nederlandse nationaliteit". "In ieder geval" laat ruimte voor anderen; of die ruimte in
een zaak wordt gebruikt, is een oordeel (`ookZonderNationaliteit`). -/
@[overweging "3.10.2"]
def bijzondereVerantwoordelijkheid (nederlander ookZonderNationaliteit : Bool) : Bool :=
  nederlander || ookZonderNationaliteit

/-- Rov. 3.10.2: worden mensenrechten van deze personen geschonden of dreigt dat, dan moet de Staat beoordelen
of hij zich kan en moet inspannen. -/
@[overweging "3.10.2"]
def moetBeoordelen (verantwoordelijk mensenrechtenGeschondenOfDreigend : Bool) : Bool :=
  verantwoordelijk && mensenrechtenGeschondenOfDreigend

/-- Rov. 3.10.4: de rechter gaat alleen na "of de Staat alle betrokken belangen heeft afgewogen en of hij
daarbij … in redelijkheid heeft kunnen komen tot zijn handelwijze (art. 3:1 lid 2 Awb en art. 3:4 Awb)". De
Hoge Raad noemt art. 3:4 zelf; daarom rekent deze toets met dat artikel. -/
@[overweging "3.10.4"]
def inRedelijkheid (b : Belangenafweging) : Bool := art3_4_voldaan b

end Rechtspraak.UitreizigstersSyrieHR2020
