import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.Basis.Tijd
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H6.Artikellijst
import Wetgeving.Rijk.Gemeentewet.H11.Burgemeester
import Wetgeving.Rijk.Omgevingsbesluit.H02.GemeentelijkeRegels

/-!
# Basis: bestuursorganen, vergunningen en aanvragen

Begrippen uit Hoofdstuk 1 en de Algemene wet bestuursrecht (Awb) die de hele APV gebruikt.
-/

namespace Wetgeving.APVNissewaard2020

/-- De bestuursorganen die de APV bevoegdheden geeft. -/
inductive Bestuursorgaan where
  | burgemeester
  | college       -- APV art. 1:1: "college: het college van burgemeester en wethouders"
  | gemeenteraad
  deriving DecidableEq, Repr

/-- Dezelfde drie organen als in art. 6 Gemeentewet. -/
def Bestuursorgaan.vanGemeentewet : Wetgeving.Gemeentewet.Orgaan → Bestuursorgaan
  | .raad => .gemeenteraad
  | .college => .college
  | .burgemeester => .burgemeester

/-- Soort toestemming waarom gevraagd wordt. -/
inductive Toestemming where
  | vergunning
  | ontheffing
  deriving DecidableEq, Repr

open Wetgeving.WetAlgemeneBepalingenOmgevingsrecht (LokaleActiviteit) in
/-- De activiteit waarvoor een artikel een vergunning eist, in de termen van art. 2.2 Wabo (zoals dat
gold tot 1 januari 2024). `planologisch`: er geldt voor het werk ook een vergunningplicht in een oud
ruimtelijk plan (een feit per perceel; alleen van belang voor 2:11). -/
def lokaleActiviteit (a : H6.ArtId) (planologisch : Bool) : LokaleActiviteit :=
  if a == ⟨2, 11, .geen⟩ then .wegAanleggenOfVeranderen planologisch
  else if a == ⟨2, 12, .geen⟩ then .uitweg
  else if a == ⟨4, 11, .geen⟩ then .houtopstandVellen
  else .anders

/-- Is de vergunning of ontheffing van dit APV-artikel een omgevingsvergunning? Dat beslissen art. 22.8
Omgevingswet en art. 2.1a Omgevingsbesluit. -/
def isOmgevingsvergunning (grondslag : H6.ArtId) (planologisch : Bool) : Bool :=
  Wetgeving.Omgevingsbesluit.art2_1a_isOmgevingsvergunning (lokaleActiviteit grondslag planologisch)

/-- Een aanvraag om een vergunning of ontheffing. -/
structure Aanvraag where
  soort : Toestemming
  /-- Het APV-artikel dat de vergunning of ontheffing eist. Dat bepaalt of het om een
  omgevingsvergunning gaat. -/
  grondslag : H6.ArtId
  /-- Datum van ontvangst door het bestuursorgaan. -/
  ontvangen : Dag
  /-- Beoogde datum van de activiteit, als die er is. -/
  beoogdeDatum : Option Dag := none
  /-- Indieningsdatum, als die afzonderlijk is vastgelegd. -/
  ingediend : Option Dag := none
  /-- Alleen bij 2:11: ook een oud ruimtelijk plan eist een vergunning (zie `lokaleActiviteit`). -/
  planologisch : Bool := false

end Wetgeving.APVNissewaard2020
