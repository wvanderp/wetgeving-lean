import ApvNissewaard.Basis.Tijd
import wetgeving.Gemeentewet.H11.Burgemeester

/-!
# Basis: bestuursorganen, vergunningen en aanvragen

Begrippen uit Hoofdstuk 1 en de Algemene wet bestuursrecht (Awb) die de hele APV gebruikt.
-/

namespace Apv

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
  | omgevingsvergunning
  deriving DecidableEq, Repr

/-- Een aanvraag om een vergunning of ontheffing. -/
structure Aanvraag where
  soort : Toestemming
  /-- Datum van ontvangst door het bestuursorgaan. -/
  ontvangen : Dag
  /-- Beoogde datum van de activiteit, als die er is. -/
  beoogdeDatum : Option Dag := none
  /-- Indieningsdatum, als die afzonderlijk is vastgelegd. -/
  ingediend : Option Dag := none

end Apv
