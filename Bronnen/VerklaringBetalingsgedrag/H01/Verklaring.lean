import Basis.Looptijd

/-!
# Verklaring betalingsgedrag nakoming fiscale verplichtingen (Belastingdienst)

Bron: de productbeschrijving op belastingdienst.nl. De tekst is de huidige; de tekst van
9 februari 2024 is niet vastgesteld. APV 3:6 lid 2 onder i vraagt bij een vergunning voor een
seksbedrijf om een actuele verklaring.
-/

namespace Bronnen.VerklaringBetalingsgedrag

open Wetgeving

/-- Hoe het met een belastingbedrag staat op het moment van afgifte. -/
inductive Schuldstatus where
  | betaald
  /-- Er is zekerheid gegeven tot het verschuldigde bedrag. -/
  | zekerheid
  /-- Uitstel wegens bezwaar, beroep, hoger beroep of cassatie. -/
  | uitstelWegensProcedure
  /-- Er loopt een betalingsregeling die tot de afgifte is nagekomen. -/
  | regelingNagekomen
  /-- Achterstand zonder uitstel, zekerheid of nagekomen regeling. -/
  | achterstand
  deriving DecidableEq, Repr

/-- De twee verklaringen die de Belastingdienst afgeeft. -/
inductive Soort where
  | schoon
  | voorbehoud
  deriving DecidableEq, Repr

/-- De fiscale positie van de aanvrager. -/
structure Positie where
  /-- De aanvrager heeft een bsn of een RSIN. -/
  bsnOfRsin : Bool
  aangiftenGedaan : Bool
  eigenSchulden : List Schuldstatus
  /-- Schulden van de fiscale eenheid (btw of vennootschapsbelasting) waarvan de aanvrager deel
  uitmaakt; daarvoor is hij hoofdelijk aansprakelijk. -/
  schuldenFiscaleEenheid : List Schuldstatus := []
  deriving DecidableEq, Repr

def Positie.schulden (p : Positie) : List Schuldstatus := p.eigenSchulden ++ p.schuldenFiscaleEenheid

/-- Welke verklaring de aanvrager krijgt; `none` als de Belastingdienst weigert. De weigerings-
gronden op de pagina zijn niet uitputtend ("onder andere"). -/
def afgifte (p : Positie) : Option Soort :=
  if !p.bsnOfRsin || !p.aangiftenGedaan || p.schulden.contains .achterstand then none
  else if p.schulden.all (fun s => s == .betaald || s == .zekerheid) then some .schoon
  else some .voorbehoud

/-- Een verstrekte verklaring. -/
structure Verklaring where
  soort : Soort
  afgegeven : Datum
  deriving DecidableEq, Repr

/-- **Koppelpunt APV 3:6 lid 2 onder i**: een door de Belastingdienst verstrekte, actuele
verklaring. Wat "actueel" is, zegt de APV niet: `actueel` is een oordeel in het dossier over de
afgiftedatum. De APV vraagt niet om een schone verklaring. -/
def voldoetAanAanvraag (v : Option Verklaring) (aanvraag : Datum)
    (actueel : Datum → Datum → Bool) : Bool :=
  v.any fun v => decide (v.afgegeven.nr ≤ aanvraag.nr) && actueel v.afgegeven aanvraag

/-- Eén achterstand, ook van de fiscale eenheid, houdt elke verklaring tegen. -/
theorem afgifte_achterstand (p : Positie) (h : .achterstand ∈ p.schulden) : afgifte p = none := by
  simp [afgifte, h]

/-- Uitstel wegens bezwaar geeft een voorbehoudsverklaring; ook die voldoet aan 3:6. -/
example : afgifte ⟨true, true, [.betaald, .uitstelWegensProcedure], []⟩ = some .voorbehoud ∧
    voldoetAanAanvraag (some ⟨.voorbehoud, ⟨2024, 1, 15⟩⟩) peildatum (fun _ _ => true) = true ∧
    afgifte ⟨true, true, [.betaald], [.achterstand]⟩ = none := by decide

end Bronnen.VerklaringBetalingsgedrag
