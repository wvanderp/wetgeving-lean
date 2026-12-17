import ApvNissewaard.H5.Standplaatsen

/-!
# Hoofdstuk 5, afdeling "5." — Snuffelmarkten (art. 5:22 – 5:23)

Brontekst: `bron/tekst/H5.md`. (Deze afdeling en "Openbaar water" heten allebei afdeling 5;
zie BEVINDINGEN.md #9.)

Verwijzingen gecontroleerd:
* 5:22 lid 2 onder b → art. 2:24 (evenement): bestaat. Omgekeerd sluit 2:24 lid 1 onder c
  "markten als bedoeld in … artikel 5:22" uit van het begrip evenement. De kwalificatie
  van gemengde gevallen komt uit het dossier.
* 5:22 lid 2 onder a noemt "artikel 160, eerste lid, aanhef en onder h, van de Gemeentewet";
  2:24 lid 1 onder c noemt voor hetzelfde begrip "onder g". Zie BEVINDINGEN_H5.
-/

namespace Apv.H5

open Apv

/-! ## APV 5:22 Definitie -/

/-- APV 5:22 lid 1 en 2: "een markt in een voor het publiek toegankelijk gebouw waar
hoofdzakelijk tweedehands en incourante goederen worden verhandeld of diensten worden
aangeboden", maar niet een Gemeentewet-markt (lid 2 onder a) of een evenement (lid 2 onder b). -/
def art5_22_snuffelmarkt (a : Verkoopactiviteit) : Bool :=
  a.isMarkt && decide (a.ligging = .publiekGebouw) &&
    (a.hoofdzakelijkTweedehands || a.hoofdzakelijkDiensten) &&
    !a.opGemeentewetMarkt && !a.opEvenement

/-! ## APV 5:23 Organiseren van een snuffelmarkt -/

/-- APV 5:23 lid 1: de burgemeester beslist op de vergunningaanvraag. -/
def art5_23_lid1_vergunningorgaan : Bestuursorgaan := .burgemeester

/-- APV 5:23 lid 1 en 2: organiseren zonder vergunning, met uitzondering voor ruimten die
(nagenoeg) geheel en voortdurend als winkel in de zin van de Winkeltijdenwet in gebruik zijn. -/
def art5_23_overtreding (a : Verkoopactiviteit) (organiseert vergunning winkelruimte : Bool) :
    Bool :=
  organiseert && art5_22_snuffelmarkt a && !winkelruimte && !vergunning

/-- APV 5:23 lid 3: de burgemeester weigert de vergunning bij strijd met het omgevingsplan
(dwingend). Verdere weigeringsgronden volgen uit art. 1:8. -/
def art5_23_lid3_moetWeigeren (strijdOmgevingsplan : Bool) : Bool := strijdOmgevingsplan

/-- Snuffelmarkt (5:22) en standplaats (5:17) sluiten elkaar uit: de een is in een gebouw, de
ander in de open lucht. -/
theorem art5_22_niet_tevens_standplaats (a : Verkoopactiviteit)
    (h : art5_22_snuffelmarkt a = true) : art5_17_standplaats a = false := by
  simp only [art5_22_snuffelmarkt, Bool.and_eq_true, decide_eq_true_eq] at h
  simp [art5_17_standplaats, h.1.1.1.2]

/-- Voorbeeld: een rommelmarkt in een sporthal is een snuffelmarkt; dezelfde markt als
onderdeel van een evenement niet. -/
def art5_22_voorbeeldSporthal : Verkoopactiviteit :=
  { aanbieden := true, ambulanteHandel := false, ligging := .publiekGebouw,
    vastePlaats := true, fysiekeMiddelen := true, isMarkt := true,
    hoofdzakelijkTweedehands := true, opGemeentewetMarkt := false, opEvenement := false,
    winkelbezorging := false }

example : art5_22_snuffelmarkt art5_22_voorbeeldSporthal = true := by decide
example : art5_22_snuffelmarkt { art5_22_voorbeeldSporthal with opEvenement := true } = false := by
  decide
example : art5_23_overtreding art5_22_voorbeeldSporthal true false false = true := by decide

end Apv.H5
