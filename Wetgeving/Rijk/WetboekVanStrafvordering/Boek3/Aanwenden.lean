import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Uitdrukkingen

/-!
# Wetboek van Strafvordering, Boek 3, titel V en VI: rechtsmiddelen instellen, intrekken en afstand (art. 449–455)

Bron: BWBR0001903, toestand 2024-01-01_0, geldend op 9 februari 2024.
-/

namespace Wetgeving.WetboekVanStrafvordering

/-- Hoe een rechtsmiddel wordt ingesteld, met de dag die telt (art. 449–451b). -/
@[artikel "449" 1, artikel "449" 2, artikel "450" 1, artikel "451a" 1, artikel "451b" 1]
inductive Instelwijze where
  /-- Art. 449 lid 1: een verklaring op de griffie. -/
  | griffie (dag : Dag)
  /-- Art. 449 lid 2: een aangetekende brief van wie op een niet onherroepelijk vonnis is aangehouden; telt vanaf ontvangst. -/
  | brief (verzonden ontvangen : Dag) (aangehoudenOpVonnis : Bool)
  /-- Art. 450 lid 1 onder a: een advocaat die verklaart te zijn gevolmachtigd. -/
  | advocaat (dag : Dag)
  /-- Art. 450 lid 1 onder b: een schriftelijk gemachtigde; `griffiemedewerker`: dan met instemming met ontvangst van de oproeping (lid 3). -/
  | gemachtigde (dag : Dag) (griffiemedewerker instemming : Bool)
  /-- Art. 451a: via het hoofd van het gesticht; telt vanaf inschrijving daar. -/
  | gesticht (ingeschreven ontvangenGriffie : Dag) (ingesloten : Bool)
  /-- Art. 451b: de bedreigde getuige bij de officier. -/
  | getuige (ontvangenOfficier : Dag)
  deriving DecidableEq, Repr

/-- De dag waarop het rechtsmiddel geldt als ingesteld; `none` als deze weg niet openstaat. -/
@[artikel "449" 1, artikel "449" 2, artikel "449" 3, artikel "450" 1, artikel "450" 3, artikel "450" 4, artikel "451a" 1, artikel "451a" 2,
  artikel "451b" 1, artikel "451b" 2, artikel "451b" 3]
def Instelwijze.dag : Instelwijze → Option Dag
  | .griffie d | .advocaat d | .getuige d => some d
  | .brief _ ontvangen aangehouden => if aangehouden then some ontvangen else none
  | .gemachtigde d medewerker instemming => if medewerker && !instemming then none else some d
  | .gesticht ingeschreven _ ingesloten => if ingesloten then some ingeschreven else none

/-- Art. 449–451b en 408: is het rechtsmiddel op tijd ingesteld? -/
@[artikel "449" 1, artikel "449" 2, artikel "451a" 2]
def Instelwijze.opTijd (w : Instelwijze) (uiterlijk : Dag) : Bool := w.dag.any (fun d => decide (d ≤ uiterlijk))

/-- **Een gewone brief of een brief van een vrije verdachte telt niet**, hoe tijdig ook. -/
theorem art449_briefVanVrije (v o u : Dag) : (Instelwijze.brief v o false).opTijd u = false := rfl

/-- **Wie vastzit in een gesticht, draagt het risico van de post niet; wie een brief stuurt wel.** -/
theorem art451a_risicoPost (d u later : Dag) (h : d ≤ u) (l : u < later) :
    (Instelwijze.gesticht d later true).opTijd u = true ∧ (Instelwijze.brief d later true).opTijd u = false := by
  have h' : ¬ later ≤ u := Nat.not_le.mpr l
  simp [Instelwijze.opTijd, Instelwijze.dag, h, h']

/-- Art. 450 lid 2, 5 en 6: de gemachtigde ontvangt de oproeping; dat geldt als uitreiking in persoon, ook als hij weigert. Een afschrift gaat naar het
opgegeven adres. -/
@[artikel "450" 2, artikel "450" 5, artikel "450" 6]
def art450_inPersoon (gemachtigdeSteltHogerBeroepIn aangeboden : Bool) : Bool := gemachtigdeSteltHogerBeroepIn && aangeboden

/-- Art. 450 lid 7: na elektronisch instellen gaan ook mededelingen elektronisch, tenzij de dagvaarding niet binnen drie dagen zo komt. -/
@[artikel "450" 7]
def art450_elektronisch (viaVoorziening : Bool) (dagenTotDagvaarding : Nat) : Bool := viaVoorziening && decide (dagenTotDagvaarding ≤ 3)

/-- Art. 451, 451a lid 3–4 en 452: van elk rechtsmiddel een akte en een aantekening in het register. Schrifturen kunnen ook door een gemachtigde
worden ingediend, in cassatie alleen door een gevolmachtigde advocaat. -/
@[artikel "451" 1, artikel "451" 2, artikel "451" 3, artikel "451" 4, artikel "451" 5, artikel "451a" 3, artikel "451a" 4, artikel "452" 1,
  artikel "452" 2, artikel "452" 3, artikel "452" 4]
def art452_schriftuur (cassatie gevolmachtigdAdvocaat zelfOfGemachtigde : Bool) : Bool := gevolmachtigdAdvocaat || (!cassatie && zelfOfGemachtigde)

/-- Art. 453 lid 1 en 2: wie kan intrekken, tot de behandeling begint? Wie het instelde, en bij de officier ook de advocaat-generaal. -/
@[artikel "453" 1, artikel "453" 2]
def art453_intrekken (behandelingBegonnen doorIndiener doorAGvanOfficiersberoep : Bool) : Bool :=
  !behandelingBegonnen && (doorIndiener || doorAGvanOfficiersberoep)

/-- Art. 453 lid 1 en 3: na intrekking of afstand kan hetzelfde rechtsmiddel niet opnieuw. -/
@[artikel "453" 1, artikel "453" 3]
def art453_opnieuw (ingetrokken afstand : Bool) : Bool := !ingetrokken && !afstand

/-- Art. 454 en 455: intrekken gaat zoals instellen; de verdachte en de benadeelde partij die van het beroep wisten, krijgen bericht. -/
@[artikel "454" 1, artikel "454" 2, artikel "454" 3, artikel "454" 4, artikel "454" 5, artikel "455" 1, artikel "455" 2]
def art455_bericht (doorOM benadeeldeWasIngelicht : Bool) : Bool := doorOM || benadeeldeWasIngelicht

end Wetgeving.WetboekVanStrafvordering
