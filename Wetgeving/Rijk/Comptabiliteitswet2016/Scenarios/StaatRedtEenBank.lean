import Wetgeving.Rijk.Comptabiliteitswet2016.H04.Rechtshandelingen

/-!
# Scenario: de Staat wil een bank redden, en de Eerste Kamer heeft vragen

**Het verhaal.** Een verzonnen bank dreigt om te vallen. De minister van Financiën wil er namens de Staat twee miljard euro eigen vermogen in steken en meldt dat op maandag 1 februari 2027 schriftelijk aan beide Kamers. Een week later vragen twintig senatoren om nadere inlichtingen.
De minister antwoordt pas op 1 maart. De aandeelhouders willen op 3 maart tekenen, dertig dagen na de melding.

**De vragen.** Mag de Staat op 3 maart tekenen? Zo nee, wanneer wel? En wat als de minister toch tekent?

**De artikelen.** Art. 4.7 lid 1 onder b (eigen vermogen), lid 2 (een vijfde van een Kamer), lid 3 (uitzonderingen), lid 4 (Rekenkamer) en 4.9 (geldigheid) Comptabiliteitswet 2016; art. 51 Grondwet (75 senatoren).
-/

namespace Wetgeving.Comptabiliteitswet2016.Scenarios.StaatRedtEenBank

def dag (maand d : Nat) : Dag := Datum.nr ⟨2027, maand, d⟩

/-- Twintig senatoren vragen op 8 februari om inlichtingen; het antwoord komt op 1 maart. -/
def vraagSenaat : Inlichtingenverzoek := ⟨.eerste, 20, dag 2 8, some (dag 3 1)⟩

def voornemen : Deelnemingsvoornemen := ⟨.eigenVermogen, [], some ⟨.privaatrechtelijk, dag 2 1, [vraagSenaat]⟩, false⟩

/-- Zonder die vraag, of met te weinig senatoren. -/
def zonderVraag : Deelnemingsvoornemen := { voornemen with voorhang := some ⟨.privaatrechtelijk, dag 2 1, []⟩ }
def veertienSenatoren : Deelnemingsvoornemen := { voornemen with voorhang := some ⟨.privaatrechtelijk, dag 2 1, [{ vraagSenaat with leden := 14 }]⟩ }

/-- **Op 3 maart mag de Staat nog niet tekenen; op 15 maart wel**, veertien dagen na het antwoord. Zonder de vraag, of met veertien senatoren in plaats van twintig, had het op 3 maart gekund. De Rekenkamer hoeft er niet over mee te praten, want er wordt niets opgericht. Tekent de minister toch op 3 maart, dan is het
contract geldig: de bank heeft haar geld, en de minister iets uit te leggen. Bij een wettelijke grondslag voor de redding was er geen voorhang nodig geweest. -/
theorem uitkomst : voornemen.magOp (dag 3 3) = false ∧ voornemen.magOp (dag 3 14) = false ∧ voornemen.magOp (dag 3 15) = true ∧ zonderVraag.magOp (dag 3 3) = true ∧ zonderVraag.magOp (dag 3 2) = false ∧ veertienSenatoren.magOp (dag 3 3) = true ∧
    (Naleving.mk true (voornemen.magOp (dag 3 3)) true).geldig = true ∧ { voornemen with uitzonderingen := [.wettelijkeGrond], voorhang := none }.magOp (dag 2 1) = true := by decide +kernel

end Wetgeving.Comptabiliteitswet2016.Scenarios.StaatRedtEenBank
