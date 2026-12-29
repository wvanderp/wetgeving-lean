import Wetgeving.Rijk.BesluitVergoedingIncassokosten.Samenhang.BurgerlijkWetboek
import Wetgeving.Rijk.WetKwaliteitIncassodienstverlening.H03.Schuldenaar

/-!
# Scenario: een brief van een ongeregistreerd incassobureau

Mevrouw De Wit uit Spijkenisse moet sinds 1 september 2026 € 1.000 betalen aan een webwinkel. Op 15 november krijgt zij een brief van bureau Snel, dat niet in het
register staat. De webwinkel merkt dat en geeft de zaak op 1 december aan bureau Net, dat wel is geregistreerd. Net stuurt op 2 december een nette aanmaning
met veertien dagen de tijd. Zij betaalt niet. Wat is zij op 29 december schuldig, en aan wie?

Artikelen: 2, 4 en 18 van de wet, art. 6:96 en 6:119 BW en art. 2 van het Besluit vergoeding voor buitengerechtelijke incassokosten. De personen en bureaus zijn
verzonnen. De wettelijke rente is voor het voorbeeld 4%; de echte rentevoet is niet opgezocht. Bedragen in centen.
-/

namespace Wetgeving.WetKwaliteitIncassodienstverlening.Scenarios.BriefVanOngeregistreerdBureau

open BurgerlijkWetboek

def hoofdsom : Nat := 100000
def verzuim : Dag := Datum.nr ⟨2026, 9, 1⟩
def briefSnel : Dag := Datum.nr ⟨2026, 11, 15⟩
def vandaag : Dag := Datum.nr ⟨2026, 12, 29⟩

/-- Bureau Snel, voor de webwinkel, tegen mevrouw De Wit. -/
def werk : Incassowerk where
  beroepOfBedrijf := true
  band := .voorDerde
  schuldenaar := some { eigen := ⟨some "Spijkenisse", none⟩ }

def valt : Bool := art2_valtOnderWet (· == "Spijkenisse") werk

def snel : Inzet := { verrichter := { stand := .nooitGeregistreerd }, valtOnderWet := valt, begin := briefSnel }
def net : Inzet := { verrichter := { stand := .geregistreerd }, valtOnderWet := valt, begin := Datum.nr ⟨2026, 12, 1⟩ }

/-- De aanmaning van bureau Net. -/
def aanmaning : Aanmaning := ⟨Datum.nr ⟨2026, 12, 2⟩, true, true, 14⟩

/-- Zijn er volgens het Burgerlijk Wetboek incassokosten verschuldigd? -/
def kostenVolgensBW : Bool := art6_96_kostenVerschuldigd true true true (some aanmaning) none vandaag

/-- **De uitkomst.**

1. Aan Snel hoeft zij niets te betalen; aan Net wel. De schuld van € 1.000 blijft dus bestaan.
2. Incassokosten betaalt zij niet, ook niet aan Net. Zonder de brief van Snel was dat € 150 geweest.
3. De rente stopt op 15 november: € 8,21 in plaats van € 13,04. -/
theorem uitkomst :
    art4_verboden valt snel.verrichter = true ∧ art18_lid1_moetAanHemBetalen snel = false ∧ art18_lid1_moetAanHemBetalen net = true ∧
    kostenVolgensBW = true ∧ art18_lid2_incassokosten [snel, net] kostenVolgensBW hoofdsom = 0 ∧
    art18_lid2_incassokosten [net] kostenVolgensBW hoofdsom = 15000 ∧
    art18_lid1_rente (fun _ => 400) hoofdsom verzuim vandaag (some briefSnel) = 821 ∧
    art18_lid1_rente (fun _ => 400) hoofdsom verzuim vandaag none = 1304 := by decide +kernel

end Wetgeving.WetKwaliteitIncassodienstverlening.Scenarios.BriefVanOngeregistreerdBureau
