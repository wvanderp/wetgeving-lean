import Wetgeving.Rijk.Comptabiliteitswet2016.H01.Begrippen
import Wetgeving.Rijk.WetOpenOverheid.H02.Reikwijdte
import Wetgeving.Rijk.WetOpenOverheid.H08.Bijlage

/-!
# Comptabiliteitswet 2016, hoofdstuk 7 § 5: openbaarheid bij de Rekenkamer (art. 7.41 en 7.42)

Bron: BWBR0039429, toestand van 4 juni 2026.
<https://wetten.overheid.nl/BWBR0039429/2026-06-04>

De bijlage bij de Wet open overheid zet haar eigen regels opzij voor deze paragraaf. De wet neemt daarna de uitzonderingen van die wet weer over, en voegt er een toe.
-/

namespace Wetgeving.Comptabiliteitswet2016

/-- Informatie die bij de Rekenkamer ligt (art. 7.41 lid 1). -/
@[artikel "7.41" 1]
structure Rekenkamerinformatie where
  /-- De passage zoals de Wet open overheid haar beoordeelt, zonder de bijlage. -/
  passage : WetOpenOverheid.Passage
  /-- 2°: de Rekenkamer verzamelde haar voor haar wettelijke taak. -/
  verzameldVoorTaak : Bool
  deriving DecidableEq, Repr

/-- Art. 7.41 lid 1: is de informatie openbaar? Art. 5.4 en 5.4a Wet open overheid staan niet in de lijst van de bijlage en gelden dus rechtstreeks. -/
@[artikel "7.41" 1]
def Rekenkamerinformatie.openbaar (i : Rekenkamerinformatie) : Bool := { i.passage with bijlagebepaling := false }.moetOpenbaar && !i.verzameldVoorTaak

/-- Art. 7.42: mag de Rekenkamer de informatie in haar rapport zetten? Zij moet dat nodig vinden, en vinden dat geen uitzondering van art. 5.1 of 5.2 aan de orde is. -/
@[artikel "7.42"]
def Rekenkamerinformatie.magInRapport (i : Rekenkamerinformatie) (nodigVolgensRekenkamer : Bool) : Bool := nodigVolgensRekenkamer && { i.passage with bijlagebepaling := false }.moetOpenbaar

/-- De paragraaf staat in de bijlage van de Wet open overheid, voor zover de documenten bij de Rekenkamer berusten. -/
theorem bijlage_noemtParagraaf5 : WetOpenOverheid.bijlage.any (fun r => r.regeling == "Comptabiliteitswet 2016" && r.bepalingen == "hoofdstuk 7, paragraaf 5, voor zover de documenten berusten bij de Algemene Rekenkamer") = true := by decide +kernel

/-- **Wat de Rekenkamer bij een ministerie ophaalt, is bij haar niet op te vragen, ook als er niets geheims in staat.** De Wet open overheid zelf verplicht haar nergens toe (de bijlage); alleen deze wet doet dat, voor haar eigen stukken. In een rapport kan dezelfde informatie wel staan. -/
theorem rekenkamer_verzameld (p : WetOpenOverheid.Passage) : (Rekenkamerinformatie.mk p true).openbaar = false ∧ { p with bijlagebepaling := true }.moetOpenbaar = false ∧ (Rekenkamerinformatie.mk {} true).magInRapport true = true ∧ (Rekenkamerinformatie.mk {} false).openbaar = true ∧ (Rekenkamerinformatie.mk {} true).magInRapport false = false := by
  refine ⟨by simp [Rekenkamerinformatie.openbaar], by simp [WetOpenOverheid.Passage.moetOpenbaar], by decide, by decide, by decide⟩

/-- Ook uitstootgegevens, die nergens geheim mogen blijven, zijn bij de Rekenkamer niet op te vragen als zij ze voor een onderzoek verzamelde. Bij het ministerie wel. -/
theorem rekenkamer_emissies (l : List WetOpenOverheid.Belang) : ({ soort := .emissies, belangen := l } : WetOpenOverheid.Passage).moetOpenbaar = true ∧ (Rekenkamerinformatie.mk { soort := .emissies, belangen := l } true).openbaar = false ∧ (Rekenkamerinformatie.mk { soort := .emissies, belangen := l } false).openbaar = true := by
  refine ⟨WetOpenOverheid.emissies_openbaar l, by simp [Rekenkamerinformatie.openbaar], ?_⟩
  have h := WetOpenOverheid.emissies_openbaar l
  simpa [Rekenkamerinformatie.openbaar] using h

/-- Art. 7.41 lid 2: moet de Rekenkamer het Woo-verzoek doorsturen? Als de informatie voor een onderzoek kwam van een orgaan waarvoor de Wet open overheid geldt (art. 2.2). -/
@[artikel "7.41" 2]
def moetDoorzenden (voorOnderzoek orgaanPubliekrechtelijk openbaarGezag : Bool) (afkomstigVan : Awb.Art1_1_Instantie) : Bool := voorOnderzoek && WetOpenOverheid.art2_2_vanToepassing orgaanPubliekrechtelijk openbaarGezag afkomstigVan

/-- **Wie bij het verkeerde loket vraagt, wordt doorgestuurd, behalve als de stukken van de CTIVD komen.** Voor die commissie geldt de Wet open overheid niet, dus loopt het verzoek dood. Stukken van de Tweede Kamer of een ministerie gaan wel terug, die van een gewoon bedrijf niet. -/
theorem doorzenden_ctivd (v p g : Bool) : moetDoorzenden v p g (.staatsorgaan .commissieVanToezichtInlichtingendiensten) = false ∧ moetDoorzenden true true g (.staatsorgaan .statenGeneraal) = true ∧ moetDoorzenden false p g (.staatsorgaan .statenGeneraal) = false ∧ moetDoorzenden true p g .ander = (p || g) := by
  cases v <;> cases p <;> cases g <;> decide

end Wetgeving.Comptabiliteitswet2016
