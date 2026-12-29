import Wetgeving.Rijk.BesluitVervolgfunctiesBewindspersonen.H01.Gegevens

/-!
# Regeling vervolgfuncties bewindspersonen, art. 2 en 3 en de bijlage

Bron: BWBR0052299, toestand 2026-02-20.
<https://wetten.overheid.nl/BWBR0052299/2026-02-20>
-/

namespace Wetgeving.RegelingVervolgfunctiesBewindspersonen

open BesluitVervolgfunctiesBewindspersonen (Adviessoort Gegeven verplicht)
open WetVervolgfunctiesBewindspersonen (Toetspunt Oordeel art2_hoorgelegenheden)

/-- Hoe een verzoek om advies binnenkomt. -/
@[artikel "2" 1, artikel "3" 1]
inductive Indiening where
  /-- Art. 2 lid 1: door de betrokkene, met het formulier op de website van het college. -/
  | formulierOpWebsite
  /-- Art. 3 lid 1: schriftelijk, door de Minister-President. -/
  | schriftelijkDoorMP
  deriving DecidableEq, Repr

/-- Art. 2 lid 1 en 3 lid 1: de juiste weg per soort advies. -/
@[artikel "2" 1, artikel "3" 1]
def juisteWeg : Adviessoort → Indiening
  | .vervolgfunctie => .formulierOpWebsite
  | _ => .schriftelijkDoorMP

/-- Alleen over een vervolgfunctie gaat de betrokkene zelf naar het college; dat past bij wie volgens het besluit de gegevens krijgt. -/
theorem juisteWeg_pastBijBesluit (s : Adviessoort) :
    juisteWeg s = .formulierOpWebsite ↔ BesluitVervolgfunctiesBewindspersonen.ontvanger s = .adviescollege := by cases s <;> decide

/-- Art. 2 lid 2: het college wijst schriftelijk op het recht om te worden gehoord, elke keer dat art. 2 lid 4 of 6 van de wet dat recht geeft. -/
@[artikel "2" 2]
def art2_lid2_mededelingen (o : Oordeel) : Nat := art2_hoorgelegenheden o

/-- Een negatief advies kan er niet zijn zonder twee brieven over het horen. -/
theorem art2_lid2_negatief : art2_lid2_mededelingen .nietAanvaardbaar = 2 ∧ art2_lid2_mededelingen .aanvaardbaar = 1 := ⟨rfl, rfl⟩

/-- Art. 3 lid 2 en 3: wat de betrokkene bij een ontheffing aan de Minister-President geeft. -/
@[artikel "3" 2, artikel "3" 3]
structure Ontheffingsverzoek where
  reden : Bool
  motivering : Bool
  reikwijdte : Bool
  deriving DecidableEq, Repr

/-- Art. 3 lid 2 en 3: het verzoek is compleet. De reikwijdte is alleen nodig bij zakelijk contact. -/
@[artikel "3" 2, artikel "3" 3]
def Ontheffingsverzoek.compleet (v : Ontheffingsverzoek) : Adviessoort → Bool
  | .vervolgfunctie => false
  | .ontheffingMinisterie => v.reden && v.motivering
  | .ontheffingContact => v.reden && v.motivering && v.reikwijdte

/-- Wat compleet is voor contact met ambtenaren, is het ook voor een baan bij het ministerie. Andersom ontbreekt de reikwijdte nog. -/
theorem compleet_contactZwaarder (v : Ontheffingsverzoek) :
    v.compleet .ontheffingContact = true ↔ v.compleet .ontheffingMinisterie = true ∧ v.reikwijdte = true := by
  simp [Ontheffingsverzoek.compleet]

/-! ## Bijlage: het formulier -/

/-- De gegevens waarnaar het formulier met een eigen vraag vraagt (vraag 1 tot en met 4 en 6). "Adres" is gelezen als adres met woonplaats. -/
@[artikel "2" 1]
def formulier_vraagtNaar : Gegeven → Bool
  | .eerderContact => false
  | _ => true

/-- **Het formulier vraagt niet apart naar eerder contact met de nieuwe werkgever, terwijl het besluit dat gegeven verplicht stelt.** Alleen de toelichting
noemt het, als hulpvraag. Wie het formulier precies volgt, kan dus een verzoek indienen dat niet in behandeling mag worden genomen. -/
theorem formulier_misteEenGegeven (g : Gegeven) :
    (g ∈ verplicht .vervolgfunctie ∧ formulier_vraagtNaar g = false ↔ g = .eerderContact) ∧
      BesluitVervolgfunctiesBewindspersonen.art2_lid2_inBehandeling true ((verplicht .vervolgfunctie).filter formulier_vraagtNaar) = false := by
  cases g <;> decide

/-- De vier criteria op het formulier. -/
@[artikel "2" 1]
inductive Criterium where
  | belangenverstrengeling | geheimhouding | draaideurverbod | lobbyverbod
  deriving DecidableEq, Repr

/-- Bij welk criterium een toetspunt van art. 2 lid 3 van de wet hoort. -/
@[artikel "2" 1]
def criterium : Toetspunt → Criterium
  | .vertrouwelijkeInzichten | .beloningVoorGunsten => .belangenverstrengeling
  | .geheimhouding => .geheimhouding
  | .terugNaarMinisterie => .draaideurverbod
  | .zakelijkContact => .lobbyverbod

/-- Het formulier noemt geen criterium dat niet in de wet staat. -/
theorem criterium_uitDeWet (c : Criterium) : ∃ t, criterium t = c := by
  cases c
  · exact ⟨.beloningVoorGunsten, rfl⟩
  · exact ⟨.geheimhouding, rfl⟩
  · exact ⟨.terugNaarMinisterie, rfl⟩
  · exact ⟨.zakelijkContact, rfl⟩

/-- Het formulier belooft: "Alle gegevens uit dit formulier worden zes weken na de aanvraag verwijderd". -/
@[artikel "2" 1]
def formulier_verwijderdOp (aanvraag : Dag) : Option Dag := AlgemeneTermijnenwet.einddag aanvraag (.weken 6)

/-- **Het formulier telt vanaf de aanvraag, het besluit vanaf het advies.** Aanvraag op 21 april 2026, advies op 19 mei 2026: volgens het formulier zijn de
gegevens op 2 juni 2026 weg, volgens het besluit mogen zij tot en met 30 juni 2026 blijven. -/
theorem formulier_andereTermijn :
    formulier_verwijderdOp (Datum.nr ⟨2026, 4, 21⟩) = some (Datum.nr ⟨2026, 6, 2⟩) ∧
      BesluitVervolgfunctiesBewindspersonen.art3_lid1_gegevensTot (Datum.nr ⟨2026, 5, 19⟩) = some (Datum.nr ⟨2026, 6, 30⟩) := by decide +kernel

end Wetgeving.RegelingVervolgfunctiesBewindspersonen
