import Wetgeving.Rijk.WetVervolgfunctiesBewindspersonen.H01.Verboden

/-!
# Besluit regels vervolgfuncties bewindspersonen, art. 2 en 3

Bron: BWBR0052295, toestand 2026-02-20.
<https://wetten.overheid.nl/BWBR0052295/2026-02-20>
-/

namespace Wetgeving.BesluitVervolgfunctiesBewindspersonen

open AlgemeneTermijnenwet (einddag)
open Kalender (jarenLater)

/-- De drie soorten adviezen: over een vervolgfunctie, en over een ontheffing van art. 3 of art. 4 van de wet. -/
@[artikel "2" 1, artikel "3" 1]
inductive Adviessoort where
  | vervolgfunctie | ontheffingMinisterie | ontheffingContact
  deriving DecidableEq, Repr

/-- Art. 2 lid 2: wat er op het formulier moet staan. -/
@[artikel "2" 2]
inductive Gegeven where
  | naam | adres | woonplaats | telefoonnummer
  /-- a -/
  | voormaligeMinisteries
  /-- b -/
  | beleidsterreinen
  /-- c -/
  | dienstverbandOfOpdracht
  /-- d: contact met de toekomstige werkgever tijdens het ambt. -/
  | eerderContact
  /-- e -/
  | andereInformatie
  deriving DecidableEq, Repr

/-- De gegevens van de onderdelen a tot en met e. -/
@[artikel "2" 2]
def inhoudelijk : List Gegeven := [.voormaligeMinisteries, .beleidsterreinen, .dienstverbandOfOpdracht, .eerderContact, .andereInformatie]

/-- Art. 2 lid 2 en 3: wat verplicht is per soort advies. Bij een ontheffing gaat het om onderdeel a tot en met e. -/
@[artikel "2" 2, artikel "2" 3]
def verplicht : Adviessoort → List Gegeven
  | .vervolgfunctie => [.naam, .adres, .woonplaats, .telefoonnummer] ++ inhoudelijk
  | _ => inhoudelijk

/-- Art. 2 lid 1 van de wet en art. 2 lid 3 van dit besluit: wie de gegevens krijgt. -/
@[artikel "2" 2, artikel "2" 3]
inductive Ontvanger where
  | adviescollege | ministerPresident
  deriving DecidableEq, Repr

@[artikel "2" 2, artikel "2" 3]
def ontvanger : Adviessoort → Ontvanger
  | .vervolgfunctie => .adviescollege
  | _ => .ministerPresident

/-- Art. 2 lid 2: het verzoek wordt "enkel in behandeling genomen" met het juiste formulier, waarin deze gegevens staan. -/
@[artikel "2" 2]
def art2_lid2_inBehandeling (vastgesteldFormulier : Bool) (ingevuld : List Gegeven) : Bool :=
  vastgesteldFormulier && (verplicht .vervolgfunctie).all (ingevuld.contains ·)

/-- Eén ontbrekend gegeven is genoeg om het verzoek niet te behandelen. -/
theorem art2_lid2_volledig (l : List Gegeven) : art2_lid2_inBehandeling true l = true ↔ ∀ g, g ∈ l := by
  simp only [art2_lid2_inBehandeling, Bool.true_and, List.all_eq_true, List.contains_iff_mem]
  constructor
  · intro h g; exact h g (by cases g <;> decide)
  · intro h g _; exact h g

/-- Wie een ontheffing wil, geeft dezelfde inhoudelijke gegevens, maar aan de Minister-President in plaats van aan het college. -/
theorem art2_lid3_andereOntvanger (s : Adviessoort) : (∀ g ∈ inhoudelijk, g ∈ verplicht s) ∧
    (ontvanger s = .adviescollege ↔ s = .vervolgfunctie) := by
  cases s <;> decide

/-! ## Art. 3: bewaren -/

/-- Art. 3 lid 1: de laatste dag waarop de gegevens bewaard mogen worden, zes weken na het advies. Art. 5 van de Algemene termijnenwet maakt die wet ook
bij een algemene maatregel van bestuur van toepassing. -/
@[artikel "3" 1]
def art3_lid1_gegevensTot (advies : Dag) : Option Dag := einddag advies (.weken 6)

/-- Art. 3 lid 1 en 2: mogen de gegevens er op dag `op` nog zijn? `nodigVoorProcedure`: noodzakelijk voor een procedure in rechte. -/
@[artikel "3" 1, artikel "3" 2]
def art3_gegevensBewaren (advies op : Dag) (nodigVoorProcedure : Bool) : Bool :=
  nodigVoorProcedure || (art3_lid1_gegevensTot advies).any fun d => decide (op ≤ d)

/-- Art. 3 lid 3: het advies zelf blijft vijf jaar bewaard. -/
@[artikel "3" 3]
def art3_lid3_adviesTot (advies : Dag) : Dag := jarenLater advies 5

/-- **Het advies overleeft zijn onderbouwing.** Een advies van 19 mei 2026: de gegevens moeten na 30 juni 2026 weg, tenzij er een procedure loopt; het
advies blijft tot en met 19 mei 2031 bewaard. -/
theorem art3_adviesBlijftLanger :
    let a := Datum.nr ⟨2026, 5, 19⟩
    art3_gegevensBewaren a (Datum.nr ⟨2026, 6, 30⟩) false = true ∧ art3_gegevensBewaren a (Datum.nr ⟨2026, 7, 1⟩) false = false ∧
      art3_gegevensBewaren a (Datum.nr ⟨2026, 7, 1⟩) true = true ∧ art3_lid3_adviesTot a = Datum.nr ⟨2031, 5, 19⟩ := by decide +kernel

end Wetgeving.BesluitVervolgfunctiesBewindspersonen
