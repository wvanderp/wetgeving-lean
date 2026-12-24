import Wetgeving.Rijk.Grondwet.H01.Grondslag
import Basis.Verwijzing

/-!
# Wet op de rechterlijke organisatie: wat de wet aan een algemene maatregel van bestuur overlaat

Bron: BWBR0001830, toestand 2023-07-01_0, geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0001830/2024-02-09>
-/

namespace Wetgeving.WetOpDeRechterlijkeOrganisatie

open Wetgeving.Grondwet (Opdracht Grondslag)

/-- Een bepaling die iets aan een algemene maatregel van bestuur (AMvB) overlaat. -/
@[artikel "11", artikel "14" 4, artikel "16" 1, artikel "16" 6, artikel "21b" 1, artikel "25" 2, artikel "48a" 5, artikel "48b" 2, artikel "48b" 3,
  artikel "66" 5, artikel "66" 6, artikel "67" 5, artikel "67" 6, artikel "73" 3, artikel "85" 4, artikel "86" 1, artikel "86" 6, artikel "86" 7,
  artikel "86" 8, artikel "89" 3, artikel "90" 2, artikel "97" 1, artikel "98" 5, artikel "102" 5, artikel "104" 8, artikel "126" 4,
  artikel "130" 3, artikel "145" 2]
inductive Delegatiebepaling where
  | ordeVanDienst                     -- art. 11
  | eedEnVergoedingBuitengriffier     -- art. 14 lid 4
  | bestuurssalaris                   -- art. 16 lid 1
  | rechtspositieBestuur              -- art. 16 lid 6
  | zittingsplaatsen                  -- art. 21b lid 1
  | bevoegdhedenGerechtsambtenaren    -- art. 25 lid 2
  | beedigingPachtleden               -- art. 48a lid 5
  | vergoedingPachtleden              -- art. 48b lid 2
  | uitvoeringPachtleden              -- art. 48b lid 3
  | beedigingRaden                    -- art. 66 lid 5
  | kostuumRaden                      -- art. 66 lid 6: ook afwezigheid, afwisseling en vergoeding
  | beedigingPenitentiair             -- art. 67 lid 5
  | kostuumPenitentiair               -- art. 67 lid 6
  | eedWaarnemendGriffier             -- art. 73 lid 3
  | procedureAanbeveling              -- art. 85 lid 4
  | salarisRaad                       -- art. 86 lid 1
  | bevoegdhedenNietRechterlijkLid    -- art. 86 lid 6
  | bevoegdhedenRechterlijkLid        -- art. 86 lid 7
  | rechtspositieRaad                 -- art. 86 lid 8
  | bureau                            -- art. 89 lid 3
  | collegeVanAfgevaardigden          -- art. 90 lid 2
  | financiering                      -- art. 97 lid 1
  | begrotingsvoorstel                -- art. 98 lid 5
  | jaarplan                          -- art. 102 lid 5
  | verslag                           -- art. 104 lid 8
  | mandaatOM                         -- art. 126 lid 4
  | toelageVoorzitterCollege          -- art. 130 lid 3
  | opleiding                         -- art. 145 lid 2
  deriving DecidableEq, Repr

/-- Alle bepalingen. -/
def Delegatiebepaling.alle : List Delegatiebepaling :=
  [.ordeVanDienst, .eedEnVergoedingBuitengriffier, .bestuurssalaris, .rechtspositieBestuur, .zittingsplaatsen, .bevoegdhedenGerechtsambtenaren,
    .beedigingPachtleden, .vergoedingPachtleden, .uitvoeringPachtleden, .beedigingRaden, .kostuumRaden, .beedigingPenitentiair,
    .kostuumPenitentiair, .eedWaarnemendGriffier, .procedureAanbeveling, .salarisRaad, .bevoegdhedenNietRechterlijkLid,
    .bevoegdhedenRechterlijkLid, .rechtspositieRaad, .bureau, .collegeVanAfgevaardigden, .financiering, .begrotingsvoorstel, .jaarplan,
    .verslag, .mandaatOM, .toelageVoorzitterCollege, .opleiding]

theorem Delegatiebepaling.mem_alle (d : Delegatiebepaling) : d ∈ Delegatiebepaling.alle := by cases d <;> decide

/-- Mag de AMvB het verder aan een ministeriële regeling overlaten? Zo ja, dan staat er "bij of krachtens". -/
@[artikel "11", artikel "14" 4, artikel "16" 6, artikel "25" 2, artikel "73" 3, artikel "86" 6, artikel "86" 7, artikel "86" 8, artikel "89" 3,
  artikel "98" 5, artikel "102" 5, artikel "104" 8]
def Delegatiebepaling.doorgeven : Delegatiebepaling → Bool
  | .eedEnVergoedingBuitengriffier | .rechtspositieBestuur | .bevoegdhedenGerechtsambtenaren | .eedWaarnemendGriffier
  | .bevoegdhedenNietRechterlijkLid | .bevoegdhedenRechterlijkLid | .rechtspositieRaad | .bureau | .begrotingsvoorstel | .jaarplan
  | .verslag => true
  | _ => false

/-- Moet de maatregel er komen? Alleen bij "kunnen" niet. -/
@[artikel "85" 4, artikel "98" 5, artikel "102" 5, artikel "104" 8]
def Delegatiebepaling.verplicht : Delegatiebepaling → Bool
  | .procedureAanbeveling | .begrotingsvoorstel | .jaarplan | .verslag => false
  | _ => true

/-- Het ontwerp gaat ten minste zoveel weken naar beide kamers (art. 21b lid 1 en 97 lid 3). -/
@[artikel "21b" 1, artikel "97" 3]
def Delegatiebepaling.voorhangWeken : Delegatiebepaling → Option Nat
  | .zittingsplaatsen | .financiering => some 4
  | _ => none

/-- **Het parlement ziet vooraf alleen waar rechtspraak plaatsvindt en hoe zij wordt betaald.** -/
theorem voorhang_twee (d : Delegatiebepaling) : d.voorhangWeken.isSome = true ↔ d = .zittingsplaatsen ∨ d = .financiering := by cases d <;> decide

/-- **Wat eerst langs het parlement gaat, mag de regering daarna niet aan een minister overlaten.** -/
theorem voorhang_nietDoorgeven (d : Delegatiebepaling) (h : d.voorhangWeken.isSome = true) : d.doorgeven = false ∧ d.verplicht = true := by
  cases d <;> first | exact ⟨rfl, rfl⟩ | exact absurd h (by decide)

/-- Art. 97 lid 2: over de financieringsregels geeft de Raad eerst zijn zienswijze; de nota van toelichting zegt waar en waarom daarvan is afgeweken. -/
@[artikel "97" 2, artikel "97" 3]
def financieringsregelsInOrde (raadGehoord afwijkingToegelicht : Bool) (wekenVoorhang : Nat) : Bool :=
  raadGehoord && afwijkingToegelicht && Delegatiebepaling.financiering.voorhangWeken.all fun w => decide (w ≤ wekenVoorhang)

/-- Voor de Grondwet is een AMvB "krachtens de wet". Art. 116 lid 2 draagt de wetgever op de inrichting te "regelen"; dat laat delegatie toe. -/
theorem delegatie_grondwettig (o : Opdracht) (h : o.term = .regelen) : o.nageleefd (some .krachtensWet) = true := by
  simp [Grondwet.Opdracht.nageleefd, h]
  decide

end Wetgeving.WetOpDeRechterlijkeOrganisatie
