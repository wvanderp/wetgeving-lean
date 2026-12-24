import Basis.Kalender
import Wetgeving.Rijk.Gemeentewet.H01.Gemeentebestuur
import Wetgeving.Rijk.WetBasisregistratiePersonen.H01.Algemeen

/-!
# Gemeentewet, Titel I: begripsbepalingen (art. 1–3 en 5) en de citeertitel (art. 310)

Bron: BWBR0005416, toestand 31 januari 2024, geldend op de peildatum 9 februari 2024.
<https://wetten.overheid.nl/BWBR0005416/2024-02-09>
-/

namespace Wetgeving.Gemeentewet

/-- Een inwonertal dat het CBS openbaar heeft gemaakt, met de dag waarop het betrekking heeft. -/
@[artikel "1"]
structure Inwonertal where
  aantal : Nat
  per : Datum
  deriving DecidableEq, Repr

/-- Art. 1 lid 1: het aantal inwoners is dat "per 1 januari". -/
@[artikel "1" 1]
def art1_lid1_telt (i : Inwonertal) : Bool := i.per.maand == 1 && i.per.dag == 1

/-- Art. 1 lid 2, eerste zin: voor de grootte van de raad geldt 1 januari van het jaar vóór het verkiezingsjaar. -/
@[artikel "1" 2]
def art1_lid2_peildatum (verkiezing : Datum) : Datum := ⟨verkiezing.jaar - 1, 1, 1⟩

/-- Art. 1 lid 2, tweede zin: "de eerste dag van de vierde maand voorafgaande aan de maand van de kandidaatstelling". -/
@[artikel "1" 2]
def art1_lid2_latere (kandidaatstelling : Datum) : Datum :=
  if 4 < kandidaatstelling.maand then ⟨kandidaatstelling.jaar, kandidaatstelling.maand - 4, 1⟩
  else ⟨kandidaatstelling.jaar - 1, kandidaatstelling.maand + 8, 1⟩

/-- Art. 1 lid 2: het inwonertal voor art. 8. Het CBS "kan" op verzoek van de raad een later cijfer vaststellen, als aannemelijk
is dat intussen een grens van art. 8 is overschreden; dat cijfer gaat dan voor (`later`). -/
@[artikel "1" 2]
def art1_lid2_inwonertal (opPeildatum : Nat) (verzoekVanRaad grensAannemelijkOverschreden : Bool) (later : Option Nat) : Nat :=
  if verzoekVanRaad && grensAannemelijkOverschreden then later.getD opPeildatum else opPeildatum

/-- Bij de verkiezing van 16 maart 2022 (kandidaatstelling op 31 januari) telden de cijfers van 1 januari 2021 of, op verzoek,
van 1 september 2021. -/
example : art1_lid2_peildatum ⟨2022, 3, 16⟩ = ⟨2021, 1, 1⟩ ∧ art1_lid2_latere ⟨2022, 1, 31⟩ = ⟨2021, 9, 1⟩ := by decide

/-- Art. 3: het vermoeden uit de basisregistratie personen, "behoudens bewijs van het tegendeel". `G` is het type van de
gemeenten; `tegenbewijs` is de gemeente waar iemand werkelijk blijkt te wonen, of `some none` als dat in geen gemeente is. -/
@[artikel "3"]
def art3_woonplaats {G : Type} (inschrijving : Option (WetBasisregistratiePersonen.Persoonslijststatus × G))
    (tegenbewijs : Option (Option G)) : Option G :=
  match tegenbewijs with
  | some w => w
  | none => inschrijving.bind fun (p, g) =>
      if WetBasisregistratiePersonen.art1_1_f_ingezetene p then some g else none

/-- Art. 2: ingezetenen zijn "zij die hun werkelijke woonplaats in de gemeente hebben". -/
@[artikel "2"]
def art2_ingezetene {G : Type} [DecidableEq G] (werkelijkeWoonplaats : Option G) (gemeente : G) : Bool :=
  werkelijkeWoonplaats == some gemeente

/-- De inschrijving alleen maakt niemand ingezetene: blijkt iemand elders te wonen, dan telt dat. -/
theorem art3_inschrijvingWijkt {G : Type} [DecidableEq G] (i : Option (WetBasisregistratiePersonen.Persoonslijststatus × G))
    (g h : G) (hgh : h ≠ g) : art2_ingezetene (art3_woonplaats i (some (some h))) g = false := by
  simp [art2_ingezetene, art3_woonplaats, hgh]

/-- Art. 5 onder a: het gemeentebestuur is "ieder bevoegd orgaan van de gemeente": niet alleen de drie van art. 6, maar ook
bijvoorbeeld een bestuurscommissie. -/
@[artikel "5"]
inductive Gemeentebestuur where
  | orgaan (o : Orgaan)
  /-- Een ander orgaan met een bevoegdheid, zoals een bestuurscommissie (art. 83), de rekenkamer of de heffingsambtenaar. -/
  | ander (bevoegd : Bool)
  deriving DecidableEq, Repr

@[inherit_doc Gemeentebestuur, artikel "5"]
def art5_a_gemeentebestuur : Gemeentebestuur → Bool
  | .orgaan _ => true
  | .ander b => b

/-- Art. 5 onder b en c: vaste afkortingen. "Onze Minister" zonder meer is die van BZK; "Onze Minister wie het aangaat" kan een
andere zijn. -/
@[artikel "5"]
inductive Minister where
  /-- Onder b: de Minister van Binnenlandse Zaken en Koninkrijksrelaties. -/
  | onzeMinister
  | wieHetAangaat
  deriving DecidableEq, Repr

/-- Art. 310: "Deze wet kan worden aangehaald als: Gemeentewet." -/
@[artikel "310"]
def art310_citeertitel : String := "Gemeentewet"

end Wetgeving.Gemeentewet
