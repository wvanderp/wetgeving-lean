import Basis.Verwijzing
import Wetgeving.Rijk.WetOpDeIdentificatieplicht.H01.Documenten

/-!
# Politiewet 2012: ambtenaren van politie en de politietaak

Bron: BWBR0031788, toestand 2023-02-18_0, geldend op 9 februari 2024. Art. 1 lid 1 onder b
(met art. 25 lid 1), 2, 3 en 8. De wet deelt art. 1 en 2 in bij hoofdstuk 1; art. 3 en 8 staan
hier omdat zij bij de kwalificatie van de ambtenaar horen.
-/

namespace Wetgeving.Politiewet2012

/-- Art. 2: waarvoor iemand is aangesteld. -/
@[artikel "2"]
inductive Taakaanstelling where
  | politietaak
  | technischAdministratiefAnders
  deriving DecidableEq, Repr

/-- Een aanstelling in de zin van art. 2. -/
inductive Aanstelling where
  | politie (t : Taakaanstelling)                -- onder a en b
  | vrijwilligePolitie (t : Taakaanstelling)     -- onder c
  | rijksrecherche (t : Taakaanstelling)         -- onder d
  | geen
  deriving DecidableEq, Repr

/-- Art. 2: ambtenaar van politie in de zin van de wet. -/
@[artikel "2"]
def art2_ambtenaarVanPolitie : Aanstelling → Bool
  | .geen => false
  | _ => true

/-- Aangesteld voor de uitvoering van de politietaak: de groep van art. 7, 8 en Sv 141 onder b. -/
@[artikel "2"]
def art2_voorPolitietaak : Aanstelling → Bool
  | .politie .politietaak | .vrijwilligePolitie .politietaak | .rijksrecherche .politietaak => true
  | _ => false

/-- Art. 1 lid 1 onder b met art. 25 lid 1: "politie" is het landelijke politiekorps. De
rijksrecherche is wel ambtenaar van politie (art. 2 onder d), maar hoort niet tot dat korps.
Deze kwalificatie vult "functionarissen van de Nationale Politie" in APV 6:2 lid 1 in. -/
@[artikel "1" 1]
def functionarisNationalePolitie : Aanstelling → Bool
  | .politie _ | .vrijwilligePolitie _ => true
  | _ => false

/-- Art. 3: de onderdelen van de politietaak. -/
@[artikel "3"]
inductive Taak where
  | handhavingRechtsorde
  | hulpverlening
  deriving DecidableEq, Repr

/-- Art. 3: het optreden hoort bij de politietaak als het de rechtsorde handhaaft of hulp
verleent, in ondergeschiktheid aan het bevoegd gezag en volgens de geldende rechtsregels. -/
@[artikel "3"]
def art3_politietaak (taak : Option Taak) (ondergeschiktAanGezag volgensRechtsregels : Bool) : Bool :=
  taak.isSome && ondergeschiktAanGezag && volgensRechtsregels

/-- Art. 8 leden 1–2: inzage van een identiteitsbewijs vorderen. `boa`: buitengewoon
opsporingsambtenaar als bedoeld in art. 142 lid 1 Sv. -/
@[artikel "8"]
def art8_magIdentiteitsbewijsVorderen (a : Aanstelling) (boa redelijkerwijsNoodzakelijk : Bool) :
    Bool :=
  (art2_voorPolitietaak a || boa) && redelijkerwijsNoodzakelijk

/-- Art. 8 met art. 2 Wet op de identificatieplicht: wie moet het identiteitsbewijs tonen. -/
@[artikel "8"]
def art8_toonplicht (a : Aanstelling) (boa noodzakelijk : Bool) (geboren op : Datum) : Bool :=
  WetOpDeIdentificatieplicht.art2_toonplicht geboren op
    (art8_magIdentiteitsbewijsVorderen a boa noodzakelijk)

/-- Wie bij het landelijke korps hoort, is ambtenaar van politie; omgekeerd niet altijd. -/
theorem functionaris_isAmbtenaar (a : Aanstelling) (h : functionarisNationalePolitie a = true) :
    art2_ambtenaarVanPolitie a = true := by cases a <;> simp_all [functionarisNationalePolitie,
      art2_ambtenaarVanPolitie]

example : art2_ambtenaarVanPolitie (.rijksrecherche .politietaak) = true ∧
    functionarisNationalePolitie (.rijksrecherche .politietaak) = false := by decide

/-- Optreden zonder taak, zonder gezag erboven of tegen de regels is geen politietaak. -/
theorem art3_elkeEis (t : Taak) (g r : Bool) : (art3_politietaak (some t) g r = true ↔ g = true ∧ r = true) ∧ art3_politietaak none g r = false := by cases g <;> cases r <;> simp [art3_politietaak]

/-- **Een agent mag niet zomaar om een paspoort vragen, en een kind van dertien hoeft het niet te hebben.** De plicht begint op de veertiende verjaardag, en alleen als de vraag redelijkerwijs nodig is. Een buitengewoon
opsporingsambtenaar kan hetzelfde. -/
theorem art8_veertien (boa n : Bool) : let agent := Aanstelling.politie .politietaak
    art8_toonplicht agent boa n ⟨2012, 6, 1⟩ ⟨2026, 6, 1⟩ = n ∧ art8_toonplicht agent boa n ⟨2012, 6, 2⟩ ⟨2026, 6, 1⟩ = false ∧ art8_magIdentiteitsbewijsVorderen agent boa n = n ∧
      art8_magIdentiteitsbewijsVorderen .geen boa n = (boa && n) := by
  cases boa <;> cases n <;> decide

end Wetgeving.Politiewet2012
