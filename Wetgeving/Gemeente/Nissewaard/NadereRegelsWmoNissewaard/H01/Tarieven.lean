import Basis.Verwijzing
import Basis.Looptijd
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender

/-!
# Nadere regels maatschappelijke ondersteuning Nissewaard 2027

Bron: CVDR775490, versie 1, geldig vanaf 1 januari 2027. <https://lokaleregelgeving.overheid.nl/CVDR775490/1>

Bedragen zijn centen. De Verordening maatschappelijke ondersteuning Nissewaard 2026, waarop de regels berusten, staat niet in Lean.
-/

namespace Wetgeving.NadereRegelsWmoNissewaard

open Wetgeving.Kalender

/-- Art. 1 lid 1: de hoogste tegemoetkoming in verhuiskosten. -/
@[artikel "1" 1]
def art1_lid1_maximum : Nat := 377000

/-- Art. 1: wat wordt uitbetaald: de aangetoonde kosten tot het maximum, mits de cliënt binnen een jaar na het besluit verhuist. -/
@[artikel "1" 1, artikel "1" 2]
def art1_verhuiskosten (besluit verhuisd : Dag) (aangetoond : Nat) : Nat :=
  if verhuisd ≤ jarenLater besluit 1 then min aangetoond art1_lid1_maximum else 0

/-- Wie een dag te laat verhuist, krijgt niets. -/
theorem art1_eenDagTeLaat :
    let besluit := Datum.nr ⟨2027, 2, 1⟩
    art1_verhuiskosten besluit (Datum.nr ⟨2028, 2, 1⟩) 500000 = 377000 ∧
      art1_verhuiskosten besluit (Datum.nr ⟨2028, 2, 2⟩) 500000 = 0 := by decide +kernel

/-- Art. 2: de diensten waarvoor een pgb kan worden gegeven. -/
@[artikel "2"]
inductive Dienst where
  | begeleidingBasis | begeleidingIntensief | begeleidingWaakvlam | dagbestedingBasis | dagbestedingIntensief
  | vervoerLaag | vervoerHoog | verblijfBasis | verblijfIntensief | huishoudenHH1 | huishoudenHH2
  deriving DecidableEq, Repr

/-- Art. 2: het tarief per uur, dagdeel, retourrit of etmaal. -/
@[artikel "2"]
def art2_tarief : Dienst → Nat
  | .begeleidingBasis | .begeleidingWaakvlam => 7929
  | .begeleidingIntensief => 9348
  | .dagbestedingBasis => 5153
  | .dagbestedingIntensief => 7525
  | .vervoerLaag => 1245
  | .vervoerHoog => 2984
  | .verblijfBasis => 18650
  | .verblijfIntensief => 24867
  | .huishoudenHH1 | .huishoudenHH2 => 4321

/-- Art. 2: de kolom "Tarief 80%", zoals zij er staat. -/
@[artikel "2"]
def art2_tarief80 : Dienst → Nat
  | .begeleidingBasis | .begeleidingWaakvlam => 6343
  | .begeleidingIntensief => 7478
  | .dagbestedingBasis => 4122
  | .dagbestedingIntensief => 6020
  | .vervoerLaag => 996
  | .vervoerHoog => 2387
  | .verblijfBasis => 14920
  | .verblijfIntensief => 19894
  | .huishoudenHH1 | .huishoudenHH2 => 3457

/-- **De tweede kolom klopt**: elk bedrag is 80% van het eerste, op hele centen afgerond. -/
theorem art2_tarief80_klopt (d : Dienst) : art2_tarief80 d = (80 * art2_tarief d + 50) / 100 := by cases d <;> decide

/-- **Zwaardere hulp in het huishouden wordt niet beter betaald.** HH2 vraagt ook regie en planning, maar kent hetzelfde tarief als HH1. Bij
begeleiding, dagbesteding, vervoer en verblijf is de zwaardere vorm wel duurder. -/
theorem art2_huishoudenGelijk :
    art2_tarief .huishoudenHH2 = art2_tarief .huishoudenHH1 ∧ art2_tarief .begeleidingBasis < art2_tarief .begeleidingIntensief ∧
      art2_tarief .dagbestedingBasis < art2_tarief .dagbestedingIntensief ∧ art2_tarief .vervoerLaag < art2_tarief .vervoerHoog ∧
      art2_tarief .verblijfBasis < art2_tarief .verblijfIntensief := by decide

/-! ## Collectief vervoer (art. 3 en 4) -/

/-- Art. 3 en 4: het aantal kilometers per jaar waarvoor de gemeente bijdraagt. -/
@[artikel "3", artikel "4"]
def kilometersPerJaar : Nat := 1800

/-- Wie er reist. -/
@[artikel "3"]
inductive Reiziger where
  /-- De cliënt, met zoveel kilometers die dit jaar al zijn gereisd. -/
  | client (gereisd : Nat)
  /-- De eerste meereizende, die op het lage tarief mee mag, en een toegestane begeleider. -/
  | meereizendLaag
  /-- Een ander die niet onder de indicatie valt, ook een kind vanaf twaalf jaar. -/
  | meereizendAnders
  deriving DecidableEq, Repr

/-- Art. 3: geldt het commerciële tarief? Voor de cliënt als het vervoer over 1800 kilometer op is. Een rit die over de grens gaat, valt hier
nog helemaal onder het lage tarief; de regeling zegt daar niets over. -/
@[artikel "3"]
def art3_commercieel : Reiziger → Bool
  | .client gereisd => decide (kilometersPerJaar ≤ gereisd)
  | .meereizendLaag => false
  | .meereizendAnders => true

/-- Art. 3: valt de rit in de daluren? Op werkdagen van 10.00 tot 12.00 uur en van 18.00 tot 20.00 uur. Interpretatiekeuze: een werkdag is een
dag die volgens de Algemene termijnenwet meetelt. -/
@[artikel "3"]
def art3_daluren (d : Dag) (minuut : Nat) : Bool :=
  AlgemeneTermijnenwet.teltMee d && (inTijdvak (klok 10 0) (klok 12 0) minuut || inTijdvak (klok 18 0) (klok 20 0) minuut)

/-- Art. 3: de prijs van een gewone rit, in honderdsten van een cent, omdat de regeling niet zegt hoe de korting wordt afgerond. In de daluren
gaat er 25% af, maar niet van het commerciële tarief. -/
@[artikel "3"]
def art3_ritprijs (r : Reiziger) (km : Nat) (dal : Bool) : Nat :=
  if art3_commercieel r then (447 + 328 * km) * 100 else (134 + 21 * km) * if dal then 75 else 100

/-- Wie door zijn kilometers heen is, heeft niets aan de daluren. -/
theorem art3_geenKortingCommercieel (gereisd km : Nat) (h : kilometersPerJaar ≤ gereisd) (dal : Bool) :
    art3_ritprijs (.client gereisd) km dal = art3_ritprijs (.client gereisd) km false := by
  simp [art3_ritprijs, art3_commercieel, h]

/-- **Na 1800 kilometer kost een rit van tien kilometer € 37,27 in plaats van € 3,44**: bijna elf keer zoveel. In de daluren was het € 2,58. -/
theorem art3_sprong :
    art3_ritprijs (.client 1799) 10 false = 34400 ∧ art3_ritprijs (.client 1799) 10 true = 25800 ∧
      art3_ritprijs (.client 1800) 10 false = 372700 := by decide

/-- Art. 3: het uur en de dag bepalen de korting: maandag 11 januari 2027 om 11.00 uur wel, op zaterdag of om 12.00 uur niet. -/
theorem art3_daluren_grenzen :
    let maandag := Datum.nr ⟨2027, 1, 11⟩
    art3_daluren maandag (klok 11 0) = true ∧ art3_daluren maandag (klok 12 0) = false ∧
      art3_daluren (maandag - 2) (klok 11 0) = false := by decide +kernel

/-- Art. 3: de tarieven per kilometer voor bijzondere ritten. -/
@[artikel "3"]
inductive BijzondereRit where
  | routegebonden | flexibel | individueel
  deriving DecidableEq, Repr

@[artikel "3"]
def art3_bijzonder : BijzondereRit → Nat
  | .routegebonden => 86
  | .flexibel => 306
  | .individueel => 266

/-- Alleen in een bus met een vaste route reist men per kilometer goedkoper dan in een rit alleen. -/
theorem art3_bijzonder_goedkoopst (r : BijzondereRit) : art3_bijzonder r < art3_bijzonder .individueel ↔ r = .routegebonden := by
  cases r <;> decide

end Wetgeving.NadereRegelsWmoNissewaard
