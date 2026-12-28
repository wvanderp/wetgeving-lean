import Basis.VerkeerdeVerwijzing
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender

/-!
# Mediawet 2008, art. 2.138a en 2.166: wat er na het einde van een erkenning gebeurt

Bron: BWBR0025028, toestand 2026-10-31. Art. 2.138a lid 1, 3 en 5 en art. 2.166 lid 1.
<https://wetten.overheid.nl/BWBR0025028/2026-10-31>

`laatsteDag` is de laatste dag van de erkenning. Bij intrekking is dat de dag vóór de ingang: lid 5 past lid 1 tot en met 4 dan "van
overeenkomstige toepassing" toe.
-/

namespace Wetgeving.Mediawet2008

open Wetgeving.Kalender (jarenLater)

/-- Waardoor een omroep ophoudt (art. 2.138a lid 1 en 5). -/
@[artikel "2.138a" 1, artikel "2.138a" 5]
structure Uittreding where
  /-- Lid 1: gaat commercieel verder na de periode. -/
  commercieel : Bool := false
  /-- Lid 5 onder a: krijgt geen erkenning als bedoeld in art. 2.23 lid 1. -/
  geenErkenning : Bool := false
  /-- Lid 5 onder b: de erkenning is ingetrokken volgens art. 2.33. -/
  ingetrokken : Bool := false
  /-- Lid 5 onder c: verzorgt in strijd met art. 2.34 lid 1 geen aanbod meer. -/
  gestopt : Bool := false
  deriving DecidableEq, Repr

/-- De afwikkeling van art. 2.138a geldt. Tussen de onderdelen van lid 5 staat "en"; gelezen als "of". -/
@[artikel "2.138a" 1, artikel "2.138a" 5]
def Uittreding.afwikkelen (u : Uittreding) : Bool := u.commercieel || u.geenErkenning || u.ingetrokken || u.gestopt

/-- Lid 5 zoals het er letterlijk staat: alle drie tegelijk. -/
@[artikel "2.138a" 5]
def Uittreding.lid5Letterlijk (u : Uittreding) : Bool := u.geenErkenning && u.ingetrokken && u.gestopt

/-- Letterlijk gelezen zou een omroep van wie alleen de erkenning is ingetrokken, niets hoeven af te rekenen. -/
theorem lid5_letterlijkTeEng : ({ ingetrokken := true } : Uittreding).lid5Letterlijk = false ∧
    ({ ingetrokken := true } : Uittreding).afwikkelen = true := ⟨rfl, rfl⟩

/-- Art. 2.138a lid 1: de eindafrekening is er binnen vier maanden, of zoveel later als het Commissariaat toestaat. -/
@[artikel "2.138a" 1]
def art2_138a_eindafrekeningUiterlijk (laatsteDag : Dag) (verlengdTot : Option Dag := none) : Option Dag :=
  (AlgemeneTermijnenwet.einddag laatsteDag (.maanden 4)).map fun d => max d (verlengdTot.getD d)

/-- Art. 2.138a lid 3 onder b en d: drie jaar lang kan de NPO het programmamateriaal, de formats, namen en merken gratis gebruiken, en blijft de
omroep er zelf van af. De laatste dag. -/
@[artikel "2.138a" 3]
def art2_138a_lid3_tot (laatsteDag : Dag) : Dag := jarenLater laatsteDag 3

/-- Art. 2.138a lid 3 onder d: de vertrokken omroep mag het oude materiaal, de naam van het programma of het format gebruiken. `overeenkomst`:
met de NPO, tegen een marktconforme vergoeding. -/
@[artikel "2.138a" 3]
def art2_138a_lid3_omroepMagGebruiken (laatsteDag op : Dag) (overeenkomst : Bool) : Bool :=
  overeenkomst || decide (art2_138a_lid3_tot laatsteDag < op)

/-- De omroep kan haar programma niet onder dezelfde naam elders voortzetten: de dag na het einde niet, en de hele drie jaar niet. -/
theorem programma_nietMeteenElders (laatsteDag op : Dag) (h : op ≤ art2_138a_lid3_tot laatsteDag) :
    art2_138a_lid3_omroepMagGebruiken laatsteDag op false = false := by
  simp [art2_138a_lid3_omroepMagGebruiken, Nat.not_lt.mpr h]

/-- Waarover art. 2.138a lid 3 per onderdeel gaat. -/
@[artikel "2.138a" 3]
inductive Lid3Onderwerp where
  | gelden | programmamateriaal
  deriving DecidableEq, Repr

@[artikel "2.138a" 3]
def art2_138a_lid3_onderwerp : Char → Option Lid3Onderwerp
  | 'a' => some .gelden
  | 'b' | 'c' | 'd' => some .programmamateriaal
  | _ => none

/-- Onder d gaat over "het programmamateriaal, bedoeld in onderdeel a". Onderdeel a gaat over geld; het materiaal staat in onderdeel b. Onderdeel
c verwijst wel goed. -/
@[verkeerdeVerwijzing in "2.138a" lid 3 onder "d", staat "2.138a" lid 3 onder "a", bedoeld "2.138a" lid 3 onder "b"]
theorem art2_138a_lid3d_verkeerdOnderdeel :
    art2_138a_lid3_onderwerp 'a' ≠ art2_138a_lid3_onderwerp 'd' ∧ art2_138a_lid3_onderwerp 'b' = art2_138a_lid3_onderwerp 'd' := by decide

/-- Art. 2.166 lid 1: waarvoor de algemene mediareserve is. -/
@[artikel "2.166" 1]
inductive Reservedoel where
  /-- a -/
  | dalendeSterinkomsten
  /-- b: `overheidsbesluit`: de reorganisatie is het gevolg van een overheidsbesluit. -/
  | reorganisatie (overheidsbesluit : Bool)
  /-- c -/
  | rekeningCourant
  | anders
  deriving DecidableEq, Repr

@[artikel "2.166" 1]
def Reservedoel.toegestaan : Reservedoel → Bool
  | .dalendeSterinkomsten | .rekeningCourant => true
  | .reorganisatie o => o
  | .anders => false

/-- Een intrekking is een overheidsbesluit; afbouwkosten daarna kunnen uit de reserve. Wie zelf commercieel verder gaat, krijgt die bijdrage
niet, maar moet wel afrekenen. -/
theorem reserve_bijIntrekking (u : Uittreding) (h : (Reservedoel.reorganisatie u.ingetrokken).toegestaan = true) : u.afwikkelen = true := by
  simp only [Reservedoel.toegestaan] at h
  simp [Uittreding.afwikkelen, h]

end Wetgeving.Mediawet2008
