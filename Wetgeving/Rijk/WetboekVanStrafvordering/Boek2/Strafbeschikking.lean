import Basis.Verwijzing
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Straffen

/-!
# Wetboek van Strafvordering, Boek 2, Titel IVA: strafbeschikking en verzet

Bron: BWBR0001903, toestand 2024-01-01_0, geldend op 9 februari 2024. Art. 257a leden 1–2, 257c leden 1–2,
257e lid 1 en 257f lid 4. Bedragen in euro.
-/

namespace Wetgeving.WetboekVanStrafvordering

open Wetgeving.WetboekVanStrafrecht (Feitsoort Hoofdstraf)

/-- Art. 257a lid 2: de straffen en maatregelen van een strafbeschikking. -/
@[artikel "257a" 2]
inductive Art257a_Sanctie where
  | taakstraf (uren : Nat)
  | geldboete (euro : Nat)
  | onttrekkingAanHetVerkeer
  | betalingTenBehoeveVanSlachtoffer (euro : Nat)
  | rijontzegging (maanden : Nat)
  deriving DecidableEq, Repr

/-- Art. 257a lid 2: de maxima. De hoogte van de geldboete volgt uit het strafbare feit. -/
@[artikel "257a" 2]
def Art257a_Sanctie.toegestaan : Art257a_Sanctie → Bool
  | .taakstraf u => decide (u ≤ 180)
  | .rijontzegging m => decide (m ≤ 6)
  | _ => true

/-- De hoofdstraf van art. 9 lid 1 onder a Sr waarmee de sanctie overeenkomt, als dat er een is. -/
def Art257a_Sanctie.hoofdstraf : Art257a_Sanctie → Option Hoofdstraf
  | .taakstraf _ => some .taakstraf
  | .geldboete _ => some .geldboete
  | _ => none

/-- Art. 257a lid 1: een overtreding, of een misdrijf met ten hoogste zes jaar gevangenisstraf. -/
@[artikel "257a" 1]
def art257a_lid1_mogelijk (soort : Feitsoort) (maximumMaanden : Nat) : Bool :=
  match soort with
  | .overtreding => true
  | .misdrijf => decide (maximumMaanden ≤ 72)

/-- Een uitgevaardigde strafbeschikking, met de feiten die voor het verzet tellen. -/
structure Strafbeschikking where
  sancties : List Art257a_Sanctie
  soort : Feitsoort
  gepleegdOp : Dag
  /-- Art. 257d: uitreiking in persoon of toezending van het afschrift. -/
  inPersoonUitgereikt : Option Dag := none
  toegezonden : Option Dag := none
  /-- De eerste dag van een andere omstandigheid waaruit bekendheid volgt. -/
  bekendGebleken : Option Dag := none
  /-- Afstand door vrijwillig te voldoen, of schriftelijk met een raadsman. -/
  afstand : Option Dag := none
  deriving DecidableEq, Repr

/-- De opgelegde geldboete, opgeteld. -/
def Strafbeschikking.geldboete (s : Strafbeschikking) : Nat :=
  (s.sancties.map fun | .geldboete e => e | _ => 0).sum

/-- Art. 257e lid 1, tweede zin: een geldboete van ten hoogste € 340 wegens een overtreding die
ten hoogste vier maanden voor de toezending is gepleegd. -/
@[artikel "257e" 1]
def art257e_kleineBoete (s : Strafbeschikking) : Bool :=
  s.soort == .overtreding && decide (0 < s.geldboete) && decide (s.geldboete ≤ 340) &&
    s.toegezonden.any (fun d => decide (d ≤ Kalender.maandenLater s.gepleegdOp 4))

/-- De vroegste van twee mogelijke dagen. -/
def vroegste : Option Dag → Option Dag → Option Dag
  | some a, some b => some (min a b)
  | some a, none | none, some a => some a
  | none, none => none

/-- Art. 257e lid 1: de laatste dag voor verzet, met de correctie van de Algemene termijnenwet.
`none`: de termijn loopt nog niet. De termijn van zes weken geldt "onverminderd" die van veertien
dagen, dus de laatste van beide telt. -/
@[artikel "257e" 1]
def art257e_uitersteVerzet (s : Strafbeschikking) : Option Dag :=
  let gewoon := (vroegste s.inPersoonUitgereikt s.bekendGebleken).map
    (fun d => AlgemeneTermijnenwet.verschuif (d + 14))
  let klein := if art257e_kleineBoete s then
    s.toegezonden.map (fun d => AlgemeneTermijnenwet.verschuif (d + weken 6)) else none
  match gewoon, klein with
  | some a, some b => some (max a b)
  | some a, none | none, some a => some a
  | none, none => none

/-- Hoe het verzet is verlopen. -/
inductive Verzet where
  | geen
  | aanhangig
  | ingetrokken (dag : Dag)
  /-- Art. 257f lid 4: niet-ontvankelijk; de dag waarop die beslissing onherroepelijk is. -/
  | nietOntvankelijk (dag : Dag)
  /-- Art. 257f lid 4: vernietigd; een veroordeling volgt dan uit de uitspraak zelf. -/
  | vernietigd
  deriving DecidableEq, Repr

/-- De dag met ingang waarvan de strafbeschikking onherroepelijk is. De wet definieert dit niet;
het volgt uit art. 257e en 257f: geen verzet meer mogelijk en geen verzet meer aanhangig. -/
def Strafbeschikking.onherroepelijkVanaf (s : Strafbeschikking) : Verzet → Option Dag
  | .geen => vroegste s.afstand ((art257e_uitersteVerzet s).map (· + 1))
  | .ingetrokken d | .nietOntvankelijk d => some d
  | .aanhangig | .vernietigd => none

def Strafbeschikking.onherroepelijkOp (s : Strafbeschikking) (v : Verzet) (nu : Dag) : Bool :=
  (s.onherroepelijkVanaf v).any (fun d => decide (d ≤ nu))

/-- Een strafbeschikking bevat nooit een vrijheidsstraf. APV 3:7 lid 1 onder h kan dus niet door
een strafbeschikking worden vervuld, onder i wel. -/
theorem art257a_geenVrijheidsstraf (s : Art257a_Sanctie) (h : Hoofdstraf)
    (e : s.hoofdstraf = some h) : h.vrijheidsstraf = false := by
  cases s <;> simp_all [Art257a_Sanctie.hoofdstraf] <;> subst e <;> rfl

/-- Zolang verzet aanhangig is, is de strafbeschikking niet onherroepelijk. -/
theorem onherroepelijk_nietTijdensVerzet (s : Strafbeschikking) (nu : Dag) :
    s.onherroepelijkOp .aanhangig nu = false := rfl

set_option maxRecDepth 8000 in
/-- In persoon uitgereikt op vrijdag 9 februari 2024: verzet tot en met 23 februari. -/
example : (Strafbeschikking.onherroepelijkVanaf
    { sancties := [.geldboete 500], soort := .overtreding, gepleegdOp := (Datum.nr ⟨2024, 1, 1⟩)
      inPersoonUitgereikt := some (Datum.nr ⟨2024, 2, 9⟩) } .geen) =
    some (Datum.nr ⟨2024, 2, 24⟩) := by decide

end Wetgeving.WetboekVanStrafvordering
