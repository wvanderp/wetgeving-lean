import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.UitdrukkingenStrafrecht

/-!
# Wetboek van Strafvordering, Boek 2, titel VI, derde afdeling: bewijs (art. 338–344a en 360)

Bron: BWBR0001903, toestand 2024-01-01_0, geldend op 9 februari 2024.
-/

namespace Wetgeving.WetboekVanStrafvordering

/-- De soorten schriftelijke bescheiden (art. 344 lid 1). -/
@[artikel "344" 1]
inductive Bescheid where
  /-- 1°: rechterlijke beslissingen en strafbeschikkingen. -/
  | beslissing
  /-- 2°: proces-verbaal; `opsporingsambtenaar`: door een opsporingsambtenaar (lid 2). -/
  | procesverbaal (opsporingsambtenaar : Bool)
  /-- 3°: van openbare colleges, ambtenaren of een vreemde staat. -/
  | ambtelijk
  /-- 4°. -/
  | deskundigenverslag
  /-- 5°: alle andere. -/
  | ander
  deriving DecidableEq, Repr

/-- Wat voor persoon een verklaring aflegde (art. 344a). -/
@[artikel "344a" 1, artikel "344a" 2, artikel "344a" 4]
inductive Verklaarder where
  | gewoon
  /-- Lid 4: een getuige met een afspraak (art. 226h lid 3 of 226k). -/
  | metAfspraak
  /-- Lid 2: een bedreigde of afgeschermde getuige, als zodanig door de rechter-commissaris gehoord. -/
  | anoniemBijRC
  /-- Lid 3: een ander wiens identiteit niet blijkt. -/
  | anoniem
  deriving DecidableEq, Repr

/-- De wettige bewijsmiddelen (art. 339 lid 1). -/
@[artikel "339" 1]
inductive Bewijsmiddel where
  /-- Art. 340: `opZitting`: persoonlijk op de zitting gedaan. -/
  | eigenWaarneming (opZitting : Bool)
  /-- Art. 341: van deze verdachte zelf; `opZitting` of anders blijkend uit een wettig bewijsmiddel (`blijkt`). -/
  | verdachte (dezeVerdachte opZitting blijkt : Bool)
  /-- Art. 342: `getuige` onderscheidt personen; `zelfWaargenomen`: geen gissing of mening. -/
  | getuige (getuige : Nat) (zelfWaargenomen : Bool) (wie : Verklaarder)
  /-- Art. 343. -/
  | deskundige (binnenKennis : Bool)
  /-- Art. 344. `verklaring`: de getuige en zijn soort, als het stuk een verklaring bevat. -/
  | geschrift (soort : Bescheid) (verklaring : Option (Nat × Verklaarder))
  deriving DecidableEq, Repr

/-- Art. 339–343 en 344 lid 1: is dit een wettig bewijsmiddel? -/
@[artikel "339" 1, artikel "340", artikel "341" 1, artikel "341" 2, artikel "341" 3, artikel "342" 1, artikel "343", artikel "344" 1]
def Bewijsmiddel.wettig : Bewijsmiddel → Bool
  | .eigenWaarneming opZitting => opZitting
  | .verdachte deze opZitting blijkt => deze && (opZitting || blijkt)
  | .getuige _ zelf _ => zelf
  | .deskundige binnenKennis => binnenKennis
  | .geschrift _ _ => true

/-- De bron waarvan het middel afkomstig is: voor de minimumregels telt een verklaring op papier als dezelfde bron. -/
inductive Bewijsbron where
  | verdachte
  | getuige (n : Nat)
  | overig
  deriving DecidableEq, Repr

def Bewijsmiddel.bron : Bewijsmiddel → Bewijsbron
  | .verdachte .. => .verdachte
  | .getuige n .. => .getuige n
  | .geschrift _ (some (n, _)) => .getuige n
  | _ => .overig

/-- Van wie de verklaring komt. -/
def Bewijsmiddel.verklaarder : Bewijsmiddel → Option Verklaarder
  | .getuige _ _ w | .geschrift _ (some (_, w)) => some w
  | _ => none

/-- Een proces-verbaal van een opsporingsambtenaar over eigen waarneming (art. 344 lid 2). -/
def Bewijsmiddel.pvOpsporing : Bewijsmiddel → Bool
  | .geschrift (.procesverbaal true) none => true
  | _ => false

/-- "Alle andere geschriften" (art. 344 lid 1 onder 5°): alleen in verband met ander bewijs. -/
def Bewijsmiddel.overigGeschrift : Bewijsmiddel → Bool
  | .geschrift .ander _ => true
  | _ => false

/-- De omstandigheden voor bewijs van anonieme personen (art. 344a lid 2 en 3). -/
@[artikel "344a" 2, artikel "344a" 3]
structure AnoniemeOmstandigheden where
  /-- Lid 2 b: het bewezen feit staat in art. 67 lid 1. -/
  feitArt67 : Bool := false
  /-- Lid 2 b: ernstige inbreuk op de rechtsorde. -/
  ernstigeInbreuk : Bool := false
  /-- Lid 3 a: in belangrijke mate steun in andersoortig bewijs. -/
  steun : Bool := false
  /-- Lid 3 b: de verdediging wilde de persoon (doen) ondervragen. -/
  ondervragingGewenst : Bool := false
  deriving DecidableEq, Repr

/-- Art. 344a lid 2 en 3: mag dit middel meewerken? -/
@[artikel "344a" 2, artikel "344a" 3]
def Bewijsmiddel.magMeewerken (o : AnoniemeOmstandigheden) (b : Bewijsmiddel) : Bool :=
  match b.verklaarder with
  | some .anoniemBijRC => o.feitArt67 && o.ernstigeInbreuk
  | some .anoniem => o.steun && !o.ondervragingGewenst
  | _ => true

def Verklaarder.identiteitOnbekend : Verklaarder → Bool
  | .anoniemBijRC | .anoniem => true
  | _ => false

/-- Komen alle middelen van één verdachte of één getuige (art. 341 lid 4 en 342 lid 2)? -/
@[artikel "341" 4, artikel "342" 2]
def eenBron (l : List Bewijsmiddel) : Bool :=
  match l with
  | [] => true
  | b :: r => b.bron != .overig && r.all (·.bron == b.bron)

/-- **Is er wettig bewijs genoeg?** Alleen middelen die mogen meewerken; en dan niet uitsluitend:
* de verdachte zelf (art. 341 lid 4) of één getuige (art. 342 lid 2);
* andere geschriften zonder ander bewijs (art. 344 lid 1 onder 5°);
* anonieme verklaringen (art. 344a lid 1; "of in beslissende mate" is een oordeel, `beslissendAnoniem`);
* getuigen met een afspraak (art. 344a lid 4). -/
@[artikel "338", artikel "341" 4, artikel "342" 2, artikel "344" 1, artikel "344" 2, artikel "344a" 1, artikel "344a" 2, artikel "344a" 3,
  artikel "344a" 4]
def wettigBewijs (o : AnoniemeOmstandigheden) (beslissendAnoniem : Bool) (l : List Bewijsmiddel) : Bool :=
  let m := l.filter fun b => b.wettig && b.magMeewerken o
  !m.isEmpty && !eenBron m && !m.all (·.overigGeschrift) && !m.all (fun b => b.verklaarder.any (·.identiteitOnbekend)) && !beslissendAnoniem &&
    !m.all (fun b => b.verklaarder == some .metAfspraak)

/-- Art. 338: bewezen als er wettig bewijs is én de rechter daaruit de overtuiging heeft. Algemeen bekende feiten hoeven geen bewijs (art. 339
lid 2). -/
@[artikel "338", artikel "339" 2]
def bewezen (o : AnoniemeOmstandigheden) (beslissendAnoniem overtuigd : Bool) (l : List Bewijsmiddel) : Bool :=
  overtuigd && wettigBewijs o beslissendAnoniem l

/-- **Een bekentenis alleen is nooit genoeg**, hoe vaak ook herhaald. -/
theorem art341_bekentenis (o : AnoniemeOmstandigheden) (b v : Bool) (n : Nat) :
    bewezen o b v (List.replicate n (.verdachte true true true)) = false := by
  have f : (List.replicate n (Bewijsmiddel.verdachte true true true)).filter (fun b => b.wettig && b.magMeewerken o) =
      List.replicate n (.verdachte true true true) := by
    apply List.filter_eq_self.mpr
    intro a h
    rw [List.eq_of_mem_replicate h]; rfl
  have e : eenBron (List.replicate n (Bewijsmiddel.verdachte true true true)) = true := by
    cases n with
    | zero => rfl
    | succ k => simp [List.replicate_succ, eenBron, Bewijsmiddel.bron]
  simp [bewezen, wettigBewijs, f, e]

/-- **Eén getuige is geen getuige**, ook niet als zijn verklaring ook op papier staat bij de rechter-commissaris. -/
theorem art342_eenGetuige : wettigBewijs {} false [.getuige 1 true .gewoon, .geschrift (.procesverbaal false) (some (1, .gewoon))] = false := by decide

/-- **Een proces-verbaal van één agent is wel genoeg**: art. 344 lid 2 maakt een uitzondering op de regel over één getuige. Zou dezelfde agent zijn
verhaal alleen op de zitting als getuige vertellen, dan is het naar de letter te weinig. -/
theorem art344_eenAgent : wettigBewijs {} false [.geschrift (.procesverbaal true) none] = true ∧
    wettigBewijs {} false [.getuige 1 true .gewoon] = false := by decide

/-- Twee kroongetuigen steunen elkaar niet; een andere getuige erbij kan wel (art. 344a lid 4). -/
theorem art344a_tweeKroongetuigen : wettigBewijs {} false [.getuige 1 true .metAfspraak, .getuige 2 true .metAfspraak] = false ∧
    wettigBewijs {} false [.getuige 1 true .metAfspraak, .getuige 2 true .gewoon] = true := by decide

/-- Een bekentenis en één getuige samen volstaan. -/
theorem bewijs_bekentenisEnGetuige : wettigBewijs {} false [.verdachte true true false, .getuige 1 true .gewoon] = true := by decide

/-- **Wie vraagt de anonieme tipgever te horen, schakelt diens verklaring uit** (art. 344a lid 3 onder b), wat de rechter ook met dat verzoek doet;
bij een bedreigde getuige helpt dat niet. -/
theorem art344a_verzoekSluitUit (o : AnoniemeOmstandigheden) (n : Nat) (h : o.ondervragingGewenst = true) :
    (Bewijsmiddel.getuige n true .anoniem).magMeewerken o = false := by
  simp [Bewijsmiddel.magMeewerken, Bewijsmiddel.verklaarder, h]

/-- Bewijs dat een bijzondere motivering vraagt, op straffe van nietigheid (art. 360). -/
@[artikel "360" 1, artikel "360" 2, artikel "360" 3]
inductive BijzonderBewijs where
  /-- Lid 1: een kind onder de zestien of iemand die de eed niet begrijpt (art. 216a lid 2). -/
  | nietBeedigd
  | bedreigdOfAfgeschermd
  /-- Lid 1: een getuige wiens personalia deels zijn verborgen (art. 190 lid 3 of 290 lid 3). -/
  | verborgenGegevens
  | anoniemGeschrift
  /-- Lid 2. -/
  | kroongetuige
  /-- Lid 3: afwijken van de burgerlijke rechter. -/
  | afwijkingBurgerlijkeRechter
  | gewoon
  deriving DecidableEq, Repr

@[artikel "360" 1, artikel "360" 2, artikel "360" 3, artikel "360" 4]
def BijzonderBewijs.vonnisGeldig (gemotiveerd : Bool) (b : BijzonderBewijs) : Bool := b == .gewoon || gemotiveerd

end Wetgeving.WetboekVanStrafvordering
