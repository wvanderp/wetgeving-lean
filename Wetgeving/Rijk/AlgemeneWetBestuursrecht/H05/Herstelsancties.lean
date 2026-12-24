import Basis.Verwijzing
import Wetgeving.Rijk.AlgemeneWetOpHetBinnentreden.H01.Binnentreden

/-!
# Awb titels 5.1 en 5.3: overtreding, last onder bestuursdwang en last onder dwangsom

Bron: BWBR0005537, toestand 2024-01-01_0, geldend op 9 februari 2024. Art. 5:1, 5:2, 5:21, 5:24, 5:25, 5:27, 5:28,
5:30–5:32b. De overige leden en artikelen staan in `AlgemeneBepalingen.lean`, `Bestuursdwang.lean` en
`LastOnderDwangsom.lean`.
<https://wetten.overheid.nl/BWBR0005537/2024-02-09>
-/

namespace Wetgeving.Awb

/-- Art. 5:1 leden 1–2: overtreder is wie een gedraging in strijd met een wettelijk voorschrift
pleegt of medepleegt. -/
@[artikel "5:1"]
def art5_1_overtreder (inStrijdMetVoorschrift pleegtOfMedepleegt : Bool) : Bool :=
  inStrijdMetVoorschrift && pleegtOfMedepleegt

/-- Art. 5:2 lid 1: de soorten bestuurlijke sanctie. -/
@[artikel "5:2" 1]
inductive Sanctiesoort where
  | herstelsanctie | bestraffendeSanctie
  deriving DecidableEq, Repr

/-- De twee herstelsancties van titel 5.3. -/
inductive LastSoort where
  | bestuursdwang | dwangsom
  deriving DecidableEq, Repr

/-- Art. 5:21 en 5:31d: beide lasten zijn herstelsancties, geen straf. -/
@[artikel "5:21"]
def LastSoort.sanctie : LastSoort → Sanctiesoort
  | .bestuursdwang | .dwangsom => .herstelsanctie

/-- Art. 5:32b lid 1: hoe de dwangsom is vastgesteld. -/
@[artikel "5:32b" 1]
inductive Dwangsomwijze where
  | ineens | perTijdseenheid | perOvertreding
  deriving DecidableEq, Repr

/-- De inhoud van een last (art. 5:24, 5:32a en 5:32b). -/
structure Last where
  soort : LastSoort
  overtreding : Bool
  herstelmaatregelenOmschreven : Bool
  /-- Dagen om de last uit te voeren. -/
  begunstigingstermijn : Option Nat
  /-- Art. 5:32a lid 2: strekt tot ongedaan maken of voorkomen van verdere overtreding. -/
  ongedaanMakenOfVerdereOvertreding : Bool := true
  dwangsom : Option Dwangsomwijze := none
  /-- Bedrag per eenheid en maximum in euro (art. 5:32b leden 1–2). -/
  bedrag : Nat := 0
  maximum : Option Nat := none
  /-- Art. 5:32b lid 3: redelijke verhouding (oordeel). -/
  evenredig : Bool := true
  /-- Art. 5:32 lid 2: het beschermde belang verzet zich tegen een dwangsom (oordeel). -/
  belangVerzetZichTegenDwangsom : Bool := false
  deriving DecidableEq, Repr

/-- Art. 5:32 lid 1: wie een last onder bestuursdwang mag opleggen, mag ook een last onder
dwangsom opleggen. De bevoegdheid tot bestuursdwang volgt uit een andere wet, voor de gemeente
uit art. 125 Gemeentewet. -/
@[artikel "5:32" 1]
def art5_32_bevoegd (bevoegdTotBestuursdwang : Bool) : LastSoort → Bool
  | .bestuursdwang | .dwangsom => bevoegdTotBestuursdwang

/-- Art. 5:21, 5:24, 5:31d–5:32b: de last voldoet aan de eisen van titel 5.3. -/
@[artikel "5:21", artikel "5:24" 1, artikel "5:24" 2, artikel "5:31d", artikel "5:32" 2, artikel "5:32a" 1,
  artikel "5:32a" 2, artikel "5:32b" 1, artikel "5:32b" 2, artikel "5:32b" 3]
def last_voldoet (bevoegdTotBestuursdwang : Bool) (l : Last) : Bool :=
  art5_32_bevoegd bevoegdTotBestuursdwang l.soort && l.overtreding &&
    l.herstelmaatregelenOmschreven &&
    match l.soort with
    | .bestuursdwang => l.begunstigingstermijn.isSome
    | .dwangsom =>
        (!l.ongedaanMakenOfVerdereOvertreding || l.begunstigingstermijn.isSome) &&
          l.dwangsom.isSome && l.maximum.isSome && l.evenredig && !l.belangVerzetZichTegenDwangsom

/-- Art. 5:32b leden 1–2: het verbeurde bedrag na `n` tijdseenheden of overtredingen. -/
@[artikel "5:32b"]
def art5_32b_verbeurd (l : Last) (n : Nat) : Nat :=
  let som := match l.dwangsom with
    | none => 0
    | some .ineens => if n = 0 then 0 else l.bedrag
    | some .perTijdseenheid | some .perOvertreding => n * l.bedrag
  match l.maximum with
  | some m => min som m
  | none => som

/-- Art. 5:31: bestuursdwang zonder voorafgaande last in spoedeisende gevallen. In het
allerspoedeisendste geval volgt het besluit achteraf (lid 2). -/
@[artikel "5:31"]
inductive Spoed where
  | geen | spoedeisend | besluitNietAfTeWachten
  deriving DecidableEq, Repr

/-- Art. 5:21 onder b, 5:24 lid 2 en 5:31: mag het bestuursorgaan feitelijk handelen? -/
@[artikel "5:21", artikel "5:31"]
def art5_21_31_magFeitelijkHandelen (s : Spoed) (lastOpgelegd nietTijdigUitgevoerd
    besluitBestuursdwang : Bool) : Bool :=
  match s with
  | .geen => lastOpgelegd && nietTijdigUitgevoerd
  | .spoedeisend => besluitBestuursdwang
  | .besluitNietAfTeWachten => true

/-- Art. 5:25 leden 1–2: de kosten van bestuursdwang zijn voor de overtreder voor zover de last (of
bij spoed het besluit) dat vermeldt en zij redelijkerwijs te zijnen laste komen. `deel` en
`redelijk` zijn bedragen in euro. -/
@[artikel "5:25"]
def art5_25_verhaalbaar (werkelijk vermeld redelijkTenLaste : Nat) : Nat :=
  min werkelijk (min vermeld redelijkTenLaste)

/-- Art. 5:27 lid 3–4: betreden van een plaats die niet bij de overtreding is betrokken, in uren
na de schriftelijke aanzegging. -/
@[artikel "5:27" 3]
def art5_27_lid3_magBetreden (betrokkenBijOvertreding spoed : Bool) (urenNaAanzegging : Option Nat) :
    Bool :=
  betrokkenBijOvertreding || spoed || urenNaAanzegging.any (fun u => decide (48 ≤ u))

/-- Art. 5:27 lid 2: voor een woning geeft het bestuursorgaan dat bestuursdwang toepast de
machtiging van art. 2 Algemene wet op het binnentreden. -/
theorem art5_27_lid2_machtiging (inGemeente : Bool) :
    AlgemeneWetOpHetBinnentreden.art3_bevoegd .bestuursdwang inGemeente
      .bestuursorgaanBestuursdwang = true := rfl

/-- Wat art. 5:28 noemt om te verzegelen. -/
@[artikel "5:28"]
inductive Art5_28_Object where
  | gebouw
  | terrein
  /-- Wat zich in een gebouw of op een terrein bevindt. -/
  | daarinOfDaarop
  | anders
  deriving DecidableEq, Repr

/-- Art. 5:28: het orgaan dat bestuursdwang toepast, mag verzegelen. -/
@[artikel "5:28"]
def art5_28_magVerzegelen (pastBestuursdwangToe : Bool) (o : Art5_28_Object) : Bool :=
  pastBestuursdwangToe && o != .anders

/-- Art. 5:30 leden 1 en 3: verkoop van een meegevoerde zaak kan na dertien weken, en niet binnen
twee weken na het afschrift van het proces-verbaal. -/
@[artikel "5:30"]
def art5_30_verkoopMogelijk (meegevoerd afschrift nu : Dag) (kostenOnevenredig
    gevaarlijkOfBederfelijk : Bool) : Bool :=
  (decide (meegevoerd + weken 13 ≤ nu) || kostenOnevenredig) &&
    (decide (afschrift + weken 2 ≤ nu) || gevaarlijkOfBederfelijk)

/-- De verbeurde dwangsom komt nooit boven het vastgestelde maximum uit. -/
theorem art5_32b_nooitBovenMaximum (l : Last) (n m : Nat) (h : l.maximum = some m) :
    art5_32b_verbeurd l n ≤ m := by
  simp only [art5_32b_verbeurd, h]; exact Nat.min_le_right _ _

/-- Een last onder bestuursdwang zonder uitvoeringstermijn voldoet niet (art. 5:24 lid 2). -/
theorem art5_24_termijnVereist (b : Bool) (l : Last) (h : l.soort = .bestuursdwang)
    (ht : l.begunstigingstermijn = none) : last_voldoet b l = false := by
  simp [last_voldoet, h, ht]

end Wetgeving.Awb
