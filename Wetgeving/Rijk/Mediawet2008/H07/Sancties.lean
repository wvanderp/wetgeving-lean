import Basis.Verwijzing
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H05.AlgemeneBepalingen
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H05.Toezicht

/-!
# Mediawet 2008, titel 7.2: handhaving door het Commissariaat voor de Media

Bron: BWBR0025028, toestand 2026-10-31. Art. 7.11 lid 1, 7.12, 7.14, 7.16a lid 1, 4 en 5, 7.20 lid 2 en 2.177 lid 1.
<https://wetten.overheid.nl/BWBR0025028/2026-10-31>

**Interpretatiekeuze.** Art. 2.33 lid 2 telt "een bestuurlijke sanctie als bedoeld in titel 7.2". Wat dat is, staat in `Lezing` en
`Besluit.telt`. Een last onder dwangsom wegens art. 5:20 Awb hangt ervan af. Beide lezingen staan er; het model kiest niet, want
hierover loopt een procedure.
-/

namespace Wetgeving.Mediawet2008

open Wetgeving.Kalender (jarenLater)

/-! ## Welke normen het Commissariaat handhaaft -/

/-- Een artikelnummer, zoals 2.88b of 3a.5. Een spatie staat voor "geen letter". -/
structure Nummer where
  hoofdstuk : Nat
  nummer : Nat
  letter : Char := ' '
  hoofdstukletter : Char := ' '
  deriving DecidableEq, Repr

/-- De volgorde in de wet: 2.88, 2.88a, 2.88b, 2.89. -/
def Nummer.plaats (n : Nummer) : Nat :=
  ((n.hoofdstuk * 1000 + n.hoofdstukletter.toNat) * 1000 + n.nummer) * 1000 + n.letter.toNat

/-- Een geschonden norm: een artikel, en zo nodig het lid en het onderdeel. -/
structure Norm where
  nummer : Nummer
  lid : Option Nat := none
  onderdeel : Option Char := none
  deriving DecidableEq, Repr

/-- Een stuk van een opsomming: "de artikelen 2.4 tot en met 2.16", of "2.3, eerste tot en met vierde lid". -/
structure Bereik where
  van : Nummer
  tot : Nummer := van
  /-- Leeg: het hele artikel. -/
  leden : List Nat := []
  onderdelen : List Char := []
  deriving Repr

/-- De norm valt in dit stuk. Noemt de wet leden, dan telt alleen een norm die zo'n lid noemt. -/
def Bereik.omvat (b : Bereik) (n : Norm) : Bool :=
  decide (b.van.plaats ≤ n.nummer.plaats) && decide (n.nummer.plaats ≤ b.tot.plaats) &&
    (b.leden.isEmpty || n.lid.any b.leden.contains) && (b.onderdelen.isEmpty || n.onderdeel.any b.onderdelen.contains)

private def h2 (n : Nat) (l : Char := ' ') : Nummer := ⟨2, n, l, ' '⟩
private def h3 (n : Nat) (l : Char := ' ') : Nummer := ⟨3, n, l, ' '⟩

/-- Art. 7.11 lid 1: wat het Commissariaat niet handhaaft. -/
@[artikel "7.11" 1]
def art7_11_uitzonderingen : List Bereik :=
  [{ van := h2 2, leden := [1] }, { van := h2 2, leden := [2], onderdelen := "abcdefghjkl".toList }, { van := h2 3, leden := [1, 2, 3, 4] },
   { van := h2 4, tot := h2 16 }, { van := h2 18, tot := h2 27 }, { van := h2 29, tot := h2 33 }, { van := h2 34 'a', tot := h2 34 'j' },
   { van := h2 36, tot := h2 41 }, { van := h2 53, tot := h2 57 }, { van := h2 59 }, { van := h2 60 }, { van := h2 60 'a', tot := h2 60 'o' },
   { van := h2 75, tot := h2 87 }, { van := h2 87 'b', tot := h2 87 'h' }, { van := h2 87 'y' }, { van := h2 125, tot := h2 131 },
   { van := h2 143, tot := h2 145 }, { van := h2 148 'a' }, { van := h2 149 }, { van := h2 150, leden := [1] }, { van := h2 151, leden := [1] },
   { van := h2 166, tot := h2 168 }, { van := h2 169 'c', leden := [1, 2, 3, 4] }, { van := h2 170 'c', leden := [1, 2, 3, 4] },
   { van := h2 170 'd' }, { van := h2 179 }, { van := h2 179 'a' }, { van := h2 180, tot := h2 187 }, { van := ⟨4, 2, ' ', ' '⟩, tot := ⟨4, 5, ' ', ' '⟩ },
   { van := ⟨6, 26, ' ', ' '⟩ }, { van := ⟨8, 0, ' ', ' '⟩, tot := ⟨8, 999, 'z', ' '⟩ }]

/-- Art. 7.11 lid 1: het Commissariaat is belast met de handhaving van deze norm. -/
@[artikel "7.11" 1]
def Norm.gehandhaafd (n : Norm) : Bool := !art7_11_uitzonderingen.any (·.omvat n)

/-- Art. 7.12 lid 1: waarvoor geen boete van dat lid mogelijk is. -/
@[artikel "7.12" 1]
def art7_12_lid1_uitzonderingen : List Bereik :=
  [{ van := h2 34, leden := [1] }, { van := h2 58, onderdelen := ['a', 'b', 'c', 'e'] }, { van := h2 170, leden := [1, 2, 3, 4, 5, 6, 8, 9] },
   { van := h2 170 'b' }, { van := h2 170 'e' }, { van := h2 170 'f', leden := [1, 2, 3] }, { van := h2 170 'g' }, { van := h2 170 'h' },
   { van := h2 179 }, { van := h2 179 'a' }]

/-- Art. 7.12 lid 3: waarvoor geen last onder dwangsom van dat lid mogelijk is. -/
@[artikel "7.12" 3]
def art7_12_lid3_uitzonderingen : List Bereik :=
  [{ van := h2 34, leden := [2] }, { van := h2 35 }, { van := h2 58, onderdelen := ['d'] }, { van := h2 70 }, { van := h2 87 'x' },
   { van := h2 88 'b', tot := h2 92 }, { van := h2 94, tot := h2 99 }, { van := h2 106, tot := h2 108 }, { van := h2 111, leden := [1] },
   { van := h2 115, tot := h2 124 }, { van := h2 150, leden := [2, 3] }, { van := h2 151, leden := [2] }, { van := h2 169 'c', leden := [5] },
   { van := h2 170, leden := [1, 2, 3, 4, 5, 6, 8, 9] }, { van := h2 170 'b' }, { van := h2 170 'c', leden := [5] }, { van := h2 170 'e' },
   { van := h2 170 'f', leden := [1, 2, 3] }, { van := h2 170 'g' }, { van := h2 170 'h' }, { van := h3 5 'b', tot := h3 14 },
   { van := h3 15, leden := [2] }, { van := h3 16 }, { van := h3 17 }, { van := h3 19, tot := h3 19 'b' }, { van := h3 20, tot := h3 26 },
   { van := h3 29 }, { van := h3 29 'd' }, { van := ⟨3, 5, ' ', 'a'⟩ }, { van := ⟨4, 1, ' ', ' '⟩ }, { van := ⟨4, 6, ' ', ' '⟩ },
   { van := ⟨5, 1, ' ', ' '⟩, tot := ⟨5, 4, ' ', ' '⟩ }, { van := ⟨6, 4, ' ', ' '⟩ }, { van := ⟨6, 6, ' ', ' '⟩, leden := [2] },
   { van := ⟨6, 23, ' ', ' '⟩, tot := ⟨6, 25, ' ', ' '⟩ }]

/-- Waarom het Commissariaat optreedt. -/
@[artikel "7.12" 1]
inductive Overtreding where
  /-- Een of meer normen van deze wet, samen één overtreding. -/
  | mediawet (normen : List Norm)
  /-- Art. 5:20 lid 1 Awb: niet meewerken met een toezichthouder. -/
  | awb5_20
  deriving DecidableEq, Repr

/-- Art. 7.12 lid 1: een boete kan, ook wegens art. 5:20 lid 1 Awb. -/
@[artikel "7.12" 1]
def Overtreding.beboetbaar : Overtreding → Bool
  | .mediawet ns => ns.any fun n => n.gehandhaafd && !art7_12_lid1_uitzonderingen.any (·.omvat n)
  | .awb5_20 => true

/-- Art. 7.12 lid 3: een last onder dwangsom kan. Art. 5:20 Awb staat, anders dan in lid 1, niet in dit lid. -/
@[artikel "7.12" 3]
def Overtreding.lastVolgensMediawet : Overtreding → Bool
  | .mediawet ns => ns.any fun n => n.gehandhaafd && !art7_12_lid3_uitzonderingen.any (·.omvat n)
  | .awb5_20 => false

/-- Art. 7.12 lid 1 en 2: de hoogste boete per overtreding, in euro. Wie geen programma's meer maakt (art. 2.34 lid 1), betaalt tien procent
van `gemiddeldBudget`, het gemiddelde jaarbedrag in de lopende periode. -/
@[artikel "7.12" 1, artikel "7.12" 2]
def Overtreding.maximumboete (gemiddeldBudget : Nat) (o : Overtreding) : Option Nat :=
  if o = .mediawet [{ nummer := ⟨2, 34, ' ', ' '⟩, lid := some 1 }] then some (gemiddeldBudget / 10)
  else if o.beboetbaar then some 225000 else none

/-! ## Besluiten van het Commissariaat -/

/-- Wat het Commissariaat kan doen. Bedragen in euro. -/
@[artikel "7.12", artikel "7.14", artikel "7.16a", artikel "2.177"]
inductive Maatregel where
  | boete (bedrag : Nat)
  | lastOnderDwangsom (perDag maximum : Nat)
  /-- Art. 7.14 onder a en b: uren verminderen of intrekken. -/
  | urenVerminderen
  /-- Art. 7.16a: een aanwijzing met maatregelen die de instelling moet nemen. -/
  | aanwijzing
  /-- Art. 2.177 lid 1: onrechtmatig gebruikt geld terugvorderen. -/
  | terugvordering
  /-- Een informele maatregel; de wet noemt haar niet. -/
  | waarschuwing
  deriving DecidableEq, Repr

/-- Het voorschrift waarop de bevoegdheid rust. -/
inductive Grondslag where
  | art7_12 | art7_14 | art7_16a | art2_177
  /-- Art. 5:20 lid 3 met art. 5:32 lid 1 Awb. -/
  | awb5_20
  deriving DecidableEq, Repr

/-- Waarop deze maatregel bij deze overtreding steunt; `none` als er geen grondslag is. -/
@[artikel "7.12" 1, artikel "7.12" 3, artikel "7.14", artikel "7.16a" 1, artikel "2.177" 1]
def Maatregel.grondslag : Maatregel → Overtreding → Option Grondslag
  | .boete _, o => if o.beboetbaar then some .art7_12 else none
  | .lastOnderDwangsom .., .awb5_20 =>
      if Awb.art5_32_bevoegd (Awb.art5_20_lid3_lastMogelijk true true false) .dwangsom then some .awb5_20 else none
  | .lastOnderDwangsom .., o => if o.lastVolgensMediawet then some .art7_12 else none
  | .urenVerminderen, _ => some .art7_14
  | .aanwijzing, _ => some .art7_16a
  | .terugvordering, _ => some .art2_177
  | .waarschuwing, _ => none

/-- De maatregel in de termen van art. 5:2 Awb. Een aanwijzing is hier een enkele last (art. 5:2 lid 2 Awb): art. 7.16a verbindt zelf geen
gevolg aan niet-naleving. -/
@[artikel "7.12", artikel "7.14", artikel "7.16a"]
def Maatregel.alsAwb : Maatregel → Awb.Art5_2_Maatregel
  | .boete _ => ⟨true, true, true, false, .leedtoevoeging⟩
  | .aanwijzing => ⟨true, true, true, true, .herstel⟩
  | .waarschuwing => ⟨true, true, false, false, .herstel⟩
  | _ => ⟨true, true, true, false, .herstel⟩

/-- Een besluit van het Commissariaat. -/
structure Besluit where
  dag : Dag
  maatregel : Maatregel
  /-- Meer overtredingen in één besluit kan (art. 5:8 Awb). -/
  overtredingen : List Overtreding
  /-- De dag waarop het besluit wegviel, bijvoorbeeld door herroeping of vernietiging. -/
  vervallenOp : Option Dag := none
  deriving DecidableEq, Repr

/-- Wanneer een sanctie er een is "als bedoeld in titel 7.2" (art. 2.33 lid 2). -/
@[artikel "2.33" 2]
inductive Lezing where
  /-- Het gaat om de soort: een sanctie die titel 7.2 noemt (boete, last onder dwangsom, minder uren), opgelegd door het Commissariaat. Zo
  leest de minister het in het besluit van 16 december 2026. Steun: art. 2.33 lid 2 noemt art. 5:20 Awb, en art. 7.14 noemt bij die
  overtreding ook de last onder dwangsom. -/
  | soort
  /-- Het gaat om de grondslag: de bevoegdheid zelf moet in titel 7.2 staan. Zo leest de omroep het. Steun: art. 7.12 lid 3 noemt art. 5:20
  Awb niet; voor die overtreding blijft in titel 7.2 de boete over. -/
  | grondslag
  deriving DecidableEq, Repr

/-- De maatregel telt mee voor art. 2.33 lid 2: een bestuurlijke sanctie (art. 5:2 Awb) als bedoeld in titel 7.2. -/
@[artikel "2.33" 2, artikel "7.12", artikel "7.14"]
def Maatregel.telt (l : Lezing) (m : Maatregel) (o : Overtreding) : Bool :=
  (Awb.art5_2_sanctie m.alsAwb).isSome &&
    match l, m.grondslag o with
    | .soort, some g => g != .art2_177
    | .grondslag, some g => g == .art7_12 || g == .art7_14
    | _, none => false

/-- Het besluit bevat een sanctie die meetelt. Een besluit telt één keer, ook bij meer overtredingen; zie `Besluit.teltPerOvertreding`
voor de andere telling. -/
@[artikel "2.33" 2]
def Besluit.telt (l : Lezing) (op : Dag) (b : Besluit) : Bool :=
  decide (b.dag ≤ op) && b.vervallenOp.all (fun d => decide (op < d)) && b.overtredingen.any (b.maatregel.telt l)

/-- De andere telling: één boetebesluit voor twee overtredingen telt als twee sancties. De minister noemt dit ten overvloede; art. 5:8 Awb laat
per overtreden voorschrift een eigen sanctie toe. -/
@[artikel "2.33" 2]
def Besluit.teltPerOvertreding (l : Lezing) (op : Dag) (b : Besluit) : Nat :=
  if b.telt l op then (b.overtredingen.filter (b.maatregel.telt l)).length else 0

/-- Twee dagen liggen "binnen een jaar". De dag een jaar later telt nog mee. -/
@[artikel "2.33" 2]
def binnenEenJaar (a b : Dag) : Bool := decide (max a b ≤ jarenLater (min a b) 1)

/-- Van deze dagen liggen er twee binnen een jaar. -/
@[artikel "2.33" 2]
def tweeBinnenEenJaar : List Dag → Bool
  | [] => false
  | d :: ds => ds.any (binnenEenJaar d) || tweeBinnenEenJaar ds

/-! ## Wat de lezingen uitmaken -/

/-- De twee lezingen verschillen alleen bij een last onder dwangsom wegens art. 5:20 Awb. Een aanwijzing, een terugvordering en een waarschuwing
tellen in geen van beide. -/
theorem lezingen_verschil (m : Maatregel) (o : Overtreding) (h : m.telt .soort o ≠ m.telt .grondslag o) :
    o = .awb5_20 ∧ ∃ p x, m = .lastOnderDwangsom p x := by
  cases m <;> cases o <;>
    simp_all [Maatregel.telt, Maatregel.grondslag, Maatregel.alsAwb, Awb.art5_2_sanctie] <;>
    (split at h <;> simp_all)

/-- Een waarschuwing en een aanwijzing zijn geen bestuurlijke sanctie in de zin van art. 5:2 Awb; een boete straft, een last herstelt. -/
theorem maatregel_soort (b p x : Nat) :
    Awb.art5_2_sanctie Maatregel.waarschuwing.alsAwb = none ∧ Awb.art5_2_sanctie Maatregel.aanwijzing.alsAwb = none ∧
    Awb.art5_2_sanctie (Maatregel.boete b).alsAwb = some .bestraffendeSanctie ∧
    Awb.art5_2_sanctie (Maatregel.lastOnderDwangsom p x).alsAwb = some .herstelsanctie := ⟨rfl, rfl, rfl, rfl⟩

/-- Voor niet meewerken met de toezichthouder kent art. 7.12 wel een boete, maar geen last onder dwangsom. Die last kan alleen op grond van de
Awb. -/
theorem last5_20_alleenAwb (p x b : Nat) :
    (Maatregel.lastOnderDwangsom p x).grondslag .awb5_20 = some .awb5_20 ∧ (Maatregel.boete b).grondslag .awb5_20 = some .art7_12 :=
  ⟨rfl, rfl⟩

/-- Voor het stilleggen van alle uitzendingen geldt niet het gewone maximum maar tien procent van het budget. Voor de andere kernnormen uit dit
model blijft het € 225.000. De eisen voor een erkenning zelf (art. 2.26) handhaaft het Commissariaat niet; dat doet de minister. -/
theorem maximumboete_kern (g : Nat) :
    (Overtreding.mediawet [{ nummer := ⟨2, 34, ' ', ' '⟩, lid := some 1 }]).maximumboete g = some (g / 10) ∧
    (Overtreding.mediawet [{ nummer := ⟨2, 178, ' ', ' '⟩, lid := some 1 }]).maximumboete g = some 225000 ∧
    (Overtreding.mediawet [{ nummer := ⟨2, 3, ' ', ' '⟩, lid := some 5 }]).maximumboete g = some 225000 ∧
    (Overtreding.mediawet [{ nummer := ⟨2, 88, ' ', ' '⟩, lid := some 2 }]).maximumboete g = some 225000 ∧
    (Overtreding.mediawet [{ nummer := ⟨2, 3, ' ', ' '⟩, lid := some 2 }]).maximumboete g = none ∧
    (Overtreding.mediawet [{ nummer := ⟨2, 26, ' ', ' '⟩, lid := some 1 }]).maximumboete g = none ∧
    Overtreding.awb5_20.maximumboete g = some 225000 := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

/-! ## Toezicht op de inhoud -/

/-- Art. 7.20 lid 2: "Het Commissariaat oefent geen voorafgaand toezicht uit op de inhoud van media-aanbod." -/
@[artikel "7.20" 2]
def art7_20_lid2_toezichtToegestaan (vooraf opInhoud : Bool) : Bool := !(vooraf && opInhoud)

end Wetgeving.Mediawet2008
