import Basis.Verwijzing
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Straffen

/-!
# Wet op de economische delicten, art. 1 en 2: Alcoholwet en Wet arbeid vreemdelingen

Bron: BWBR0002063, toestand 2024-01-01_0, geldend op 9 februari 2024. Alleen de twee regelingen uit
APV 3:7 lid 1 onder i die art. 1 noemt. De Opiumwet en de Vreemdelingenwet 2000 hebben eigen
strafbepalingen.
-/

namespace Wetgeving.WetEconomischeDelicten

open Wetgeving.WetboekVanStrafrecht

inductive Regeling where
  | alcoholwet
  | wetArbeidVreemdelingen
  deriving DecidableEq, Repr

/-- Het overtreden voorschrift. Een voorschrift "krachtens" een artikel, zoals een verordening op grond
van art. 4 Alcoholwet, krijgt het nummer van dat artikel. -/
structure Voorschrift where
  regeling : Regeling
  artikel : Nat
  letter : Option Char := none
  lid : Option Nat := none
  deriving DecidableEq, Repr

/-- De categorieën van art. 1 waarin deze twee regelingen staan. -/
@[artikel "1"]
inductive Art1_Categorie where
  | onder1
  | onder4
  deriving DecidableEq, Repr

/-- Art. 1 onder 4°, "de Alcoholwet, de artikelen 2, 2a, 3, 4, 12 tot en met 19, 20, eerste tot en met
vijfde lid, 20a, tweede tot en met vierde lid, 21, 22, eerste en tweede lid, 24, 25, 25a tot en met 25g,
29, derde lid, 35, tweede en vierde lid, en 38". -/
@[artikel "1"]
def art1_onder4_alcoholwet (v : Voorschrift) : Bool :=
  let lid (ls : List Nat) := v.lid.any ls.contains
  match v.artikel, v.letter with
  | 2, none | 2, some 'a' | 3, none | 4, none | 21, none | 24, none | 25, none | 38, none => true
  | 20, none => lid [1, 2, 3, 4, 5]
  | 20, some 'a' => lid [2, 3, 4]
  | 22, none => lid [1, 2]
  | 25, some c => ['a', 'b', 'c', 'd', 'e', 'f', 'g'].contains c
  | 29, none => lid [3]
  | 35, none => lid [2, 4]
  | n, _ => decide (12 ≤ n ∧ n ≤ 19)

/-- Art. 1 onder 1°, "de Wet arbeid vreemdelingen, artikel 17b, zesde lid": een bevel tot staken van het
werk niet opvolgen. De rest van die wet staat niet in art. 1. -/
@[artikel "1"]
def art1_onder1_wetArbeidVreemdelingen (v : Voorschrift) : Bool :=
  v.artikel == 17 && v.letter == some 'b' && v.lid == some 6

@[artikel "1"]
def art1_categorie (v : Voorschrift) : Option Art1_Categorie :=
  match v.regeling with
  | .alcoholwet => if art1_onder4_alcoholwet v then some .onder4 else none
  | .wetArbeidVreemdelingen =>
      if art1_onder1_wetArbeidVreemdelingen v then some .onder1 else none

/-- Art. 2 lid 1 en 4: onder 1° een misdrijf bij opzet en anders een overtreding, onder 4° altijd een
overtreding. -/
@[artikel "2"]
def art2_feitsoort_art1 (c : Art1_Categorie) (opzettelijk : Bool) : Feitsoort :=
  match c with
  | .onder1 => if opzettelijk then .misdrijf else .overtreding
  | .onder4 => .overtreding

/-- Art. 45 en 45a Alcoholwet (toestand 1 januari 2024) stellen zelf straf op drank bij iemand onder de 18
en op drank geven aan zo iemand op een voor publiek toegankelijke plaats. Beide zijn overtredingen. -/
@[artikel "45"]
def alcoholwet_eigenStrafbepaling (v : Voorschrift) : Bool :=
  v.regeling == .alcoholwet && v.artikel == 45 && v.lid == some 1 &&
    (v.letter.isNone || v.letter == some 'a')

/-- Is overtreding van het voorschrift strafbaar, en als wat? `none`: niet strafbaar. -/
def Voorschrift.feitsoort (v : Voorschrift) (opzettelijk : Bool) : Option Feitsoort :=
  if alcoholwet_eigenStrafbepaling v then some .overtreding
  else (art1_categorie v).map (art2_feitsoort_art1 · opzettelijk)

/-- Een overtreding van de Alcoholwet is nooit een misdrijf. -/
theorem alcoholwet_nooitMisdrijf (v : Voorschrift) (h : v.regeling = .alcoholwet) (o : Bool) :
    v.feitsoort o ≠ some .misdrijf := by
  unfold Voorschrift.feitsoort art1_categorie
  simp only [h]
  split
  · simp
  · split <;> simp [art2_feitsoort_art1]

/-- Werken laten verrichten zonder tewerkstellingsvergunning (art. 2 lid 1 Wav) is niet strafbaar: daar
staat alleen een bestuurlijke boete op. Een stilleggingsbevel negeren is dat wel. Schenken aan een
minderjarige (art. 20 lid 1 Alcoholwet) is een overtreding. -/
example :
    (⟨.wetArbeidVreemdelingen, 2, none, some 1⟩ : Voorschrift).feitsoort true = none ∧
    (⟨.wetArbeidVreemdelingen, 17, some 'b', some 6⟩ : Voorschrift).feitsoort true = some .misdrijf ∧
    (⟨.wetArbeidVreemdelingen, 17, some 'b', some 6⟩ : Voorschrift).feitsoort false =
      some .overtreding ∧
    (⟨.alcoholwet, 20, none, some 1⟩ : Voorschrift).feitsoort true = some .overtreding ∧
    (⟨.alcoholwet, 45, none, some 1⟩ : Voorschrift).feitsoort true = some .overtreding ∧
    (⟨.alcoholwet, 8, none, some 1⟩ : Voorschrift).feitsoort true = none := by decide

end Wetgeving.WetEconomischeDelicten
