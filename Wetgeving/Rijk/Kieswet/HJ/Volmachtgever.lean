import Wetgeving.Rijk.Kieswet.HJ.Stemming
import Wetgeving.Rijk.Kieswet.HN.Stemopneming
import Wetgeving.Rijk.Kieswet.HZ.Strafbepalingen

/-!
# Kieswet, art. L 2 lid 1: wat de volmachtgever zelf moet doen

Bron: BWBR0004627, toestand 1 oktober 2026 (zie `HA/Begrippen.lean`). De twee laatste zinnen van art. L 2 lid 1 gelden sinds
1 januari 2026 (Stb. 2025, 272), samen met de strengere straf op ronselen (`HZ/Strafbepalingen.lean`).
-/

namespace Wetgeving.Kieswet

/-- Art. L 2 lid 1: wat de volmachtgever kan opdragen: een kandidaat (lijst en nummer) of een blanco stem. -/
@[artikel "L 2" 1]
inductive Steminstructie where
  | kandidaat (lijst nummer : Nat)
  | blanco
  deriving DecidableEq, Repr

/-- De stem die uit de opdracht volgt, in de termen van art. N 7. -/
@[artikel "L 2" 1]
def Steminstructie.stem : Steminstructie → Stem
  | .kandidaat l k => .geldig l k
  | .blanco => .blanco

/-- Het biljet dat bij de opdracht hoort. -/
def Steminstructie.biljet : Steminstructie → Stembiljet
  | .kandidaat l k => { keuze := some (l, k) }
  | .blanco => { roodGemaakt := false, keuze := none }

/-- **Een opdracht volgens art. L 2 levert altijd een stem op die telt zoals bedoeld.** Een ongeldige stem kan de volmachtgever niet
opdragen, en art. N 7 leest het biljet zoals hij wilde. -/
theorem art_L2_nooitOngeldig (i : Steminstructie) : i.stem ≠ .ongeldig ∧ art_N7_stem i.biljet = i.stem := by
  cases i <;> exact ⟨by simp [Steminstructie.stem], rfl⟩

/-- Wat over het geven van de volmacht vaststaat. -/
structure Volmachtverlening where
  zelfAangewezen : Bool
  /-- De opdracht aan de gemachtigde; `none`: er is niets gezegd. -/
  instructie : Option Steminstructie
  tijdig : Bool := true
  deriving DecidableEq, Repr

/-- Art. L 2 lid 1: de volmachtgever wijst zelf een gemachtigde aan en zegt hem tijdig wat hij moet stemmen. -/
@[artikel "L 2" 1]
def art_L2_lid1_nageleefd (v : Volmachtverlening) : Bool := v.zelfAangewezen && v.instructie.isSome && v.tijdig

/-- **Wie blanco volmacht geeft ("stem maar wat jij wilt"), overtreedt art. L 2, maar de volmacht blijft bruikbaar.** Alleen de eigen keuze
van de gemachtigde komt terug als afwijzingsgrond (art. L 10 onder a). De opdracht controleert niemand: het stembureau vraagt er niet naar
(art. J 25), en er staat geen straf op. -/
theorem art_L2_zonderInstructie (a : Volmachtaanvraag) (h : art_L10_toewijzen a = true) (t : Bool) :
    art_L2_lid1_nageleefd { zelfAangewezen := a.zelfAangewezen, instructie := none, tijdig := t } = false ∧ a.zelfAangewezen = true := by
  simp only [art_L10_toewijzen, Bool.and_eq_true] at h
  exact ⟨by simp [art_L2_lid1_nageleefd], h.1.1.1⟩

/-- **Ronselen is strafbaar, maar tast de volmacht zelf niet aan.** Wie na aandringen toch zelf een gemachtigde aanwijst, krijgt zijn
schriftelijke volmacht: art. L 10 noemt ronselen niet als afwijzingsgrond. -/
theorem art_L10_naRonselen (a : Volmachtaanvraag) (h : a = {}) :
    art_Z8_vervuld true 1 .verzoekschriftIndienen = true ∧ art_L10_toewijzen a = true := by subst h; decide

end Wetgeving.Kieswet
