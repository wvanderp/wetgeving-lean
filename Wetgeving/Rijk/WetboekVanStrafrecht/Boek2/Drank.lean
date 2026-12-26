import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.Strafbepaling

/-!
# Wetboek van Strafrecht, art. 151f: iemand dronken maken

Bron: BWBR0001854, toestand 17 december 2026.
<https://wetten.overheid.nl/BWBR0001854/2026-12-17>

De Wet seksuele misdrijven verplaatste op 1 juli 2024 art. 252 naar art. 151f, van de zedenmisdrijven naar de openbare orde. Dat de inhoud
gelijk bleef, staat in `Zeden2024.lean`.
-/

namespace Wetgeving.WetboekVanStrafrecht

/-- Art. 151f lid 1: drank geven aan een dronkaard, een minderjarige dronken maken, of iemand tot drank dwingen. -/
@[artikel "151f" 1]
def art151f_lid1 : Strafbepaling := strafbaar sr!"151f" 1 (gevangenisOfBoete (maand 9) .derde)
/-- Art. 151f lid 2: zwaar lichamelijk letsel als gevolg. -/
@[artikel "151f" 2]
def art151f_lid2 : Strafbepaling := strafbaar sr!"151f" 2 (gevangenisOfBoete (jaar 6) .vierde)
/-- Art. 151f lid 3: de dood als gevolg. -/
@[artikel "151f" 3]
def art151f_lid3 : Strafbepaling := strafbaar sr!"151f" 3 (gevangenisOfBoete (jaar 9) .vijfde)

/-- Art. 151f lid 1: de drie gedragingen. -/
@[artikel "151f" 1]
inductive Drankfeit where
  /-- 1°: bedwelmende drank verkopen of toedienen aan wie kennelijk dronken is. -/
  | aanDronkaard
  /-- 2°: iemand onder de achttien dronken maken. -/
  | dronkenMaken (leeftijd : Nat)
  /-- 3°: iemand met geweld of bedreiging tot drank dwingen. -/
  | dwingen (geweldOfBedreiging : Bool)
  deriving DecidableEq, Repr

/-- Art. 151f: welk lid geldt? -/
@[artikel "151f" 1, artikel "151f" 2, artikel "151f" 3]
def art151f_toepasselijk (f : Drankfeit) (gevolg : Letselgevolg) : Option Strafbepaling :=
  (match gevolg with | .dood => art151f_lid3 | .zwaarLetsel => art151f_lid2 | _ => art151f_lid1).als
    (match f with | .aanDronkaard => true | .dronkenMaken l => decide (l < 18) | .dwingen g => g)

/-- Art. 151f lid 4: beroepsontzetting. -/
@[artikel "151f" 4]
def art151f_bijkomend (inBeroepBegaan : Bool) : Bijkomend := { beroep := inBeroepBegaan }

/-- **Een kind dronken maken is overal strafbaar, ook thuis.** Het artikel kent geen plaats. De grens ligt bij de achttiende verjaardag. -/
theorem art151f_leeftijd (l : Nat) :
    (art151f_toepasselijk (.dronkenMaken l) .geen).isSome = decide (l < 18) := by
  by_cases h : l < 18 <;> simp [art151f_toepasselijk, Strafbepaling.als, h]

/-- Een kroegbaas die een dronken klant blijft schenken, kan ook zijn beroep kwijtraken; wie dat thuis doet, niet. -/
theorem art151f_kroegbaas (beroep : Bool) : art151f_toepasselijk .aanDronkaard .geen = some art151f_lid1 ∧
    (art151f_bijkomend beroep).beroep = beroep := ⟨by decide, rfl⟩

end Wetgeving.WetboekVanStrafrecht
