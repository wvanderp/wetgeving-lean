import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.Zeden

/-!
# Wetboek van Strafrecht, art. 151f: iemand dronken maken

Bron: BWBR0001854, toestand 17 december 2026. <https://wetten.overheid.nl/BWBR0001854/2026-12-17>

De Wet seksuele misdrijven verplaatste op 1 juli 2024 art. 252 naar art. 151f. Art. 252 gaat nu over beeldmateriaal van seksueel
misbruik van kinderen. De rest van titel XIV staat hier nog in de tekst van vóór die dag (`Zeden`).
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

/-- Art. 151f: welk lid geldt? De drie gedragingen (`Drankfeit`) zijn die van het oude art. 252. -/
@[artikel "151f" 1, artikel "151f" 2, artikel "151f" 3]
def art151f_toepasselijk (f : Drankfeit) (gevolg : Letselgevolg) : Option Strafbepaling :=
  (match gevolg with | .dood => art151f_lid3 | .zwaarLetsel => art151f_lid2 | _ => art151f_lid1).als
    (match f with | .aanDronkaard => true | .dronkenMaken l => decide (l < 18) | .dwingen g => g)

/-- De verhuizing veranderde niets aan de inhoud: voor elk feit en elk gevolg is de straf die van het oude art. 252. -/
theorem art151f_wasArt252 (f : Drankfeit) (g : Letselgevolg) :
    (art151f_toepasselijk f g).map (·.straf) = (f.toepasselijk g).map (·.straf) := by
  cases f <;> cases g <;>
    simp [art151f_toepasselijk, Drankfeit.toepasselijk, Strafbepaling.als, art151f_lid1, art151f_lid2, art151f_lid3,
      art252_lid1, art252_lid2, art252_lid3, strafbaar, apply_ite]

/-- **Een kind dronken maken is overal strafbaar, ook thuis.** Het artikel kent geen plaats. De grens ligt bij de achttiende verjaardag. -/
theorem art151f_leeftijd (l : Nat) :
    (art151f_toepasselijk (.dronkenMaken l) .geen).isSome = decide (l < 18) := by
  by_cases h : l < 18 <;> simp [art151f_toepasselijk, Strafbepaling.als, h]

end Wetgeving.WetboekVanStrafrecht
