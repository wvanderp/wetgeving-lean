import Basis.Verwijzing
/-!
# Vreemdelingenwet 2000, art. 108: strafbare feiten

Bron: BWBR0011823, toestand 17 december 2026. <https://wetten.overheid.nl/BWBR0011823/2026-12-17>

Sinds 1 juli 2025 noemt lid 1 art. 2a lid 3 onder b in plaats van lid 2 (Stb. 2025, 124); de zorgplicht van de referent verhuisde mee.

APV 3:7 lid 1 onder i telt veroordelingen "wegens overtreding van bepalingen, gesteld bij of krachtens
… de Vreemdelingenwet 2000". Alleen de feiten hieronder kunnen tot zo'n veroordeling leiden.
-/

namespace Wetgeving.Vreemdelingenwet2000

/-- De voorschriften die art. 108 noemt. -/
inductive Voorschrift where
  /-- Bij ministeriële regeling aangewezen voorschriften van de Schengengrenscode. -/
  | schengengrenscodeAangewezen
  | art2a_lid3b | art2t_lid2_3 | art4_lid1_3 | art5_lid1_2 | art6_lid1_3 | art6a_lid1 | art24a_lid2_3
  | art46_lid2b | art54 | art55 | art56_lid1 | art57_lid1 | art58_lid1 | art65_lid3
  /-- Lid 6: verblijf met wetenschap van een inreisverbod; `art66a_lid7`: het verbod is met
  toepassing van art. 66a lid 7 gegeven. -/
  | verblijfOndanksInreisverbod (art66a_lid7 : Bool)
  /-- Verblijf zonder rechtmatig verblijf in de zin van art. 8, zonder meer. -/
  | verblijfZonderRecht
  /-- Enig ander voorschrift. -/
  | overig
  deriving DecidableEq, Repr

/-- Art. 108 lid 1, 2 en 6: strafbaar, en volgens lid 3 steeds een overtreding, geen misdrijf. -/
@[artikel "108"]
def art108_strafbaar : Voorschrift → Bool
  | .verblijfOndanksInreisverbod lid7 => !lid7
  | .verblijfZonderRecht | .overig => false
  | _ => true

/-- Illegaal verblijf zelf is geen strafbaar feit: het telt wel voor APV 3:7 lid 1 onder g en 3:14,
niet voor 3:7 lid 1 onder i. -/
theorem illegaalVerblijf_nietStrafbaar : art108_strafbaar .verblijfZonderRecht = false := rfl

end Wetgeving.Vreemdelingenwet2000
