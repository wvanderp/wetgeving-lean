import Basis.Verwijzing

/-!
# Wetboek van Strafvordering, art. 67 lid 1: misdrijven met voorlopige hechtenis

Bron: BWBR0001903, toestand 1 juli 2026. <https://wetten.overheid.nl/BWBR0001903/2026-07-01>
Alleen lid 1: art. 3.3 lid 2 Alcoholbesluit verwijst daarnaar. Lid 1 is al bijgewerkt, omdat onderdeel b naar het Wetboek van Strafrecht
verwijst; de rest van dit wetboek volgt nog de toestand van 2024.

De geldende tekst van onderdeel b bevat "350d351", zonder scheiding. Het model leest daar art. 350d en
351.
-/

namespace Wetgeving.WetboekVanStrafvordering

/-- Art. 67 lid 1 onder b: de artikelen van het Wetboek van Strafrecht, met de leden als alleen die zijn
genoemd (`[]`: het hele artikel). -/
@[artikel "67" 1]
def art67_lid1_b_strafrecht : List (String × List Nat) := [
  ("132", []), ("138a", []), ("138aa", []), ("138ab", []), ("138b", []), ("138c", []), ("139c", []),
  ("139d", [1, 2]), ("139g", []), ("140", [2]), ("141a", []), ("137c", [3]),
  ("137d", [1]), ("137e", [2]), ("137g", [2]), ("151", []), ("184a", []), ("189a", [1, 3]), ("251", []),
  ("254b", []), ("254ba", []), ("254c", []), ("272", []), ("284", [1]), ("285", [1]), ("285b", []), ("285c", []), ("285d", []),
  ("300", [1]), ("321", []), ("326c", [2]), ("326d", []), ("340", []), ("342", []), ("344a", []),
  ("344b", []), ("347", [1]), ("350", []), ("350a", []), ("350c", []), ("350d", []), ("351", []),
  ("372", []), ("395", []), ("417bis", []), ("420bis.1", []), ("420quater", []), ("420quater.1", [])]

/-- Art. 67 lid 1 onder c: de andere wetten met hun artikelen en leden (`[]`: het hele artikel). Sinds 1 januari 2026 staat de Energiewet er in plaats van de
Elektriciteitswet 1998 en de Gaswet, en is voorbereiding met een stof van lijst IA (art. 10c Opiumwet) erbij gekomen. Art. 176 lid 2 Wegenverkeerswet 1994
telt alleen bij verlaten van de plaats van een ongeval (art. 7 lid 1 onder a en c). -/
@[artikel "67" 1]
def art67_lid1_c_andereWetten : List (String × List (String × List Nat)) := [
  ("Energiewet", [("2.66", [])]), ("Wet dieren", [("8.12", [1, 2])]), ("Wegenverkeerswet 1994", [("175", [1]), ("176", [1, 2])]),
  ("Wet buitengewone bevoegdheden burgerlijk gezag", [("30", [2])]),
  ("Wet gewetensbezwaren militaire dienst", [("52", []), ("53", [1]), ("54", [])]), ("Wet op de kansspelen", [("36", [])]),
  ("Opiumwet", [("10c", []), ("11", [2]), ("11a", [])]), ("Wet wapens en munitie", [("55", [2])]),
  ("Wet tijdelijk huisverbod", [("11", [])]), ("Tijdelijke wet bestuurlijke maatregelen terrorismebestrijding", [("8", [])])]

/-- Waar een misdrijf is omschreven. -/
@[artikel "67" 1]
inductive Art67_Misdrijf where
  | strafrecht (artikel : String) (lid : Option Nat := none)
  /-- Een andere wet; `genoemd`: het staat in de opsomming van lid 1 onder c (`art67_lid1_c_andereWetten`), in het genoemde lid. -/
  | andereWet (genoemd : Bool)
  deriving DecidableEq, Repr

/-- **Koppelpunt art. 3.3 lid 2 Alcoholbesluit.** Art. 67 lid 1: voor dit misdrijf kan voorlopige
hechtenis worden bevolen. `strafmaximumMaanden` is de gevangenisstraf in de wettelijke omschrijving. -/
@[artikel "67" 1]
def art67_lid1_toegelaten (m : Art67_Misdrijf) (strafmaximumMaanden : Nat) : Bool :=
  decide (48 ≤ strafmaximumMaanden) ||
    match m with
    | .strafrecht a lid =>
        art67_lid1_b_strafrecht.any fun (b, leden) => a == b && (leden.isEmpty || lid.any leden.contains)
    | .andereWet genoemd => genoemd

/-- Eenvoudige mishandeling (art. 300 lid 1 Sr) valt eronder, ook al staat er minder dan vier jaar op.
Eenvoudige belediging (art. 266 Sr) niet. -/
example : art67_lid1_toegelaten (.strafrecht "300" (some 1)) 36 = true ∧
    art67_lid1_toegelaten (.strafrecht "266") 3 = false := by decide +kernel

end Wetgeving.WetboekVanStrafvordering
