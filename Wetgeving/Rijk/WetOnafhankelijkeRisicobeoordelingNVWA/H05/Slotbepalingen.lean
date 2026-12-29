import Basis.Looptijd
import Basis.Verwijzing

/-!
# Wet onafhankelijke risicobeoordeling NVWA, art. 12 tot en met 14: evaluatie, inwerkingtreding en citeertitel

Bron: BWBR0019795, toestand 2021-07-01.
<https://wetten.overheid.nl/BWBR0019795/2021-07-01>
-/

namespace Wetgeving.WetOnafhankelijkeRisicobeoordelingNVWA

/-- Art. 13: "met ingang van de eerste dag van de derde kalendermaand na de datum van uitgifte van het Staatsblad". -/
@[artikel "13"]
def art13_inwerkingtreding (uitgifte : Datum) : Datum := ({ uitgifte with dag := 1 } : Datum).plusMaanden 3

/-- Het Staatsblad (2006, 247) verscheen op 23 mei 2006. De wet geldt dus sinds 1 augustus 2006, zoals het Basiswettenbestand vermeldt. -/
theorem art13_datum : art13_inwerkingtreding ⟨2006, 5, 23⟩ = ⟨2006, 8, 1⟩ := by decide

/-- Art. 12: de uiterste dag van verslag `n` (vanaf 0): binnen vijf jaar na de inwerkingtreding "en vervolgens telkens na vier jaar". Lezing: de vier
jaar tellen vanaf de vorige uiterste dag. -/
@[artikel "12"]
def art12_verslagUiterlijk (uitgifte : Datum) (n : Nat) : Datum := (art13_inwerkingtreding uitgifte).plusJaren (5 + 4 * n)

/-- Op de peildatum moeten er vier verslagen over deze wet zijn: van 2011, 2015, 2019 en 2023. Het vijfde is uiterlijk 1 augustus 2027 nodig. -/
theorem art12_stand : (List.range 5).map (art12_verslagUiterlijk ⟨2006, 5, 23⟩) =
      [⟨2011, 8, 1⟩, ⟨2015, 8, 1⟩, ⟨2019, 8, 1⟩, ⟨2023, 8, 1⟩, ⟨2027, 8, 1⟩] ∧
    ((List.range 5).filter fun n => decide ((art12_verslagUiterlijk ⟨2006, 5, 23⟩ n).nr ≤ peildatum.nr)).length = 4 := by decide +kernel

/-- Art. 14: "Deze wet wordt aangehaald als". Sinds 25 januari 2014 staat "Nederlandse" erin. -/
@[artikel "14"]
def art14_citeertitel : String := "Wet onafhankelijke risicobeoordeling Nederlandse Voedsel- en Warenautoriteit"

end Wetgeving.WetOnafhankelijkeRisicobeoordelingNVWA
