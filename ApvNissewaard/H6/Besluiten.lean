import ApvNissewaard.H6.Artikellijst
import wetgeving.UitvoeringHoofdstuk3Nissewaard.H01.Onderzoek
import wetgeving.UitvoeringHoofdstuk4Nissewaard.H01.Onderzoek
import wetgeving.UitvoeringHoofdstuk5Nissewaard.H01.Onderzoek

/-!
# Uitvoeringsbesluiten bij de hoofdstukken 3 tot en met 5

De APV laat veel over aan besluiten van het college of de burgemeester. `wetgeving/` legt per grondslag
vast of er op de peildatum een geldend besluit bekend is. Hier staat dat die grondslagen echt in de APV
staan. Een besluit dat niet is gevonden, blijft in het artikel een parameter.
-/

namespace Apv.H6

open Wetgeving (Grondslagonderzoek)

def Suffix.tekst : Suffix → String
  | .geen => "" | .a => "a" | .b => "b" | .c => "c" | .d => "d" | .e => "e" | .f => "f" | .g => "g"
  | .h => "h" | .i => "i"

/-- Het artikelnummer zoals het in de tekst staat, bijvoorbeeld "5:8a". -/
def ArtId.tekst (a : ArtId) : String :=
  toString a.hoofdstuk ++ ":" ++ toString a.nummer ++ a.suffix.tekst

/-- De grondslag is een geldend artikel van de APV en heeft de genoemde leden. -/
def grondslagBestaat (g : Grondslagonderzoek) : Bool :=
  artikelen.any fun a => a.status == .geldend && a.id.tekst == g.artikel &&
    g.leden.all a.leden.contains

theorem grondslagen_bestaan :
    Wetgeving.UitvoeringHoofdstuk3Nissewaard.grondslagen.all grondslagBestaat = true ∧
    Wetgeving.UitvoeringHoofdstuk4Nissewaard.grondslagen.all grondslagBestaat = true ∧
    Wetgeving.UitvoeringHoofdstuk5Nissewaard.grondslagen.all grondslagBestaat = true := by
  decide +kernel

/-- De controle onderscheidt: 5:27 is vervallen en 5:3 heeft geen negende lid. -/
example :
    grondslagBestaat ⟨"5:27", [], "ligplaatsen", .nietGevonden⟩ = false ∧
    grondslagBestaat ⟨"5:3", [9], "verkoop van voertuigen", .nietGevonden⟩ = false := by decide +kernel

end Apv.H6
