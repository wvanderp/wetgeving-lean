import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H6.Artikellijst
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.Onderzoek.Hoofdstuk3
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.Onderzoek.Hoofdstuk4
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.Onderzoek.Hoofdstuk5

/-!
# Uitvoeringsbesluiten bij de hoofdstukken 3 tot en met 5

De APV laat veel over aan besluiten van het college of de burgemeester. De map `Onderzoek/` legt per grondslag
vast of er op de voorbeelddag een geldend besluit bekend is. Hier staat dat die grondslagen echt in de APV
staan. Een besluit dat niet is gevonden, blijft in het artikel een parameter.
-/

namespace Wetgeving.APVNissewaard2020.H6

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
    Wetgeving.APVNissewaard2020.Onderzoek.Hoofdstuk3.grondslagen.all grondslagBestaat = true ∧
    Wetgeving.APVNissewaard2020.Onderzoek.Hoofdstuk4.grondslagen.all grondslagBestaat = true ∧
    Wetgeving.APVNissewaard2020.Onderzoek.Hoofdstuk5.grondslagen.all grondslagBestaat = true := by
  decide +kernel

/-- De controle onderscheidt: 5:27 is vervallen en 5:3 heeft geen negende lid. -/
example :
    grondslagBestaat ⟨"5:27", [], "ligplaatsen", .nietGevonden⟩ = false ∧
    grondslagBestaat ⟨"5:3", [9], "verkoop van voertuigen", .nietGevonden⟩ = false := by decide +kernel

end Wetgeving.APVNissewaard2020.H6
