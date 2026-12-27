import Basis.Ministerie
import Basis.Verwijzing

/-!
# Vermelding van de overgang van onderwijs naar Binnenlandse Zaken in 1824

Bron: Nederlandsche Staatscourant van 3 april 1824. <https://resolver.kb.nl/resolve?urn=ddd:010049010:mpeg21:a0001>
-/

namespace Bekendmakingen.VermeldingBinnenlandseZaken1824

open Wetgeving Wetgeving.Ministeries

/-- Het bericht: de zaken van onderwijs, kunsten en wetenschappen "voortaan zullen worden behandeld bij het departement van Binnenlandsche Zaken en Watentaat", dat gaat heten "Departement voor de Binnenlandsche Zaken, het Onderwijs en den IVaterstaat". -/
@[artikel "enig"]
def enig_onderwijs : List Verandering :=
  [.naamswijziging .binnenlandseZakenWaterstaat .binnenlandseZakenOnderwijsWaterstaat,
   .taken [.onderwijs, .kunstEnWetenschap] [.onderwijsNijverheidKolonien] (.bij .binnenlandseZakenOnderwijsWaterstaat),
   .naamswijziging .onderwijsNijverheidKolonien .nationaleNijverheidKolonien]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "VermeldingBinnenlandseZaken1824"
  vindplaats := "Nederlandsche Staatscourant van 3 april 1824"
  url := "https://resolver.kb.nl/resolve?urn=ddd:010049010:mpeg21:a0001"
  grondslag := .vermelding
  ondertekend := ⟨1824, 3, 30⟩
  bekendgemaakt := ⟨1824, 4, 3⟩
  ingang := .nietBepaald
  veranderingen := enig_onderwijs

end Bekendmakingen.VermeldingBinnenlandseZaken1824
