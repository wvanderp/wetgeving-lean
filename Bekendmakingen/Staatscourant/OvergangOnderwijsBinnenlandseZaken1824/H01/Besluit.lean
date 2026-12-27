import Basis.Ministerie
import Basis.Verwijzing

/-!
# Bericht over de overgang van onderwijs naar Binnenlandse Zaken

Bron: Stcrt. 1824, 81. <https://resolver.kb.nl/resolve?urn=ddd:010049010:mpeg21:a0001>
-/

namespace Bekendmakingen.OvergangOnderwijsBinnenlandseZaken1824

open Wetgeving Wetgeving.Ministeries

/-- Het bericht: "de zaken van het Onderwijs, de Kunsten en Wetenschappen, tot hiertoe bij eene afdeeling van het departement voor het Publieke Onderwijs, de Nationale Nijverheid en de Kolonien behandeld, voortaan zullen worden behandeld bij het departement van Binnenlandsche Zaken en Waterstaat, hetwelk dienvolgens de benaming zal voeren van: Departement voor de Binnenlandsche Zaken, het Onderwijs en den Waterstaat". -/
@[artikel "enig"]
def enig_overgang : List Verandering :=
  [.naamswijziging .binnenlandseZakenWaterstaat .binnenlandseZakenOnderwijsWaterstaat,
   .taken [.onderwijs, .kunstEnWetenschap] [.onderwijsNijverheidKolonien] (.bij .binnenlandseZakenOnderwijsWaterstaat),
   .naamswijziging .onderwijsNijverheidKolonien .nationaleNijverheidKolonien]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "OvergangOnderwijsBinnenlandseZaken1824"
  vindplaats := "Stcrt. 1824, 81"
  url := "https://resolver.kb.nl/resolve?urn=ddd:010049010:mpeg21:a0001"
  grondslag := .vermelding
  ondertekend := ⟨1824, 3, 30⟩
  bekendgemaakt := ⟨1824, 4, 3⟩
  ingang := .nietBepaald
  veranderingen := enig_overgang

end Bekendmakingen.OvergangOnderwijsBinnenlandseZaken1824
