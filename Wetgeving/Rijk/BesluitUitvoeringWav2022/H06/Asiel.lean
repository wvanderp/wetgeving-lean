import Basis.Verwijzing
import Wetgeving.Rijk.BesluitUitvoeringWav2022.H02.Kennismigrant

/-!
# Besluit uitvoering Wav 2022, art. 6.1–6.5, en alle vrijgestelde categorieën samen

Bron: BWBR0046078, toestand 1 augustus 2026. <https://wetten.overheid.nl/BWBR0046078/2026-08-01>

Art. 6.2 (asielaanvraag langer dan zes maanden in behandeling) versoepelt alleen de verlening van een tewerkstellingsvergunning en is dus geen vrijstelling. Het staat in
`H06/AsielzoekerMetVergunning.lean`.
-/

namespace Wetgeving.BesluitUitvoeringWav2022

open Wetgeving.Vreemdelingenwet2000

/-- Art. 6.1: verblijfsvergunning asiel (art. 28 Vw). Het opschrift zegt nog "voor bepaalde tijd", maar sinds 12 juni 2026 heeft die vergunning geen einddatum. -/
@[artikel "6.1"]
def art6_1_asiel (v : Verblijf) (d : Dag) : Bool := heeft v d (· == .asiel)

/-- Art. 6.5: tijdelijke bescherming. -/
@[artikel "6.5"]
def art6_5_tijdelijkeBescherming (f : Categoriefeiten) : Bool :=
  f.tijdelijkeBescherming && (f.arbeidsovereenkomst || f.tijdelijkeBeschermingZelfstandigeToegestaan)

/-- Wav art. 3 lid 1 c: de vreemdeling behoort tot een aangewezen categorie. -/
def vrijgesteldeCategorie (v : Verblijf) (d : Dag) (f : Categoriefeiten) : Bool :=
  art2_1_kennismigrant v d f || art2_2_blauweKaart v d f || f.startupbaan.any (art2_7_vrijgesteld d) || art6_1_asiel v d || f.geldigeSticker ||
    art7_10_vrijgesteld v d f ||
    art6_5_tijdelijkeBescherming f || f.vrijwilligOfStrafrechtelijk || f.andereCategorie

end Wetgeving.BesluitUitvoeringWav2022
