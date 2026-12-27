import Basis.Ministerie
import Basis.Verwijzing

/-!
# Besluit departementale herindeling met betrekking tot generieke digitale overheid voor bedrijven

Bron: Stcrt. 2017, 72516. <https://zoek.officielebekendmakingen.nl/stcrt-2017-72516.html>
-/

namespace Bekendmakingen.HerindelingDigitaleOverheid2017

open Wetgeving Wetgeving.Ministeries

/-- Art. 1: "het randvoorwaardelijke beleid ten aanzien van digitale informatievoorziening en dienstverlening van de overheid aan bedrijven". -/
@[artikel "1"]
def art1_overgang : List Verandering :=
  [.taken [.digitaleOverheidBedrijven] [.economischeZakenKlimaat] (.bij .binnenlandseZakenKoninkrijksrelaties)]

/-- Het besluit als geheel, met zijn grondslag en datums. -/
def besluit : Organisatiebesluit where
  sleutel := "HerindelingDigitaleOverheid2017"
  vindplaats := "Stcrt. 2017, 72516"
  url := "https://zoek.officielebekendmakingen.nl/stcrt-2017-72516.html"
  grondslag := .grondwet 44
  ondertekend := ⟨2017, 12, 7⟩
  bekendgemaakt := ⟨2017, 12, 19⟩
  ingang := .terugTot ⟨2017, 12, 1⟩ 1
  veranderingen := art1_overgang

end Bekendmakingen.HerindelingDigitaleOverheid2017
