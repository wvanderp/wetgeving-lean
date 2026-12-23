import ApvNissewaard.H2.Evenementen
import ApvNissewaard.H5.Standplaatsen

/-!
# Hoofdstuk 5 — "evenement als bedoeld in artikel 2:24" (5:17 lid 2 onder b, 5:22 lid 2 onder b)

5:17 en 5:22 sluiten evenementen uit, en 2:24 sluit op zijn beurt snuffelmarkten uit. Daarom staat
de uitkomst van 2:24 in hoofdstuk 5 als veld (`isEvenement`, `opEvenement`). Dit bestand vult die
velden met het antwoord van 2:24 zelf. De functies hier zijn de volledige toets.
-/

namespace Apv.H5

open Apv.H2 (Art2_24_Activiteit Art2_24_Vechtsportbesluit art2_24_isEvenement)

/-- De markt, met het antwoord van 2:24 op de vraag of zij een evenement is. `a` geeft de overige
feiten voor 2:24, zoals een braderie. -/
def Markt.volgens2_24 (m : Markt) (besluiten : List Art2_24_Vechtsportbesluit) (op : Datum)
    (a : Art2_24_Activiteit) : Markt :=
  { m with isEvenement := art2_24_isEvenement besluiten op { a with markt := some m } }

/-- APV 5:22 met 2:24: de markt is een snuffelmarkt en geen evenement. -/
def art5_22_snuffelmarkt_volgens2_24 (m : Markt) (besluiten : List Art2_24_Vechtsportbesluit)
    (op : Datum) (a : Art2_24_Activiteit) : Bool :=
  art5_22_snuffelmarkt (m.volgens2_24 besluiten op a)

/-- APV 5:17 met 2:24: de activiteit is een standplaats. `gebeurtenis` is wat er ter plaatse gaande
is; `none`: niets. Of dat een evenement is, beslist 2:24. -/
def art5_17_standplaats_volgens2_24 (v : Verkoopactiviteit)
    (besluiten : List Art2_24_Vechtsportbesluit) (op : Datum)
    (gebeurtenis : Option Art2_24_Activiteit) : Bool :=
  art5_17_standplaats
    { v with opEvenement := gebeurtenis.any (art2_24_isEvenement besluiten op) }

/-- De rommelmarkt in de sporthal is een snuffelmarkt; is zij tegelijk een braderie, dan is zij een
evenement en geen snuffelmarkt. -/
example :
    art5_22_snuffelmarkt_volgens2_24 art5_22_voorbeeldSporthal [] peildatum {} = true ∧
    art5_22_snuffelmarkt_volgens2_24 art5_22_voorbeeldSporthal [] peildatum
      { mede := some .braderie } = false := by decide +kernel

/-- Een viskraam op een braderie is geen standplaats. Bij een gewone sportwedstrijd is hij dat wel,
want die is volgens 2:24 lid 1 onder g geen evenement. -/
example :
    art5_17_standplaats_volgens2_24 art5_17_voorbeeldViskraam [] peildatum none = true ∧
    art5_17_standplaats_volgens2_24 art5_17_voorbeeldViskraam [] peildatum
      (some { mede := some .braderie }) = false ∧
    art5_17_standplaats_volgens2_24 art5_17_voorbeeldViskraam [] peildatum
      (some { sportwedstrijd := true }) = true := by decide +kernel

end Apv.H5
