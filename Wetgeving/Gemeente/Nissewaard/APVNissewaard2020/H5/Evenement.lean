import Basis.Verwijzing
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.Evenementen

/-!
# Hoofdstuk 5 — markten, verkoop en evenementen (5:14, 5:17 en 5:22 met 2:24)

5:17 lid 2 onder b en 5:22 lid 2 onder b sluiten een "evenement als bedoeld in artikel 2:24" uit, en 2:24
sluit op zijn beurt snuffelmarkten uit. Of iets een evenement is, beslist hier 2:24 zelf.
-/

namespace Wetgeving.APVNissewaard2020.H5

open Wetgeving.APVNissewaard2020
open Wetgeving.APVNissewaard2020.H2 (Art2_24_Activiteit art2_24_isEvenement)

/-- APV 5:22 leden 1 en 2: de gebeurtenis is een snuffelmarkt en geen evenement. -/
@[artikel "5:22"]
def art5_22_snuffelmarkt (op : Datum) (a : Art2_24_Activiteit) : Bool :=
  a.markt.any Markt.snuffelmarktZonderLid2b && !art2_24_isEvenement op a

/-- 2:24 lid 1 onder c en 5:22 lid 2 onder b kloppen samen: vult men de uitkomst van 5:22 in bij 2:24,
dan geeft 2:24 dezelfde uitkomst. -/
theorem art5_22_consistentMet2_24 (op : Datum) (a : Art2_24_Activiteit) (m : Markt)
    (hm : a.markt = some m) :
    H2.art2_24_isEvenementBij (art5_22_snuffelmarkt op a) op a = art2_24_isEvenement op a := by
  simpa [art5_22_snuffelmarkt, hm] using H2.art2_24_lid1c_consistent op a m hm

/-- De rommelmarkt in de sporthal is een snuffelmarkt. Is zij tegelijk een braderie, dan is zij een
evenement en geen snuffelmarkt. Een overkapping zonder wanden is geen gebouw. -/
example :
    let hal : Art2_24_Activiteit := { markt := some art5_22_voorbeeldSporthal }
    art5_22_snuffelmarkt voorbeelddag hal = true ∧
    art5_22_snuffelmarkt voorbeelddag { hal with mede := some .braderie } = false ∧
    art5_22_snuffelmarkt voorbeelddag { markt := some { art5_22_voorbeeldSporthal with
      bouwsel := { H1.voorbeeldSchuur with ruimte := ⟨true, true, false⟩ } } } = false := by
  decide +kernel

/-- Feiten over een activiteit waarbij goederen of diensten worden aangeboden. -/
structure Verkoopactiviteit where
  /-- Te koop aanbieden, verkopen of afleveren van goederen, of aanbieden van diensten. -/
  aanbieden : Bool := true
  /-- In de uitoefening van de ambulante handel (5:14 lid 1). -/
  ambulanteHandel : Bool
  ligging : Ligging
  /-- Vanaf een vaste plaats (5:17 lid 1). -/
  vastePlaats : Bool
  /-- Met fysieke middelen zoals een kraam, wagen of tafel (5:17 lid 1). -/
  fysiekeMiddelen : Bool
  dag : Datum
  /-- Wat er ter plaatse gaande is, zoals een markt of een feest; `none`: niets. Of dat een evenement of
  een snuffelmarkt is, beslissen 2:24 en 5:22. -/
  gebeurtenis : Option Art2_24_Activiteit := none
  bezorging : Option Bezorging := none

/-- 5:14 lid 2 onder b en 5:17 lid 2 onder a: op een (jaar)markt van het college. -/
def Verkoopactiviteit.opGemeentewetMarkt (a : Verkoopactiviteit) : Bool :=
  a.gebeurtenis.any fun g => g.markt.any Markt.opGemeentewetMarkt

/-- 5:17 lid 2 onder b: op een evenement als bedoeld in 2:24. -/
def Verkoopactiviteit.opEvenement (a : Verkoopactiviteit) : Bool :=
  a.gebeurtenis.any (art2_24_isEvenement a.dag)

/-- 5:14 lid 2 onder b: op een snuffelmarkt als bedoeld in 5:22. -/
def Verkoopactiviteit.opSnuffelmarkt (a : Verkoopactiviteit) : Bool :=
  a.gebeurtenis.any (art5_22_snuffelmarkt a.dag)

/-- 5:14 lid 2 onder a: aan huis afleveren in het kader van de exploitatie van een winkel. -/
def Verkoopactiviteit.winkelbezorging (a : Verkoopactiviteit) : Bool :=
  a.bezorging.any fun b => Wetgeving.Winkeltijdenwet.bezorgingVanuitWinkel b.herkomst
    b.aanHuisAfleverenVanGoederen b.inKaderVanExploitatie

/-- Een gewone markt, zonder verrichting van vermaak. -/
def marktZonderVermaak (m : Markt) : Art2_24_Activiteit := { vermaak := false, markt := some m }

end Wetgeving.APVNissewaard2020.H5
