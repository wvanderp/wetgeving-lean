import Wetgeving.Rijk.WetOpenbareManifestaties.H02.Kennisgeving
import Wetgeving.Rijk.WetOpenbareManifestaties.H03.AnderePlaatsen
import Wetgeving.Rijk.WetOpenbareManifestaties.H04.BijzondereBepalingen

/-!
# Wet openbare manifestaties: wanneer de wet in een situatie voorziet

Koppelpunt voor APV 4:6 lid 3 ("situaties waarin wordt voorzien bij of krachtens … de Wet openbare
manifestaties").

Interpretatiekeuze: de wet voorziet in de situatie zodra een van haar regelingen erop van toepassing
is, ook als de burgemeester in het concrete geval geen maatregel neemt. Dat zijn art. 3 en 4
(openbare plaatsen), art. 8 (publiek toegankelijke vergaderingen en betogingen elders) en art. 10
(klokgelui en oproepen).
-/

namespace Wetgeving.WetOpenbareManifestaties

/-- Feiten over een situatie, voor zover de wet er een regeling aan verbindt. -/
structure Situatie where
  /-- Art. 1: de plaats is een openbare plaats (`art1_openbarePlaats`). -/
  openbarePlaats : Bool
  /-- Kwalificatie van de activiteit; `none`: geen manifestatie in de zin van de wet. -/
  manifestatie : Option Manifestatie := none
  /-- Art. 8 lid 1: op een andere dan openbare plaats, maar publiek toegankelijk. -/
  publiekToegankelijk : Bool := false
  /-- Art. 10: klokgelui bij een godsdienstige, levensbeschouwelijke of lijkplechtigheid. -/
  klokgeluiBijPlechtigheid : Bool := false
  /-- Art. 10: oproep tot het belijden van godsdienst of levensovertuiging. -/
  oproepTotBelijden : Bool := false
  deriving DecidableEq, Repr

/-- **Koppelpunt APV 4:6 lid 3.** Een regeling van de wet is op de situatie van toepassing. -/
def Situatie.voorziet (s : Situatie) : Bool :=
  s.manifestatie.any (fun m => art3_lid1_bereik s.openbarePlaats m ||
      art4_lid1_bereik s.openbarePlaats m ||
      art8_lid1_bereik s.openbarePlaats s.publiekToegankelijk m) ||
    art10_toegestaan s.klokgeluiBijPlechtigheid s.oproepTotBelijden true

/-- Op een openbare plaats voorziet de wet in iedere manifestatie. -/
theorem voorziet_openbarePlaats (m : Manifestatie) :
    ({ openbarePlaats := true, manifestatie := some m } : Situatie).voorziet = true := by
  cases m <;> decide

/-- Buiten een openbare plaats regelt de wet een godsdienstige samenkomst niet, een publiek
toegankelijke vergadering wel (art. 8 lid 1). Een straatconcert is geen manifestatie. -/
theorem voorziet_verschil :
    ({ openbarePlaats := false, publiekToegankelijk := true,
       manifestatie := some .godsdienstigeOfLevensbeschouwelijkeSamenkomst } : Situatie).voorziet =
      false ∧
    ({ openbarePlaats := false, publiekToegankelijk := true,
       manifestatie := some .vergadering } : Situatie).voorziet = true ∧
    ({ openbarePlaats := true } : Situatie).voorziet = false := by decide

end Wetgeving.WetOpenbareManifestaties
