import Wetgeving.Rijk.AlgemeneWetBestuursrecht.Regeling
import Wetgeving.Rijk.BurgerlijkWetboek.Regeling
import Wetgeving.Rijk.Grondwet.H05.Bestuur
import Wetgeving.Rijk.WetboekVanBurgerlijkeRechtsvordering.Regeling
import Wetgeving.Rijk.WetboekVanStrafrecht.Regeling
import Wetgeving.Rijk.WetboekVanStrafvordering.Regeling

/-!
# Art. 107 Grondwet: vier wetboeken en één algemene wet

"De wet regelt het burgerlijk recht, het strafrecht en het burgerlijk en strafprocesrecht in algemene wetboeken" (lid 1). Voor het bestuursrecht vraagt lid 2 alleen "algemene
regels".
-/

namespace Wetgeving.Grondwet

/-- Komt het woord in de naam voor? -/
def inNaam (woord naam : String) : Bool := (List.range naam.length).any fun i => woord.toList.isPrefixOf (naam.toList.drop i)

/-- **De wetgever noemt precies de vier wetten "wetboek" waarvoor de Grondwet een wetboek eist.** Alle vijf zijn wetten in formele zin. De Algemene wet bestuursrecht heet geen wetboek, en art. 107
lid 2 vraagt dat ook niet. -/
theorem art107_wetboeken :
    [(Rechtsgebied.burgerlijkRecht, BurgerlijkWetboek.regeling), (.burgerlijkProcesrecht, WetboekVanBurgerlijkeRechtsvordering.regeling), (.strafrecht, WetboekVanStrafrecht.regeling),
      (.strafprocesrecht, WetboekVanStrafvordering.regeling), (.bestuursrecht, AlgemeneWetBestuursrecht.regeling)].all (fun (r, w) =>
        w.soort == .wet && inNaam "Wetboek" w.naam == (art107_codificatie r == .algemeenWetboek)) = true := by decide +kernel

end Wetgeving.Grondwet
