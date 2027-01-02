import Basis.Verwijzing

/-!
# Auteurswet, art. 19 tot en met 21: het portretrecht

Bron: BWBR0001886, toestand 1 januari 2026 (`BWBR0001886_2026-01-01_0.xml`). <https://wetten.overheid.nl/BWBR0001886/2026-01-01>

De wet regelt alleen het openbaar maken van een portret door of met toestemming van wie het auteursrecht heeft, meestal de maker. Het maken zelf regelt zij niet.
-/

namespace Wetgeving.Auteurswet

/-- Hoe een portret is ontstaan, met wat dan telt (art. 19 lid 4, 20 en 21). -/
@[artikel "19" 4, artikel "20" 1, artikel "20" 2, artikel "20" 3, artikel "21"]
inductive Portret where
  /-- Art. 20: gemaakt in opdracht van of namens de geportretteerde. `toestemmingAllen`: iedereen op het beeld stemt in (lid 2). -/
  | inOpdracht (toestemmingAllen andersOvereengekomen : Bool)
  /-- Art. 21: zonder zo'n opdracht. `redelijkBelang`: "een redelijk belang van den geportretteerde" verzet zich ertegen (open norm). -/
  | zonderOpdracht (redelijkBelang : Bool)
  deriving DecidableEq, Repr

/-- Art. 20 en 21: mag de maker het portret openbaar maken? -/
@[artikel "20" 1, artikel "20" 2, artikel "21"]
def Portret.openbaarmakingGeoorloofd : Portret → Bool
  | .inOpdracht t a => t || a
  | .zonderOpdracht b => !b

/-- **Stiekem gefilmd is zonder opdracht gefilmd, dus beslist het belang en niet de toestemming.** Bij een bestelde foto is het andersom: daar is toestemming nodig,
ook als niemand er last van heeft. -/
theorem portret_opdracht (b : Bool) : (Portret.zonderOpdracht b).openbaarmakingGeoorloofd = !b ∧
    (Portret.inOpdracht false false).openbaarmakingGeoorloofd = false ∧ (Portret.inOpdracht true false).openbaarmakingGeoorloofd = true ∧
    (Portret.inOpdracht false true).openbaarmakingGeoorloofd = true := ⟨rfl, rfl, rfl, rfl⟩

end Wetgeving.Auteurswet
