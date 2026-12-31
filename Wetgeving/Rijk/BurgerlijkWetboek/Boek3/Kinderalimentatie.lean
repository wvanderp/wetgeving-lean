import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Levensonderhoud
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verhaal

/-!
# Burgerlijk Wetboek Boek 3, art. 3:288 onder f: het voorrecht voor kinderalimentatie

Bron: BWBR0005291, toestand 1 juli 2025 (`BWBR0005291_2025-07-01_0.xml`).
<https://wetten.overheid.nl/BWBR0005291/2025-07-01>

Art. 1:400 zegt wie voorgaat als de draagkracht te klein is, art. 3:288 wie voorgaat als een schuldenaar failliet is of beslag krijgt. Sinds 1 juli 2025 kiezen beide voor kinderen onder de 21.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 3:288 onder f: het voorrecht dat iemand voor zijn levensonderhoud heeft. Alleen kinderen onder de 21. -/
@[artikel "3:288"]
def Gerechtigde.voorrecht : Gerechtigde → Option AlgemeenVoorrecht
  | .kindTot21 => some .kinderalimentatie
  | _ => none

/-- De grond waarop achterstallig levensonderhoud in de verdeling meedoet. -/
def Gerechtigde.voorranggrond (g : Gerechtigde) : Voorranggrond := ((g.voorrecht.bind (·.plaats)).map .algemeenVoorrecht).getD .geen

/-- **Bevoorrecht is precies wie bij de alimentatie zelf ook vooraan staat**: de eerste rang van art. 1:400. -/
theorem art3_288_f_alsRang (g : Gerechtigde) : g.voorrecht.isSome = true ↔ g.rang = 1 := by cases g <;> simp [Gerechtigde.voorrecht, Gerechtigde.rang]

/-- **Het kind gaat in een faillissement voor de ex-partner en de leveranciers, maar na wat de werkgever zijn personeel schuldig is en na de bank.** Partneralimentatie is een gewone schuld. -/
theorem art3_288_f_volgorde (z : Zekerheidsrecht) :
    Gerechtigde.kindTot21.voorranggrond.gaatVoor Gerechtigde.echtgenootOfGewezen.voorranggrond = true ∧ Gerechtigde.kindTot21.voorranggrond.gaatVoor .geen = true ∧
      ((Boedelvordering.wegensBeeindiging true).grond 1).gaatVoor Gerechtigde.kindTot21.voorranggrond = true ∧ (Voorranggrond.pandOfHypotheek z).gaatVoor Gerechtigde.kindTot21.voorranggrond = true := by
  simp [Gerechtigde.voorranggrond, Gerechtigde.voorrecht, Boedelvordering.grond, Boedelvordering.voorrecht, AlgemeenVoorrecht.plaats, Voorranggrond.gaatVoor, Voorranggrond.bijzonderBoven, Voorranggrond.trap]

end Wetgeving.BurgerlijkWetboek
