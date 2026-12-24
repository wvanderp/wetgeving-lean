import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H08.Uitspraakregels
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H02.Algemeen

/-!
# Wet op de rechterlijke organisatie, art. 5, naast art. 8:77 Algemene wet bestuursrecht

Bron: BWBR0001830, toestand 2023-07-01_0, geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0001830/2024-02-09>
-/

namespace Wetgeving.WetOpDeRechterlijkeOrganisatie

/-- **Een uitspraak van de bestuursrechter zonder gronden is fout, maar niet op straffe van nietigheid.** Art. 8:77 Algemene wet bestuursrecht eist de gronden; art. 5
stelt alleen in burgerlijke zaken en strafzaken nietigheid op het ontbreken ervan. -/
@[artikel "5" 1]
theorem bestuursrechter_zonderGronden (b : Beslissing) (h : b.zaak = .bestuursrecht) (v : Samenstelling) (s : Awb.SchriftelijkeUitspraak)
    (u : Awb.Uitspraaksoort) (hs : s.gronden = false) : s.inOrde u = false ∧ b.nietig v .nietGemotiveerd = false :=
  ⟨by simp [Awb.SchriftelijkeUitspraak.inOrde, hs], (art5_beschikking b v (.inr h)).1⟩

end Wetgeving.WetOpDeRechterlijkeOrganisatie
