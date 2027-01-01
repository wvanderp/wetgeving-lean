import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.SchadeVanNaasten
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Slachtoffer

/-!
# Het Wetboek van Strafvordering en het Burgerlijk Wetboek: naasten in het strafproces

Art. 51f lid 2 laat anderen dan het slachtoffer meedoen "ter zake van de daar bedoelde vorderingen": die van art. 6:107 en 6:108 BW. Beide wetten moeten dus ja zeggen.
-/

namespace Wetgeving.WetboekVanStrafvordering

open BurgerlijkWetboek (Letselpost Overlijdenspost Naastenband)

/-- Wat een ander dan het slachtoffer in het strafproces vraagt. -/
@[artikel "51f" 2]
inductive Naastenvordering where
  | bijLetsel (post : Letselpost)
  | bijOverlijden (post : Overlijdenspost)
  deriving DecidableEq, Repr

/-- Art. 51f lid 2: hij kan zich voegen en het BW geeft hem deze vordering, aangenomen dat de verdachte aansprakelijk is. -/
@[artikel "51f" 2]
def Naastenvordering.toewijsbaar (gevolg : Gevolg) : Naastenvordering → Bool
  | .bijLetsel p => Voeger.naaste6_107.kanZichVoegen gevolg && p.vergoed true
  | .bijOverlijden p => Voeger.nabestaande6_108.kanZichVoegen gevolg && p.vergoed true

/-- **Beide wetten beslissen mee.** Het Wetboek van Strafvordering kijkt naar het gevolg van het feit, het Burgerlijk Wetboek naar de vordering. -/
theorem naastenvordering_tweeWetten (g : Gevolg) (p : Letselpost) (q : Overlijdenspost) :
    (Naastenvordering.bijLetsel p).toewijsbaar g = (Voeger.naaste6_107.namensGetroffene g && p.vergoed true) ∧
    (Naastenvordering.bijOverlijden q).toewijsbaar g = (Voeger.nabestaande6_108.namensGetroffene g && q.vergoed true) := ⟨rfl, rfl⟩

/-- **Een ouder krijgt affectieschade als het kind overlijdt of blijvend ernstig letsel heeft, niet bij een gebroken arm of gestolen fiets.** -/
theorem ouder_affectieschade (e : Bool) : (Naastenvordering.bijOverlijden (.affectieschade .ouder)).toewijsbaar .overleden = true ∧
    (Naastenvordering.bijLetsel (.affectieschade .ouder e)).toewijsbaar .letsel = e ∧
    (Naastenvordering.bijLetsel (.affectieschade .ouder e)).toewijsbaar .andereSchade = false := by cases e <;> decide

/-- **Overlijdt het slachtoffer, dan kan een naaste zich niet meer voegen voor affectieschade wegens letsel**, alleen nog voor die van art. 6:108 BW. -/
theorem overlijden_anderePost (b : Naastenband) (e : Bool) : (Naastenvordering.bijLetsel (.affectieschade b e)).toewijsbaar .overleden = false ∧
    (Naastenvordering.bijOverlijden (.affectieschade b)).toewijsbaar .overleden = b.isNaasteBijOverlijden := by
  simp [Naastenvordering.toewijsbaar, Voeger.kanZichVoegen, Voeger.namensGetroffene, Overlijdenspost.vergoed]

end Wetgeving.WetboekVanStrafvordering
