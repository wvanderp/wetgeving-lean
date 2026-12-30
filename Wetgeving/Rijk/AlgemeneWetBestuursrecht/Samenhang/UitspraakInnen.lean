import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H08.Uitspraakregels
import Wetgeving.Rijk.WetboekVanBurgerlijkeRechtsvordering.Boek2.ExecutorialeTitel

/-!
# De Algemene wet bestuursrecht en het Wetboek van Burgerlijke Rechtsvordering: een uitspraak laten innen

Betaalt de verliezer niet, dan levert de uitspraak voor sommige bedragen een executoriale titel op, uit te voeren volgens het Wetboek van
Burgerlijke Rechtsvordering (art. 8:76). Dat vraagt om een stuk dat "bij de wet als executoriale titel" is aangewezen (art. 430 lid 1).
-/

namespace Wetgeving.Awb

open WetboekVanBurgerlijkeRechtsvordering (Executiestuk)

/-- Art. 8:76 met art. 430 Rv: de uitspraak van de bestuursrechter als stuk voor de deurwaarder. -/
@[artikel "8:76"]
def Uitspraakbetaling.stuk (b : Uitspraakbetaling) : Executiestuk := .ander b.executorialeTitel

/-- **Proceskosten en schade kan de deurwaarder innen, maar pas na betekening.** Voor het griffierecht hangt het af van het artikel: dat van art. 8:74 wel, dat
van art. 8:82 lid 5 niet. Een dwangsom staat niet in art. 8:76. -/
theorem uitspraak_innen (betekend : Bool) : (∀ b : Uitspraakbetaling, b.stuk.uitvoerbaar true true = b.executorialeTitel) ∧
    Uitspraakbetaling.proceskosten.stuk.uitvoerbaar true betekend = betekend ∧ Uitspraakbetaling.schade.stuk.uitvoerbaar true betekend = betekend ∧
    (Uitspraakbetaling.griffierecht "8:74").stuk.uitvoerbaar true betekend = betekend ∧
    (Uitspraakbetaling.griffierecht "8:82 lid 5").stuk.uitvoerbaar true true = false ∧
    Uitspraakbetaling.dwangsom.stuk.uitvoerbaar true true = false := by
  refine ⟨fun b => by simp [Uitspraakbetaling.stuk, Executiestuk.uitvoerbaar, Executiestuk.isTitel], ?_⟩
  cases betekend <;> decide

end Wetgeving.Awb
