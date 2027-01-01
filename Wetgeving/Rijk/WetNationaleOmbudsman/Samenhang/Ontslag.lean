import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.DringendeReden
import Wetgeving.Rijk.WetNationaleOmbudsman.H02.Substituut

/-!
# De Wet Nationale ombudsman en het Burgerlijk Wetboek: ontslag op staande voet bij het bureau

De ombudsman heeft geen koninklijk besluit nodig als hij opzegt op grond van art. 7:677 BW (art. 11 lid 2).
-/

namespace Wetgeving.WetNationaleOmbudsman

open BurgerlijkWetboek (Arbeidspartij Dringendheid OpzeggingOpStaandeVoet)

/-- **Wacht de ombudsman te lang met ontslag op staande voet, dan heeft hij alsnog een koninklijk besluit nodig.** Alleen een opzegging die aan art. 7:677 lid 1 BW voldoet, kan hij
alleen doen. -/
theorem bureau_staandeVoet (o : OpzeggingOpStaandeVoet) : (Personeelsbesluit.beeindigen o.terecht).koninklijkBesluitNodig false = !o.terecht ∧
    (o.onverwijldOpgezegd = false → (Personeelsbesluit.beeindigen o.terecht).koninklijkBesluitNodig false = true) := by
  obtain ⟨d, v, m⟩ := o
  cases d <;> cases v <;> cases m <;> decide

/-- **Een bezuiniging is geen dringende reden, dus dan kan de ombudsman niet alleen beslissen.** Alleen wat uit de medewerker zelf voortkomt, telt, en alleen als doorgaan niet van de ombudsman is te vergen. -/
theorem bureau_bezuiniging (n : Bool) : let nodig (r : Dringendheid) := (Personeelsbesluit.beeindigen (r.opzegging .werkgever true true).terecht).koninklijkBesluitNodig false
    nodig (.voorWerkgever .buitenWerknemer n) = true ∧ nodig (.voorWerkgever (.genoemd (.misdrijf true)) n) = !n := by cases n <;> decide

end Wetgeving.WetNationaleOmbudsman
