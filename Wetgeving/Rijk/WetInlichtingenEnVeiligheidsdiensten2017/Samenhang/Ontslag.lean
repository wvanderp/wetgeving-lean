import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ZiekteEnOntslag
import Wetgeving.Rijk.WetInlichtingenEnVeiligheidsdiensten2017.H07.Commissies

/-!
# De Wiv 2017 en het Burgerlijk Wetboek: ontslag op staande voet bij het secretariaat

De voorzitter kan iemand van het secretariaat alleen buiten de ministers om ontslaan "op grond van artikel 677 van Boek 7 van het Burgerlijk Wetboek" (art. 34 lid 2 en 103 lid 2).
-/

namespace Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017

open BurgerlijkWetboek (OpzeggingOpStaandeVoet art7_678_dringend)

/-- **Wacht de voorzitter te lang, dan zijn de ministers weer aan zet.** Een terechte opzegging op staande voet kan hij alleen doen; anders is een koninklijk besluit nodig. -/
theorem secretariaat_staandeVoet (o : OpzeggingOpStaandeVoet) : (Secretariaatsbesluit.mk false [] false o.terecht false).inOrde = o.terecht ∧
    (o.onverwijldOpgezegd = false → (Secretariaatsbesluit.mk false [] false o.terecht false).inOrde = false) := by
  have h : (Secretariaatsbesluit.mk false [] false o.terecht false).inOrde = o.terecht := by simp [Secretariaatsbesluit.inOrde]
  refine ⟨h, fun hv => ?_⟩
  rw [h]; simp [OpzeggingOpStaandeVoet.terecht, hv]

/-- **Wie geheimen lekt, kan meteen worden ontslagen door de voorzitter alleen**, als van hem niet te vergen is dat het dienstverband doorloopt. -/
theorem secretariaat_lek (n : Bool) :
    (Secretariaatsbesluit.mk false [] false (OpzeggingOpStaandeVoet.mk (art7_678_dringend (some .geheimSchenden) n) true true).terecht false).inOrde = n := by
  cases n <;> decide

end Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017
