import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.DringendeReden
import Wetgeving.Rijk.WetInlichtingenEnVeiligheidsdiensten2017.H07.Commissies

/-!
# De Wiv 2017 en het Burgerlijk Wetboek: ontslag op staande voet bij het secretariaat

De voorzitter kan iemand van het secretariaat alleen buiten de ministers om ontslaan "op grond van artikel 677 van Boek 7 van het Burgerlijk Wetboek" (art. 34 lid 2 en 103 lid 2).
-/

namespace Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017

open BurgerlijkWetboek (Arbeidspartij Dringendheid OpzeggingOpStaandeVoet)

/-- **Wacht de voorzitter te lang, dan zijn de ministers weer aan zet.** Een terechte opzegging op staande voet kan hij alleen doen; anders is een koninklijk besluit nodig. -/
theorem secretariaat_staandeVoet (o : OpzeggingOpStaandeVoet) : (Secretariaatsbesluit.mk .beeindigen false [] false o.terecht false).inOrde = o.terecht ∧
    (o.onverwijldOpgezegd = false → (Secretariaatsbesluit.mk .beeindigen false [] false o.terecht false).inOrde = false) := by
  have h : (Secretariaatsbesluit.mk .beeindigen false [] false o.terecht false).inOrde = o.terecht := by simp [Secretariaatsbesluit.inOrde]
  refine ⟨h, fun hv => ?_⟩
  rw [h]; simp [OpzeggingOpStaandeVoet.terecht, hv]

/-- **Wie geheimen lekt, kan meteen worden ontslagen door de voorzitter alleen**, als van de werkgever niet te vergen is dat het dienstverband doorloopt. Een reden die de medewerker zelf heeft om weg te gaan, zoals te laat loon, geeft de voorzitter die bevoegdheid niet. -/
theorem secretariaat_lek (n : Bool) : let b (r : Dringendheid) := (Secretariaatsbesluit.mk .beeindigen false [] false (r.opzegging .werkgever true true).terecht false).inOrde
    b (.voorWerkgever (.genoemd (.geheimBekend true)) n) = n ∧ (∀ r, b (.voorWerknemer r n) = false) := by
  refine ⟨by cases n <;> decide, fun r => ?_⟩
  simp [Dringendheid.opzegging, Dringendheid.voor, OpzeggingOpStaandeVoet.terecht, Secretariaatsbesluit.inOrde]

end Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017
