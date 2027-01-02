import Wetgeving.Rijk.Auteurswet.H01.Gebruik
import Wetgeving.Rijk.WetOpDeNaburigeRechten.H02.Uitvoering

/-!
# Naburige rechten en auteursrecht: dezelfde opname, twee antwoorden

Wie een lezing of toneelstuk filmt, heeft met twee rechten te maken: dat van de maker van de tekst (Auteurswet) en dat van wie haar voordraagt of speelt (Wet op de
naburige rechten). Een spreker die zijn eigen tekst voordraagt, heeft ze allebei.
-/

namespace Wetgeving.WetOpDeNaburigeRechten

/-- **Filmen voor thuis mag van de schrijver, maar niet van de speler.** De Auteurswet staat elke verveelvoudiging voor eigen gebruik toe (art. 16b en 16c), de Wet op de
naburige rechten alleen een kopie van een opname die er al is (art. 11). Voor online zetten is van beiden toestemming nodig. -/
theorem priveopname_verschil (p : Auteurswet.Privekopie) (h : p.toegestaan = true) :
    Auteurswet.inbreuk .toneelwerk .verveelvoudigen false (some p) = false ∧ inbreuk .werk .opnemen false true = true ∧
    Auteurswet.inbreuk .toneelwerk .openbaarMaken false (some p) = true ∧ inbreuk .werk .openbaarMaken false true = true := by
  refine ⟨by simp [Auteurswet.inbreuk, h], by decide, by simp [Auteurswet.inbreuk, Auteurswet.Inhoud.beschermd, Auteurswet.Handeling.voorbehouden], by decide⟩

end Wetgeving.WetOpDeNaburigeRechten
