import Wetgeving.Rijk.Arbeidsomstandighedenwet.H03.Raadpleging2026
import Wetgeving.Rijk.WetOpDeOndernemingsraden.H05a.KleineOndernemingen

/-!
# Samenhang: raadpleging (art. 12) en de organen van de Wet op de ondernemingsraden

Art. 1 lid 1 van de Arbeidsomstandighedenwet neemt "ondernemingsraad" en "personeelsvertegenwoordiging" over uit de Wet op de ondernemingsraden. Of er zo'n orgaan is, volgt dus
uit die wet.
-/

namespace Wetgeving.Arbeidsomstandighedenwet

open WetOpDeOndernemingsraden (Bedrijf)

/-- Een bedrijf uit de Wet op de ondernemingsraden, zoals art. 12 het ziet. Een vertegenwoordiging telt alleen als zij geldig is gekozen (art. 35c lid 1 Wet op de ondernemingsraden). -/
def ondernemingVan (b : Bedrijf) : Onderneming := ⟨b.ondernemingsraad || b.vertegenwoordiging.any (·.geldig), b.personen⟩

/-- **Waar de personeelsvergadering verplicht is, overlegt de werkgever nu ook over arbeidsomstandigheden met het personeel zelf.** Tot 1 juli 2026 eiste de
Arbeidsomstandighedenwet juist in die bedrijven, van tien tot vijftig personen, helemaal geen overleg. -/
theorem vergaderplicht_raadpleging (b : Bedrijf) (h : b.vergaderplicht = true) :
    (ondernemingVan b).raadpleegt = .belanghebbendeWerknemers ∧ (ondernemingVan b).overlegdeTot2026 = none := by
  simp only [Bedrijf.vergaderplicht, WetOpDeOndernemingsraden.grensVergadering, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨h1, _⟩, h2⟩, h3⟩ := h
  have h1 := of_decide_eq_true h1
  have hm : (ondernemingVan b).medezeggenschap = false := by simp only [ondernemingVan, h2, h3, Bool.or_self]
  have hp : ¬ (ondernemingVan b).werkzamePersonen < 10 := Nat.not_lt.2 h1
  simp [Onderneming.raadpleegt, Onderneming.overlegdeTot2026, hm, hp]

/-- **Een zelf aangewezen vertegenwoordiging helpt de werkgever niet**: dan moet hij alsnog de werknemers raadplegen. -/
theorem schijnvertegenwoordiging_raadpleging (n l : Nat) : (ondernemingVan ⟨n, false, some ⟨l, false⟩⟩).raadpleegt = .belanghebbendeWerknemers := by
  simp [ondernemingVan, Onderneming.raadpleegt, WetOpDeOndernemingsraden.Vertegenwoordiging.geldig]

end Wetgeving.Arbeidsomstandighedenwet
