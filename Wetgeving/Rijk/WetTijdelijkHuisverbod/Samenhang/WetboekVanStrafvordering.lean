import Wetgeving.Rijk.WetTijdelijkHuisverbod.H01.Huisverbod

/-!
# Wet tijdelijk huisverbod en Wetboek van Strafvordering: de raadsman (art. 5 lid 2)
-/

namespace Wetgeving.WetTijdelijkHuisverbod

open WetboekVanStrafvordering (Art37_Hoedanigheid Art38_Kiezer)

/-- Art. 37 Sv werkt door: alleen een ingeschreven advocaat, of een buitenlandse die met zo'n advocaat
samenwerkt, kan raadsman zijn. Wie hem kiest, maakt daarvoor niet uit. -/
theorem art5_lid2_alleenAdvocaat (r : Art37_Hoedanigheid) (kiezer : Art38_Kiezer) (verhinderd vertegenwoordiger : Bool)
    (h : art5_lid2_raadsmanToegelaten r kiezer verhinderd vertegenwoordiger = true) :
    r = .ingeschrevenAdvocaat ∨ r = .buitenlandseAdvocaat true := by
  cases r with
  | ingeschrevenAdvocaat => exact .inl rfl
  | buitenlandseAdvocaat s =>
    cases s
    · simp [art5_lid2_raadsmanToegelaten, WetboekVanStrafvordering.art37_toegelaten] at h
    · exact .inr rfl
  | anders => simp [art5_lid2_raadsmanToegelaten, WetboekVanStrafvordering.art37_toegelaten] at h

/-- Art. 38 lid 3 Sv werkt door: de partner van de uithuisgeplaatste, vaak degene die het verbod beschermt,
kan alleen een advocaat voor hem kiezen als hij zijn wil niet kan uiten en geen wettige vertegenwoordiger
heeft. -/
theorem art5_lid2_partnerKiest (verhinderd vertegenwoordiger : Bool) :
    art5_lid2_raadsmanToegelaten .ingeschrevenAdvocaat .partnerOfVerwant verhinderd vertegenwoordiger = true ↔
      verhinderd = true ∧ vertegenwoordiger = false := by
  revert verhinderd vertegenwoordiger
  decide

/-- Art. 44 Sv werkt door: is de aangewezen raadsman verhinderd, dan komt er zonder verzoek alleen een ander
als hij zelf geen waarneming heeft geregeld en het nodig is. -/
theorem art5_lid2_waarnemingGaatVoor (waarneming nodig : Bool) :
    art5_lid2_andereRaadsman true waarneming nodig false = true ↔ waarneming = false ∧ nodig = true := by
  revert waarneming nodig
  decide

end Wetgeving.WetTijdelijkHuisverbod
