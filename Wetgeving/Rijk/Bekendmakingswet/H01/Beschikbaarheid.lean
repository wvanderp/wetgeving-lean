import Wetgeving.Rijk.Bekendmakingswet.H01.Bekendmaking

/-!
# Bekendmakingswet, art. 19: geldende regels blijven raadpleegbaar

Bron: BWBR0004287, toestand 2024-01-01_0. Op 26 december 2026 is dat de geldende tekst.
<https://wetten.overheid.nl/BWBR0004287/2024-01-01>

Veel wetten verklaren dit artikel van overeenkomstige toepassing op besluiten over de verdeling van bevoegdheden, zoals art. 156 lid 4 Gemeentewet en art. 33a lid 3 Wet gemeenschappelijke regelingen.
-/

namespace Wetgeving.Bekendmakingswet

/-- Hoe de tekst van een bekendgemaakt besluit beschikbaar is (art. 19). -/
@[artikel "19" 1, artikel "19" 2, artikel "19" 3, artikel "19" 4]
structure Beschikbaarstelling where
  /-- Lid 1: "in geconsolideerde vorm": met alle wijzigingen verwerkt. -/
  geconsolideerd : Bool
  /-- Lid 1: "voor eenieder kosteloos". -/
  kosteloos : Bool
  /-- Lid 1 en 4: in het aangewezen elektronische medium, via de voorziening van de minister van BZK. -/
  inAangewezenMedium : Bool
  /-- Lid 3: ook oude versies en ingetrokken besluiten staan er nog. -/
  oudeVersiesBlijven : Bool
  /-- Lid 2: een algemene maatregel van bestuur zondert dit soort besluiten uit. -/
  uitgezonderd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 19 lid 1–4: is het besluit beschikbaar zoals het moet? -/
@[artikel "19" 1, artikel "19" 2, artikel "19" 3, artikel "19" 4]
def Beschikbaarstelling.voldoet (b : Beschikbaarstelling) : Bool := b.uitgezonderd || (b.geconsolideerd && b.kosteloos && b.inAangewezenMedium && b.oudeVersiesBlijven)

/-- Elke eis telt. **Een pdf van de laatste wijziging is niet genoeg**: iedereen moet de hele geldende tekst gratis kunnen lezen, en de oude versies ook. -/
theorem Beschikbaarstelling.elkeEis (g k m o : Bool) : (Beschikbaarstelling.mk g k m o false).voldoet = (g && k && m && o) ∧ (Beschikbaarstelling.mk g k m o true).voldoet = true := by simp [voldoet]

/-- Bekendmaken en beschikbaar houden zijn twee dingen: een besluit in het juiste blad hoeft nog niet als doorlopende tekst te vinden te zijn. -/
theorem bekendgemaakt_nietBeschikbaar (d : Dag) : art6_bekendgemaakt .gemeente .algemeenVerbindendVoorschrift ⟨.gemeenteblad, d⟩ = true ∧ (Beschikbaarstelling.mk false true true true false).voldoet = false := ⟨rfl, rfl⟩

end Wetgeving.Bekendmakingswet
