import Basis.VerkeerdeVerwijzing
import Wetgeving.Rijk.InvoeringswetOmgevingswet.H04.LopendeAanvragen
import Wetgeving.Rijk.Waterwet.H01.Begrippen

/-!
# Waterwet, hoofdstuk 10: slotbepalingen (art. 10.3 en 10.4)

Bron: BWBR0025458, toestand van 1 januari 2026.
<https://wetten.overheid.nl/BWBR0025458/2026-01-01>
-/

namespace Wetgeving.Waterwet

/-- De inwerkingtreding van de wet over mariene geo-engineering (Stb. 2018, 98). -/
@[artikel "10.3"]
def geoEngineering : Datum := ⟨2018, 7, 1⟩

/-- Art. 10.3: berust een oude watervergunning voor geo-engineering op zee op het nieuwe art. 6.3 lid 1 onder d? Alleen als zij vóór die wet is verleend en bijlage 4 bij het Londense Protocol de activiteit vergunbaar noemt. -/
@[artikel "10.3"]
def art10_3_nieuweGrondslag (verleend : Dag) (vergunbaarVolgensProtocol : Bool) : Bool := decide (verleend < geoEngineering.nr) && vergunbaarVolgensProtocol

vereist InvoeringswetOmgevingswet art "4.13" lid 1 voor art10_3_nieuweGrondslag omdat "sinds 2024 geldt een onherroepelijke vergunning als omgevingsvergunning"

/-- Een vergunning van 30 juni 2018 valt eronder, een van 1 juli 2018 niet meer. -/
theorem art10_3_dagen : art10_3_nieuweGrondslag (Datum.nr ⟨2018, 6, 30⟩) true = true ∧ art10_3_nieuweGrondslag (Datum.nr ⟨2018, 7, 1⟩) true = false := by decide +kernel

/-- **Het overgangsrecht van 2018 geeft een vergunning een grondslag die sinds 2024 niet meer bestaat**: art. 6.3 is vervallen toen de Omgevingswet inging. -/
@[verkeerdeVerwijzing in "10.3", staat "6.3" lid 1 onder "d", bedoeld onbekend]
theorem art10_3_grondslagVervallen (v : Bool) : art10_3_nieuweGrondslag (geoEngineering.nr - 1) v = v ∧ art10_3_nieuweGrondslag geoEngineering.nr v = false ∧ geldendeArtikelen.contains "6.3" = false ∧ geoEngineering.nr < InvoeringswetOmgevingswet.inwerkingtreding := by
  refine ⟨?_, ?_, by decide, by decide +kernel⟩ <;> cases v <;> decide +kernel

/-- Art. 10.4 lid 2: de laatste dag voor het verslag aan de Staten-Generaal over art. 7.23 tot en met 7.26: "vóór 1 januari 2025". -/
@[artikel "10.4" 2]
def art10_4_lid2_uiterlijk : Dag := Datum.nr ⟨2025, 1, 1⟩ - 1

/-- Art. 10.4 lid 1: de laatste dag voor het verslag over de hele wet: vijf jaar na de volledige inwerkingtreding; `none`: de wet is nog niet volledig in werking. -/
@[artikel "10.4" 1]
def art10_4_lid1_uiterlijk (volledigInWerking : Option Dag) : Option Dag := volledigInWerking.map (Kalender.jarenLater · 5)

/-- Beide termijnen zijn voorbij, als de wet op 22 december 2009 volledig inging. Een vaste datum voor een volgend verslag staat er niet. -/
theorem art10_4_voorbij : Kalender.datumVan art10_4_lid2_uiterlijk = ⟨2024, 12, 31⟩ ∧ (art10_4_lid1_uiterlijk (some (Datum.nr ⟨2009, 12, 22⟩))) = some (Datum.nr ⟨2014, 12, 22⟩) ∧ art10_4_lid1_uiterlijk none = none ∧ art10_4_lid2_uiterlijk < Datum.nr ⟨2026, 12, 27⟩ := by decide +kernel

end Wetgeving.Waterwet
