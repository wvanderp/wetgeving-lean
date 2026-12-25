import Wetgeving.Rijk.Postwet2009.H14.Overgangsrecht
import Wetgeving.Rijk.Postbesluit2009.H01.Poststukken

/-!
# Postwet 2009, art. 2: poststuk en verlener van de universele postdienst

Bron: BWBR0025572, toestand 1 januari 2019. <https://wetten.overheid.nl/BWBR0025572/2019-01-01>
-/

namespace Wetgeving.Postwet2009

/-- Art. 2 lid 1 onder b: "een brief of een ander bij algemene maatregel van bestuur aangewezen geadresseerd stuk". -/
@[artikel "2" 1]
def art2_lid1_b_poststuk (s : Stuk) (t : Traject) : Bool :=
  art2_lid1_a_brief s || Postbesluit2009.art2_anderPoststuk s t

/-- Zonder adres is niets een poststuk, ook geen huis-aan-huisfolder. -/
theorem poststuk_geadresseerd (s : Stuk) (t : Traject) (h : s.geadresseerd = false) : art2_lid1_b_poststuk s t = false := by
  simp [art2_lid1_b_poststuk, art2_lid1_a_brief, Postbesluit2009.art2_anderPoststuk, h]

/-- Hoe lees je "ingevolge artikel 15, eerste lid, is aangewezen" (art. 2 lid 1 onder g)? -/
@[artikel "2" 1]
inductive Lezing2g where
  /-- Ook het bedrijf dat volgens art. 84 "in afwijking van artikel 15, eerste lid" is aangewezen. Deze lezing gebruiken we. -/
  | metOvergangsrecht
  /-- Alleen een bedrijf dat na een selectieprocedure is aangewezen. -/
  | letterlijk
  deriving DecidableEq, Repr

/-- Art. 2 lid 1 onder g: is dit bedrijf een verlener van de universele postdienst? -/
@[artikel "2" 1]
def art2_lid1_g_verlener (b : Postvervoerbedrijf) : (l : Lezing2g := .metOvergangsrecht) → Bool
  | .metOvergangsrecht => b.aanwijzing.isSome
  | .letterlijk => b.aanwijzing == some .art15_lid1

/-- **Letterlijk is er geen verlener.** Wie volgens art. 84 is aangewezen, valt niet onder de definitie van art. 2, want die noemt alleen
art. 15 lid 1. -/
theorem art84_letterlijkGeenVerlener (r : AanwijzingVerlenerUniverselePostdienst2009.Rechtspersoon) :
    art2_lid1_g_verlener (art84_bedrijf r) .letterlijk = false ∧
    art2_lid1_g_verlener (art84_bedrijf r) = AanwijzingVerlenerUniverselePostdienst2009.art1_aangewezen r := by
  unfold art84_bedrijf art2_lid1_g_verlener
  cases AanwijzingVerlenerUniverselePostdienst2009.art1_aangewezen r <;> decide

end Wetgeving.Postwet2009
