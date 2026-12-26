import Wetgeving.Rijk.WetOpDeKansspelbelasting.H01.Belastingplicht
import Wetgeving.Rijk.WetOpDeKansspelen.Titel1.Kansspel

/-!
# Samenhang: het kansspel van de belastingwet en dat van de Wet op de kansspelen

Beide wetten omschrijven een kansspel met bijna dezelfde woorden. De uitzonderingen verschillen: een besloten spel zonder bedrijf mag zonder
vergunning, maar is voor de belasting gewoon een kansspel.
-/

namespace Wetgeving.WetOpDeKansspelbelasting

/-- Art. 2 lid 1 onder a: "enige kansbepaling waarop de deelnemers in het algemeen geen overwegende invloed kunnen uitoefenen", "met
uitzondering van levensverzekeringen en premieleningen". Het piramidespel en de prijsvraag (onder b) staan er niet in. -/
@[artikel "2" 1]
def art2_lid1_a_kansspel (g : WetOpDeKansspelen.Gelegenheid) : Bool :=
  g.prijzenOfPremies && g.kansbepaling && !g.overwegendeInvloed && !g.levensverzekeringOfPremielening

/-- **Alles waarvoor de Wet op de kansspelen een vergunning vraagt, is ook voor de belasting een kansspel.** -/
theorem vergunningplichtig_isBelastbaar (g : WetOpDeKansspelen.Gelegenheid) (h : WetOpDeKansspelen.art1_voorziet g = true) :
    art2_lid1_a_kansspel g = true := by
  simp only [WetOpDeKansspelen.art1_voorziet, WetOpDeKansspelen.art1_kansspel, WetOpDeKansspelen.art2_uitgezonderd] at h
  simp only [art2_lid1_a_kansspel]
  revert h
  cases g.prijzenOfPremies <;> cases g.kansbepaling <;> cases g.overwegendeInvloed <;> cases g.levensverzekeringOfPremielening <;> simp

/-- **Een loterij onder vrienden mag zonder vergunning, maar valt wel onder de belastingwet.** Andersom geldt de vorige stelling dus niet. -/
theorem vriendenloterij_vrijMaarBelastbaar :
    let g : WetOpDeKansspelen.Gelegenheid := ⟨true, true, false, false, false, false⟩
    WetOpDeKansspelen.art1_lid1_a_verboden g false = false ∧ art2_lid1_a_kansspel g = true := by decide

end Wetgeving.WetOpDeKansspelbelasting
