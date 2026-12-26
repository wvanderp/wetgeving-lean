import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Samenloop

/-!
# Wetboek van Strafrecht: samenloop tot 1 juli 2026 (art. 57 en 63)

Bron: BWBR0001854, toestand 1 januari 2024.
<https://wetten.overheid.nl/BWBR0001854/2024-01-01>

Tot 1 juli 2026 mocht de straf bij meer misdrijven een derde boven het hoogste maximum uitkomen; nu is dat de helft (Stb. 2026, 20). Voor feiten van
vóór die dag geldt de gunstigste regel (art. 1 lid 2). Of de wijzigingswet zelf overgangsrecht heeft, is niet nagegaan.
-/

namespace Wetgeving.WetboekVanStrafrecht

/-- Tot 1 juli 2026, art. 57 lid 2: "niet meer dan een derde boven het hoogste maximum". -/
def cumulatieTot2026 (l : List Nat) : Nat := min l.sum (metDerde (hoogste l))

/-- Tot 1 juli 2026: de langste gevangenisstraf bij meer misdrijven. -/
def gevangenisstrafTot2026 (maxima : List Nat) : Nat := min (cumulatieTot2026 maxima) (art10_maximum (some .samenloopMisdrijven))

/-- De nieuwe regel is voor de verdachte nooit beter. -/
theorem samenloop_nieuwNooitLager (l : List Nat) : gevangenisstrafTot2026 l ≤ art57_gevangenisstraf l := by
  simp only [gevangenisstrafTot2026, cumulatieTot2026, art57_gevangenisstraf, cumulatie, metDerde, metHelft]
  omega

/-- **Wie voor 1 juli 2026 meer misdrijven pleegde, houdt de grens van een derde, wanneer hij ook terechtstaat.** Art. 1 lid 2 kiest de
gunstigste regel, met het strafmaximum als maat. -/
theorem samenloop_overgang (l : List Nat) (gewijzigd : Bool) :
    art1_lid2_toepasselijk id (gevangenisstrafTot2026 l) (art57_gevangenisstraf l) gewijzigd = gevangenisstrafTot2026 l := by
  have := samenloop_nieuwNooitLager l
  simp [art1_lid2_toepasselijk, Nat.not_lt.2 this]

/-- Twee feiten van negen jaar: twaalf jaar volgens het oude recht, dertien en een half volgens het nieuwe. -/
example : gevangenisstrafTot2026 [jaar 9, jaar 9] = jaar 12 ∧ art57_gevangenisstraf [jaar 9, jaar 9] = jaar 13 + maand 6 := by decide

end Wetgeving.WetboekVanStrafrecht
