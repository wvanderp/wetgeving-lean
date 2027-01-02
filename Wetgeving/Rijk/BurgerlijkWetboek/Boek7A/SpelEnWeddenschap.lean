import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Rechtshandelingen

/-!
# Burgerlijk Wetboek Boek 7A, art. 7A:1825–1828: spel en weddenschap (titel 16)

Bron: BWBR0006000, toestand 1 juli 2025 (`BWBR0006000_2025-07-01_0.xml`). Deze artikelen luiden hetzelfde als in de
toestand van 1 januari 2019. <https://wetten.overheid.nl/BWBR0006000/2025-07-01>

Voor prijzen uit een kansspel met vergunning zet art. 39 van de Wet op de kansspelen art. 7A:1825 opzij.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Een schuld, met wat de wet over haar oorsprong vraagt. -/
structure Speelschuld where
  uitSpelOfWeddenschap : Bool
  /-- Art. 7A:1826 lid 1: een spel dat geschikt is tot lichaamsoefening, zoals schermen of hardlopen. -/
  lichaamsoefening : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7A:1825 en 1826 lid 1: kan de schuldeiser naar de rechter? "De wet staat geene regtsvordering toe, ter zake van
eene schuld uit spel of uit weddingschap voortgesproten." De matiging van art. 1826 lid 2 is aan de rechter. -/
@[artikel "7A:1825", artikel "7A:1826" 1]
def art7A_1825_rechtsvordering (s : Speelschuld) : Bool := !s.uitSpelOfWeddenschap || s.lichaamsoefening

/-- Art. 7A:1828: wie het verlorene vrijwillig heeft betaald, kan het niet terugeisen, tenzij de winnaar bedrog, list of
oplichting gebruikte. -/
@[artikel "7A:1828"]
def art7A_1828_terugeisen (vrijwilligBetaald bedrogDoorWinnaar : Bool) : Bool := !vrijwilligBetaald || bedrogDoorWinnaar

/-- **Een speelschuld is niet af te dwingen, maar eenmaal betaald ook niet terug te halen.** -/
theorem art7A_speelschuld_blijftLiggen (s : Speelschuld) (h : s.uitSpelOfWeddenschap = true) (hl : s.lichaamsoefening = false) :
    art7A_1825_rechtsvordering s = false ∧ art7A_1828_terugeisen true false = false := by
  simp [art7A_1825_rechtsvordering, art7A_1828_terugeisen, h, hl]

/-- Art. 7A:1827: van art. 7A:1825 en 1826 "kan op generlei wijze worden afgeweken". -/
@[artikel "7A:1827"]
def art7A_1827_beding (wijktAf : Bool) : Geldigheid := if wijktAf then .nietig else .geldig

/-- **Afspreken dat een speelschuld toch bij de rechter kan, helpt niet**: dat beding is nietig, en de schuld blijft niet afdwingbaar. -/
theorem art7A_1827_dwingend (s : Speelschuld) (h : s.uitSpelOfWeddenschap = true) (hl : s.lichaamsoefening = false) :
    art7A_1827_beding true = .nietig ∧ art7A_1825_rechtsvordering s = false := by
  simp [art7A_1827_beding, art7A_1825_rechtsvordering, h, hl]

end Wetgeving.BurgerlijkWetboek
