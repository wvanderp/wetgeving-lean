import Wetgeving.Rijk.Postwet2009.H04.UniverselePostdienst
import Wetgeving.Rijk.Postbesluit2009.H03.Porten
import Wetgeving.Rijk.Postregeling2009.H02.Afmetingen

/-!
# Postwet 2009, art. 18 en 19: moet de verlener het poststuk vervoeren?

Bron: BWBR0025572, toestand 1 januari 2019. <https://wetten.overheid.nl/BWBR0025572/2019-01-01>
-/

namespace Wetgeving.Postwet2009

/-- Art. 18: de verlener verzorgt de universele postdienst, alleen als het poststuk is aangeboden volgens de regels van art. 7 van het
Postbesluit. Binnen Nederland moeten ook de maten van art. 2 van de Postregeling kloppen. -/
@[artikel "18" 1, artikel "18" 2]
def art18_verplicht (b : Postvervoerbedrijf) (s : Stuk) (t : Traject) (a : Postbesluit2009.Aanbieding) : Bool :=
  art2_lid1_g_verlener b && art16_universeel s t && Postbesluit2009.art7_lid1_aangeboden a &&
    (t != .binnenNederland || Postregeling2009.art2_maten s)

/-- Wat de verlener met een poststuk doet. -/
@[artikel "19"]
inductive Reactie where
  | vervoeren
  /-- Art. 19 lid 2: weigeren mag, maar hoeft niet. -/
  | magWeigeren
  /-- Art. 19 lid 1: weigeren moet. -/
  | moetWeigeren
  /-- Art. 18 geldt niet: de wet verplicht tot niets. -/
  | geenPlicht
  deriving DecidableEq, Repr

/-- Art. 18 en 19 samen. Weigeren moet bij strijd met de wet of gevaar, en mag bij strijd met de eisen "die met het oog op een doelmatig
postvervoer in zijn algemene voorwaarden zijn gesteld", zoals genoeg postzegels. -/
@[artikel "19" 1, artikel "19" 2]
def art19_reactie (verplicht strijdMetWetOfGevaar strijdMetVoorwaarden : Bool) : Reactie :=
  if strijdMetWetOfGevaar then .moetWeigeren
  else if !verplicht then .geenPlicht
  else if strijdMetVoorwaarden then .magWeigeren else .vervoeren

/-- **Alleen de verlener is verplicht.** Een ander postbedrijf mag een brief laten liggen, hoe goed hij ook is gefrankeerd. -/
theorem art18_alleenVerlener (b : Postvervoerbedrijf) (s : Stuk) (t : Traject) (a : Postbesluit2009.Aanbieding)
    (h : b.aanwijzing = none) (v : Bool) : art19_reactie (art18_verplicht b s t a) false v = .geenPlicht := by
  simp [art18_verplicht, art2_lid1_g_verlener, h, art19_reactie]

/-- Een goed aangeboden, veilig stuk mag de verlener alleen weigeren als het tegen zijn eigen voorwaarden ingaat. -/
theorem art19_weigeren (g v : Bool) : art19_reactie true g v = .vervoeren ↔ g = false ∧ v = false := by
  cases g <;> cases v <;> decide

end Wetgeving.Postwet2009
