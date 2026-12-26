import Wetgeving.Gemeente.Nissewaard.CamperplaatsenNissewaard.H01.Camperplaatsen
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.Slaapplaatsen
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H5.Parkeren
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H6.Strafbepaling

/-!
# Samenhang: de camperplaatsen naast de APV Nissewaard

APV 4:18 verbiedt recreatief kamperen buiten een kampeerterrein. Volgens 4:19 lid 1 geldt dat niet "op door het college aangewezen plaatsen".
Dit bestand laat zien wat er gebeurt met wie zich niet aan het besluit houdt, en hoe 5:6 en 2:47 zich tot de camperplaatsen verhouden.
-/

namespace Wetgeving.CamperplaatsenNissewaard

open APVNissewaard2020

/-- Hoe ver de vrijstelling van APV 4:19 lid 1 gaat. -/
inductive Lezing where
  /-- De plaats is aangewezen, dus geldt het kampeerverbod daar voor niemand. Zo staat het in 4:19. -/
  | heelDePlaats
  /-- De plaats is alleen aangewezen voor wat art. 3 van het besluit toestaat: een camper, in een vak, drie dagen. -/
  | alleenWatMag
  deriving DecidableEq, Repr

/-- De aanwijzing die bij dit verblijf telt. -/
def aanwijzingVoor (l : Lezing) (v : Verblijf) : List H5.Aanwijzingsbesluit :=
  if l == .heelDePlaats || art3_toegestaan v then [H4.art4_19_besluit] else []

/-- Het verblijf in de termen van APV 4:18, op een plaats waar het omgevingsplan geen kampeerterrein kent. -/
def Verblijf.apv (v : Verblijf) (l : Lezing) (plek : Locatie) (dag : Dag) : H4.Art4_18_Situatie :=
  { middel := H4.voorbeeldCamper, dag, terrein := plek.adres, omgevingsplan := {}, aanwijzingen := aanwijzingVoor l v }

/-- **Bevinding.** Wie langer blijft dan drie dagen, buiten het vak staat of met een ander voertuig komt, overtreedt het kampeerverbod van
4:18 alleen in de tweede lezing. In de eerste geldt dat verbod op de hele plaats niet, wat het besluit ook bepaalt. -/
theorem lezingen (v : Verblijf) (plek : Locatie) :
    H4.art4_18_overtreding (v.apv .heelDePlaats plek peildatum.nr) = false ∧
    H4.art4_18_overtreding (v.apv .alleenWatMag plek peildatum.nr) = !art3_toegestaan v := by
  cases plek <;> cases h : art3_toegestaan v <;> simp only [Verblijf.apv, aanwijzingVoor, h] <;> decide +kernel

/-- **Bevinding.** De nadere regels van het besluit steunen op 4:19 lid 2. APV 6:1 noemt 4:18 wel en 4:19 niet, zodat op overtreding van die
regels, zoals niet betalen, geen straf staat. -/
theorem nadereRegels_zonderStraf :
    H6.art6_1_genoemd ⟨4, 18, .geen⟩ = true ∧ H6.art6_1_genoemd ⟨4, 19, .geen⟩ = false := by decide +kernel

/-- **Na drie dagen moet de camper weg, in beide lezingen.** Het maximum van het besluit is dat van APV 5:6 lid 1 onder a. Is het parkeervak een
weg, dan overtreedt wie langer staat dat artikel, tenzij er een ontheffing is of de provinciale verordening voorgaat. Daarop staat wel straf. -/
theorem na3Dagen (dl : H5.DagenLezing) (b : List H5.Aanwijzingsbesluit) (s : H5.Art5_6_Situatie)
    (hr : s.recreatievoertuig = true) (hw : H1.art1_1_weg s.stand.plaats) (ho : s.ontheffingLid1a = false)
    (hp : H5.art5_6_lid3_uitgezonderd s = false) (h : H5.langerDanDagen dl art3_lid2_maxDagen s.periode = true) :
    H5.art5_6_overtreding dl b s = true ∧ H6.art6_1_genoemd ⟨5, 6, .geen⟩ = true := by
  have h' : H5.langerDanDagen dl 3 s.periode = true := h
  exact ⟨by simp [H5.art5_6_overtreding, H5.art5_6_lid1a_verboden, hr, hw, ho, hp, h'], by decide +kernel⟩

/-- **Bevinding: slapen op de camperplaats is sinds 19 december 2026 naar de letter verboden.** Het besluit staat "recreatief nachtverblijf" toe
en 4:18 verbiedt het er niet. Maar 2:47 lid 1 onder c verbiedt 's nachts slapen in een voertuig op elke openbare plaats en maakt voor deze
plaatsen geen uitzondering. -/
theorem overnachten_botst (v : Verblijf) (hv : art3_toegestaan v = true) (l : Lezing) (plek : Locatie)
    (p : H1.Plaats) (hp : H1.art1_1_openbarePlaats p) (m : H1.Vervoermiddel) (hm : H1.art1_1_voertuig m) :
    H4.art4_18_overtreding (v.apv l plek peildatum.nr) = false ∧
      H2.art2_47_overtreding { plaats := p, slaapplaats := some (.voertuig m), nacht := true } = true := by
  refine H2.art2_47_lid1c_ookOpCamperplaats _ ?_ p hp m hm
  cases l <;> cases plek <;> simp only [Verblijf.apv, aanwijzingVoor, hv] <;> decide +kernel

end Wetgeving.CamperplaatsenNissewaard
