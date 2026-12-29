import Wetgeving.Rijk.BurgerlijkWetboek.Boek10.Adoptie
import Wetgeving.Rijk.BurgerlijkWetboek.Boek10.Partnerschap
import Wetgeving.Rijk.RijkswetNederlanderschap.H02.VanRechtswege

/-!
# Rijkswet op het Nederlanderschap en Boek 10 BW: erkenning van een buitenlands partnerschap en een buitenlandse adoptie

Art. 1 lid 2 en 5b laten het Nederlanderschap afhangen van erkenning volgens Boek 10 van het Burgerlijk Wetboek (art. 10:61, 10:62, 10:108, 10:109 en 10:111).
-/

namespace Wetgeving.RijkswetNederlanderschap

open BurgerlijkWetboek (BuitenlandsPartnerschap Adoptiebeslissing art10_111_omzettingMogelijk)

/-- Art. 1 lid 2: een partnerschap van buiten Nederland telt mee vanaf de dag waarop het is aangegaan, als art. 10:61 en 10:62 BW het erkennen. -/
@[artikel "1" 2]
def Verbintenis.vanBuiten (p : BuitenlandsPartnerschap) (sinds : Dag) : Option Verbintenis := if p.erkend then some { sinds, partnerschap := true } else none

/-- **Een zeventienjarige met een buitenlands partnerschap is voor deze wet alleen volwassen als Nederland het partnerschap erkent.** -/
theorem partnerschap_meerderjarig (p : BuitenlandsPartnerschap) (g : Datum) (sinds op : Dag) (hg : oud g 18 op = false) (hs : sinds ≤ op) :
    art1_lid1_b_meerderjarig g (Verbintenis.vanBuiten p sinds) op = p.erkend ∧ (p.erkend = true → (Verbintenis.vanBuiten p sinds).any (art1_lid2_huwelijk ·) = true) := by
  cases h : p.erkend <;> simp [Verbintenis.vanBuiten, art1_lid1_b_meerderjarig, art1_lid2_huwelijk, h, hg, hs]

/-- **Ook een erkend buitenlands partnerschap is bij art. 15A onder a geen huwelijk.** Het helpt daar dus niet om het Nederlanderschap te houden. -/
theorem partnerschap_nietVoorArt15A (p : BuitenlandsPartnerschap) (sinds : Dag) : (Verbintenis.vanBuiten p sinds).any (art1_lid2_huwelijk · true) = false := by
  cases h : p.erkend <;> simp [Verbintenis.vanBuiten, art1_lid2_huwelijk, h]

/-- Art. 5b: de adoptie zoals deze wet haar ziet, met de toets van art. 10:108 of 10:109 BW. Een omzetting telt alleen als art. 10:111 BW haar toelaat. -/
@[artikel "5b" 1, artikel "5b" 2]
def BuitenlandseAdoptie.volgensBW (a : Adoptiebeslissing) (eersteAanleg : Dag) (gewijsde : Option Dag) (verbreekt woontHier permanentToegelaten toestemming : Bool)
    (omzetting : Option (Plaats × Rechtsgang)) : BuitenlandseAdoptie :=
  { grondslag := .erkenningBW, voldoet := a.erkend, eersteAanleg, krachtVanGewijsde := gewijsde, verbreektBetrekkingen := verbreekt
    omzetting := omzetting.filter fun _ => art10_111_omzettingMogelijk verbreekt woontHier permanentToegelaten toestemming }

/-- **Zonder erkenning geen Nederlanderschap.** Adopteren ouders die in Nederland wonen een kind in het buitenland en slaan zij de Nederlandse rechter over (art. 10:109 lid 2
BW), dan wordt het kind geen Nederlander. -/
theorem art5b_zonderRechter (a : Adoptiebeslissing) (h : a.oudersInNederland = true) (hr : a.rechterVastgesteld = false) (geboren : Datum) (vb : Option Verbintenis) (ea : Dag)
    (gw : Option Dag) (v w p t : Bool) (o : Option (Plaats × Rechtsgang)) (ouders : List Ouder) :
    art5a_5b_nederlanderVanaf geboren vb (BuitenlandseAdoptie.volgensBW a ea gw v w p t o) ouders = none := by
  have := Adoptiebeslissing.art10_109_nietZonderRechter a h hr
  simp [art5a_5b_nederlanderVanaf, BuitenlandseAdoptie.volgensBW, this]

/-- **Een zwak geadopteerd kind dat hier niet permanent mag blijven, komt niet via omzetting aan een paspoort.** Art. 10:111 BW laat de omzetting dan niet toe. -/
theorem art5b_lid2_tijdelijk (a : Adoptiebeslissing) (geboren : Datum) (vb : Option Verbintenis) (ea : Dag) (gw : Option Dag) (w t : Bool) (o : Option (Plaats × Rechtsgang))
    (ouders : List Ouder) : art5a_5b_nederlanderVanaf geboren vb (BuitenlandseAdoptie.volgensBW a ea gw false w false t o) ouders = none ∧
    art10_111_omzettingMogelijk false w false t = false := by
  have : (BuitenlandseAdoptie.volgensBW a ea gw false w false t o).omzetting = none := by cases o <;> simp [BuitenlandseAdoptie.volgensBW, art10_111_omzettingMogelijk, Option.filter]
  exact ⟨art5_zwakkeAdoptie geboren vb _ ouders rfl this, BurgerlijkWetboek.art10_111_grenzen false w false t (.inr rfl)⟩

end Wetgeving.RijkswetNederlanderschap
