import Wetgeving.Rijk.WetInlichtingenEnVeiligheidsdiensten2017.H05.Kennisneming
import Wetgeving.Rijk.WetOpenOverheid.H02.Reikwijdte
import Wetgeving.Rijk.WetOpenOverheid.H08.Bijlage

/-!
# De Wiv 2017 en de Wet open overheid (art. 74, 75, 81, 84, 85 en 157a)

De Woo geldt niet voor gegevens van de diensten. Hoofdstuk 5 Wiv heeft een eigen regeling, die op de Woo lijkt. Waar zitten de verschillen?
-/

namespace Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017

open Wetgeving.WetOpenOverheid (Uitzonderingsgrond Opvatting Informatiesoort)

/-- **De minister valt onder de Woo, zijn inlichtingendienst niet.** Een minister is een bestuursorgaan, dus zonder art. 157a zou een Woo-verzoek
kunnen. De bijlage bij de Woo noemt de Wiv niet: de uitzondering staat alleen in de Wiv zelf. -/
theorem art157a_woo : WetOpenOverheid.art2_2_vanToepassing true true .ander = true ∧ Kennisweg.aanvraagWoo.open_ = false ∧
    WetOpenOverheid.bijlageVan "Wet op de inlichtingen- en veiligheidsdiensten 2017" = [] := by decide +kernel

/-- De grond in de Woo die met een weigeringsbelang van art. 84 overeenkomt. De Wiv kent geen extra eis voor economische belangen, en geen
"uitzonderlijke gevallen" bij onevenredige benadeling. -/
@[artikel "84" 1, artikel "84" 2]
def Weigeringsbelang.wooGrond : Weigeringsbelang → Uitzonderingsgrond
  | .eenheidVanDeKroon => .eenheidKroon
  | .nationaleVeiligheid => .veiligheidStaat
  | .vertrouwelijkeBedrijfsgegevens _ ernstig => .vertrouwelijkeBedrijfsgegevens ernstig
  | .internationaleBetrekkingen => .buitenlandseBetrekkingen
  | .economischeBelangenStaat => .economischeBelangen false
  | .opsporingEnVervolging => .opsporing
  | .inspectieEnToezicht => .toezicht
  | .persoonlijkeLevenssfeer => .levenssfeer
  | .andereConcurrentiegegevens => .andereBedrijfsgegevens
  | .milieubescherming => .milieubescherming
  | .beveiligingEnSabotage => .beveiliging
  | .functionerenStaat => .functionerenStaat
  | .onevenredigeBenadeling _ => .onevenredigeBenadeling true

/-- Het belang met de soort informatie erin, want de Wiv onderscheidt die alleen bij twee belangen. -/
def Weigeringsbelang.bij (w : Weigeringsbelang) (milieu : Bool) : Weigeringsbelang :=
  match w with
  | .vertrouwelijkeBedrijfsgegevens _ e => .vertrouwelijkeBedrijfsgegevens milieu e
  | .onevenredigeBenadeling _ => .onevenredigeBenadeling milieu
  | w => w

/-- **Voor gewone informatie zijn de gronden gelijk.** Wie via de Wiv nul op het rekest krijgt wegens een belang van art. 84, zou dat via de Woo
ook krijgen, en omgekeerd. -/
theorem art84_gelijkAanWoo (w : Weigeringsbelang) (weegtZwaarder : Bool) :
    (w.bij false).weigeren true weegtZwaarder = w.wooGrond.magWeigeren .gewoon (!weegtZwaarder) := by
  cases w <;> cases weegtZwaarder <;> rfl

/-- **Voor milieu-informatie is de Wiv nooit opener, en in twee gevallen strenger:** bij ernstige schade voor een bedrijf weegt zij het publieke belang
niet mee, en economische belangen van de staat gelden er ook zonder vertrouwelijk karakter. -/
theorem art84_milieuStrenger (w : Weigeringsbelang) (z : Bool) :
    (w.wooGrond.magWeigeren .milieu (!z) = true → (w.bij true).weigeren true z = true) ∧
      ((w.bij true).weigeren true z ≠ w.wooGrond.magWeigeren .milieu (!z) →
        (∃ m, w = .vertrouwelijkeBedrijfsgegevens m true ∧ z = false) ∨ (w = .economischeBelangenStaat ∧ z = true)) := by
  cases w with
  | vertrouwelijkeBedrijfsgegevens m e => cases m <;> cases e <;> cases z <;> simp [Weigeringsbelang.bij, Weigeringsbelang.wooGrond,
      Weigeringsbelang.weigeren, Uitzonderingsgrond.magWeigeren]
  | _ => cases z <;> simp [Weigeringsbelang.bij, Weigeringsbelang.wooGrond, Weigeringsbelang.weigeren, Weigeringsbelang.absoluut,
      Uitzonderingsgrond.magWeigeren]

/-- **De Wiv kent geen uitzondering voor uitstootgegevens.** Volgens de Woo zijn die altijd openbaar; een dienst kan ze weigeren wegens de nationale
veiligheid. -/
theorem art84_uitstoot (z : Bool) : (Weigeringsbelang.nationaleVeiligheid.bij true).weigeren true z = true ∧
    Weigeringsbelang.nationaleVeiligheid.wooGrond.magWeigeren .emissies (!z) = false := by cases z <;> decide

/-- De opvatting van art. 85 in de termen van art. 5.2 Woo. Art. 75 neemt "intern beraad" en "persoonlijke beleidsopvatting" van de Woo over. -/
@[artikel "75", artikel "85"]
def Beleidsopvatting.alsWoo (b : Beleidsopvatting) (formeleBesluitvorming : Bool) : Opvatting :=
  { internBeraad := b.internBeraad, objectief := false, bestuursvoering := b.bestuursvoering, instemming := b.instemming,
    formeleBesluitvorming := formeleBesluitvorming }

/-- **Dezelfde grens voor namen:** wat volgens de Wiv herleidbaar mag worden verstrekt, mag volgens de Woo met naam. Alleen adviescommissies die het
vooraf wisten, vallen buiten de vergelijking; de Woo kent die regel niet. -/
theorem art85_namenAlsWoo (b : Beleidsopvatting) (hc : b.adviescommissieVoorafBekend = false) (hh : b.herleidbaar = true) :
    b.magVerstrekken = true ↔ (b.alsWoo false).tenHoogste .gewoon = .metNamen := by
  obtain ⟨i, r, v, n, a⟩ := b
  cases hc; cases hh
  cases i <;> cases v <;> cases n <;> decide

/-- **De omkering voor formele besluiten ontbreekt in de Wiv.** Een advies aan de minister moet volgens de Woo zonder namen openbaar worden; over een
dienst mag de minister het binnenhouden. -/
theorem art85_geenPlicht (b : Beleidsopvatting) (hi : b.internBeraad = true) (hv : b.bestuursvoering = false)
    (hc : b.adviescommissieVoorafBekend = false) :
    b.magVerstrekken = false ∧ (b.alsWoo true).tenMinste .gewoon = .zonderNamen := by
  simp [Beleidsopvatting.magVerstrekken, hi, hv, hc, Beleidsopvatting.alsWoo, Opvatting.tenMinste, Opvatting.persoonlijk]

/-- Art. 75 met art. 2.1 Woo: een beleidsopvatting staat in een document. Wat iemand alleen heeft gezegd, valt er niet onder. -/
@[artikel "75"]
def Beleidsopvatting.inDocument (_b : Beleidsopvatting) (s : WetOpenOverheid.Stukgegevens) : Bool := s.document

/-- Een mondeling advies is geen beleidsopvatting in een document, hoe vertrouwelijk het gesprek ook was. -/
theorem art75_mondeling (b : Beleidsopvatting) (s : WetOpenOverheid.Stukgegevens) (h : s.vastgelegd = false) : b.inDocument s = false := by
  simp [Beleidsopvatting.inDocument, WetOpenOverheid.Stukgegevens.document, h]

/-- Art. 81 lid 3: wat de aanvrager voor deze wijze van kennisneming kan worden gevraagd, volgens de regels van art. 8.6 Woo. -/
@[artikel "81" 3]
def Kenniswijze.magVragen (k : Kenniswijze) (kostprijs gevraagd : Nat) : Bool :=
  WetOpenOverheid.art8_6_magVragen k.vergoedingMogelijk kostprijs gevraagd

/-- **Ook bij de diensten is meer dan de kostprijs nooit toegestaan, en inzage gratis.** -/
theorem art81_kosten (k : Kenniswijze) (p g : Nat) (h : k.magVragen p g = true) : g ≤ p ∧ (k.vergoedingMogelijk = false → g = 0) := by
  simp only [Kenniswijze.magVragen, WetOpenOverheid.art8_6_magVragen, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with rfl | ⟨hk, hg⟩
  · exact ⟨Nat.zero_le _, fun _ => rfl⟩
  · exact ⟨hg, fun hn => by rw [hn] at hk; cases hk⟩

/-- **Voor een samenvatting kan een dienst wel iets vragen, een ander bestuursorgaan niet.** Art. 8.6 Woo noemt alleen kopieën. -/
theorem art81_samenvatting (p : Nat) : Kenniswijze.uittrekselOfSamenvatting.vergoedingMogelijk = true ∧
    Kenniswijze.uittrekselOfSamenvatting.magVragen (p + 1) (p + 1) = true ∧ WetOpenOverheid.art8_6_magVragen false (p + 1) (p + 1) = false := by
  simp [Kenniswijze.vergoedingMogelijk, Kenniswijze.magVragen, WetOpenOverheid.art8_6_magVragen]

end Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017
