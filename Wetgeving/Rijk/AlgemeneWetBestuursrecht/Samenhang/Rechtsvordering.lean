import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H08.Getuigen
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H08.NietTijdig
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H08.Uitspraakregels
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H08.Verzending
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H08.Vooronderzoek
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H08.Zitting
import Wetgeving.Rijk.WetboekVanBurgerlijkeRechtsvordering.Boek1.Getuigen
import Wetgeving.Rijk.WetboekVanBurgerlijkeRechtsvordering.Boek2.Dwangsom

/-!
# De Algemene wet bestuursrecht en het Wetboek van Burgerlijke Rechtsvordering

De Awb leent de regels over getuigen (art. 8:33, 8:34, 8:46, 8:60 en 8:63) en over de dwangsom (art. 8:55c, 8:55d en 8:72 lid 6), maar niet alles.
Wat ontbreekt, maakt soms verschil.
-/

namespace Wetgeving.Awb

open WetboekVanBurgerlijkeRechtsvordering (Getuige Strafgevaar Getuigengedrag Oproepwijze Verhoorbeletsel Getuigenverklaring Medegetuige
  Dwangsomontvanger Dwangsomveroordeling art170_opTijd art177_beedigen art611a_kanOpleggen art611g_verjaard)

/-! ## Getuigen en deskundigen -/

/-- Art. 8:33 lid 3 en 8:34 lid 2: dezelfde persoon, opgeroepen door de bestuursrechter. Een getuige heeft het hele verschoningsrecht van art. 165
lid 2 Rv, een deskundige alleen dat van de geheimhouder (onderdeel b). -/
@[artikel "8:33" 3, artikel "8:34" 2]
def Opgeroepene.van (rol : Procesdeelnemer) (benoemingAanvaard : Bool) (g : Getuige) : Opgeroepene :=
  { rol, opgeroepen := g.opgeroepen, benoemingAanvaard
    verschoningsrecht := match rol with | .getuige => g.kanZichVerschonen | .deskundige => g.beroepsgeheim | .tolk => false }

/-- **Wie bij de civiele rechter moet getuigen, moet dat ook bij de bestuursrechter, en andersom.** -/
theorem art8_33_zoalsCiviel (g : Getuige) (b : Bool) : (Opgeroepene.van .getuige b g).moetMeewerken = g.moetVerklaren := rfl

/-- **Een deskundige kan zich niet achter zijn huwelijk verschuilen.** Is hij getrouwd met een partij, dan mag hij als getuige zwijgen, maar moet hij als
deskundige de aanvaarde opdracht afmaken. Of hij dan onpartijdig genoeg is, is een andere vraag. -/
theorem art8_34_partner (g : Getuige) (w : Bool) (h : g.band = .partner w) (hh : g.partijInHoedanigheid = false) (hb : g.beroepsgeheim = false) :
    (Opgeroepene.van .getuige true g).moetMeewerken = false ∧ (Opgeroepene.van .deskundige true g).moetMeewerken = true := by
  simp [Opgeroepene.van, Opgeroepene.moetMeewerken, Getuige.kanZichVerschonen, Getuige.familierecht, h, hh, hb]

/-- **Wie mag zwijgen, moet toch komen.** Blijft hij weg, dan kan hij de kosten moeten betalen (art. 178 Rv); zwijgt hij, dan niet, en gegijzeld
(art. 173 Rv) wordt hij nooit. -/
theorem art8_33_komenEnZwijgen (o : Opgeroepene) (g : Getuigengedrag) (hr : o.rol = .getuige) (ho : o.opgeroepen = true)
    (hv : o.verschoningsrecht = true) (hg : g.moetVerklaren = o.moetMeewerken) :
    o.moetVerschijnen = true ∧ g.kosten = !g.verschenen ∧ g.gijzeling = false := by
  have h : o.moetMeewerken = false := by simp [Opgeroepene.moetMeewerken, hr, hv]
  simp [Opgeroepene.moetVerschijnen, hr, ho, Getuigengedrag.kosten, Getuigengedrag.gijzeling, hg, h]

/-- Hoe de griffier een getuige oproept: aangetekend, tenzij de rechter een exploot bepaalt (art. 8:37 lid 1). -/
@[artikel "8:37" 1]
def oproepwijze (exploot : Bool) : Oproepwijze := if exploot then .exploot else .aangetekendeBrief

/-- **De bestuursrechter kan een getuige die niet komt alleen laten halen als hij een exploot had bepaald.** Art. 172 Rv eist een exploot, en de
griffier roept op bij aangetekende brief (art. 8:37). De tussenstap van art. 171 Rv, een nieuwe oproeping bij exploot, neemt de Awb niet over. -/
theorem art8_33_ophalen (o : Opgeroepene) (_h : o.moetVerschijnen = true) (exploot : Bool) (g : Getuigengedrag)
    (hw : g.wijze = oproepwijze exploot) (hv : g.verschenen = false) : g.openbareMacht = exploot := by
  cases exploot <;> simp [Getuigengedrag.openbareMacht, hw, hv, oproepwijze]

/-- **Ziekte of afstand ontslaat een getuige niet van zijn plicht; de rechter komt naar hem toe of vraagt een ander** (art. 174–176 Rv). -/
theorem art8_33_elders (o : Opgeroepene) (hr : o.rol = .getuige) (ho : o.opgeroepen = true) :
    o.moetVerschijnen = true ∧ Verhoorbeletsel.kanHoren { verhinderd := true } .rechterAanHuis = true ∧
      Verhoorbeletsel.kanHoren { teVer := true } .rechterWoonplaats = true ∧
      Verhoorbeletsel.kanHoren { buitenland := true } .consulaireAmbtenaar = true ∧
      Verhoorbeletsel.kanHoren {} .rechterWoonplaats = false := by
  simp [Opgeroepene.moetVerschijnen, hr, ho, Verhoorbeletsel.kanHoren]

/-- **Bij de bestuursrechter is de eed een keuze, bij de civiele rechter de regel.** Zonder bevel mag de bestuursrechter een volwassen getuige onbeëdigd
horen; in een civiel vonnis is zo'n verklaring alleen bruikbaar als het gemis is verantwoord. -/
theorem art8_33_eed (v : Getuigenverklaring) (hl : art177_beedigen v.leeftijd v.beseftEed = true) (hb : v.beedigd = false)
    (he : v.eigenWaarneming = true) : art8_33_lid4_magHoren false v.beedigd = true ∧ v.bruikbaar = v.gemisVermeld := by
  simp [art8_33_lid4_magHoren, Getuigenverklaring.bruikbaar, hl, hb, he]

/-- **Tien dagen is bij de civiele rechter langer dan bij de bestuursrechter.** Wie een getuige volgens art. 170 Rv op tijd opgeeft, is dat ook voor art.
8:60 lid 4; maar precies tien dagen tevoren volstaat alleen daar. -/
theorem art8_60_tienDagen (g : EigenGetuige) (d z : Dag) (hg : g.gemeld = some d) (hm : g.meegebrachtOfFormeelOpgeroepen = true)
    (hk : g.kanNietBijdragen = false) :
    (art170_opTijd d z = true → g.moetHoren z = true) ∧ g.moetHoren (d + 10) = true ∧ art170_opTijd d (d + 10) = false := by
  refine ⟨fun h => ?_, by simp [EigenGetuige.moetHoren, hg, hm, hk], by simp [art170_opTijd]⟩
  have : d + 10 < z := by simpa [art170_opTijd] using h
  simp [EigenGetuige.moetHoren, hg, hm, hk, Nat.le_of_lt this]

/-- Een getuige die te vroeg binnenkomt, bederft het verhoor van een ander (art. 8:46 lid 3). -/
theorem art8_46_wachtBuiten (b : Getuigenbericht) (d : Dag) (l : List Medegetuige) (m : Medegetuige) (hm : m ∈ l) (hg : m.gehoord = false)
    (hp : m.isPartij = false) (p : WetboekVanBurgerlijkeRechtsvordering.Verhoorverslag) : b.verhoorInOrde d l p = false := by
  have : l.all (·.magErbijZijn) = false := by
    rw [List.all_eq_false]; exact ⟨m, hm, by simp [Medegetuige.magErbijZijn, hg, hp]⟩
  simp [Getuigenbericht.verhoorInOrde, this]

/-! ## De dwangsom -/

/-- **De bestuursrechter heeft voor een dwangsom geen vordering nodig, en kan er naar de letter ook betaling mee afdwingen.** Art. 8:72 lid 6 neemt van art. 611a Rv
alleen lid 4 over. De civiele rechter kan zonder vordering of bij een veroordeling tot betaling van geld geen dwangsom opleggen (lid 1). -/
theorem art8_72_ruimerDanCiviel (d : Dictum) (v : WetboekVanBurgerlijkeRechtsvordering.Dwangsomvorm) (h : d.mogelijk = true) (x : Bool) :
    ({ d with dwangsom := some v } : Dictum).mogelijk = true ∧ art611a_kanOpleggen false x = false ∧ art611a_kanOpleggen true true = false := by
  refine ⟨h, rfl, rfl⟩

/-- **De dwangsom voor een te laat besluit is voor de aanvrager, niet voor de schatkist** (art. 611c Rv): ten hoogste € 1.442, en de Staat krijgt niets. -/
theorem art8_55c_voorAanvrager (e nu : Dag) (x : Nat) (h : art8_55c_dwangsom true true e nu = some x) :
    Dwangsomontvanger.wieDeVeroordelingKreeg.krijgt x ≤ 1442 ∧ Dwangsomontvanger.staat.krijgt x = 0 := by
  simp only [art8_55c_dwangsom, Bool.and_self, ite_true, Option.some.injEq] at h
  subst h
  exact ⟨art4_17_maximum _, rfl⟩

/-- **Wie een half jaar wacht met innen, is alles kwijt** (art. 611g Rv). De dwangsom liep van 1 juni tot en met 12 juli 2026 vol tot € 1.442. Op 1 december
is de eerste dag nog niet verjaard, op 2 december wel, en op 13 januari 2027 ook de laatste. -/
theorem art8_55c_verjaring :
    art8_55c_dwangsom true true (Datum.nr ⟨2026, 6, 1⟩) (Datum.nr ⟨2026, 9, 1⟩) = some 1442 ∧
    art611g_verjaard (Datum.nr ⟨2026, 6, 1⟩) (Datum.nr ⟨2026, 12, 1⟩) = false ∧
    art611g_verjaard (Datum.nr ⟨2026, 6, 1⟩) (Datum.nr ⟨2026, 12, 2⟩) = true ∧
    Datum.nr ⟨2026, 6, 1⟩ + 41 = Datum.nr ⟨2026, 7, 12⟩ ∧
    art611g_verjaard (Datum.nr ⟨2026, 7, 12⟩) (Datum.nr ⟨2027, 1, 13⟩) = true := by decide +kernel

end Wetgeving.Awb
