import Wetgeving.Rijk.BurgerlijkWetboek.Boek7A.Slotbepalingen
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.NvBestuur
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Vernietiging
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Ontbinding
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.WettelijkeRente
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.OntslagVernietiging
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.TransitievergoedingCompensatie

/-!
# Burgerlijk Wetboek Boek 7, titel 10, afdeling 9: ontbinding wegens een tekortkoming en de procedure (art. 7:686 en 7:686a)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Tot wanneer iemand na een ontslag naar de rechter kan (`Ontslaggrondslag.laatsteDag`), vanaf wanneer rente loopt, en hoe de procedure gaat. Aan het eind staat hoe deze termijnen doorwerken: wie te laat komt, is ontslagen, ook als het ontslag niet had gemogen (`Ontslagzaak.eindeDienst`).
Art. 7:685 is vervallen.

**Lezingen.**
1. *Vervaltermijnen (lid 4).* "twee maanden na de dag" begint op de dag erna en duurt twee hele maanden: na een einde op 30 juni tot en met 31 augustus. Zo telt `termijnEindeMaanden` ook in Boek 3. Andere lezing: tot en met 30 augustus.
2. *Algemene termijnenwet (lid 4).* Zij geldt: het zijn termijnen in een wet van ten hoogste drie maanden. Eindigt de termijn op een zaterdag, zondag of feestdag, dan loopt hij door tot de volgende werkdag.
3. *Ten laatste (lid 4 onder c).* De 26 weken verstrijken op hun laatste dag. Daarna komen nog twee maanden; ook die verlengt de Algemene termijnenwet.
4. *De dag van weigering (lid 4 onder d)* is de dagtekening van de beslissing.
5. *Rente (lid 1).* De dag waarop de overeenkomst is geëindigd, is haar laatste dag. "een maand na" die dag is de eerste dag na een hele maand, zoals bij art. 7:668 lid 3: na een einde op 15 juni 2026 loopt de rente vanaf 16 juli. Andere lezing: vanaf dezelfde datum een maand later, dus vanaf 15 juli. Over de billijke vergoeding zegt lid 1 niets; daarvoor geldt art. 6:119 zelf.
   Betaalt de werkgever in termijnen (art. 7:673c lid 2), dan loopt de rente toch over het hele bedrag dat nog niet is betaald, met de verhoging: lid 1 noemt art. 7:673c uitdrukkelijk en kent één begindag voor "het bedrag van de transitievergoeding". Andere lezing: alleen over de termijnen waarvan de dag is gekomen (`Transitieschuld.openstaand`), want wat nog niet hoeft te worden betaald, is niet te laat.
6. *De vierde week (lid 5).* Een week loopt van maandag tot en met zondag. De Algemene termijnenwet verlengt dit niet, want de wet noemt een week en geen termijn. Andere lezing: de maandag erna is nog op tijd.
7. *Een vergoeding (lid 6 en 7).* Alleen de vergoedingen van art. 7:671b en 7:671c. De transitievergoeding volgt uit de wet en wordt niet aan de ontbinding "verbonden". Hoeft de rechter niets mee te delen, dan kan de verzoeker zijn verzoek nog intrekken tot de beschikking (art. 283 Rv). Moet hij dat wel, dan kan het tot het einde van de gestelde termijn. Andere lezing: ook daarna nog, tot de beschikking.
8. *Art. 3:55 (lid 8).* Bevestigen en een termijn om te kiezen hebben bij art. 7:677 en 7:681 geen gevolg. De werknemer verliest zijn recht dus niet door te laten blijken dat hij in het ontslag berust; alleen de tijd telt.
9. *De bestuurder van een nv of bv (lid 9).* Art. 2:131 en 2:241 gaan als bijzondere regel voor: zijn zaak hoort bij de rechtbank van de woonplaats van de vennootschap, en bij geen andere. Lid 9 zegt dat niet. Boek 2 noemt "alle rechtsvorderingen betreffende de overeenkomst" en apart de verzoeken van art. 7:671b en 7:671c. Een verzoek van de bestuurder op grond van art. 7:681 of 7:682 rekenen wij tot die rechtsvorderingen; anders zou de rechtbank over zijn ontbinding gaan en de kantonrechter over zijn opzegging. Vraagt hij alleen geld, dan telt het bedrag, met de vergoeding van art. 7:682 lid 7 erbij; vernietiging, herstel en een vergoeding waarvoor hij geen bedrag noemt, hebben geen bepaald bedrag. Andere lezing: elke vergoeding telt apart.
   Andere lezing: omdat Boek 2 van de verzoeken er maar twee noemt, blijft voor de andere de kantonrechter van lid 9 bevoegd. De vervaltermijnen van lid 4 gelden ook voor hem, al noemt dat lid alleen de kantonrechter.

10. *De uitspraak (`Ontslagzaak`).* Een uitspraak die de wet niet kent, zoals vernietiging én een billijke vergoeding, telt niet mee. De opzegging kan op grond van art. 7:681 en van art. 7:677 lid 4 worden vernietigd; voor beide geldt lid 4 onder a.
11. *Splitsen (lid 10).* De tekst spreekt van "het verzoek" en "de … vorderingen": afsplitsen kan alleen een vordering van lid 3, en het verzoek komt in één zaak. Andere lezing: twee verzoeken op grond van deze afdeling kunnen ook van elkaar worden gesplitst.

**Invoer.** Of de eis met de ontslagzaak verband houdt, en wat de rechter van splitsen vindt. Welk artikel van het Wetboek van Burgerlijke Rechtsvordering de rechter aanwijst, en het bijkomende griffierecht: die artikelen staan nog niet in Lean.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Rente (art. 7:686a lid 1) -/

/-- De vergoedingen waarvoor art. 7:686a lid 1 zegt vanaf wanneer rente loopt. -/
@[artikel "7:686a" 1]
inductive Ontslagrente where
  /-- Art. 7:672 lid 11 en art. 7:677 lid 2 en 4. -/
  | opzegvergoeding
  /-- Art. 7:673 en 7:673c. -/
  | transitievergoeding
  deriving DecidableEq, Repr

/-- Art. 7:686a lid 1: de eerste dag waarover wettelijke rente is verschuldigd. `geeindigd`: de dag waarop de overeenkomst eindigde. -/
@[artikel "7:686a" 1]
def Ontslagrente.vanaf (r : Ontslagrente) (geeindigd : Dag) : Dag := match r with
  | .opzegvergoeding => geeindigd
  | .transitievergoeding => termijnEindeMaanden geeindigd 1 + 1

/-- Art. 7:686a lid 1 met 6:119: de rente over dit bedrag tot dag `tot`, die zelf niet meetelt. Het bedrag stond al die tijd open. Een ingebrekestelling is niet nodig. -/
@[artikel "7:686a" 1, artikel "6:119" 1, artikel "6:119" 2]
def Ontslagrente.rente (r : Ontslagrente) (voet : Dag → Nat) (bedrag : Nat) (geeindigd tot : Dag) : Nat := if r.vanaf geeindigd < tot then art6_119_rente voet bedrag (r.vanaf geeindigd) tot else 0

/-- Art. 7:686a lid 1 met 7:673c: over welk deel van de transitievergoeding op dag `op` rente loopt: over alles wat nog niet is betaald, ook bij betaling in termijnen (lezing 5). Na insolventie over niets. -/
@[artikel "7:686a" 1, artikel "7:673c" 1, artikel "7:673c" 2]
def Transitieschuld.rentedragend (s : Transitieschuld) (op : Dag) : Bedragbreuk := if op < Ontslagrente.transitievergoeding.vanaf s.einde || s.vervallen op then (0, 1) else s.totaal.zonder (((s.betalingen.filter (·.1 ≤ op)).map (·.2)).sum, 1)

/-- **Wie te vroeg of onterecht opzegt, betaalt vanaf de laatste dag rente; bij de transitievergoeding heeft de werkgever een maand de tijd.** Bij een verzonnen voet van 4% kost een jaar wachten met € 35.700 (art. 7:677 lid 4) € 1.428, en met € 12.000 transitievergoeding € 480, maar dat jaar begint pas op 1 augustus. -/
theorem art7_686a_lid1 : let juni := Datum.nr ⟨2026, 6, 30⟩; let v := Ontslagrente.vanaf; let r (s : Ontslagrente) := s.rente (fun _ => 400)
    v .opzegvergoeding juni = juni ∧ v .transitievergoeding juni = Datum.nr ⟨2026, 8, 1⟩ ∧ v .transitievergoeding (Datum.nr ⟨2026, 1, 31⟩) = Datum.nr ⟨2026, 3, 1⟩ ∧ v .transitievergoeding (Datum.nr ⟨2026, 6, 15⟩) = Datum.nr ⟨2026, 7, 16⟩ ∧ Kalender.maandenLater (Datum.nr ⟨2026, 6, 15⟩) 1 = Datum.nr ⟨2026, 7, 15⟩ ∧
    r .opzegvergoeding (((voorbeeldStaandeVoet .werkgever (voorbeeldTijdcontract ⟨2026, 12, 31⟩ []) false).vergoedingLid4 none).getD 0 / loonnoemer) (Datum.nr ⟨2026, 1, 15⟩) (Datum.nr ⟨2027, 1, 15⟩) = 142800 ∧
    r .transitievergoeding 1200000 juni (Datum.nr ⟨2027, 8, 1⟩) = 48000 ∧ r .transitievergoeding 1200000 juni (Datum.nr ⟨2026, 8, 1⟩) = 0 ∧ 0 < r .transitievergoeding 1200000 juni (Datum.nr ⟨2026, 8, 2⟩) := by decide +kernel

/-- Wat tot en met een latere dag is betaald, is nooit minder. -/
theorem betaaldTotEnMet_stijgt (l : List (Dag × Nat)) (a b : Dag) (h : a ≤ b) : ((l.filter (·.1 ≤ a)).map (·.2)).sum ≤ ((l.filter (·.1 ≤ b)).map (·.2)).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons x l ih =>
    by_cases ha : x.1 ≤ a
    · have hb : x.1 ≤ b := Nat.le_trans ha h
      simpa [List.filter_cons, ha, hb] using ih
    · by_cases hb : x.1 ≤ b
      · simp only [List.filter_cons, ha, hb, decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false, List.map_cons, List.sum_cons]
        exact Nat.le_trans ih (Nat.le_add_left ..)
      · simpa [List.filter_cons, ha, hb] using ih

/-- **Betaalt de werkgever de hele transitievergoeding binnen een maand, dan is er nooit rente**, op geen enkele dag en bij geen enkel bedrag. Betalen kan tot en met de dag voordat de rente gaat lopen. -/
theorem art7_686a_lid1_opTijdBetaald (s : Transitieschuld) (laatste op : Dag) (hl : laatste + 1 = Ontslagrente.transitievergoeding.vanaf s.einde) (h : s.totaal.1 ≤ ((s.betalingen.filter (·.1 ≤ laatste)).map (·.2)).sum * s.totaal.2) : (s.rentedragend op).1 = 0 := by
  unfold Transitieschuld.rentedragend
  split
  · rfl
  · rename_i k
    have n : ¬ op < Ontslagrente.transitievergoeding.vanaf s.einde := fun q => k (by simp [q])
    have o : laatste ≤ op := by rw [← hl] at n; exact Nat.le_trans (Nat.le_succ _) (Nat.not_lt.1 n)
    have m := Nat.mul_le_mul_right s.totaal.2 (betaaldTotEnMet_stijgt s.betalingen laatste op o)
    have z := Nat.sub_eq_zero_of_le (Nat.le_trans h m)
    simp only [Bedragbreuk.zonder, Bedragbreuk.vereenvoudigd, Nat.mul_one, z, Nat.zero_div]

/-- **Over de transitievergoeding loopt rente vanaf een maand na het einde, over wat dan nog niet is betaald.** Een voorbeeld met € 12.000: wie op 31 juli alles betaalt, betaalt geen rente. Na een deelbetaling loopt zij over de rest, en na een faillissement over niets. -/
theorem art7_686a_lid1_transitie : let s := voorbeeldTransitieschuld; let b (s : Transitieschuld) (d : Datum) := s.rentedragend d.nr; let juli := Datum.nr ⟨2026, 7, 31⟩
    b s ⟨2026, 7, 31⟩ = (0, 1) ∧ b s ⟨2026, 8, 1⟩ = (1200000, 1) ∧ b { s with betalingen := [(juli, 1200000)] } ⟨2026, 8, 1⟩ = (0, 1) ∧ b { s with betalingen := [(juli, 500000)] } ⟨2026, 8, 1⟩ = (700000, 1) ∧
    b { s with insolventie := [{ soort := .faillissement, van := juli }] } ⟨2026, 8, 1⟩ = (0, 1) := by decide +kernel

/-- **Mag de werkgever in termijnen betalen, dan kost dat hem rente over het hele bedrag dat nog openstaat.** Van € 12.000 is op 1 augustus de helft betaald en hoeft de rest pas in december: dan loopt er rente over € 6.000. Met een verhoging van 5% is dat € 6.600. In de andere lezing is er op die dag nog geen rente. Zonder termijnen zijn beide lezingen na een maand gelijk. -/
theorem art7_686a_lid1_termijnen : let juli := Datum.nr ⟨2026, 7, 31⟩; let aug := juli + 1; let s (v : Nat) : Transitieschuld := { voorbeeldTransitieschuld with termijnen := some { verhoging := v, delen := [(juli, 600000), (Datum.nr ⟨2026, 12, 31⟩, 600000)] }, betalingen := [(juli, 600000)] }
    (s 0).rentedragend aug = (600000, 1) ∧ (s 500).rentedragend aug = (660000, 1) ∧ (s 0).openstaand aug = (0, 1) ∧ (s 0).rentedragend juli = (0, 1) ∧ { voorbeeldTransitieschuld with betalingen := [(juli, 600000)] }.rentedragend aug = { voorbeeldTransitieschuld with betalingen := [(juli, 600000)] }.openstaand aug := by decide +kernel

/-! ## Het verzoekschrift (art. 7:686a lid 2, 3 en 10) -/

/-- Waarop een eis in een ontslagzaak steunt. -/
@[artikel "7:686a" 2, artikel "7:686a" 3]
inductive Ontslageis where
  /-- "op het in, bij of krachtens deze afdeling bepaalde … gebaseerd". -/
  | opAfdeling9
  /-- Een "daarmee verband houdende andere vordering", zoals achterstallig loon. -/
  | verbandHoudend
  | los
  deriving DecidableEq, Repr

/-- Hoe een geding wordt ingeleid. -/
@[artikel "7:686a" 2, artikel "7:686a" 3]
inductive Gedinginleiding where
  | dagvaarding
  | verzoekschrift
  deriving DecidableEq, Repr

vereist WetboekVanBurgerlijkeRechtsvordering art "78" voor Ontslageis omdat "een zaak die niet met een verzoekschrift moet worden ingeleid, begint met een dagvaarding"
vereist WetboekVanBurgerlijkeRechtsvordering art "261" lid 2 voor Ontslageis omdat "met een verzoekschrift worden ingeleid de zaken waarvoor dat uit de wet volgt"

/-- Art. 7:686a lid 2 en 3: hoe kan deze eis worden ingediend? Lid 2: gedingen op grond van deze afdeling "worden" met een verzoekschrift ingeleid. Lid 3: in zo'n geding (`inOntslaggeding`) "kunnen" andere vorderingen mee. -/
@[artikel "7:686a" 2, artikel "7:686a" 3]
def Ontslageis.inleiding (e : Ontslageis) (inOntslaggeding : Bool) : List Gedinginleiding := match e with
  | .opAfdeling9 => [.verzoekschrift]
  | .verbandHoudend => if inOntslaggeding then [.dagvaarding, .verzoekschrift] else [.dagvaarding]
  | .los => [.dagvaarding]

/-- **Een ontslagzaak begint altijd met een verzoekschrift, en achterstallig loon mag daarin mee.** Zonder ontslagzaak, of zonder verband daarmee, moet die vordering met een dagvaarding. -/
theorem art7_686a_lid2_lid3 (e : Ontslageis) (b : Bool) : (Gedinginleiding.verzoekschrift ∈ e.inleiding b ↔ e = .opAfdeling9 ∨ (e = .verbandHoudend ∧ b = true)) ∧ (Gedinginleiding.dagvaarding ∈ e.inleiding b ↔ e ≠ .opAfdeling9) := by cases e <;> cases b <;> decide

/-- De splitsing van een zaak (art. 7:686a lid 10). -/
@[artikel "7:686a" 10]
structure Ontslagsplitsing where
  /-- De eisen in elke nieuwe zaak. -/
  zaken : List (List Ontslageis)
  /-- Zij "zich naar het oordeel van de rechter niet lenen voor gezamenlijke behandeling". -/
  nietSamen : Bool := true
  /-- Het bijkomende griffierecht dat partijen door de splitsing moeten betalen, in centen; `none`: er is geen. -/
  bijkomend : Option Nat := none
  /-- Wat de beslissing vermeldt: het bedrag en de laatste dag om te betalen. -/
  vermeld : Option (Nat × Dag) := none
  deriving DecidableEq, Repr

vereist WetGriffierechtenBurgerlijkeZaken art "8" voor Ontslagsplitsing omdat "art. 7:686a lid 10: het bijkomende griffierecht als een zaak naar een andere kamer gaat"

/-- Art. 7:686a lid 10: kan de rechter zo splitsen, en staat in zijn beslissing wat erin moet? "in twee of meer zaken": elke zaak heeft een eis. "het verzoek" op grond van deze afdeling blijft bij elkaar in één zaak; de andere zaken bestaan uit vorderingen als bedoeld in lid 3. Een vordering die met de ontslagzaak geen verband houdt, hoort niet in het verzoekschrift en dus ook niet in een splitsing. -/
@[artikel "7:686a" 10]
def Ontslagsplitsing.juist (s : Ontslagsplitsing) : Bool :=
  s.nietSamen && s.zaken.all (!·.isEmpty) && decide (2 ≤ s.zaken.length) && (s.zaken.filter (·.contains .opAfdeling9)).length == 1 && !s.zaken.flatten.contains .los && s.bijkomend.all fun b => s.vermeld.any (·.1 == b)

/-- Art. 7:686a lid 10, laatste zin: elke nieuwe zaak gaat verder "in de stand waarin zij zich bevinden op het moment van de splitsing". -/
@[artikel "7:686a" 10]
def Ontslagsplitsing.voortgezet {α : Type} (s : Ontslagsplitsing) (stand : α) : List (List Ontslageis × α) := s.zaken.map (·, stand)

/-- **De rechter kan een loonvordering van de ontslagzaak afsplitsen, maar hij moet zeggen wat dat kost.** Is er alleen een verzoek op grond van deze afdeling, of vindt hij dat alles samen kan, dan kan hij niet splitsen. Het verzoek zelf kan niet in twee zaken terechtkomen, maar een van de vorderingen mag er wel bij blijven. Niemand hoeft opnieuw te beginnen. -/
theorem art7_686a_lid10 {α : Type} (x : α) (d : Dag) : let s : Ontslagsplitsing := { zaken := [[.opAfdeling9], [.verbandHoudend]] }
    s.juist = true ∧ { s with nietSamen := false }.juist = false ∧ { s with zaken := [[.opAfdeling9, .verbandHoudend]] }.juist = false ∧ { s with zaken := [[.opAfdeling9, .verbandHoudend], []] }.juist = false ∧ { s with zaken := [[.opAfdeling9], [.opAfdeling9]] }.juist = false ∧ { s with zaken := [[.verbandHoudend], [.verbandHoudend]] }.juist = false ∧ { s with zaken := [[.opAfdeling9], [.verbandHoudend], [.los]] }.juist = false ∧
    { s with zaken := [[.opAfdeling9, .verbandHoudend], [.opAfdeling9]] }.juist = false ∧ { s with zaken := [[.opAfdeling9], [.verbandHoudend], []] }.juist = false ∧ { s with zaken := [[.opAfdeling9, .verbandHoudend], [.verbandHoudend]] }.juist = true ∧
    { s with bijkomend := some 9000 }.juist = false ∧ { s with bijkomend := some 9000, vermeld := some (9000, d) }.juist = true ∧ { s with bijkomend := some 9000, vermeld := some (100, d) }.juist = false ∧ (s.voortgezet x).map (·.2) = [x, x] := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Tot wanneer (art. 7:686a lid 4) -/

/-- Het artikel waarop een verzoek aan de kantonrechter steunt. -/
@[artikel "7:686a" 4]
inductive Ontslaggrondslag where
  | art672lid11
  | art677
  | art681 (onderdeel : Vernietigingsonderdeel)
  | art682 (lid : Nat)
  | art673
  | art673b
  | art673c
  | art671b (weg : Ontbindingsweg)
  | art671c
  | art668lid3
  | art686
  deriving DecidableEq, Repr

/-- De onderdelen van art. 7:686a lid 4. -/
@[artikel "7:686a" 4]
inductive Vervalonderdeel where
  /-- a: twee maanden na het einde. -/
  | a
  /-- b: drie maanden na het einde. -/
  | b
  /-- c: twee maanden nadat de werknemer het wist of kon weten. -/
  | c
  /-- d: twee maanden na de weigering van de toestemming. -/
  | d
  /-- e: drie maanden nadat de aanzegplicht ontstond. -/
  | e
  deriving DecidableEq, Repr

/-- Art. 7:686a lid 4: onder welk onderdeel valt het verzoek? `none`: de wet noemt geen vervaltermijn. Dat geldt ook voor art. 7:682 lid 7. -/
@[artikel "7:686a" 4]
def Ontslaggrondslag.onderdeel : Ontslaggrondslag → Option Vervalonderdeel
  | .art672lid11 | .art677 | .art681 .a | .art681 .b | .art681 .c => some .a
  | .art682 lid => if [1, 2, 3].contains lid then some .a else if [4, 5].contains lid then some .c else none
  | .art673 | .art673b | .art673c => some .b
  | .art681 .d | .art681 .e => some .c
  | .art671b .naWeigering => some .d
  | .art668lid3 => some .e
  | .art671b .rechterlijkeGrond | .art671b .nietTussentijds | .art671c | .art686 => none

/-- De dagen waarvan de vervaltermijnen afhangen. `none`: die dag is er (nog) niet. -/
@[artikel "7:686a" 4]
structure Vervaldagen where
  /-- "de dag waarop de arbeidsovereenkomst is geëindigd". -/
  geeindigd : Option Dag := none
  /-- c: "de dag waarop de werknemer op de hoogte is of redelijkerwijs had kunnen zijn van de situatie". -/
  bekend : Option Dag := none
  /-- c: de dag van de opzegging of van de ontbindingsbeschikking, waarna de 26 weken lopen. -/
  begin26 : Option Dag := none
  /-- d: "de dag waarop de toestemming … is geweigerd". -/
  geweigerd : Option Dag := none
  /-- e: de dag waarop de verplichting van art. 7:668 lid 1 ontstond (`Eindegeval.aanzegplichtOp`). -/
  aanzegplicht : Option Dag := none
  deriving DecidableEq, Repr

/-- De laatste dag van een vervaltermijn van zoveel maanden na dag `na`, zo nodig verlengd volgens art. 1 Algemene termijnenwet. -/
@[artikel "7:686a" 4]
def ontslagvervaldag (maanden : Nat) (na : Dag) : Dag := art7A_2031_verschuif .art7_686a_lid4 (termijnEindeMaanden na maanden)

/-- Art. 7:686a lid 4: de laatste dag volgens dit onderdeel. Onderdeel c kent twee grenzen; de eerste telt. -/
@[artikel "7:686a" 4]
def Vervalonderdeel.laatsteDag (o : Vervalonderdeel) (v : Vervaldagen) : Option Dag := match o with
  | .a => v.geeindigd.map (ontslagvervaldag 2)
  | .b => v.geeindigd.map (ontslagvervaldag 3)
  | .c => eerste (v.bekend.map (ontslagvervaldag 2)) (v.begin26.map fun d => ontslagvervaldag 2 (zesentwintigWekenTot d))
  | .d => v.geweigerd.map (ontslagvervaldag 2)
  | .e => v.aanzegplicht.map (ontslagvervaldag 3)

/-- **Art. 7:686a lid 4**: de laatste dag om het verzoekschrift in te dienen. `none`: er loopt geen vervaltermijn. -/
@[artikel "7:686a" 4]
def Ontslaggrondslag.laatsteDag (g : Ontslaggrondslag) (v : Vervaldagen) : Option Dag := g.onderdeel.bind (·.laatsteDag v)

/-- Art. 7:686a lid 4: is een verzoek op dag `op` op tijd? Erna is de bevoegdheid vervallen; stuiten kan niet. -/
@[artikel "7:686a" 4]
def Ontslaggrondslag.opTijd (g : Ontslaggrondslag) (v : Vervaldagen) (op : Dag) : Bool := (g.laatsteDag v).all (op ≤ ·)

/-- **Welk verzoek welke termijn heeft.** Alles wat het ontslag zelf aanvecht, valt onder a, de transitievergoeding onder b. -/
theorem art7_686a_lid4_welke : [Ontslaggrondslag.art672lid11, .art677, .art681 .a, .art681 .b, .art681 .c, .art682 1, .art682 2, .art682 3].map (·.onderdeel) = List.replicate 8 (some .a) ∧ [Ontslaggrondslag.art673, .art673b, .art673c].map (·.onderdeel) = List.replicate 3 (some .b) ∧
    [Ontslaggrondslag.art681 .d, .art681 .e, .art682 4, .art682 5].map (·.onderdeel) = List.replicate 4 (some .c) ∧ (Ontslaggrondslag.art671b .naWeigering).onderdeel = some .d ∧ Ontslaggrondslag.art668lid3.onderdeel = some .e ∧
    [Ontslaggrondslag.art671b .rechterlijkeGrond, .art671b .nietTussentijds, .art671c, .art686].map (·.onderdeel) = List.replicate 4 none := by decide

/-- **Wie eind juni is ontslagen, moet voor 1 september naar de rechter; voor de transitievergoeding heeft hij tot en met 30 september.** Valt de laatste dag in het weekend, dan telt de maandag erna nog mee: na 31 augustus is dat 2 november, na 31 december 1 maart. Zolang de overeenkomst niet is geëindigd, loopt er niets. -/
theorem art7_686a_lid4_a_b : let l (g : Ontslaggrondslag) (d : Datum) := (g.laatsteDag { geeindigd := some d.nr }).map Kalender.datumVan; let op (g : Ontslaggrondslag) (d : Datum) := g.opTijd { geeindigd := some (Datum.nr ⟨2026, 6, 30⟩) } d.nr
    l (.art681 .a) ⟨2026, 6, 30⟩ = some ⟨2026, 8, 31⟩ ∧ l .art673 ⟨2026, 6, 30⟩ = some ⟨2026, 9, 30⟩ ∧ l (.art681 .a) ⟨2026, 8, 31⟩ = some ⟨2026, 11, 2⟩ ∧ l (.art682 1) ⟨2026, 12, 31⟩ = some ⟨2027, 3, 1⟩ ∧ l .art677 ⟨2026, 6, 15⟩ = some ⟨2026, 8, 17⟩ ∧
    op (.art681 .a) ⟨2026, 8, 31⟩ = true ∧ op (.art681 .a) ⟨2026, 9, 1⟩ = false ∧ op .art673 ⟨2026, 9, 30⟩ = true ∧ op .art673 ⟨2026, 10, 1⟩ = false ∧ (Ontslaggrondslag.art681 .a).opTijd {} 0 = true := by decide +kernel

/-- **Ontdekt de werknemer dat een ander zijn werk doet, dan heeft hij twee maanden, maar na acht maanden is het hoe dan ook voorbij.** Bij een opzegging op 1 september 2026 eindigen de 26 weken op 2 maart 2027, en de laatste dag is maandag 3 mei 2027. Dat geldt ook als hij het nooit hoorde. -/
theorem art7_686a_lid4_c (g : Ontslaggrondslag) (hg : g ∈ [Ontslaggrondslag.art681 .d, .art681 .e, .art682 4, .art682 5]) : let l (b : Option Datum) := (g.laatsteDag { bekend := b.map (·.nr), begin26 := some (Datum.nr ⟨2026, 9, 1⟩), geeindigd := some (Datum.nr ⟨2026, 11, 30⟩) }).map Kalender.datumVan
    Kalender.datumVan (zesentwintigWekenTot (Datum.nr ⟨2026, 9, 1⟩)) = ⟨2027, 3, 2⟩ ∧ l (some ⟨2026, 10, 15⟩) = some ⟨2026, 12, 15⟩ ∧ l (some ⟨2027, 3, 1⟩) = some ⟨2027, 5, 3⟩ ∧ l (some ⟨2027, 4, 20⟩) = some ⟨2027, 5, 3⟩ ∧ l none = some ⟨2027, 5, 3⟩ := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> decide +kernel

/-- Art. 7:686a lid 4 onder d: de dag waarop de toestemming is geweigerd. -/
@[artikel "7:686a" 4, artikel "7:671a" 4]
def Toestemmingsbeslissing.geweigerdOp (b : Toestemmingsbeslissing) : Option Dag := if b.verleend then none else some b.dagtekening

/-- Art. 7:686a lid 4 onder d met 7:671b lid 1: is het verzoek van de werkgever op tijd? Het is genoeg als een van de wegen nog openstaat. -/
@[artikel "7:686a" 4, artikel "7:671b" 1]
def Werkgeversontbinding.opTijd (v : Werkgeversontbinding) : Bool := v.wegen.any fun w => (Ontslaggrondslag.art671b w).opTijd { geweigerd := v.beslissing.bind (·.geweigerdOp) } v.zaak.ontvangen

/-- **Weigert het UWV, dan heeft de werkgever twee maanden om naar de rechter te gaan.** Na een weigering van 1 juni 2026 is dat tot en met maandag 3 augustus. Voor een conflict, en bij een contract dat niet tussentijds kan worden opgezegd, is er geen termijn. -/
theorem art7_686a_lid4_d : let nee : Toestemmingsbeslissing := { verzoek := voorbeeldVerzoek, verleend := false, dagtekening := Datum.nr ⟨2026, 6, 1⟩ }; let aug := Datum.nr ⟨2026, 8, 3⟩; let t (v : Werkgeversontbinding) (op : Dag) := { v with beslissing := some nee, zaak := { v.zaak with ontvangen := op } }.opTijd
    let a : Ontslagomstandigheden := .vervallen (.maatregelen true true true 26); let v := voorbeeldOntbinding a
    t v aug = true ∧ t v (aug + 1) = false ∧ t (voorbeeldOntbinding a (voorbeeldTijdelijkContract [])) (aug + 1) = true ∧ t (voorbeeldOntbinding (.verstoord true true)) (aug + 1) = true ∧ v.opTijd = false := by decide +kernel

/-- **De termijn voor de aanzegvergoeding begint al voordat het contract is afgelopen.** Bij een jaarcontract over 2026 ontstond de plicht op 30 november; het verzoek kan tot en met maandag 1 maart 2027. Dat is twee maanden na het einde, terwijl de vergoeding pas vanaf 1 januari is verschuldigd. Was er geen aanzegplicht, dan loopt er geen termijn. -/
theorem art7_686a_lid4_e : let g := voorbeeldJaarcontract; let l (g : Eindegeval) := (Ontslaggrondslag.art668lid3.laatsteDag { aanzegplicht := g.aanzegplichtOp }).map Kalender.datumVan
    g.aanzegplichtOp = some (Datum.nr ⟨2026, 11, 30⟩) ∧ l g = some ⟨2027, 3, 1⟩ ∧ g.aanzegvergoedingVanaf = some (Datum.nr ⟨2027, 1, 1⟩) ∧ l { g with dienst := { g.dienst with duur := .onbepaald } } = none ∧
    l { g with dienst := { g.dienst with duur := .totEnMet (Datum.nr ⟨2026, 9, 30⟩) } } = some ⟨2026, 11, 30⟩ := by decide +kernel

/-- **Voor de extra vergoeding van art. 7:682 lid 7 noemt de wet geen vervaltermijn.** De bestuurder die dezelfde opzegging met lid 3 wil aanvechten, heeft twee maanden; voor lid 7 is hij nooit te laat. -/
theorem art7_686a_lid4_zonderLid7 (v : Vervaldagen) (op : Dag) : (Ontslaggrondslag.art682 7).opTijd v op = true ∧ (Ontslaggrondslag.art682 3).opTijd { geeindigd := some (Datum.nr ⟨2026, 6, 30⟩) } (Datum.nr ⟨2026, 9, 1⟩) = false ∧
    (voorbeeldHerstelZonder .bestuurder (.combinatie [.d, .g] true)).lid7Mogelijk { vraagt := [], vraagtLid7 := true } (voorbeeldTransitie voorbeeldTransitiedeel) 600000 = true := ⟨rfl, by decide +kernel, by decide +kernel⟩

/-! ## Ontbinding wegens een tekortkoming (art. 7:686) -/

/-- Een tekortkoming in de nakoming van een arbeidsovereenkomst. -/
@[artikel "7:686"]
structure Arbeidstekortkoming where
  /-- Wie tekortschoot. -/
  van : Arbeidspartij
  tekort : Tekortkoming
  /-- Zij is zwaar genoeg voor ontbinding (art. 6:265 lid 1, oordeel). -/
  gerechtvaardigd : Bool := true
  /-- De schade die de ander lijdt. Schoot de werkgever tekort, dan telt alleen `volgensGewoneRegels`; de rest is voor art. 7:661. -/
  schade : Werknemersschade := { volgensGewoneRegels := 0 }
  deriving DecidableEq, Repr

/-- Art. 7:686, eerste zin, met 6:265: kan deze partij op dag `d` ontbinding wegens de tekortkoming vragen? Afdeling 9 sluit dat "voor geen van beide partijen" uit: redelijke gronden, opzegverboden en toestemming spelen geen rol. -/
@[artikel "7:686", artikel "6:265" 1]
def Arbeidstekortkoming.ontbindingMogelijk (z : Arbeidstekortkoming) (door : Arbeidspartij) (d : Dag) : Bool := door == z.van.wederpartij && z.tekort.magOntbinden d z.gerechtvaardigd

/-- Art. 7:686, eerste zin, met 6:74 en 7:661: hoeveel schadevergoeding, in centen, kan deze partij op dag `d` wegens de tekortkoming vragen? Afdeling 9 sluit die niet uit, maar art. 7:661 beschermt de werknemer: bij de uitvoering van het werk betaalt hij alleen bij opzet of bewuste roekeloosheid, tenzij uit de omstandigheden iets anders volgt. -/
@[artikel "7:686", artikel "6:74" 1, artikel "7:661" 1]
def Arbeidstekortkoming.schadevergoeding (z : Arbeidstekortkoming) (door : Arbeidspartij) (d : Dag) : Nat :=
  if door == z.van.wederpartij && z.tekort.heeftSchadevordering d then (match z.van with
    | .werknemer => z.schade.teVergoeden
    | .werkgever => z.schade.volgensGewoneRegels) else 0

/-- Art. 7:686, tweede zin: de dag waarop deze partij de arbeidsovereenkomst op deze wijze heeft ontbonden wegens een tekortkoming; `none`: zij is niet ontbonden. "slechts door de rechter", dus anders dan in art. 6:267 werkt een verklaring niet. -/
@[artikel "7:686", artikel "6:267" 1]
def Arbeidstekortkoming.ontbondenOp (z : Arbeidstekortkoming) (door : Arbeidspartij) : Ontbindingswijze → Option Dag
  | .uitspraak d => if z.ontbindingMogelijk door d then (Ontbindingswijze.uitspraak d).op else none
  | .verklaring .. | .elektronisch .. => none

/-- **Wie de arbeidsovereenkomst niet nakomt, loopt het risico van ontbinding en schadevergoeding, of hij nu werkgever of werknemer is.** De ander kan die vragen, hij zelf niet. Schadevergoeding vraagt schuld of een andere reden voor toerekening, ontbinding niet. De werkgever betaalt dan de hele schade, de werknemer alleen bij opzet of bewuste roekeloosheid (art. 7:661), of wat uit de omstandigheden volgt; schade buiten het werk betaalt hij gewoon. Het ontslagrecht staat er niet aan in de weg: ook als de werkgever geen redelijke grond heeft voor ontbinding op grond van art. 7:671b, blijft deze weg open, en art. 7:686a lid 4 noemt er geen termijn voor. -/
theorem art7_686_beidePartijen (p : Arbeidspartij) (d n a : Nat) (ha : a ≤ n) (v : Vervaldagen) : let s : Werknemersschade := { volgensGewoneRegels := n }; let z (schuld : Bool) : Arbeidstekortkoming := { van := p, schade := s, tekort := { opeisbaar := d, onmogelijk := some { sinds := d, oorzaak := { schuld := schuld } } } }
    (z true).ontbindingMogelijk p.wederpartij d = true ∧ (z true).schadevergoeding p.wederpartij d = (if p = .werkgever then n else 0) ∧ (z true).ontbindingMogelijk p d = false ∧ (z true).schadevergoeding p d = 0 ∧ (z false).ontbindingMogelijk p.wederpartij d = true ∧ (z false).schadevergoeding p.wederpartij d = 0 ∧
    { z true with schade := { s with fout := .opzet } }.schadevergoeding p.wederpartij d = n ∧ { z true with schade := { s with fout := .bewustRoekeloos } }.schadevergoeding p.wederpartij d = n ∧ { z true with schade := { s with bijUitvoering := false } }.schadevergoeding p.wederpartij d = n ∧
    { z true with schade := { s with andersUitOmstandigheden := some a } }.schadevergoeding p.wederpartij d = (if p = .werkgever then n else a) ∧
    { z true with gerechtvaardigd := false }.ontbindingMogelijk p.wederpartij d = false ∧ (voorbeeldOntbinding (.verwijtbaar true false)).inwilligbaar = false ∧ Ontslaggrondslag.art686.opTijd v d = true := by
  have h : (voorbeeldOntbinding (.verwijtbaar true false)).inwilligbaar = false := by decide +kernel
  have m : min n a = a := Nat.min_eq_right ha
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h, rfl⟩ <;> cases p <;>
    simp [Arbeidspartij.wederpartij, Arbeidstekortkoming.ontbindingMogelijk, Arbeidstekortkoming.schadevergoeding, Tekortkoming.magOntbinden, Tekortkoming.openstaand, Option.filter, Tekortkoming.heeftSchadevordering, Tekortkoming.schadeplichtig, Tekortkoming.onmogelijkheidToegerekend, Oorzaak.toerekenbaar, Tekortkoming.verzuimLoopt, Tekortkoming.zonderLevering, Tekortkoming.vertragingsdagen, Tekortkoming.inVerzuim, Tekortkoming.isOnmogelijk,
      Werknemersschade.teVergoeden, Werknemersschade.onderLid1, Werknemersschade.beidenAansprakelijk, Werknemersfout.bevrijdt, art6_170_lid3_deelOndergeschikte, m,
      show (Arbeidspartij.werkgever == .werknemer) = false from rfl, show (Arbeidspartij.werknemer == .werkgever) = false from rfl]

/-- **Een arbeidsovereenkomst ontbind je niet met een brief.** Bij elke andere overeenkomst kan dat wel (art. 6:267). De rechter kan haar ontbinden als de tekortkoming zwaar genoeg is. -/
theorem art7_686_alleenRechter (p : Arbeidspartij) (d : Dag) : let z : Arbeidstekortkoming := { van := p, tekort := { opeisbaar := d, onmogelijk := some { sinds := d } } }; let brief : Ontbindingswijze := .verklaring .schriftelijk ⟨some d, d, false, none⟩; let w := p.wederpartij
    z.ontbindingMogelijk w d = true ∧ brief.op = some d ∧ z.ontbondenOp w brief = none ∧ z.ontbondenOp w (.uitspraak d) = some d ∧ { z with gerechtvaardigd := false }.ontbondenOp w (.uitspraak d) = none ∧
    (∀ x : Arbeidstekortkoming, ∀ q o, x.ontbondenOp q o ≠ none → ∃ e, o = .uitspraak e) := by
  have m : ({ van := p, tekort := { opeisbaar := d, onmogelijk := some { sinds := d } } } : Arbeidstekortkoming).ontbindingMogelijk p.wederpartij d = true := by
    simp [Arbeidstekortkoming.ontbindingMogelijk, Tekortkoming.magOntbinden, Tekortkoming.openstaand, Option.filter]
  refine ⟨m, rfl, rfl, by simp [Arbeidstekortkoming.ontbondenOp, m, Ontbindingswijze.op], by simp [Arbeidstekortkoming.ontbondenOp, Arbeidstekortkoming.ontbindingMogelijk, Tekortkoming.magOntbinden], fun x q o h => ?_⟩
  cases o with
  | uitspraak e => exact ⟨e, rfl⟩
  | verklaring v b => exact absurd rfl h
  | elektronisch e v b => exact absurd rfl h

/-! ## De behandeling (art. 7:686a lid 5, 6 en 7) -/

/-- Art. 7:686a lid 5: de laatste dag waarop de behandeling kan beginnen: de zondag van "de vierde week volgende op die waarin het verzoekschrift is ingediend". Dagnummers die door zeven deelbaar zijn, zijn een maandag. -/
@[artikel "7:686a" 5]
def behandelingUiterlijk (ingediend : Dag) : Dag := 7 * (ingediend / 7 + 4) + 6

/-- **Een verzoek van maandag en een van zondag moeten uiterlijk in dezelfde week worden behandeld.** Voor de week van 7 september 2026 is dat de week tot en met 11 oktober. De vierde week eindigt dus vier tot bijna vijf weken later, altijd op een zondag. -/
theorem art7_686a_lid5 (d : Nat) : Kalender.datumVan (behandelingUiterlijk (Datum.nr ⟨2026, 9, 7⟩)) = ⟨2026, 10, 11⟩ ∧ Kalender.datumVan (behandelingUiterlijk (Datum.nr ⟨2026, 9, 13⟩)) = ⟨2026, 10, 11⟩ ∧ Kalender.datumVan (behandelingUiterlijk (Datum.nr ⟨2026, 9, 14⟩)) = ⟨2026, 10, 18⟩ ∧
    Kalender.weekdag (Datum.nr ⟨2026, 10, 11⟩) = .zondag ∧ d + 28 ≤ behandelingUiterlijk d ∧ behandelingUiterlijk d ≤ d + 34 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩ <;> show (_ : Nat) ≤ _ <;> simp only [behandelingUiterlijk] <;> omega

/-- Verbindt deze uitspraak een vergoeding aan de ontbinding? -/
@[artikel "7:686a" 6, artikel "7:671b" 9, artikel "7:671c" 3]
def Ontbindingsuitspraak.metVergoeding (u : Ontbindingsuitspraak) : Bool := u.loonvergoeding != 0 || u.billijk != 0 || u.combinatie != 0 || u.aanWerkgever != 0

/-- Een ontbinding die de rechter wil uitspreken. -/
@[artikel "7:686a" 6, artikel "7:686a" 7]
structure Ontbindingsvoornemen where
  uitspraak : Ontbindingsuitspraak
  /-- Lid 7: de verzoeker vroeg om een vergoeding. -/
  vergoedingVerzocht : Bool := false
  /-- De laatste dag van de termijn die de rechter stelde toen hij "de partijen van zijn voornemen in kennis" stelde; `none`: dat deed hij niet. -/
  intrekkenTot : Option Dag := none
  /-- De dag waarop de verzoeker zijn verzoek introk. -/
  ingetrokken : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 7:686a lid 6 en 7: moet de rechter zijn voornemen eerst meedelen? Lid 6: als hij een vergoeding toekent. Lid 7: ook als hij de vergoeding die de verzoeker vroeg, niet toekent. -/
@[artikel "7:686a" 6, artikel "7:686a" 7]
def Ontbindingsvoornemen.meedelen (v : Ontbindingsvoornemen) : Bool := v.uitspraak.metVergoeding || v.vergoedingVerzocht

/-- Wat de rechter op dag `op` kan beslissen. -/
@[artikel "7:686a" 6]
inductive Ontbindingsafloop where
  /-- Hij kan de ontbinding uitspreken. -/
  | ontbinden
  /-- Hij moet eerst het voornemen meedelen of de termijn afwachten. -/
  | afwachten
  /-- Het verzoek is ingetrokken: hij geeft "alleen een beslissing … omtrent de proceskosten". -/
  | alleenProceskosten
  deriving DecidableEq, Repr

/-- Is het verzoek op dag `op` ingetrokken? Moet de rechter zijn voornemen meedelen, dan kan dat tot en met de laatste dag van de termijn die hij stelt; anders tot de beschikking (lezing 7). -/
@[artikel "7:686a" 6, artikel "7:686a" 7]
def Ontbindingsvoornemen.isIngetrokken (v : Ontbindingsvoornemen) (op : Dag) : Bool := v.ingetrokken.any fun d => decide (d ≤ op) && (!v.meedelen || v.intrekkenTot.all (d ≤ ·))

vereist WetboekVanBurgerlijkeRechtsvordering art "283" voor Ontbindingsvoornemen.isIngetrokken omdat "de verzoeker kan het verzoek verminderen zolang er geen eindbeschikking is"

/-- Art. 7:686a lid 6 en 7: de afloop op dag `op`. -/
@[artikel "7:686a" 6, artikel "7:686a" 7]
def Ontbindingsvoornemen.afloop (v : Ontbindingsvoornemen) (op : Dag) : Ontbindingsafloop :=
  if v.isIngetrokken op then .alleenProceskosten else if v.meedelen && v.intrekkenTot.all (op ≤ ·) then .afwachten else .ontbinden

/-- **Wie ontbinding vraagt, mag zich bedenken als het hem geld kost of minder oplevert dan hij vroeg.** De rechter moet dat vooraf zeggen en tijd geven. Trekt de verzoeker zijn verzoek op tijd in, dan blijft de arbeidsovereenkomst bestaan. Gaat het niet om geld, dan kan de rechter meteen ontbinden, maar ook dan niet meer als het verzoek al was ingetrokken. -/
theorem art7_686a_lid6_lid7 (e t : Dag) : let u : Ontbindingsuitspraak := { eindigt := e }; let v (u : Ontbindingsuitspraak) (b : Bool) : Ontbindingsvoornemen := { uitspraak := u, vergoedingVerzocht := b, intrekkenTot := some t }
    [{ u with loonvergoeding := 1 }, { u with billijk := 1 }, { u with combinatie := 1 }, { u with aanWerkgever := 1 }].map (fun u => (v u false).meedelen) = [true, true, true, true] ∧ (v u true).meedelen = true ∧ (v u false).meedelen = false ∧
    (v u false).afloop t = .ontbinden ∧ { v u true with intrekkenTot := none }.afloop t = .afwachten ∧ (v u true).afloop t = .afwachten ∧ (v u true).afloop (t + 1) = .ontbinden ∧ { v u true with ingetrokken := some t }.afloop t = .alleenProceskosten ∧ { v u true with ingetrokken := some t }.afloop (t + 1) = .alleenProceskosten ∧
    { v u true with ingetrokken := some (t + 1) }.afloop (t + 1) = .ontbinden ∧
    { v u false with ingetrokken := some (t + 1) }.afloop (t + 1) = .alleenProceskosten ∧ { v u false with ingetrokken := some (t + 1) }.afloop t = .ontbinden ∧ { v u true with intrekkenTot := none, ingetrokken := some t }.afloop t = .alleenProceskosten := by
  have a : ¬ t + 1 ≤ t := Nat.not_succ_le_self t
  have b : t ≤ t + 1 := Nat.le_succ t
  simp [Ontbindingsvoornemen.meedelen, Ontbindingsuitspraak.metVergoeding, Ontbindingsvoornemen.afloop, Ontbindingsvoornemen.isIngetrokken, a, b]

/-! ## Geen bevestiging, en welke rechter (art. 7:686a lid 8 en 9) -/

/-- Art. 7:686a lid 8: is art. 3:55 niet van toepassing? Alleen bij art. 7:677 en 7:681. -/
@[artikel "7:686a" 8]
def Ontslaggrondslag.zonder3_55 : Ontslaggrondslag → Bool
  | .art677 | .art681 _ => true
  | _ => false

/-- Art. 7:686a lid 8: een poging tot vernietiging, zonder wat art. 3:55 eraan verbindt: een bevestiging en een termijn om te kiezen doen niet mee. -/
@[artikel "7:686a" 8, artikel "3:55" 1, artikel "3:55" 2]
def Vernietigingspoging.volgensLid8 (v : Vernietigingspoging) (g : Ontslaggrondslag) : Vernietigingspoging := if g.zonder3_55 then { v with bevestigdOp := none, keuzetermijn := none } else v

/-- **Wie na zijn ontslag laat weten dat hij het ermee eens is, kan het toch laten vernietigen.** Bij een andere vernietiging, bijvoorbeeld van een beëindigingsovereenkomst wegens bedrog, kost bevestigen dat recht wel. Ook een termijn die de werkgever stelt om te kiezen, helpt hem niet. -/
theorem art7_686a_lid8 (v : Vernietigingspoging) (h : v.zijdigheid = .eenzijdigGericht) (o : Vernietigingsonderdeel) : (v.volgensLid8 (.art681 o)).vervallen = false ∧ (v.volgensLid8 .art677).vervallen = false ∧ v.volgensLid8 (.art682 1) = v ∧
    (let w : Vernietigingspoging := { weg := .vordering { partijen := true, geadresseerden := true }, grond := .andere (some 10), op := 30, zijdigheid := .eenzijdigGericht };
      { w with bevestigdOp := some 20 }.vervallen = true ∧ { w with keuzetermijn := some { gesteldOp := 11, tot := 20 } }.vervallen = true ∧ ({ w with bevestigdOp := some 20 }.volgensLid8 (.art681 o)).slaagt = true ∧ ({ w with keuzetermijn := some { gesteldOp := 11, tot := 20 } }.volgensLid8 .art677).slaagt = true) := by
  have m : (Zijdigheid.eenzijdigGericht == .meerzijdig) = false := rfl
  have k (g : Ontslaggrondslag) (hg : g.zonder3_55 = true) : (v.volgensLid8 g).vervallen = false := by
    cases e : v.grond.begint <;> simp [Vernietigingspoging.volgensLid8, hg, Vernietigingspoging.vervallen, Vernietigingspoging.bevestigingen, Vernietigingspoging.nadeelOpgeheven, h, m, e]
  exact ⟨k _ rfl, k _ rfl, rfl, by decide +kernel, by decide +kernel, by cases o <;> decide +kernel, by decide +kernel⟩

/-- De artikelen van het Wetboek van Burgerlijke Rechtsvordering die volgens art. 7:686a lid 9 zeggen waar de kantonrechter zit. -/
@[artikel "7:686a" 9]
def art7_686a_lid9_artikelen : List Nat := [99, 100, 107, 108, 109]

vereist WetboekVanBurgerlijkeRechtsvordering art "99" voor art7_686a_lid9_artikelen omdat "de rechter van de woonplaats van de wederpartij"
vereist WetboekVanBurgerlijkeRechtsvordering art "100" voor art7_686a_lid9_artikelen omdat "de rechter van de plaats waar gewoonlijk wordt gewerkt"
vereist WetboekVanBurgerlijkeRechtsvordering art "107" voor art7_686a_lid9_artikelen omdat "meer verweerders"
vereist WetboekVanBurgerlijkeRechtsvordering art "108" voor art7_686a_lid9_artikelen omdat "een afgesproken rechter, bij een arbeidsovereenkomst alleen onder voorwaarden"
vereist WetboekVanBurgerlijkeRechtsvordering art "109" voor art7_686a_lid9_artikelen omdat "als geen ander artikel een rechter aanwijst"

/-- Een rechter bij wie een verzoek is ingediend. -/
@[artikel "7:686a" 9]
structure Ontslagrechter where
  kantonrechter : Bool := true
  /-- Het nummer van de rechtbank. -/
  rechtbank : Nat := 0
  /-- Het artikel van het Wetboek van Burgerlijke Rechtsvordering dat deze rechter aanwijst. -/
  volgens : Nat
  deriving DecidableEq, Repr

/-- Een zaak tussen een nv of bv en haar bestuurder over zijn arbeidsovereenkomst. -/
@[artikel "7:686a" 9, artikel "2:131", artikel "2:241"]
inductive Bestuurdersontslagzaak where
  /-- Een verzoek op grond van art. 7:671b of 7:671c. -/
  | ontbinding
  /-- Een verzoek op grond van art. 7:681 of 7:682. `billijk` en `lid7`: de gevraagde billijke vergoeding en die van art. 7:682 lid 7, in centen; `none`: hij vraagt haar zonder een bedrag te noemen. Zij tellen alleen als het verzoek erom vraagt. -/
  | naOpzegging (verzoek : Ontslagverzoek) (billijk lid7 : Option Nat)
  /-- Een andere vordering; `none`: het bedrag is onbepaald. -/
  | vordering (bedrag : Option Nat)
  deriving DecidableEq, Repr

/-- Art. 2:131 en 2:241: als wat voor zaak dit telt (lezing 9). Alleen wie enkel geld vraagt en zegt hoeveel, heeft een bepaald bedrag; de twee vergoedingen worden opgeteld. -/
@[artikel "7:686a" 9, artikel "2:131", artikel "2:241"]
def Bestuurdersontslagzaak.zaak : Bestuurdersontslagzaak → Bestuurderszaak
  | .ontbinding => .ontbindingsverzoek
  | .naOpzegging verzoek billijk lid7 =>
    let b := if verzoek.vraagt.contains .billijkeVergoeding then billijk else some 0
    let l := if verzoek.vraagtLid7 then lid7 else some 0
    .vordering (if verzoek.vraagt.all (· == .billijkeVergoeding) then b.bind fun x => l.map (x + ·) else none)
  | .vordering bedrag => .vordering bedrag

/-- Art. 7:686a lid 9: is deze rechter bevoegd voor een verzoek op grond van deze afdeling? `bestuurder`: de zaak is er een tussen een nv of bv en haar bestuurder, met het nummer van de rechtbank van haar woonplaats. Zo'n zaak gaat alleen naar die rechtbank, en niet naar de kantonrechter (art. 2:131 en 2:241, lezing 9). -/
@[artikel "7:686a" 9, artikel "2:131", artikel "2:241"]
def Ontslagrechter.bevoegd (r : Ontslagrechter) (bestuurder : Option (Bestuurdersontslagzaak × Nat) := none) : Bool := match bestuurder.filter (·.1.zaak.bijRechtbank) with
  | some (z, woonplaats) => z.zaak.bevoegdeRechter r.rechtbank woonplaats r.kantonrechter
  | none => r.kantonrechter && art7_686a_lid9_artikelen.contains r.volgens

/-- **Ontslagzaken horen bij de kantonrechter, maar die van een statutair bestuurder bij de rechtbank waar de vennootschap zit.** Lid 9 zegt het eerste zonder uitzondering; het tweede staat alleen in Boek 2. Een andere rechtbank is niet bevoegd. Gaat het om een vordering van € 25.000 of minder, dan is het toch de kantonrechter. De bijzondere regels voor bijvoorbeeld huur (art. 103) en rechtspersonen (art. 106) tellen hier niet. -/
theorem art7_686a_lid9 : let k (n : Nat) : Ontslagrechter := { volgens := n }; let rb (n : Nat) : Ontslagrechter := { kantonrechter := false, rechtbank := n, volgens := 100 }; let klein := some (Bestuurdersontslagzaak.vordering (some 2500000), 3)
    [99, 100, 107, 108, 109].map (fun n => (k n).bevoegd) = List.replicate 5 true ∧ [98, 101, 102, 103, 104, 105, 106, 110].map (fun n => (k n).bevoegd) = List.replicate 8 false ∧ (rb 3).bevoegd = false ∧
    { k 100 with rechtbank := 3 }.bevoegd (some (.ontbinding, 3)) = false ∧ (rb 3).bevoegd (some (.ontbinding, 3)) = true ∧ (rb 4).bevoegd (some (.ontbinding, 3)) = false ∧ (k 100).bevoegd klein = true ∧ (rb 3).bevoegd klein = false ∧
    (rb 3).bevoegd (some (.vordering (some 2500001), 3)) = true := by decide

/-- **Ook als een bestuurder zijn opzegging wil laten vernietigen of herstel vraagt, gaat hij naar de rechtbank**, ook als hij daarnaast een klein bedrag vraagt. Vraagt hij alleen een billijke vergoeding, dan gaat dat tot en met € 25.000 naar de kantonrechter en daarboven naar de rechtbank. In de andere lezing is het steeds de kantonrechter. -/
theorem art7_686a_lid9_bestuurderNaOpzegging (b : Nat) : let k : Ontslagrechter := { volgens := 100 }; let rb : Ontslagrechter := { kantonrechter := false, rechtbank := 3, volgens := 100 }
    let z (v : List Ontslaggevolg) (b : Option Nat) := some (Bestuurdersontslagzaak.naOpzegging { vraagt := v } b none, 3)
    [Ontslaggevolg.vernietiging, .herstel].map (fun g => (rb.bevoegd (z [g] (some b)), k.bevoegd (z [g] (some b)), rb.bevoegd (z [.billijkeVergoeding, g] (some b)))) = [(true, false, true), (true, false, true)] ∧
    rb.bevoegd (z [.billijkeVergoeding] (some 2500000)) = false ∧ k.bevoegd (z [.billijkeVergoeding] (some 2500000)) = true ∧ rb.bevoegd (z [.billijkeVergoeding] (some 2500001)) = true ∧ k.bevoegd (z [.billijkeVergoeding] (some 2500001)) = false ∧
    rb.bevoegd (z [.billijkeVergoeding] none) = true ∧ k.bevoegd (z [.billijkeVergoeding] none) = false := ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **De extra vergoeding van art. 7:682 lid 7 telt mee voor de grens van € 25.000.** Wie alleen € 40.000 op grond van lid 7 vraagt, gaat naar de rechtbank; wie € 20.000 billijke vergoeding en € 10.000 op grond van lid 7 vraagt ook. Met € 5.000 erbij is het precies € 25.000 en dus de kantonrechter. Noemt hij bij lid 7 geen bedrag, dan is het onbepaald. Een bedrag waar hij niet om vraagt, telt niet. -/
theorem art7_686a_lid9_lid7 : let rb : Ontslagrechter := { kantonrechter := false, rechtbank := 3, volgens := 100 }; let k : Ontslagrechter := { volgens := 100 }; let z (v : List Ontslaggevolg) (vraagt7 : Bool) (b l : Option Nat) := some (Bestuurdersontslagzaak.naOpzegging { vraagt := v, vraagtLid7 := vraagt7 } b l, 3); let b := [Ontslaggevolg.billijkeVergoeding]
    [z [] true none (some 4000000), z b true (some 2000000) (some 1000000), z b true (some 2000000) (some 500000), z [] true none none, z b true (some 1) none, z b false (some 2000000) (some 1000000), z [] true (some 4000000) (some 1), z [] true none (some 2500000), z [] true none (some 2500001)].map (fun x => (rb.bevoegd x, k.bevoegd x)) =
      [(true, false), (true, false), (false, true), (true, false), (true, false), (false, true), (false, true), (false, true), (true, false)] := by decide

/-! ## Hoe alles samenhangt -/

/-- Een ontslag door de werkgever, van de opzegging tot de uitspraak. -/
@[artikel "7:681" 1, artikel "7:686a" 4]
structure Ontslagzaak where
  geval : Vernietigingsgeval
  /-- De laatste dag van de overeenkomst volgens de opzegging. -/
  geeindigd : Dag
  /-- De dag waarop de werknemer wist of kon weten dat een ander zijn werk kreeg. -/
  bekend : Option Dag := none
  /-- De dag waarop hij het verzoekschrift indiende; `none`: dat deed hij niet. -/
  ingediend : Option Dag := none
  verzoek : Ontslagverzoek := { vraagt := [.vernietiging] }
  /-- Wat de rechter toewijst: hij "kan" dat doen (oordeel). -/
  toegewezen : List Ontslaggevolg := [.vernietiging]
  deriving Repr

/-- Art. 7:681 lid 1 met 7:686a lid 4: de onderdelen waarop het verzoek nog kan steunen. -/
@[artikel "7:681" 1, artikel "7:686a" 4]
def Ontslagzaak.onderdelenOpTijd (z : Ontslagzaak) : List Vernietigingsonderdeel := match z.ingediend with
  | none => []
  | some d => z.geval.onderdelen.filter fun o => (Ontslaggrondslag.art681 o).opTijd { geeindigd := some z.geeindigd, bekend := z.bekend, begin26 := some z.geval.op } d

/-- Het geval met de dag waartegen echt is opgezegd: voor art. 7:677 lid 4 is dat de laatste dag van de overeenkomst volgens de opzegging (`geeindigd`), wat er ook in `voortijdig` als dag staat. -/
@[artikel "7:677" 4]
def Ontslagzaak.gevalTegenEinde (z : Ontslagzaak) : Vernietigingsgeval := { z.geval with voortijdig := z.geval.voortijdig.map fun v => { v with handeling := { v.handeling with tegen := z.geeindigd } } }

/-- Art. 7:677 lid 4 met 7:686a lid 4 onder a: kan het verzoek nog steunen op de voortijdige opzegging van een contract voor bepaalde tijd? -/
@[artikel "7:677" 4, artikel "7:686a" 4]
def Ontslagzaak.lid4OpTijd (z : Ontslagzaak) : Bool := z.gevalTegenEinde.vernietigbaarLid4 && z.ingediend.any (Ontslaggrondslag.art677.opTijd { geeindigd := some z.geeindigd })

/-- Wat de rechter op dit verzoek kan doen: wat art. 7:681 kent als een onderdeel daarvan op tijd is ingeroepen, en anders alleen vernietigen als art. 7:677 lid 4 dat toelaat. -/
@[artikel "7:681" 1, artikel "7:677" 4, artikel "7:686a" 4]
def Ontslagzaak.mogelijk (z : Ontslagzaak) : List Ontslaggevolg := if !z.onderdelenOpTijd.isEmpty then z.geval.gevolgen else if z.lid4OpTijd then [.vernietiging] else []

/-- De laatste dag van de arbeidsovereenkomst na alles wat er is gebeurd; `none`: zij loopt door. Dat is zo als de opzegging nooit heeft plaatsgevonden (art. 7:671 lid 4), als een andere wet haar nietig maakt, of als de rechter haar op een tijdig verzoek vernietigt, op grond van art. 7:681 of van art. 7:677 lid 4. -/
@[artikel "7:681" 1, artikel "7:677" 4, artikel "7:671" 4, artikel "7:686a" 4]
def Ontslagzaak.eindeDienst (z : Ontslagzaak) : Option Dag :=
  if z.geval.opzegging.stand z.geval.feiten == .geachtNietGedaan || z.geval.nietigDoorAndereWet then none
  else if z.verzoek.uitspraakMogelijk z.mogelijk z.toegewezen && z.toegewezen.contains .vernietiging then none else some z.geeindigd

/-- **Wie te laat naar de rechter gaat, is ontslagen, ook al mocht de werkgever niet opzeggen.** Een opzegging in strijd met art. 7:671 is niet nietig: zonder verzoek binnen twee maanden blijft zij staan, ook als het contract niet tussentijds kon worden opgezegd. -/
theorem art7_686a_teLaat (z : Ontslagzaak) (h : z.geval.onderdelen = [.a]) (d : Dag) (hd : z.ingediend = some d) (k : ontslagvervaldag 2 z.geeindigd < d) : z.geval.opzegging.stand z.geval.feiten = .nietRechtsgeldig ∧ z.eindeDienst = some z.geeindigd := by
  have ho := h
  simp only [Vernietigingsgeval.onderdelen] at ho
  split at ho
  · cases ho
  · have m : Vernietigingsonderdeel.a ∈ [Vernietigingsonderdeel.a, .b, .c, .d, .e].filter z.geval.valtOnder := by rw [ho]; exact List.mem_singleton.2 rfl
    have s : z.geval.opzegging.stand z.geval.feiten = .nietRechtsgeldig := by simpa [Vernietigingsgeval.valtOnder] using (List.mem_filter.1 m).2
    have b : z.geval.valtOnder .b = false := by
      cases e : z.geval.valtOnder .b
      · rfl
      · have n : Vernietigingsonderdeel.b ∈ [Vernietigingsonderdeel.a, .b, .c, .d, .e].filter z.geval.valtOnder := List.mem_filter.2 ⟨by decide, e⟩
        rw [ho] at n; exact absurd n (by decide)
    have v : z.geval.opzegging.verboden z.geval.feiten = [] := by simpa [Vernietigingsgeval.valtOnder] using b
    have t : z.onderdelenOpTijd = [] := by
      simp [Ontslagzaak.onderdelenOpTijd, hd, h, Ontslaggrondslag.opTijd, Ontslaggrondslag.laatsteDag, Ontslaggrondslag.onderdeel, Vervalonderdeel.laatsteDag, Nat.not_le.2 k]
    have l : z.lid4OpTijd = false := by
      simp [Ontslagzaak.lid4OpTijd, hd, Ontslaggrondslag.opTijd, Ontslaggrondslag.laatsteDag, Ontslaggrondslag.onderdeel, Vervalonderdeel.laatsteDag, Nat.not_le.2 k]
    have g : z.mogelijk = [] := by simp [Ontslagzaak.mogelijk, t, l]
    have u : (z.verzoek.uitspraakMogelijk [] z.toegewezen && z.toegewezen.contains .vernietiging) = false := by
      cases z.toegewezen <;> simp [Ontslagverzoek.uitspraakMogelijk, Ontslagverzoek.toewijsbaar]
    exact ⟨s, by simp only [Ontslagzaak.eindeDienst, s, Vernietigingsgeval.nietigDoorAndereWet, v, g, u]; rfl⟩

/-- **Eén dag maakt het verschil tussen een baan en geen baan.** Ontslagen zonder toestemming per 31 oktober 2026: een verzoek van 31 december is op tijd, een van 1 januari niet. Wie alleen geld vraagt, krijgt zijn baan niet terug. Wie niets doet, is ontslagen, behalve als hij zijn instemming introk of als een andere wet het ontslag nietig maakt. -/
theorem Ontslagzaak.verloop : let z : Ontslagzaak := { geval := voorbeeldVernietiging, geeindigd := Datum.nr ⟨2026, 10, 31⟩, ingediend := some (Datum.nr ⟨2026, 12, 31⟩) }; let stil := { z with ingediend := none }
    z.eindeDienst = none ∧ { z with ingediend := some (Datum.nr ⟨2027, 1, 1⟩) }.eindeDienst = some z.geeindigd ∧ { z with verzoek := { vraagt := [.billijkeVergoeding] } }.eindeDienst = some z.geeindigd ∧ { z with toegewezen := [] }.eindeDienst = some z.geeindigd ∧
    { z with verzoek := { vraagt := [.vernietiging, .billijkeVergoeding] }, toegewezen := [.vernietiging, .billijkeVergoeding] }.eindeDienst = some z.geeindigd ∧ { z with verzoek := { vraagt := [.vernietiging, .billijkeVergoeding] } }.eindeDienst = none ∧
    stil.eindeDienst = some z.geeindigd ∧ { stil with geval := { z.geval with opzegging := { z.geval.opzegging with instemming := some voorbeeldHerroepen } } }.eindeDienst = none ∧
    { stil with geval := { z.geval with feiten := { elders := [.wms3lid13 true] } } }.eindeDienst = none ∧ { stil with geval := { z.geval with feiten := { elders := [.wms3lid12 true] } } }.eindeDienst = some z.geeindigd := by decide +kernel

/-- **Had de werkgever toestemming maar mocht het tijdelijke contract niet tussentijds worden opgezegd, dan kan de werknemer toch zijn baan houden** (art. 7:677 lid 4), als hij binnen twee maanden naar de rechter gaat. Een billijke vergoeding kan hij langs deze weg niet krijgen. Is opgezegd tegen de laatste dag van het contract, 31 december 2027, dan is er niet te vroeg opgezegd. -/
theorem Ontslagzaak.voortijdig : let z : Ontslagzaak := { geval := voorbeeldVoortijdig, geeindigd := Datum.nr ⟨2026, 10, 31⟩, ingediend := some (Datum.nr ⟨2026, 12, 31⟩) }
    z.onderdelenOpTijd = [] ∧ z.mogelijk = [.vernietiging] ∧ z.eindeDienst = none ∧ { z with ingediend := some (Datum.nr ⟨2027, 1, 1⟩) }.eindeDienst = some z.geeindigd ∧ { z with ingediend := none }.eindeDienst = some z.geeindigd ∧ { z with geval := { z.geval with voortijdig := none } }.eindeDienst = some z.geeindigd ∧
    (let op := { z with geeindigd := Datum.nr ⟨2027, 12, 31⟩ }; op.geval.vernietigbaarLid4 = true ∧ op.gevalTegenEinde.vernietigbaarLid4 = false ∧ op.eindeDienst = some op.geeindigd ∧ { op with geeindigd := op.geeindigd - 1 }.eindeDienst = none) := by decide +kernel

/-- **Is de termijn voor het ontslag zelf voorbij, dan kan een nieuwe collega op de oude plek hem nog een kans geven.** Het ontslag was per 31 oktober 2026 met toestemming om een reorganisatie, en in februari 2027 neemt de werkgever een ander aan. De termijn loopt dan vanaf de dag waarop de werknemer het hoort. -/
theorem Ontslagzaak.laterOntdekt : let feb := Datum.nr ⟨2027, 2, 1⟩; let z : Ontslagzaak := { geval := { opzegging := voorbeeldOpgezegdMetToestemming (.vervallen (.maatregelen true true true 26)), herbezetting := some { op := feb } }, geeindigd := Datum.nr ⟨2026, 10, 31⟩, bekend := some feb, ingediend := some (feb + 59) }
    z.onderdelenOpTijd = [.d] ∧ z.eindeDienst = none ∧ { z with ingediend := some (feb + 60) }.eindeDienst = some z.geeindigd ∧ { z with geval := { z.geval with herbezetting := none } }.eindeDienst = some z.geeindigd := by decide +kernel

/-- **Art. 7:681 onder a en art. 7:682 lid 1, 2 en 3 sluiten elkaar uit, maar de klok loopt gelijk.** Wie twijfelt welke weg de zijne is, kan dus voor dezelfde dag beide verzoeken doen. -/
theorem art7_681_en_7_682_zelfdeTermijn (v : Vernietigingsgeval) (h : Herstelgeval) (ho : h.opzegging = v.opzegging) (d : Vervaldagen) (lid : Nat) (hl : lid ∈ [1, 2, 3]) (k : h.gaatOverHem lid = true) :
    Vernietigingsonderdeel.a ∉ v.onderdelen ∧ (Ontslaggrondslag.art681 .a).laatsteDag d = (Ontslaggrondslag.art682 lid).laatsteDag d := by
  refine ⟨(art7_681_onderA_en_7_682 v h ho lid).1 k, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl <;> rfl

end Wetgeving.BurgerlijkWetboek
