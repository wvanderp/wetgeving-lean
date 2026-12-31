import Basis.Terugrekenen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Gemeenschap

import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.RechtenEchtgenoten

/-!
# Burgerlijk Wetboek Boek 1, titel 7: de wettelijke gemeenschap van goederen (art. 1:93–1:113)

Bron: BWBR0002656, toestand 5 juli 2025 (`BWBR0002656_2025-07-05_0.xml`).
<https://wetten.overheid.nl/BWBR0002656/2025-07-05>

Dit is de beperkte gemeenschap. De tekst van art. 1:94 geldt voor gemeenschappen die sinds 1 januari 2018 zijn ontstaan; het overgangsrecht staat niet in Boek 1. Na de ontbinding geldt titel 7 van
Boek 3 (`art1_99_verdelingVorderen`). De verbanden met Boek 4 staan in `Samenhang/ErfrechtEnGemeenschap.lean` en `Boek4/Vereffening.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Wat erin valt (art. 1:94 en 1:95) -/

/-- Art. 1:94 lid 2 onder c en lid 7 onder c: noemt de wet dit artikel van Boek 4? Art. 29, 30, 34, 35, 36, 38, 63 tot en met 92, en 126 lid 1 en lid 2 onder a en c. Niet genoemd zijn art. 28 (zes maanden blijven wonen)
en 126 lid 2 onder b (een sommenverzekering). -/
@[artikel "1:94" 2, artikel "1:94" 7]
def art1_94_genoemdInBoek4 (artikelnummer : Nat) (lid : Nat := 1) (onderdeel : Option Char := none) : Bool :=
  [29, 30, 34, 35, 36, 38].contains artikelnummer || (decide (63 ≤ artikelnummer) && decide (artikelnummer ≤ 92)) ||
    (artikelnummer == 126 && (lid == 1 || (lid == 2 && (onderdeel == some 'a' || onderdeel == some 'c'))))

/-- **Van de legitieme telt de hele afdeling mee, maar het half jaar blijven wonen (art. 28) niet, en ook art. 37 en 93 niet.** Van art. 126 lid 2 alleen a en c. -/
theorem art1_94_boek4Lijst :
    (List.range 130).filter (art1_94_genoemdInBoek4 ·) = [29, 30, 34, 35, 36, 38] ++ (List.range 30).map (· + 63) ++ [126] ∧
      ['a', 'b', 'c'].map (fun o => art1_94_genoemdInBoek4 126 2 (some o)) = [true, false, true] := by decide

/-- Hoe een echtgenoot een goed kreeg. -/
@[artikel "1:94" 2, artikel "1:94" 3, artikel "1:94" 6, artikel "1:96" 3]
inductive Verkrijging where
  /-- Al vóór het huwelijk van beiden samen. -/
  | voorafGezamenlijk
  /-- Al vóór het huwelijk van een van beiden. -/
  | voorafEigen
  /-- Tijdens het huwelijk gekocht, verdiend of anders dan om niet verkregen. `eigenAandeel` van `tegenprestatie` kwam uit eigen vermogen. -/
  | tijdensTegenBetaling (eigenAandeel tegenprestatie : Nat)
  /-- Tijdens het huwelijk om niet verkregen, maar niet door erfrecht of gift, zoals door vinden of verjaring: "alle overige goederen". -/
  | tijdensAnders
  /-- Onder a: "krachtens erfopvolging bij versterf, making, lastbevoordeling of gift". -/
  | erfenisOfGift
  /-- Lid 3 onder a: een gift van een gemeenschapsgoed aan de andere echtgenoot. -/
  | giftVanEchtgenootUitGemeenschap
  /-- Onder b: pensioenrechten onder de Wet verevening pensioenrechten bij scheiding, en "met die pensioenrechten verband houdende rechten op nabestaandenpensioen". -/
  | pensioen
  /-- Op grond van dit artikel van Boek 4, anders dan door erfopvolging, making, last of gift. Of het onder c valt, zegt `art1_94_genoemdInBoek4`. -/
  | krachtensBoek4 (artikelnummer : Nat) (lid : Nat := 1) (onderdeel : Option Char := none)
  /-- Lid 6: vrucht van, betaling op of vergoeding voor een eigen goed. -/
  | uitEigenGoed
  /-- Art. 1:96 lid 3: de helft van de opbrengst na verhaal voor een privéschuld van de ander, of het goed dat hij toen overnam. -/
  | naVerhaalOpGemeenschapsgoed
  /-- Verkregen na de ontbinding. -/
  | naOntbinding
  deriving DecidableEq, Repr

/-- Wat een erflater of gever erbij heeft bepaald. -/
@[artikel "1:94" 3, artikel "1:94" 4]
inductive Clausule where
  | geen
  /-- Lid 4: het valt buiten de gemeenschap, ook tegen de huwelijkse voorwaarden in. -/
  | uitsluiting
  /-- Lid 3 onder b: het valt in de gemeenschap. -/
  | insluiting
  deriving DecidableEq, Repr

/-- Een goed van een van de echtgenoten. -/
@[artikel "1:94" 2, artikel "1:94" 4]
structure Huwelijksgoed where
  verkrijging : Verkrijging
  /-- Bij uiterste wilsbeschikking of gift bepaald; ook bij een goed dat zij al voor het huwelijk samen kregen. -/
  clausule : Clausule := .geen
  deriving DecidableEq, Repr

/-- Art. 1:95 lid 1: een gekocht goed blijft privé als meer dan de helft uit eigen vermogen is betaald. -/
@[artikel "1:95" 1]
def art1_95_prive (eigenAandeel tegenprestatie : Nat) : Bool := decide (tegenprestatie < 2 * eigenAandeel)

/-- **Art. 1:94 en 1:95: valt dit goed in de gemeenschap?** Een uitsluiting door erflater of gever gaat altijd voor (lid 4). `voorwaardenOokErfenis`: huwelijkse voorwaarden brengen erfenissen en giften in de gemeenschap
(lid 4). Een goed dat bijzonder verknocht is, kan er toch (voor een deel) buiten blijven; zie `Huwelijksgoed.deelInGemeenschap`. -/
@[artikel "1:94" 2, artikel "1:94" 3, artikel "1:94" 4, artikel "1:94" 6, artikel "1:95" 1, artikel "1:96" 3]
def Huwelijksgoed.inGemeenschap (g : Huwelijksgoed) (voorwaardenOokErfenis : Bool := false) : Bool :=
  g.clausule != .uitsluiting && match g.verkrijging with
    | .voorafGezamenlijk | .giftVanEchtgenootUitGemeenschap | .tijdensAnders => true
    | .voorafEigen | .pensioen | .uitEigenGoed | .naVerhaalOpGemeenschapsgoed | .naOntbinding => false
    | .krachtensBoek4 a l o => !art1_94_genoemdInBoek4 a l o
    | .tijdensTegenBetaling e t => !art1_95_prive e t
    | .erfenisOfGift => g.clausule == .insluiting || voorwaardenOokErfenis

/-- Art. 1:94 lid 5: welk deel van de `waarde` in de gemeenschap valt. Een goed dat "op enigerlei bijzondere wijze verknocht" is, valt er "slechts in [...] voor zover die verknochtheid zich hiertegen niet verzet"; `verknocht`: het
deel waarvoor zij zich verzet. -/
@[artikel "1:94" 5]
def Huwelijksgoed.deelInGemeenschap (g : Huwelijksgoed) (waarde verknocht : Nat) (voorwaardenOokErfenis : Bool := false) : Nat :=
  if g.inGemeenschap voorwaardenOokErfenis then waarde - verknocht else 0

/-- **De uitsluitingsclausule wint van de huwelijkse voorwaarden, en ook van elke andere regel** (lid 4): kregen zij voor het huwelijk samen een schilderij met zo'n clausule, dan blijft het erbuiten. -/
theorem art1_94_lid4_uitsluiting (v : Verkrijging) (h : Bool) : (⟨v, .uitsluiting⟩ : Huwelijksgoed).inGemeenschap h = false ∧ (⟨.voorafGezamenlijk, .geen⟩ : Huwelijksgoed).inGemeenschap h = true := by
  simp [Huwelijksgoed.inGemeenschap]

/-- **Een schadevergoeding voor letsel kan voor een deel privé blijven**: is van € 100.000 een bedrag van € 70.000 verknocht, dan valt € 30.000 in de gemeenschap. Een privégoed komt er door verknochtheid nooit in. -/
theorem art1_94_lid5_voorZover (g : Huwelijksgoed) (w k : Nat) (v : Bool) :
    (⟨.tijdensAnders, .geen⟩ : Huwelijksgoed).deelInGemeenschap 100000 70000 = 30000 ∧ g.deelInGemeenschap w w v = 0 ∧ (g.inGemeenschap v = false → g.deelInGemeenschap w k v = 0) := by
  refine ⟨by decide, by simp [Huwelijksgoed.deelInGemeenschap], fun h => by simp [Huwelijksgoed.deelInGemeenschap, h]⟩

/-- **Een gevonden schat is van beiden, een nabestaandenpensioen van een van hen**; en wat de ander na verhaal voor een privéschuld overhoudt, blijft van hem alleen (art. 1:96 lid 3). -/
theorem art1_94_lid2_overig (v : Bool) :
    (⟨.tijdensAnders, .geen⟩ : Huwelijksgoed).inGemeenschap v = true ∧ (⟨.pensioen, .geen⟩ : Huwelijksgoed).inGemeenschap v = false ∧
      (⟨.naVerhaalOpGemeenschapsgoed, .geen⟩ : Huwelijksgoed).inGemeenschap v = false ∧ (⟨.erfenisOfGift, .geen⟩ : Huwelijksgoed).inGemeenschap v = v ∧
      (⟨.erfenisOfGift, .insluiting⟩ : Huwelijksgoed).inGemeenschap v = true := by cases v <;> decide

/-- **Precies de helft is niet genoeg**: een huis dat voor de helft met eigen geld is betaald, is van de gemeenschap; één euro meer en het is privé. Andersom levert de bijdrage een vergoeding op. -/
theorem art1_95_helft (t : Nat) : art1_95_prive t (2 * t) = false ∧ (0 < t → art1_95_prive (t + 1) (2 * t) = true) := by
  simp [art1_95_prive]

/-- Trouwen maakt niemand meer mede-eigenaar van wat de ander al had. -/
theorem art1_94_voorafEigen (c : Clausule) (v : Bool) : (⟨.voorafEigen, c⟩ : Huwelijksgoed).inGemeenschap v = false := by cases c <;> rfl

/-- Art. 1:95 lid 1 en 2: de vergoeding aan de gemeenschap (goed privé), "voor zover de tegenprestatie ten laste van de gemeenschap komt", of aan de echtgenoot (goed gemeenschappelijk), berekend volgens art. 1:87 lid 2 en 3.
`uitGemeenschap`: wat de gemeenschap betaalde; de rest van de tegenprestatie (`goed.geheel`) kan ook van de andere echtgenoot komen. -/
@[artikel "1:95" 1, artikel "1:95" 2, artikel "1:87" 2, artikel "1:87" 3]
def art1_95_vergoeding (eigenAandeel uitGemeenschap : Nat) (goed : Vergoedingsgoed) : Nat :=
  goed.vergoeding (if art1_95_prive eigenAandeel goed.geheel then uitGemeenschap else eigenAandeel)

/-- **Huis van € 400.000, € 100.000 eigen geld, nu € 600.000 waard: van de gemeenschap, die € 150.000 vergoedt.** Bij € 300.000 eigen geld is het privé en gaat er ook € 150.000 naar de gemeenschap, maar slechts € 75.000 als de
andere echtgenoot de helft van de rest uit zijn eigen vermogen betaalde. Zakt de waarde naar € 300.000, dan is het € 75.000, en zonder toestemming € 100.000. -/
theorem art1_95_huis :
    let huis : Vergoedingsgoed := { geheel := 400000, waardeNu := 600000 }
    art1_95_vergoeding 100000 300000 huis = 150000 ∧ art1_95_vergoeding 300000 100000 huis = 150000 ∧ art1_95_vergoeding 300000 50000 huis = 75000 ∧
      art1_95_vergoeding 300000 100000 { huis with waardeNu := 300000 } = 75000 ∧ art1_95_vergoeding 300000 100000 { huis with waardeNu := 300000, metToestemming := false } = 100000 := by decide

/-- Een schuld. -/
@[artikel "1:94" 7]
inductive Schuldsoort where
  /-- Van vóór het huwelijk, van beiden of over een goed van beiden. -/
  | voorafGezamenlijk
  | voorafEigen
  | tijdens
  /-- Onder a: "betreffende van de gemeenschap uitgezonderde goederen". -/
  | overPrivegoed
  /-- Onder b. -/
  | uitNalatenschap
  /-- Uit een gift, beding of omzetting van een echtgenoot, tijdens de gemeenschap. `volgens126`: het lid en het onderdeel van art. 4:126 waaronder zij valt, omdat zij pas na zijn overlijden wordt uitgevoerd; `none`: een gewone gift. -/
  | uitEigenGift (volgens126 : Option (Nat × Option Char))
  deriving DecidableEq, Repr

/-- Art. 1:94 lid 7: valt de schuld in de gemeenschap? Onder c vallen alleen giften, bedingen en omzettingen "als bedoeld in artikel 126, eerste lid en tweede lid, onderdelen a en c, van Boek 4". -/
@[artikel "1:94" 7]
def Schuldsoort.inGemeenschap : Schuldsoort → Bool
  | .voorafGezamenlijk | .tijdens => true
  | .voorafEigen | .overPrivegoed | .uitNalatenschap => false
  | .uitEigenGift volgens126 => !volgens126.any fun (lid, onderdeel) => art1_94_genoemdInBoek4 126 lid onderdeel

/-- Art. 1:94 lid 5 voor schulden: welk deel in de gemeenschap valt. `verknocht`: het deel waarvoor de verknochtheid zich verzet. -/
@[artikel "1:94" 5, artikel "1:94" 7]
def Schuldsoort.deelInGemeenschap (s : Schuldsoort) (bedrag verknocht : Nat) : Nat := if s.inGemeenschap then bedrag - verknocht else 0

/-- **Belooft een echtgenoot tijdens het huwelijk een schenking, dan betaalt de gemeenschap mee; belooft hij haar voor na zijn dood, dan niet.** Een begunstiging in een verzekering (art. 4:126 lid 2 onder b) staat niet bij de
uitzonderingen. -/
theorem art1_94_lid7_gift (b : Nat) :
    (Schuldsoort.uitEigenGift none).deelInGemeenschap b 0 = b ∧ (Schuldsoort.uitEigenGift (some (1, none))).deelInGemeenschap b 0 = 0 ∧
      (Schuldsoort.uitEigenGift (some (2, some 'a'))).inGemeenschap = false ∧ (Schuldsoort.uitEigenGift (some (2, some 'c'))).inGemeenschap = false ∧
      (Schuldsoort.uitEigenGift (some (2, some 'b'))).inGemeenschap = true := by
  refine ⟨?_, ?_, by decide, by decide, by decide⟩ <;> simp [Schuldsoort.deelInGemeenschap, Schuldsoort.inGemeenschap, art1_94_genoemdInBoek4]

/-- **Wat iemand voor het huwelijk schuldig was, blijft zijn eigen schuld, net als wat bij zijn erfenis of zijn privéhuis hoort**; een gewone schuld van tijdens het huwelijk is van de gemeenschap, wie van beiden haar ook maakte. -/
theorem art1_94_lid7_eigenSchuld : [Schuldsoort.voorafEigen, .uitNalatenschap, .overPrivegoed, .tijdens, .voorafGezamenlijk].map (·.inGemeenschap) = [false, false, false, true, true] := by decide

/-- Tussen wie het vermoeden een rol speelt (art. 1:94 lid 8 en 1:131 lid 2). -/
@[artikel "1:94" 8, artikel "1:131" 2]
inductive Vermoedenpartij where
  | echtgenoten
  /-- Een schuldeiser van een van hen; `tenNadele`: het vermoeden zou hem schaden. -/
  | schuldeiser (tenNadele : Bool)
  deriving DecidableEq, Repr

/-- Art. 1:94 lid 8: kan geen van beiden bewijzen van wie "een goed" is, dan is het gemeenschappelijk. Dat "werkt niet ten nadele van de schuldeisers". Buiten gemeenschap van goederen geldt `art1_131_vermoeden`. -/
@[artikel "1:94" 8, artikel "1:131" 2, artikel "1:136" 2]
def vermoedenGezamenlijk (eenVanBeidenBewijst : Bool) (tegenover : Vermoedenpartij) : Bool := !eenVanBeidenBewijst && tegenover != .schuldeiser true

/-- **Een schuldeiser mag het vermoeden wel gebruiken, maar het kan niet tegen hem worden gebruikt.** -/
theorem art1_94_lid8_schuldeiser (b : Bool) :
    vermoedenGezamenlijk false (.schuldeiser false) = true ∧ vermoedenGezamenlijk false .echtgenoten = true ∧ vermoedenGezamenlijk b (.schuldeiser true) = false ∧ ∀ p, vermoedenGezamenlijk true p = false := by
  cases b <;> simp [vermoedenGezamenlijk]

/-- Waarover de echtgenoten twisten (art. 1:131 lid 1). -/
@[artikel "1:131" 1]
inductive Goedsoort131 where
  | rechtAanToonder
  | registergoed
  /-- "een zaak die geen registergoed is", zoals een schilderij. -/
  | andereZaak
  /-- Een ander recht, zoals een vordering op naam of een bankrekening. -/
  | anderRecht
  deriving DecidableEq, Repr

/-- Art. 1:131: zijn de echtgenoten "niet in gemeenschap van goederen gehuwd" en kan geen van beiden zijn recht bewijzen, wordt het goed dan geacht aan ieder voor de helft toe te behoren? Alleen "een recht aan toonder of een zaak die geen
registergoed is", en niet ten nadele van de schuldeisers. -/
@[artikel "1:131" 1, artikel "1:131" 2]
def art1_131_vermoeden (inGemeenschapGehuwd : Bool) (goed : Goedsoort131) (eenVanBeidenBewijst : Bool) (tegenover : Vermoedenpartij) : Bool :=
  !inGemeenschapGehuwd && (goed == .rechtAanToonder || goed == .andereZaak) && vermoedenGezamenlijk eenVanBeidenBewijst tegenover

/-- **Wie buiten gemeenschap is getrouwd en over een schilderij twist, krijgt zonder bewijs de helft; over een huis of een bankrekening zegt art. 1:131 niets.** In een gemeenschap maakt de soort niet uit. Een schuldeiser mag het vermoeden wel
gebruiken, maar het kan niet tegen hem worden gebruikt. -/
theorem art1_131_soort (b : Bool) (p : Vermoedenpartij) (g : Goedsoort131) :
    art1_131_vermoeden false .andereZaak b p = vermoedenGezamenlijk b p ∧ art1_131_vermoeden false .rechtAanToonder b p = vermoedenGezamenlijk b p ∧ art1_131_vermoeden false .registergoed b p = false ∧
      art1_131_vermoeden false .anderRecht b p = false ∧ art1_131_vermoeden true g b p = false ∧ art1_131_vermoeden false .andereZaak false (.schuldeiser false) = true ∧
      art1_131_vermoeden false .andereZaak false (.schuldeiser true) = false := by
  simp [art1_131_vermoeden, vermoedenGezamenlijk]

/-- Art. 1:95a: een redelijke vergoeding aan de gemeenschap voor werk in een onderneming die er buiten valt, voor zover zij niet al is betaald. Ook bij een vennootschap of rechtspersoon waarvan de echtgenoot de
winst in overwegende mate stuurt. -/
@[artikel "1:95a" 1, artikel "1:95a" 2]
def art1_95a_vergoeding (ondernemingPrive viaRechtspersoon beschiktOverWinst : Bool) (redelijk alTenBateVanBeiden : Nat) : Nat :=
  if ondernemingPrive && (!viaRechtspersoon || beschiktOverWinst) then redelijk - alTenBateVanBeiden else 0

/-- **Keert de bv van de een het loon al uit dat bij zijn werk hoort, dan is er niets meer te vergoeden; keert zij minder uit, dan het verschil.** Kan hij niet over de winst beschikken, dan is er geen vergoeding. -/
theorem art1_95a_verschil (r b : Nat) (w : Bool) :
    art1_95a_vergoeding true true true r r = 0 ∧ art1_95a_vergoeding true true true 60000 40000 = 20000 ∧ art1_95a_vergoeding true true false r b = 0 ∧ art1_95a_vergoeding true false w r b = r - b ∧
      art1_95a_vergoeding false w w r b = 0 := by cases w <;> simp [art1_95a_vergoeding]

/-! ## Verhaal (art. 1:96–1:96b) -/

/-- Waar een schuldeiser op uitkomt. -/
@[artikel "1:96" 1, artikel "1:96" 2]
inductive Verhaalsobject where
  | gemeenschap
  /-- De eigen goederen van de echtgenoot die de schuld heeft, niet die van de ander. -/
  | eigenGoed
  deriving DecidableEq, Repr

/-- De echtgenoot die de schuld heeft, of de andere. -/
@[artikel "1:96" 2, artikel "1:96" 3, artikel "1:96" 6]
inductive Schuldrol where
  | schuldenaar
  | andereEchtgenoot
  deriving DecidableEq, Repr

/-- Iemand wijst de schuldeiser andere goederen aan (art. 1:96 lid 2). -/
@[artikel "1:96" 2]
structure Aanwijzing96 where
  door : Schuldrol
  goederen : Verhaalsobject
  voldoendeVerhaal : Bool := true
  deriving DecidableEq, Repr

/-- Art. 1:96 lid 1 en 2: beide vermogens staan open. De gemeenschap niet als de schuld er buiten valt en "de andere echtgenoot eigen goederen van eerstgenoemde aanwijst"; de eigen goederen van de schuldenaar niet als de schuld er in
valt en "hij goederen van de gemeenschap aanwijst". Beide keren moeten zij "voldoende verhaal bieden". -/
@[artikel "1:96" 1, artikel "1:96" 2]
def art1_96_verhaalMogelijk (schuldInGemeenschap : Bool) (aanwijzing : Option Aanwijzing96) : Verhaalsobject → Bool
  | .gemeenschap => schuldInGemeenschap || aanwijzing != some ⟨.andereEchtgenoot, .eigenGoed, true⟩
  | .eigenGoed => !schuldInGemeenschap || aanwijzing != some ⟨.schuldenaar, .gemeenschap, true⟩

/-- Een schuldeiser staat nooit met lege handen door een aanwijzing. -/
theorem art1_96_altijdIets (s : Bool) (a : Option Aanwijzing96) : (art1_96_verhaalMogelijk s a .gemeenschap || art1_96_verhaalMogelijk s a .eigenGoed) = true := by
  cases s <;> simp [art1_96_verhaalMogelijk]

/-- **Wie een privéschuld heeft, kan de schuldeiser niet zelf van de gemeenschap weghouden; dat kan alleen de ander.** Bij een gemeenschapsschuld is het andersom: daar beschermt de schuldenaar zijn eigen goederen. -/
theorem art1_96_lid2_wieWijstAan (a : Aanwijzing96) :
    (art1_96_verhaalMogelijk false (some a) .gemeenschap = false → a.door = .andereEchtgenoot ∧ a.goederen = .eigenGoed ∧ a.voldoendeVerhaal = true) ∧
      art1_96_verhaalMogelijk false (some ⟨.andereEchtgenoot, .eigenGoed, true⟩) .gemeenschap = false ∧ art1_96_verhaalMogelijk false (some ⟨.schuldenaar, .eigenGoed, true⟩) .gemeenschap = true ∧
      art1_96_verhaalMogelijk true (some ⟨.schuldenaar, .gemeenschap, true⟩) .eigenGoed = false ∧ art1_96_verhaalMogelijk true (some ⟨.andereEchtgenoot, .gemeenschap, true⟩) .eigenGoed = true := by
  refine ⟨?_, by decide, by decide, by decide, by decide⟩
  obtain ⟨d, g, v⟩ := a; cases d <;> cases g <;> cases v <;> decide

/-- Art. 1:96 lid 3, eerste en tweede zin: van een gemeenschapsgoed krijgt een privéschuldeiser hoogstens de helft; de andere helft komt de andere echtgenoot toe en valt voortaan buiten de gemeenschap
(`Verkrijging.naVerhaalOpGemeenschapsgoed`). Eerste waarde: schuldeiser; tweede: andere echtgenoot. -/
@[artikel "1:96" 3]
def art1_96_lid3_opbrengst (opbrengst schuld : Nat) (schuldInGemeenschap : Bool) : Nat × Nat :=
  if schuldInGemeenschap then (min schuld opbrengst, 0) else (min schuld (opbrengst / 2), opbrengst - opbrengst / 2)

/-- **Een gemeenschapsschuld mag het hele goed opmaken**; dan is er geen helft voor de andere echtgenoot, en bij een privéschuld samen nooit meer dan de opbrengst. -/
theorem art1_96_lid3_gemeenschapsschuld (o s : Nat) :
    art1_96_lid3_opbrengst o s true = (min s o, 0) ∧ (art1_96_lid3_opbrengst o s false).1 + (art1_96_lid3_opbrengst o s false).2 ≤ o := by
  refine ⟨rfl, ?_⟩
  simp only [art1_96_lid3_opbrengst, Bool.false_eq_true, ite_false]
  omega

/-- **De andere echtgenoot houdt minstens de helft, hoe groot de privéschuld ook is.** -/
theorem art1_96_lid3_helft (o s : Nat) : o ≤ 2 * (art1_96_lid3_opbrengst o s false).2 := by simp [art1_96_lid3_opbrengst]; omega

/-- Art. 1:96 lid 3, derde zin: wat overnemen kost. Alleen de andere echtgenoot kan het, en alleen als de schuldeiser verhaal zoekt voor een schuld die niet in de gemeenschap valt: "tegen betaling van de helft van de waarde van dat goed
uit zijn eigen vermogen". Het goed valt daarna buiten de gemeenschap. `none`: overnemen kan niet. -/
@[artikel "1:96" 3]
def art1_96_overnameprijs (wie : Schuldrol) (schuldInGemeenschap : Bool) (waarde : Nat) : Option Nat :=
  if wie == .andereEchtgenoot && !schuldInGemeenschap then some (waarde - waarde / 2) else none

/-- **Overnemen kost de andere echtgenoot evenveel als hij bij een verkoop zou overhouden**, en daarna is het goed van hem alleen. De schuldenaar kan het niet, en bij een gemeenschapsschuld kan niemand het. -/
theorem art1_96_lid3_overnemen (w s : Nat) :
    art1_96_overnameprijs .andereEchtgenoot false w = some (art1_96_lid3_opbrengst w s false).2 ∧ art1_96_overnameprijs .schuldenaar false w = none ∧ art1_96_overnameprijs .andereEchtgenoot true w = none ∧
      (⟨.naVerhaalOpGemeenschapsgoed, .geen⟩ : Huwelijksgoed).inGemeenschap = false := ⟨rfl, rfl, rfl, rfl⟩

/-- Wie er vergoedt als een schuld uit het verkeerde vermogen is betaald (art. 1:96 lid 4 en 5). -/
@[artikel "1:96" 4, artikel "1:96" 5]
inductive Vergoedingsrichting where
  /-- Lid 4: "recht op vergoeding uit de goederen van de gemeenschap". -/
  | gemeenschapAanEchtgenoot
  /-- Lid 5: "gehouden tot vergoeding aan de gemeenschap". -/
  | echtgenootAanGemeenschap
  deriving DecidableEq, Repr

/-- Art. 1:96 lid 4 en 5: is een gemeenschapsschuld uit eigen goederen betaald, of een privéschuld uit de gemeenschap, dan volgt een vergoeding: het betaalde bedrag, of bij een schuld over een goed van het vermogen dat de schuld draagt
(`overGoed`) het bedrag volgens art. 1:87 lid 2 en 3. `none`: uit het juiste vermogen betaald. -/
@[artikel "1:96" 4, artikel "1:96" 5, artikel "1:87" 2, artikel "1:87" 3]
def art1_96_vergoeding (schuldInGemeenschap : Bool) (betaaldUit : Verhaalsobject) (betaald : Nat) (overGoed : Option Vergoedingsgoed) : Option (Vergoedingsrichting × Nat) :=
  let bedrag := (overGoed.map (·.vergoeding betaald)).getD betaald
  match schuldInGemeenschap, betaaldUit with
  | true, .eigenGoed => some (.gemeenschapAanEchtgenoot, bedrag)
  | false, .gemeenschap => some (.echtgenootAanGemeenschap, bedrag)
  | _, _ => none

/-- **Lost de gemeenschap € 100.000 af op het privéhuis van een van hen, dat van € 400.000 naar € 600.000 stijgt, dan is die € 150.000 schuldig; betaalt zij zijn privéboete van € 100.000, dan € 100.000.** Wie zijn eigen schuld uit eigen
vermogen betaalt, krijgt niets. -/
theorem art1_96_lid5_aflossing (b : Nat) (g : Option Vergoedingsgoed) :
    art1_96_vergoeding false .gemeenschap 100000 (some { geheel := 400000, waardeNu := 600000 }) = some (.echtgenootAanGemeenschap, 150000) ∧
      art1_96_vergoeding false .gemeenschap b none = some (.echtgenootAanGemeenschap, b) ∧ art1_96_vergoeding true .eigenGoed b none = some (.gemeenschapAanEchtgenoot, b) ∧
      art1_96_vergoeding false .eigenGoed b g = none ∧ art1_96_vergoeding true .gemeenschap b g = none := ⟨by decide, rfl, rfl, rfl, rfl⟩

/-- Art. 1:96 lid 6: wat een schuldeiser van een goed krijgt als een echtgenoot hem tegenwerpt dat het niet tot de gemeenschap behoort. Die "draagt daarvan de bewijslast": `bewezenVan` zegt van wie het goed blijkt te zijn, en is `none` als hij
het niet bewijst; dan geldt het als gemeenschapsgoed. -/
@[artikel "1:96" 6, artikel "1:96" 1]
def art1_96_lid6_verhaal (bewezenVan : Option Schuldrol) (opbrengst schuld : Nat) (schuldInGemeenschap : Bool) : Nat :=
  match bewezenVan with
  | none => (art1_96_lid3_opbrengst opbrengst schuld schuldInGemeenschap).1
  | some .schuldenaar => min schuld opbrengst
  | some .andereEchtgenoot => 0

/-- **Kan de echtgenoot niet bewijzen dat de auto van hem alleen is, dan is hij voor de helft de schuld van de ander kwijt.** Bewijst hij het wel, dan krijgt de schuldeiser er niets van. -/
theorem art1_96_lid6_bewijslast (o s : Nat) (g : Bool) :
    art1_96_lid6_verhaal none o s false = min s (o / 2) ∧ art1_96_lid6_verhaal (some .andereEchtgenoot) o s g = 0 ∧ art1_96_lid6_verhaal none o s false ≤ art1_96_lid6_verhaal (some .schuldenaar) o s false ∧
      art1_96_lid6_verhaal (some .schuldenaar) o s g ≤ o := by
  refine ⟨rfl, rfl, ?_, Nat.min_le_right ..⟩
  simp only [art1_96_lid6_verhaal, art1_96_lid3_opbrengst, Bool.false_eq_true, ite_false]
  omega

/-- Art. 1:96a: wat de echtgenoot aan de gemeenschap vergoedt als zij premies betaalde voor een sommenverzekering met een derde als begunstigde: het evenredige deel van de uitkering. Alleen als de verzekering "door zijn overlijden tot
uitkering" komt en de begunstiging "een gift aan een derde" is. -/
@[artikel "1:96a"]
def art1_96a_vergoeding (doorOverlijden giftAanDerde : Bool) (uitkering premiesGemeenschap premiesTotaal : Nat) : Nat :=
  if doorOverlijden && giftAanDerde then uitkering * premiesGemeenschap / premiesTotaal else 0

/-- **Was de begunstigde een schuldeiser die zo werd betaald, dan is er geen gift en hoeft er niets te worden vergoed.** Betaalde de gemeenschap een kwart van de premies voor een gift van € 100.000, dan is het € 25.000. -/
theorem art1_96a_alleenGift (u p t : Nat) (d g : Bool) :
    art1_96a_vergoeding d false u p t = 0 ∧ art1_96a_vergoeding false g u p t = 0 ∧ art1_96a_vergoeding true true 100000 50 200 = 25000 := by
  refine ⟨by simp [art1_96a_vergoeding], by simp [art1_96a_vergoeding], by decide⟩

/-- Art. 1:96b: anders afspreken mag, wat niet nauwkeurig vaststaat wordt geschat (en van die schatting gaat niets meer af, maar was alles nakoming van een eigen verbintenis, dan is het nul), en "voor zover" met het `betaald` bedrag een eigen verbintenis is nagekomen (`nakoming`), is er geen vergoeding (art. 1:87
lid 4, tweede zin). -/
@[artikel "1:96b", artikel "1:87" 4]
def art1_96b_vergoeding (wettelijk afspraak : Option Nat) (betaald nakoming schatting : Nat) : Nat :=
  match afspraak with
  | some a => zonderEigenVerbintenis a betaald nakoming
  | none => vastgesteldOfGeschat (wettelijk.map (zonderEigenVerbintenis · betaald nakoming)) betaald nakoming schatting

/-- **Is van 100 een deel van 40 nakoming van een eigen verbintenis, dan blijft er 60 te vergoeden.** Wordt de vergoeding op 80 geschat, dan is het 80: de eigen verbintenis zit al in de schatting. Was
alles nakoming, dan valt er niets te schatten. -/
theorem art1_96b_voorZover (s n : Nat) (k : n < 100) :
    art1_96b_vergoeding (some 100) none 100 40 s = 60 ∧ art1_96b_vergoeding (some 100) (some 50) 100 0 s = 50 ∧ art1_96b_vergoeding (some 100) (some 50) 100 40 s = 30 ∧ art1_96b_vergoeding none none 100 n s = s ∧
      art1_96b_vergoeding none none 100 100 s = 0 := by
  simp [Nat.not_le.2 k, art1_96b_vergoeding, zonderEigenVerbintenis, vastgesteldOfGeschat]

/-! ## Bestuur (art. 1:97) -/

/-- Hoe het bestuur over een gemeenschapsgoed is verdeeld. -/
@[artikel "1:97" 1, artikel "1:97" 2]
inductive Bestuurder where
  | alleen (p : Huwelijkspartner)
  | iederVanBeiden
  | gezamenlijk
  deriving DecidableEq, Repr

/-- Een goed dat dienstbaar is aan het beroep of bedrijf van een echtgenoot (art. 1:97 lid 2). -/
@[artikel "1:97" 2]
structure Dienstbaarheid97 where
  bedrijfVan : Huwelijkspartner
  /-- De andere echtgenoot heeft toestemming verleend. -/
  toestemmingVanAnder : Bool := true
  /-- De dag waarop het beroep of bedrijf eindigde. -/
  bedrijfGeeindigd : Option Dag := none
  /-- De echtgenoten zijn "anders overeengekomen": de toestemming geldt tot deze dag. -/
  afgesprokenTot : Option Dag := none
  /-- De dag waarop de rechtbank de dienstbaarheid beëindigde. -/
  doorRechtbankBeeindigd : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 1:97 lid 2, tweede zin: geldt de dienstbaarheid op dag `op`? "voor de gehele duur van het beroep of bedrijf, tenzij de echtgenoten anders overeenkomen", en tot de rechtbank haar beëindigt. -/
@[artikel "1:97" 2]
def Dienstbaarheid97.geldt (d : Dienstbaarheid97) (op : Dag) : Bool :=
  d.toestemmingVanAnder && [d.bedrijfGeeindigd, d.afgesprokenTot, d.doorRechtbankBeeindigd].all (·.all (decide <| op < ·))

/-- Een goed van de gemeenschap (art. 1:97). -/
@[artikel "1:97" 1, artikel "1:97" 2]
structure Gemeenschapsgoed97 where
  opNaamVan : List Huwelijkspartner := []
  /-- Wie het "krachtens erfopvolging bij versterf, making, lastbevoordeling of gift" verkreeg. -/
  geerfdOfGekregenDoor : List Huwelijkspartner := []
  dienstbaar : Option Dienstbaarheid97 := none
  deriving DecidableEq, Repr

/-- Art. 1:97 lid 1, eerste en tweede zin: het bestuur zonder dienstbaarheid. Gekozen lezing: staat een goed op naam van beiden, of kregen zij het samen, dan besturen zij het gezamenlijk. Andere lezing: ieder van beiden is bevoegd,
want de eerste zin gaat over een goed op naam van "een echtgenoot" en "voor het overige" is ieder bevoegd. -/
@[artikel "1:97" 1]
def Gemeenschapsgoed97.gewoonBestuur (g : Gemeenschapsgoed97) : Bestuurder :=
  let van (p : Huwelijkspartner) := g.opNaamVan.contains p || g.geerfdOfGekregenDoor.contains p
  match van .eerste, van .tweede with
  | true, true => .gezamenlijk
  | true, false => .alleen .eerste
  | false, true => .alleen .tweede
  | false, false => .iederVanBeiden

/-- Art. 1:97 lid 1 en 2: wie het goed bestuurt op dag `op`. Is het dienstbaar aan het bedrijf van de een, met toestemming van de ander, die het "alleen of mede" bestuurde, dan bestuurt de een bij normale uitoefening van het bedrijf
alleen, "en voor het overige" beiden gezamenlijk. Een goed dat de ondernemer al alleen bestuurde, blijft van hem. Droeg de rechtbank het bestuur over dit goed
(`nummer`) aan een van hen op, dan bestuurt die het "met uitsluiting van" de ander (art. 1:91 lid 1); aan een derde die daar niets van wist, kan dat pas worden tegengeworpen zoals bij art. 1:86 (`beroep`). -/
@[artikel "1:97" 1, artikel "1:97" 2, artikel "1:91" 1, artikel "1:91" 2]
def Gemeenschapsgoed97.bestuur (g : Gemeenschapsgoed97) (normaleUitoefening : Bool) (op : Dag) (opdracht : Option Bestuursopdracht91 := none) (nummer : Nat := 0) (beroep : Beroep91 := .nietTegenDerde) : Bestuurder :=
  match opdracht.filter fun o => o.omvat nummer && o.werkt beroep op, g.dienstbaar with
  | some o, _ => .alleen o.aan
  | none, some d =>
    if d.geldt op && g.gewoonBestuur != .alleen d.bedrijfVan then (if normaleUitoefening then .alleen d.bedrijfVan else .gezamenlijk) else g.gewoonBestuur
  | none, none => g.gewoonBestuur

/-- **Mede-eigendom is geen medezeggenschap**: een auto op naam van de een valt in de gemeenschap, maar alleen hij bestuurt hem, ook als hij hem in zijn eigen bedrijf gebruikt. -/
theorem art1_97_opNaam (p : Huwelijkspartner) (d : Dienstbaarheid97) (h : d.bedrijfVan = p) (n : Bool) (op : Dag) :
    (⟨.tijdensTegenBetaling 0 100, .geen⟩ : Huwelijksgoed).inGemeenschap = true ∧ ({ opNaamVan := [p], dienstbaar := some d } : Gemeenschapsgoed97).bestuur n op = .alleen p := by
  refine ⟨by decide, ?_⟩
  cases p <;> simp [Gemeenschapsgoed97.bestuur, Gemeenschapsgoed97.gewoonBestuur, h]

/-- **Leent de een zijn bestelbus met toestemming aan het bedrijf van de ander, dan beslist die in het gewone bedrijf alleen, maar verkopen moeten zij samen.** Zonder toestemming, na het einde van het bedrijf of na een beslissing van de
rechtbank blijft alles bij wie de bus op zijn naam heeft. -/
theorem art1_97_lid2_bestelbus (p : Huwelijkspartner) (e op : Dag) (h : e ≤ op) :
    let bus (d : Dienstbaarheid97) : Gemeenschapsgoed97 := { opNaamVan := [p], dienstbaar := some d }
    (bus { bedrijfVan := p.ander }).bestuur true op = .alleen p.ander ∧ (bus { bedrijfVan := p.ander }).bestuur false op = .gezamenlijk ∧
      (bus { bedrijfVan := p.ander, toestemmingVanAnder := false }).bestuur true op = .alleen p ∧ (bus { bedrijfVan := p.ander, bedrijfGeeindigd := some e }).bestuur true op = .alleen p ∧
      (bus { bedrijfVan := p.ander, doorRechtbankBeeindigd := some e }).bestuur false op = .alleen p ∧ (bus { bedrijfVan := p.ander, afgesprokenTot := some e }).bestuur false op = .alleen p := by
  have h' : ¬ op < e := Nat.not_lt.2 h
  cases p <;> simp [Gemeenschapsgoed97.bestuur, Gemeenschapsgoed97.gewoonBestuur, Dienstbaarheid97.geldt, Huwelijkspartner.ander, h']

/-- De echtgenoten als deelgenoten in de zin van Boek 3, ieder met een gelijk aandeel. -/
@[artikel "1:97" 1]
def huwelijksdeelgenoten : Deelgenootschap := { deelgenoten := [{ naam := "eerste" }, { naam := "tweede" }] }

/-- De naam waaronder een echtgenoot in `huwelijksdeelgenoten` staat. -/
@[artikel "1:97" 1]
def Huwelijkspartner.naam : Huwelijkspartner → String
  | .eerste => "eerste"
  | .tweede => "tweede"

/-- Art. 1:97 lid 1, derde zin: mogen deze echtgenoten samen de handeling verrichten? "Artikel 170, eerste lid, van Boek 3 is van overeenkomstige toepassing": gewoon onderhoud, behoud, wat geen uitstel kan lijden en het stuiten van verjaring
kan ieder zelfstandig, wie het goed ook bestuurt; onderhoud, behoud en spoed alleen als het nodig is dat hij het zonder de ander doet ("zo nodig zelfstandig", zie `Deelgenootschap.magHandelen`). Voor het overige beslist het bestuur. -/
@[artikel "1:97" 1, artikel "3:170" 1]
def Bestuurder.magHandelen (b : Bestuurder) (wie : List Huwelijkspartner) (h : Gemeenschapshandeling) : Bool :=
  ((h matches .onderhoudBehoudOfSpoed _ | .verjaringStuiten) && huwelijksdeelgenoten.magHandelen .geen (wie.map (·.naam)) h) || match b with
    | .alleen p => wie.contains p
    | .iederVanBeiden => !wie.isEmpty
    | .gezamenlijk => wie.contains .eerste && wie.contains .tweede

/-- **Het dak van het huis dat op naam van de een staat, mag de ander met spoed laten repareren, maar hij mag het huis niet verkopen.** Kan het onderhoud op de ander wachten, dan beslist wie het huis bestuurt. Besturen zij gezamenlijk, dan kan geen van beiden dat alleen. -/
theorem art1_97_spoedreparatie (p : Huwelijkspartner) (b : Bestuurder) :
    b.magHandelen [p] (.onderhoudBehoudOfSpoed true) = true ∧ (Bestuurder.alleen p).magHandelen [p.ander] (.onderhoudBehoudOfSpoed false) = false ∧ b.magHandelen [p] .verjaringStuiten = true ∧ (Bestuurder.alleen p).magHandelen [p.ander] .anders = false ∧
      (Bestuurder.alleen p).magHandelen [p.ander] .procederen = false ∧ (Bestuurder.alleen p).magHandelen [p] .anders = true ∧ Bestuurder.gezamenlijk.magHandelen [p] .anders = false ∧ Bestuurder.gezamenlijk.magHandelen [p, p.ander] .anders = true ∧
      Bestuurder.iederVanBeiden.magHandelen [p] .anders = true := by
  cases p <;> cases b <;> (try rename_i q; cases q) <;> decide

/-- Art. 1:91 lid 2 met art. 1:86 lid 3 en 1:97: kan de derde met wie deze echtgenoten handelden, hen voor bevoegd houden? Hij mag zich zelf op de beschikking van art. 1:91 beroepen, maar als hij haar niet kende, kan zij hem niet altijd worden tegengeworpen; zie
`art1_90_bevoegd` voor eigen goederen. -/
@[artikel "1:91" 2, artikel "1:86" 3, artikel "1:97" 1]
def Gemeenschapsgoed97.bevoegd (g : Gemeenschapsgoed97) (normaleUitoefening : Bool) (op : Dag) (opdracht : Option Bestuursopdracht91) (nummer : Nat) (wie : List Huwelijkspartner) (h : Gemeenschapshandeling) (derdeOnkundig : Bool) : Bool :=
  [Beroep91.nietTegenDerde, .tegenDerde derdeOnkundig].any fun b => (g.bestuur normaleUitoefening op opdracht nummer b).magHandelen wie h

/-- Wie het goed alleen of mede bestuurt. -/
@[artikel "1:97" 1, artikel "1:91" 4]
def Bestuurder.wie : Bestuurder → List Huwelijkspartner
  | .alleen p => [p]
  | .iederVanBeiden | .gezamenlijk => [.eerste, .tweede]

/-- Art. 1:91 lid 4 bij een goed van de gemeenschap: kan de aangewezen echtgenoot de ander vertegenwoordigen? Alleen als die het goed zonder de opdracht alleen of mede bestuurde, want anders wordt hem niets onttrokken. -/
@[artikel "1:91" 4, artikel "1:97" 1]
def Gemeenschapsgoed97.vertegenwoordigt (g : Gemeenschapsgoed97) (o : Bestuursopdracht91) (nummer : Nat) (bestuurshandeling : Bool) (beroep : Beroep91) (op : Dag) : Bool :=
  o.vertegenwoordigt nummer (g.bestuur false op).wie bestuurshandeling beroep op

/-- **Een opdracht over alle goederen laat de vrouw haar man vertegenwoordigen voor de auto op zijn naam en voor wat zij samen bestuurden, niet voor de auto op haar eigen naam.** -/
theorem art1_91_lid4_onttrokken (p : Huwelijkspartner) (b op : Dag) (h : b ≤ op) (nr : Nat) :
    let o : Bestuursopdracht91 := { aan := p.ander, beschikking := { beschikking := b, ingeschreven := none } }
    let v (namen : List Huwelijkspartner) := ({ opNaamVan := namen } : Gemeenschapsgoed97).vertegenwoordigt o nr false .nietTegenDerde op
    v [p] = true ∧ v [] = true ∧ v [p, p.ander] = true ∧ v [p.ander] = false := by
  cases p <;> simp [Gemeenschapsgoed97.vertegenwoordigt, Bestuursopdracht91.vertegenwoordigt, Bestuursopdracht91.werkt, Bestuursopdracht91.omvat, Gemeenschapsgoed97.bestuur, Gemeenschapsgoed97.gewoonBestuur, Bestuurder.wie, Huwelijkspartner.ander, h]

/-- **Ook voor de bestelbus op zijn eigen naam die in het bedrijf van de ander wordt gebruikt, kan de aangewezen echtgenoot hem vertegenwoordigen**: buiten de normale uitoefening van het bedrijf besturen zij de bus samen (art. 1:97 lid 2), dus
wordt hem iets onttrokken. -/
theorem art1_91_lid4_bestelbus (p : Huwelijkspartner) (b op : Dag) (h : b ≤ op) (nr : Nat) :
    let o : Bestuursopdracht91 := { aan := p.ander, beschikking := { beschikking := b, ingeschreven := none } }
    ({ opNaamVan := [p], dienstbaar := some { bedrijfVan := p.ander } } : Gemeenschapsgoed97).vertegenwoordigt o nr false .nietTegenDerde op = true := by
  cases p <;> simp [Gemeenschapsgoed97.vertegenwoordigt, Bestuursopdracht91.vertegenwoordigt, Bestuursopdracht91.werkt, Bestuursopdracht91.omvat, Gemeenschapsgoed97.bestuur, Gemeenschapsgoed97.gewoonBestuur, Dienstbaarheid97.geldt, Bestuurder.wie,
    Huwelijkspartner.ander, h]

/-- **Laat de een de gezamenlijke auto op zijn naam verkommeren, dan kan de rechtbank het bestuur aan de ander geven: die kan hem daarna verkopen en hij niet meer.** Dat geldt ook voor een goed dat zij allebei bestuurden. Wie van niets weet, kan de auto nog van
hem kopen zolang de beschikking niet is ingeschreven, maar ook van de ander, die het bestuur kreeg; na de opheffing en voor een goed buiten de opdracht is alles gewoon. -/
theorem art1_91_gemeenschapsgoed (p : Huwelijkspartner) (b op : Dag) (h : b ≤ op) (n : Bool) (d : Option Dienstbaarheid97) (nr : Nat) (nrs : List Nat) (k : nr ∉ nrs) :
    let o : Bestuursopdracht91 := { aan := p.ander, beschikking := { beschikking := b, ingeschreven := none } }
    let auto : Gemeenschapsgoed97 := { opNaamVan := [p] }
    art1_91_kanOpdragen true false true true = true ∧ auto.bestuur n op (some o) nr = .alleen p.ander ∧ (auto.bestuur n op (some o) nr).magHandelen [p] .anders = false ∧ (auto.bestuur n op (some o) nr).magHandelen [p.ander] .anders = true ∧
      ({ dienstbaar := d } : Gemeenschapsgoed97).bestuur n op (some o) nr = .alleen p.ander ∧ auto.bestuur n op (some o) nr (.tegenDerde true) = .alleen p ∧ (∀ k, auto.bevoegd n op (some o) nr [p.ander] .anders k = true) ∧
      auto.bevoegd n op (some o) nr [p] .anders true = true ∧ auto.bevoegd n op (some o) nr [p] .anders false = false ∧ auto.bestuur n op (some { o with goederen := some nrs }) nr = .alleen p ∧
      auto.bestuur n op (some { o with beschikking := { o.beschikking with opgeheven := some op } }) nr = .alleen p := by
  have e : ∀ q : Huwelijkspartner, (Bestuurder.alleen q).magHandelen [q.ander] .anders = false ∧ (Bestuurder.alleen q).magHandelen [q] .anders = true := by intro q; cases q <;> decide
  have e1 := e p.ander
  have a : p.ander.ander = p := by cases p <;> rfl
  rw [a] at e1
  have f : ({ opNaamVan := [p] } : Gemeenschapsgoed97).gewoonBestuur = .alleen p := by cases p <;> rfl
  have e2 := e p
  simp [Gemeenschapsgoed97.bevoegd, Gemeenschapsgoed97.bestuur, Bestuursopdracht91.omvat, Bestuursopdracht91.werkt, Ontheffing86.bekendVoorDerden, Option.filter, h, k, e1, e2, f, art1_91_kanOpdragen]

/-- Wat een echtgenoot de rechtbank over het bestuur kan voorleggen (art. 1:97 lid 2 en 3). -/
@[artikel "1:97" 2, artikel "1:97" 3]
inductive Bestuursverzoek97 where
  /-- Lid 3: een geschil over het bestuur van goederen van de gemeenschap. -/
  | geschil (overGemeenschapsgoed : Bool)
  /-- Lid 2, slot: de dienstbaarheid "te allen tijde wegens gegronde redenen" beëindigen. -/
  | dienstbaarheidBeeindigen (gegrondeRedenen : Bool)
  deriving DecidableEq, Repr

/-- Art. 1:97 lid 2 en 3: op verzoek van beide echtgenoten of van een van hen. -/
@[artikel "1:97" 2, artikel "1:97" 3]
def Bestuursverzoek97.kan (v : Bestuursverzoek97) (verzoekers : List Huwelijkspartner) : Bool :=
  !verzoekers.isEmpty && match v with
    | .geschil g => g
    | .dienstbaarheidBeeindigen r => r

/-- **Eén echtgenoot kan de rechtbank vragen de bus aan het bedrijf van de ander te onttrekken, maar moet daar een goede reden voor hebben.** Over een eigen goed kan dit lid niet worden gebruikt. -/
theorem art1_97_lid3_rechtbank (p : Huwelijkspartner) (v : Bestuursverzoek97) (b : Bool) :
    (Bestuursverzoek97.dienstbaarheidBeeindigen b).kan [p] = b ∧ (Bestuursverzoek97.geschil b).kan [p] = b ∧ v.kan [] = false := ⟨rfl, rfl, rfl⟩

/-! ## Ontbinding (art. 1:99–1:102) -/

/-- Art. 1:99 lid 1: waardoor de gemeenschap ophoudt, met het moment dat telt. -/
@[artikel "1:99" 1]
inductive Gemeenschapseinde where
  | overlijden (op : Dag)
  /-- b, c en d: echtscheiding, ontbinding van het partnerschap door de rechter, scheiding van tafel en bed of opheffing: het verzoek, niet de uitspraak. -/
  | verzoek (ingediend uitspraakWerkt : Dag)
  /-- e. -/
  | wederzijdsGoedvinden (overeenkomst ingeschreven : Dag)
  /-- f: "vermissing en een daarop gevolgd huwelijk of geregistreerd partnerschap": de dag waarop de beschikking van art. 1:417 lid 1 onherroepelijk werd, en die van het nieuwe huwelijk of partnerschap. -/
  | vermissingEnNieuwHuwelijk (krachtVanGewijsde nieuwHuwelijk : Dag)
  /-- g: de dag van art. 1:120 lid 1 (`HuwelijkseVoorwaarden.werktVanaf`). -/
  | huwelijkseVoorwaarden (werktVanaf : Dag)
  deriving DecidableEq, Repr

@[artikel "1:99" 1]
def Gemeenschapseinde.ontbondenOp : Gemeenschapseinde → Dag
  | .overlijden d | .verzoek d _ | .wederzijdsGoedvinden d _ | .vermissingEnNieuwHuwelijk d _ | .huwelijkseVoorwaarden d => d

/-- Art. 1:94 lid 1 en 1:99 lid 1: is er op dag `op` een gemeenschap? "Van het ogenblik van de voltrekking van het huwelijk [...] van rechtswege", tot zij is ontbonden, tenzij de voorwaarden haar uitsluiten (art. 1:93). -/
@[artikel "1:94" 1, artikel "1:93", artikel "1:99" 1]
def art1_94_lid1_bestaat (voltrokken : Dag) (uitgeslotenBijVoorwaarden : Bool) (einde : Option Gemeenschapseinde) (op : Dag) : Bool :=
  !uitgeslotenBijVoorwaarden && decide (voltrokken ≤ op) && einde.all fun e => decide (op < e.ontbondenOp)

/-- **Wie trouwt, is meteen in gemeenschap getrouwd, zonder iets te tekenen; en na het verzoek om te scheiden is die er niet meer, ook al duurt het huwelijk nog tot de uitspraak werkt.** Wat iemand daartussen verdient, is
verkregen na de ontbinding en dus privé. -/
theorem art1_99_eerderDanHuwelijk (t i u d : Dag) (h : i ≤ d) (_nogGetrouwd : d < u) :
    art1_94_lid1_bestaat t false none t = true ∧ art1_94_lid1_bestaat t false (some (.verzoek i u)) d = false ∧ (⟨.naOntbinding, .geen⟩ : Huwelijksgoed).inGemeenschap true = false ∧
      art1_94_lid1_bestaat t true none d = false := by
  simp [art1_94_lid1_bestaat, Gemeenschapseinde.ontbondenOp, Huwelijksgoed.inGemeenschap, Nat.not_lt.2 h]

/-- Art. 1:99 lid 2 en 1:120 lid 2: kan de ontbinding op dag `op` aan een derde worden tegengeworpen? Alleen als de gemeenschap dan al is ontbonden. Bij b tot en met e aan wie het niet wist alleen als het verzoek of de overeenkomst in het
huwelijksgoederenregister stond; bij g alleen als de
voorwaarden er "ten minste veertien dagen" in stonden. `ingeschreven`: de dag van inschrijving. Dat voorwaarden ook geldig moeten zijn, staat bij `HuwelijkseVoorwaarden.tegenDerde`. -/
@[artikel "1:99" 2, artikel "1:120" 2]
def Gemeenschapseinde.tegenDerde (derdeOnkundig : Bool) (ingeschreven : Option Dag) (op : Dag) (e : Gemeenschapseinde) : Bool := decide (e.ontbondenOp ≤ op) && match e with
  | .verzoek .. | .wederzijdsGoedvinden .. => !derdeOnkundig || ingeschreven.any (decide <| · ≤ op)
  | .huwelijkseVoorwaarden _ => !derdeOnkundig || ingeschreven.any fun d => decide (d + 14 ≤ op)
  | .overlijden _ | .vermissingEnNieuwHuwelijk .. => true

/-- **Een verzoek dat niet is ingeschreven, en voorwaarden die dat niet zijn, werken niet tegen een bank die van niets weet; een overlijden wel.** Voor het verzoek is er nog niets tegen te werpen, ook niet aan wie weet dat het
eraan komt. -/
theorem art1_99_lid2_onkundig (i u w d op : Dag) (hi : i ≤ op) (hd : d ≤ op) (k : Bool) (r : Option Dag) (e : Gemeenschapseinde) :
    (Gemeenschapseinde.verzoek i u).tegenDerde true none op = false ∧ (Gemeenschapseinde.huwelijkseVoorwaarden w).tegenDerde true none op = false ∧ (Gemeenschapseinde.verzoek i u).tegenDerde true (some op) op = true ∧
      (Gemeenschapseinde.huwelijkseVoorwaarden w).tegenDerde true (some op) op = false ∧ (Gemeenschapseinde.overlijden d).tegenDerde true none op = true ∧ (Gemeenschapseinde.verzoek i u).tegenDerde false none op = true ∧
      (op < e.ontbondenOp → e.tegenDerde k r op = false) := by
  refine ⟨by simp [Gemeenschapseinde.tegenDerde], by simp [Gemeenschapseinde.tegenDerde], by simp [Gemeenschapseinde.tegenDerde, Gemeenschapseinde.ontbondenOp, hi], by simp [Gemeenschapseinde.tegenDerde],
    by simp [Gemeenschapseinde.tegenDerde, Gemeenschapseinde.ontbondenOp, hd], by simp [Gemeenschapseinde.tegenDerde, Gemeenschapseinde.ontbondenOp, hi], fun l => by simp [Gemeenschapseinde.tegenDerde, Nat.not_le.2 l]⟩

/-- Art. 1:99 lid 3: leidt het verzoek nergens meer toe, dan is de gemeenschap geacht te zijn doorgelopen, tenzij er intussen een andere grond is. Lid 4: verdeling kan al bij het verzoek worden gevorderd
(`art1_99_verdelingVorderen`). -/
@[artikel "1:99" 3, artikel "1:99" 4]
def art1_99_lid3_doorgelopen (kanNietMeerLeiden andereGrond : Bool) : Bool := kanNietMeerLeiden && !andereGrond

/-- Art. 1:99 lid 3, tweede zin: gold er voor een handeling op dag `handeling` een gemeenschap, als op dag `blijkt` vaststaat dat het verzoek (of de overeenkomst) van dag `verzoek` nergens toe leidt? De gemeenschap geldt als doorgelopen, maar
"nochtans wordt de geldigheid van rechtshandelingen" uit de tussentijd "beoordeeld naar het tijdstip van de handeling", en toen was zij ontbonden. Heeft zich "een andere grond voor ontbinding" voorgedaan (`andereGrond`), zoals een overlijden, dan is
zij vanaf dat tijdstip ontbonden. -/
@[artikel "1:99" 3]
def art1_99_lid3_voorGeldigheid (verzoek blijkt handeling : Dag) (andereGrond : Option Gemeenschapseinde := none) : Bool :=
  (decide (handeling < verzoek) || decide (blijkt ≤ handeling)) && andereGrond.all fun e => decide (handeling < e.ontbondenOp)

/-- **Trekken zij het verzoek in, dan is de gemeenschap er altijd geweest, maar een verkoop uit de tussentijd blijft geldig als die toen geldig was.** Sterft een van hen voordat blijkt dat het verzoek nergens toe leidt, dan is er
daarna geen gemeenschap meer. -/
theorem art1_99_lid3_tussentijd (v b h : Dag) (g : v ≤ h) (k : h < b) (e : Gemeenschapseinde) :
    art1_99_lid3_doorgelopen true false = true ∧ art1_99_lid3_voorGeldigheid v b h = false ∧ art1_99_lid3_voorGeldigheid v b b = true ∧ art1_99_lid3_doorgelopen true true = false ∧
      art1_99_lid3_voorGeldigheid v b b (some e) = art1_99_lid3_doorgelopen true (decide (e.ontbondenOp ≤ b)) ∧ art1_99_lid3_voorGeldigheid 1 60 61 (some (.overlijden 59)) = false := by
  refine ⟨rfl, by simp [art1_99_lid3_voorGeldigheid, Nat.not_lt.2 g, Nat.not_le.2 k], by simp [art1_99_lid3_voorGeldigheid], rfl, ?_, by decide⟩
  by_cases x : e.ontbondenOp ≤ b
  · simp [art1_99_lid3_doorgelopen, art1_99_lid3_voorGeldigheid, x, Nat.not_lt.2 x]
  · simp [art1_99_lid3_doorgelopen, art1_99_lid3_voorGeldigheid, x, Nat.not_le.1 x]

/-- Art. 1:99 lid 4 met art. 3:178 en 3:189: een echtgenoot kan verdeling vorderen zodra de gemeenschap is ontbonden, en samen met het verzoek dat haar ontbindt al eerder. `echtgenoot`: wie vordert; een overeenkomst om niet te verdelen bindt alleen wie haar sloot (art. 3:178 lid 5). -/
@[artikel "1:99" 4]
def art1_99_verdelingVorderen (echtgenoot : String) (ontbonden tegelijkMetVerzoek : Bool) (uitsluitingen : List Verdelingsuitsluiting) (op : Dag) : Bool :=
  ((Gemeenschapssoort.huwelijkOfPartnerschap ontbonden).titel7 || tegelijkMetVerzoek) && (Verdelingseiser.deelgenoot echtgenoot).kanVorderen false uitsluitingen op

/-- **Wie niet om een scheiding of opheffing verzoekt, kan tijdens het huwelijk geen verdeling van de gemeenschap vorderen; samen met zo'n verzoek kan het wel.** -/
theorem art1_99_zonderVerzoek (e : String) (us : List Verdelingsuitsluiting) (op : Dag) : art1_99_verdelingVorderen e false false us op = false ∧ art1_99_verdelingVorderen e false true [] op = true := by
  simp [art1_99_verdelingVorderen, Gemeenschapssoort.titel7, (art3_178_teAllenTijde e [] true op).1]

/-- Hoe de echtgenoten een ander aandeel hebben afgesproken (art. 1:100 lid 1). -/
@[artikel "1:100" 1]
inductive Aandeelvorm where
  | huwelijkseVoorwaarden
  /-- Een overeenkomst "bij geschrift", "met het oog op de aanstaande ontbinding der gemeenschap" op deze manier. -/
  | geschriftMetOogOp (einde : Gemeenschapseinde)
  /-- Mondeling, of een geschrift zonder dat er een ontbinding aankomt. -/
  | anders
  deriving DecidableEq, Repr

/-- Art. 1:100 lid 1: telt de afspraak? Een geschrift alleen met het oog op een ontbinding "anders dan door de dood of ten gevolge van opheffing bij huwelijkse voorwaarden". -/
@[artikel "1:100" 1]
def Aandeelvorm.telt : Aandeelvorm → Bool
  | .huwelijkseVoorwaarden => true
  | .geschriftMetOogOp (.overlijden _) | .geschriftMetOogOp (.huwelijkseVoorwaarden _) => false
  | .geschriftMetOogOp _ => true
  | .anders => false

/-- Een afgesproken aandeel van de eerste echtgenoot, in procenten. -/
@[artikel "1:100" 1]
structure Aandeelafspraak where
  aandeelEerste : Nat
  vorm : Aandeelvorm
  deriving DecidableEq, Repr

/-- Art. 1:100 lid 1 en 2: het saldo per echtgenoot. Eerste paar: goederen na schulden, ieder een gelijk aandeel, tenzij een geldige afspraak anders bepaalt. Tweede paar: het tekort, ieder een gelijk deel, tenzij uit "de eisen van redelijkheid en
billijkheid, mede in verband met de aard van de schulden", een andere draagplicht volgt (`eersteDraagt`: wat de eerste dan draagt). -/
@[artikel "1:100" 1, artikel "1:100" 2]
def art1_100_verdeling (goederen schulden : Nat) (afspraak : Option Aandeelafspraak := none) (eersteDraagt : Option Nat := none) : (Nat × Nat) × (Nat × Nat) :=
  let saldo := goederen - schulden
  let tekort := schulden - goederen
  let eerste := saldo * min 100 ((afspraak.filter (·.vorm.telt)).elim 50 (·.aandeelEerste)) / 100
  let vanTekort := min tekort (eersteDraagt.getD (tekort / 2))
  ((eerste, saldo - eerste), (vanTekort, tekort - vanTekort))

/-- **Een afgesproken ongelijke verdeling van het saldo verandert niets aan het tekort**: dat blijft bij helfte, of wat redelijkheid en billijkheid eisen. -/
theorem art1_100_tekort (g s : Nat) (a : Option Aandeelafspraak) (d : Option Nat) : (art1_100_verdeling g s a d).2 = (art1_100_verdeling g s none d).2 := rfl

/-- **Tachtig-twintig kan alleen in huwelijkse voorwaarden of in een geschrift bij de scheiding**; mondeling, of op papier voor het geval van overlijden, blijft het de helft. -/
theorem art1_100_lid1_vorm (d i u : Dag) :
    let saldo (v : Aandeelvorm) := (art1_100_verdeling 100 0 (some ⟨80, v⟩)).1
    saldo .huwelijkseVoorwaarden = (80, 20) ∧ saldo (.geschriftMetOogOp (.verzoek i u)) = (80, 20) ∧ saldo .anders = (50, 50) ∧ saldo (.geschriftMetOogOp (.overlijden d)) = (50, 50) ∧
      saldo (.geschriftMetOogOp (.huwelijkseVoorwaarden d)) = (50, 50) := by
  simp [art1_100_verdeling, Aandeelvorm.telt, Option.filter]

/-- **Samen krijgen zij altijd precies het saldo**, wat er ook is afgesproken; ook wie honderdvijftig procent bedingt, krijgt niet meer dan alles. -/
theorem art1_100_lid1_samen (g s : Nat) (a : Option Aandeelafspraak) (d : Option Nat) : (art1_100_verdeling g s a d).1.1 + (art1_100_verdeling g s a d).1.2 = g - s := by
  simp only [art1_100_verdeling]
  generalize (Option.filter _ a).elim 50 (·.aandeelEerste) = p
  have h : (g - s) * min 100 p / 100 ≤ g - s := Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (Nat.min_le_left ..))
  omega

/-- **Laat de rechter de gokschulden bij wie ze maakte, dan draagt die het hele tekort**; samen dragen zij het altijd helemaal. -/
theorem art1_100_lid2_gokschuld (g s : Nat) (a : Option Aandeelafspraak) (d : Option Nat) :
    (art1_100_verdeling 0 100 none (some 100)).2 = (100, 0) ∧ (art1_100_verdeling 0 100).2 = (50, 50) ∧ (art1_100_verdeling g s a d).2.1 + (art1_100_verdeling g s a d).2.2 = s - g := by
  refine ⟨rfl, rfl, ?_⟩
  simp only [art1_100_verdeling]; omega

/-- Art. 1:100 lid 3: wat een schuldeiser na de ontbinding uit een gemeenschapsgoed kan halen. Alleen wie "bij de ontbinding van de gemeenschap schuldeiser" was, en zolang de goederen "niet verdeeld zijn". "Artikel 96, derde lid, blijft van
toepassing": voor een schuld buiten de gemeenschap hoogstens de helft van de opbrengst. -/
@[artikel "1:100" 3, artikel "1:96" 3]
def art1_100_lid3_verhaal (schuldeiserBijOntbinding alVerdeeld schuldInGemeenschap : Bool) (opbrengst schuld : Nat) : Nat :=
  if schuldeiserBijOntbinding && !alVerdeeld then (art1_96_lid3_opbrengst opbrengst schuld schuldInGemeenschap).1 else 0

/-- **Wie pas na de scheiding schuldeiser werd, of te laat komt, haalt op grond van dit lid niets uit de gemeenschap**; een oude privéschuldeiser hoogstens de helft. -/
theorem art1_100_lid3_wie (v b g : Bool) (o s : Nat) :
    art1_100_lid3_verhaal false v g o s = 0 ∧ art1_100_lid3_verhaal b true g o s = 0 ∧ art1_100_lid3_verhaal true false false o s ≤ o / 2 ∧ art1_100_lid3_verhaal true false true o s = min s o := by
  refine ⟨by simp [art1_100_lid3_verhaal], by simp [art1_100_lid3_verhaal], ?_, rfl⟩
  simp only [art1_100_lid3_verhaal, art1_96_lid3_opbrengst, Bool.not_false, Bool.and_self, ite_true, Bool.false_eq_true, ite_false]
  exact Nat.min_le_right ..

/-- Wat een echtgenoot uit de ontbonden gemeenschap wil overnemen (art. 1:101). -/
@[artikel "1:101", artikel "1:103" 3]
inductive Overneembaar where
  /-- "de te zijnen gebruike strekkende kleren en kleinodiën" -/
  | klerenEnKleinodien
  /-- "zijn beroeps- en bedrijfsmiddelen" -/
  | beroepsEnBedrijfsmiddelen
  /-- "de papieren en gedenkstukken tot zijn familie behorende" -/
  | familiepapierenEnGedenkstukken
  /-- Al het andere, ook zulke zaken van de andere echtgenoot. -/
  | ander
  deriving DecidableEq, Repr

/-- Art. 1:101: wat overnemen kost: "Na de ontbinding der gemeenschap [...] tegen de geschatte prijs". `none`: dit artikel geeft het recht niet. -/
@[artikel "1:101"]
def Overneembaar.prijs (o : Overneembaar) (ontbonden : Bool) (geschat : Nat) : Option Nat := if ontbonden && o != .ander then some geschat else none

/-- Art. 1:102: hoeveel een schuldeiser na de ontbinding van een echtgenoot kan halen voor een gemeenschapsschuld. Was hij al aansprakelijk, dan alles; anders alleen wat hij bij de verdeling kreeg, en de vordering verjaart
samen met die op de ander. -/
@[artikel "1:102"]
def art1_102_uitwinbaar (alAansprakelijk : Bool) (schuld uitVerdeling : Nat) : Nat := if alAansprakelijk then schuld else min schuld uitVerdeling

/-- **Een scheiding maakt niemand armer dan de verdeling hem gaf** door schulden van de ander. -/
theorem art1_102_begrensd (s v : Nat) : art1_102_uitwinbaar false s v ≤ v := Nat.min_le_right ..

/-- Art. 1:102, derde zin: wanneer de vordering op hem verjaart: is hij alleen door de ontbinding verbonden, "tegelijkertijd met de rechtsvordering tegen de echtgenoot, in wiens persoon" de schuld is ontstaan (`tegenAnder`). -/
@[artikel "1:102"]
def art1_102_verjaartOp (alAansprakelijk : Bool) (eigenTermijn tegenAnder : Dag) : Dag := if alAansprakelijk then eigenTermijn else tegenAnder

/-- Art. 1:102, tweede zin, slot: "onverminderd de artikelen 190, eerste lid, en 191, eerste lid, van Boek 3": kan een schuldeiser het aandeel van deze echtgenoot in de ontbonden gemeenschap uitwinnen? `geheel`: in de hele gemeenschap, en niet in
één goed. -/
@[artikel "1:102", artikel "3:190" 1, artikel "3:191" 1]
def art1_102_aandeelUitwinnen (geheel toestemmingAnder rechtsverhoudingVerzet : Bool) : Bool := art3_175_uitwinbaar (.huwelijkOfPartnerschap true) geheel toestemmingAnder rechtsverhoudingVerzet == some true

/-- **Zolang er niet is verdeeld, kan een schuldeiser het aandeel in de hele gemeenschap uitwinnen, maar niet het halve huis**, tenzij de ander dat goedvindt. Stuit hij de verjaring tegen wie de schuld maakte, dan telt dat ook tegen de
ander. -/
theorem art1_102_onverdeeld (e a : Dag) :
    art1_102_aandeelUitwinnen true false false = true ∧ art1_102_aandeelUitwinnen false false false = false ∧ art1_102_aandeelUitwinnen false true false = true ∧ art1_102_verjaartOp false e a = a ∧
      art1_102_verjaartOp true e a = e := ⟨by decide, by decide, by decide, rfl, rfl⟩

/-! ## Afstand (art. 1:103–1:108) -/

/-- De rechtbank verlengt de termijn (art. 1:106). -/
@[artikel "1:106"]
structure Termijnverlenging where
  /-- De dag van de beslissing. -/
  gegeven : Dag
  tot : Dag
  bijzondereOmstandigheden : Bool := true
  deriving DecidableEq, Repr

/-- Art. 1:106: de termijn die op `eind` afloopt, na deze verlengingen, op volgorde. Een verlenging telt alleen als de rechtbank haar geeft "voor de afloop daarvan" en "op grond van bijzondere omstandigheden"; het kan "een of meer malen". Gekozen
lezing: de beslissing zelf moet er voor de afloop zijn. Andere lezing: het is genoeg dat er voor de afloop om is verzocht. -/
@[artikel "1:106"]
def metVerlengingen (eind : Dag) (vs : List Termijnverlenging) : Dag := vs.foldl (fun e v => if v.bijzondereOmstandigheden && decide (v.gegeven ≤ e) then max e v.tot else e) eind

/-- De echtgenoot overlijdt terwijl hij nog afstand kon doen (art. 1:105 lid 1). -/
@[artikel "1:105" 1]
structure Overlijden105 where
  op : Dag
  /-- De dag waarop de erfgenaam met het overlijden bekend werd. -/
  bekend : Option Dag
  deriving DecidableEq, Repr

/-- De situatie van wie afstand van de gemeenschap wil doen. -/
@[artikel "1:104" 1, artikel "1:104" 2, artikel "1:105" 1, artikel "1:106", artikel "1:107" 1]
structure Afstand where
  einde : Gemeenschapseinde
  /-- Art. 1:104 lid 2 en 1:105: eindigde de gemeenschap door overlijden, de dag waarop de langstlevende of de erfgenaam van het overlijden hoorde. -/
  bekendMetOverlijden : Option Dag := none
  /-- Art. 1:105 lid 1, tweede geval: de echtgenoot overleed later zelf "zonder afstand te hebben gedaan", en een erfgenaam doet het. -/
  overledenZonderAfstand : Option Overlijden105 := none
  /-- Art. 1:106: verlengingen van de termijn van de echtgenoot, of van de erfgenaam van wie door zijn overlijden de gemeenschap ontbond. -/
  verlengingen : List Termijnverlenging := []
  /-- Art. 1:106: verlengingen van de nieuwe termijn van de erfgenaam bij `overledenZonderAfstand`. Die termijn is een andere, dus een verlenging voor de echtgenoot telt daarvoor niet. -/
  verlengingenErfgenaam : List Termijnverlenging := []
  ingeschreven : Dag
  /-- Art. 1:107 lid 1: zich goederen aangetrokken, weggemaakt of verduisterd; "Daden van dagelijks bestuur of tot behoud van de goederen" tellen niet. -/
  goederenAangetrokken : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:104 en 1:106: de laatste dag voor de echtgenoot, of voor de erfgenaam van wie door zijn overlijden de gemeenschap ontbond: drie maanden na de ontbinding, of na het bekend worden van het overlijden. `none`: hij weet nog niet van het
overlijden, en de termijn loopt nog niet. -/
@[artikel "1:104" 1, artikel "1:104" 2, artikel "1:105" 1, artikel "1:106"]
def Afstand.eersteTermijn (a : Afstand) : Option Dag :=
  let vanaf := match a.einde with
    | .overlijden d => a.bekendMetOverlijden.map (max d)
    | e => some e.ontbondenOp
  vanaf.map fun v => metVerlengingen (Kalender.maandenLater v 3) a.verlengingen

/-- Art. 1:104, 1:105 lid 1 en 1:106: de laatste dag voor de inschrijving. Overleed de echtgenoot binnen zijn termijn zonder afstand te doen, dan hebben zijn erfgenamen "drie maanden nadat zij met het overlijden bekend zijn geworden". `none`: de
termijn loopt nog niet. -/
@[artikel "1:104" 1, artikel "1:104" 2, artikel "1:105" 1, artikel "1:106"]
def Afstand.uiterlijk (a : Afstand) : Option Dag :=
  match a.overledenZonderAfstand with
  | some o => if a.eersteTermijn.all (decide <| o.op ≤ ·) then o.bekend.map fun b => metVerlengingen (Kalender.maandenLater (max o.op b) 3) a.verlengingenErfgenaam else a.eersteTermijn
  | none => a.eersteTermijn

/-- Art. 1:103 lid 1, 1:104 en 1:107 lid 1: is de afstand geldig? Ingeschreven "na de ontbinding" en op tijd, door iemand die zich de goederen niet heeft aangetrokken. -/
@[artikel "1:103" 1, artikel "1:104" 1, artikel "1:107" 1]
def Afstand.geldig (a : Afstand) : Bool := !a.goederenAangetrokken && decide (a.einde.ontbondenOp ≤ a.ingeschreven) && a.uiterlijk.all (decide <| a.ingeschreven ≤ ·)

/-- **De tweede zin van art. 1:104 lid 2 voegt niets toe.** Bij scheiding van tafel en bed en opheffing eindigt de termijn "drie maanden nadat het verzoek [...] is ingediend", maar volgens art. 1:99 is de gemeenschap dan al bij
dat verzoek ontbonden, zodat lid 1 dezelfde dag geeft. Voor de echtscheiding, waar het net zo gaat, zegt lid 2 niets. -/
theorem art1_104_lid2_overbodig (i u : Dag) (x : Dag) : ({ einde := .verzoek i u, ingeschreven := x } : Afstand).uiterlijk = some (Kalender.maandenLater i 3) := rfl

/-- **Afstand moet vaak al vóór de scheiding.** Wie na zijn verzoek vier maanden op de uitspraak wacht, is te laat; en wie afstand doet voordat er een verzoek is, te vroeg. -/
theorem art1_104_voorDeUitspraak :
    let a (op : Datum) : Afstand := { einde := .verzoek (Datum.nr ⟨2024, 1, 10⟩) (Datum.nr ⟨2024, 5, 10⟩), ingeschreven := op.nr }
    (a ⟨2024, 5, 10⟩).geldig = false ∧ (a ⟨2024, 4, 11⟩).geldig = false ∧ (a ⟨2024, 4, 10⟩).geldig = true ∧ (a ⟨2024, 1, 10⟩).geldig = true ∧ (a ⟨2024, 1, 9⟩).geldig = false := by decide +kernel

/-- **Overlijdt de echtgenoot in de laatste week, dan krijgen zijn erfgenamen opnieuw drie maanden**; overlijdt hij na zijn termijn, dan is het te laat. Wie nog niet weet dat zijn echtgenoot is overleden, heeft nog alle tijd. -/
theorem art1_105_nieuweTermijn :
    let a (sterft bekend : Datum) : Afstand :=
      { einde := .verzoek (Datum.nr ⟨2024, 1, 10⟩) (Datum.nr ⟨2024, 8, 1⟩), overledenZonderAfstand := some ⟨sterft.nr, some bekend.nr⟩, ingeschreven := Datum.nr ⟨2024, 6, 1⟩ }
    (a ⟨2024, 4, 5⟩ ⟨2024, 4, 5⟩).uiterlijk = some (Datum.nr ⟨2024, 7, 5⟩) ∧ (a ⟨2024, 4, 5⟩ ⟨2024, 4, 5⟩).geldig = true ∧ (a ⟨2024, 4, 11⟩ ⟨2024, 4, 11⟩).geldig = false ∧
      ({ einde := .overlijden 5, ingeschreven := 900 } : Afstand).geldig = true ∧ ({ einde := .overlijden 5, bekendMetOverlijden := some 5, ingeschreven := 900 } : Afstand).geldig = false := by decide +kernel

/-- **Ook wie op de allerlaatste dag van zijn termijn sterft, of voordat hij wist dat zijn echtgenoot dood was, geeft zijn erfgenamen nieuwe drie maanden.** Die lopen nooit vanaf een dag voor het overlijden. -/
theorem art1_105_laatsteDag :
    let maart := Datum.nr ⟨2024, 3, 1⟩
    let na (einde : Gemeenschapseinde) (o : Overlijden105) := ({ einde, overledenZonderAfstand := some o, ingeschreven := maart } : Afstand).uiterlijk
    na (.verzoek (Datum.nr ⟨2024, 1, 10⟩) 0) ⟨Datum.nr ⟨2024, 4, 10⟩, some (Datum.nr ⟨2024, 4, 12⟩)⟩ = some (Datum.nr ⟨2024, 7, 12⟩) ∧ na (.overlijden maart) ⟨maart + 1, some (maart + 1)⟩ = some (Datum.nr ⟨2024, 6, 2⟩) ∧
      na (.overlijden maart) ⟨maart + 1, some maart⟩ = some (Datum.nr ⟨2024, 6, 2⟩) ∧
      ({ einde := .overlijden maart, bekendMetOverlijden := some (maart - 1), ingeschreven := maart } : Afstand).uiterlijk = some (Datum.nr ⟨2024, 6, 1⟩) := by decide +kernel

/-- **Uitstel voor de echtgenoot is geen uitstel voor zijn erfgenamen**: kreeg hij tot 1 december en sterft hij op 1 april, dan hebben zij tot 1 juli, tenzij zij zelf verlenging krijgen. Sterft hij pas in november, dus in de verlengde termijn, dan krijgen zij
nog steeds hun eigen drie maanden. -/
theorem art1_105_106_eigenTermijn :
    let n (m d : Nat) := Datum.nr ⟨2024, m, d⟩
    let a (sterft : Dag) (erf : List Termijnverlenging) : Afstand :=
      { einde := .verzoek (n 1 10) (n 8 1), verlengingen := [⟨n 3 1, n 12 1, true⟩], overledenZonderAfstand := some ⟨sterft, some sterft⟩, verlengingenErfgenaam := erf, ingeschreven := n 6 1 }
    (a (n 4 1) []).uiterlijk = some (n 7 1) ∧ (a (n 4 1) [⟨n 6 1, n 9 1, true⟩]).uiterlijk = some (n 9 1) ∧ (a (n 11 1) []).uiterlijk = some (Datum.nr ⟨2025, 2, 1⟩) ∧
      { a (n 4 1) [] with overledenZonderAfstand := none }.uiterlijk = some (n 12 1) := by decide +kernel

/-- **De rechtbank kan de termijn meer dan eens verlengen, maar niet meer als zij al voorbij is** (gekozen lezing), en alleen om een bijzondere reden. -/
theorem art1_106_opTijd (e : Dag) :
    metVerlengingen e [⟨e, e + 30, true⟩, ⟨e + 20, e + 60, true⟩] = e + 60 ∧ metVerlengingen e [⟨e + 1, e + 60, true⟩] = e ∧ metVerlengingen e [⟨e, e + 60, false⟩] = e := by
  refine ⟨?_, ?_, ?_⟩
  · have a : max e (e + 30) = e + 30 := Nat.max_eq_right (Nat.le_add_right ..)
    have b : e + 20 ≤ e + 30 := Nat.add_le_add_left (by decide) e
    have c : max (e + 30) (e + 60) = e + 60 := Nat.max_eq_right (Nat.add_le_add_left (by decide) e)
    simp only [metVerlengingen, List.foldl_cons, List.foldl_nil, Bool.true_and, Nat.le_refl, decide_true, ite_true, a, b, c]
  · simp [metVerlengingen, Nat.not_succ_le_self]
  · simp [metVerlengingen]

/-- Hoe een bepaling zich tegen afwijken verzet (art. 1:93). -/
@[artikel "1:93"]
inductive Verzet93 where
  | geen
  | uitdrukkelijk
  | naarHaarAard
  deriving DecidableEq, Repr

/-- Art. 1:93: van deze titel mag "bij huwelijkse voorwaarden" worden afgeweken, "uitdrukkelijk of door de aard der bedingen", behalve waar een bepaling zich "uitdrukkelijk of naar hun aard" verzet. -/
@[artikel "1:93"]
def art1_93_afwijken (bijHuwelijkseVoorwaarden : Bool) (verzet : Verzet93) : Bool := bijHuwelijkseVoorwaarden && verzet == .geen

/-- Art. 1:103 lid 1: "alle daarmede strijdige overeenkomsten zijn nietig": van het recht om afstand te doen kan niemand vooraf afzien. -/
@[artikel "1:103" 1]
def art1_103_overeenkomst (strijdigMetAfstandsrecht : Bool) : Geldigheid := if strijdigMetAfstandsrecht then .nietig else .geldig

/-- **Ook in huwelijkse voorwaarden kan iemand het recht op afstand niet weggeven**: art. 1:103 lid 1 verzet zich uitdrukkelijk. Buiten huwelijkse voorwaarden kan van deze titel nooit worden afgeweken. -/
theorem art1_103_lid1_nietWegTeGeven (h : Bool) (v : Verzet93) :
    art1_103_overeenkomst true = .nietig ∧ art1_93_afwijken h .uitdrukkelijk = false ∧ art1_93_afwijken h .naarHaarAard = false ∧ art1_93_afwijken false v = false ∧ art1_93_afwijken true .geen = true := by
  cases h <;> cases v <;> decide

/-- Een geldige afstand van een echtgenoot, of van een van zijn erfgenamen. -/
@[artikel "1:103" 2, artikel "1:105" 1]
structure Afstandsdaad where
  /-- De echtgenoot zelf, of die van wie hij erfgenaam is. -/
  kant : Huwelijkspartner
  /-- Art. 1:105 lid 1: een erfgenaam doet afstand "voor hun aandeel": `deel` van de `delen` van het aandeel van de echtgenoot. -/
  deel : Nat := 1
  delen : Nat := 1
  deriving DecidableEq, Repr

/-- Art. 1:108 lid 1: van welke van deze afstanden, op volgorde van tijd, wast het deel aan? Niet van een afstand die is gedaan "nadat door de andere echtgenoot of een of meer van diens erfgenamen afstand werd gedaan". -/
@[artikel "1:108" 1]
def afstandenMetAanwas : List Afstandsdaad → List Afstandsdaad
  | [] => []
  | a :: as => a :: as.takeWhile (·.kant == a.kant)

/-- Art. 1:105 lid 1: welk deel van het aandeel van een echtgenoot deze afstanden samen zijn, als breuk (teller, noemer). -/
@[artikel "1:105" 1]
def samenAfgestaan (afstanden : List Afstandsdaad) : Nat × Nat :=
  afstanden.foldl (fun (t, n) a => (t * max 1 a.delen + min a.deel a.delen * n, n * max 1 a.delen)) (0, 1)

/-- Art. 1:103 lid 2, 1:105 lid 1 en 1:108 lid 1: hoe het saldo van de gemeenschap na deze afstanden, op volgorde van tijd, is verdeeld: eerst de eerste echtgenoot (met zijn erfgenamen), dan de tweede. Het deel van art. 1:100 "waarvan afstand wordt
gedaan, wast aan bij het deel van de andere echtgenoot", ook als dat deel volgens de huwelijkse voorwaarden geen helft is. De afstanden aan een kant zijn eerst
opgeteld en dan pas afgerond in hele centen. -/
@[artikel "1:103" 2, artikel "1:105" 1, artikel "1:108" 1, artikel "1:100" 1]
def art1_103_aanwas (goederen schulden : Nat) (afstanden : List Afstandsdaad) (afspraak : Option Aandeelafspraak := none) : Nat × Nat :=
  let (eerste, tweede) := (art1_100_verdeling goederen schulden afspraak).1
  let weg (k : Huwelijkspartner) (eigen : Nat) :=
    let deel := samenAfgestaan ((afstandenMetAanwas afstanden).filter (·.kant == k))
    min eigen (eigen * deel.1 / deel.2)
  (eerste - weg .eerste eerste + weg .tweede tweede, tweede - weg .tweede tweede + weg .eerste eerste)

/-- **Wie afstand doet, houdt niets, en de ander krijgt alles, wat er ook over de aandelen is afgesproken.** Doet een van twee erfgenamen het, dan gaat de helft van dat aandeel over: bij 400 een kwart, en bij een aandeel van 80 procent 160. Doen
zij het allebei, dan alles, bij elk saldo; ook drie erfgenamen met ieder een derde, of met een half en twee keer een kwart, laten geen cent achter. -/
theorem art1_103_lid2_alles (g s : Nat) (a : Option Aandeelafspraak) :
    art1_103_aanwas g s [{ kant := .eerste }] a = (0, g - s) ∧ art1_103_aanwas g s [{ kant := .tweede }] a = (g - s, 0) ∧ art1_103_aanwas g s [] a = (art1_100_verdeling g s a).1 ∧
      art1_103_aanwas 400 0 [⟨.eerste, 1, 2⟩] = (100, 300) ∧ art1_103_aanwas 400 0 [⟨.eerste, 1, 2⟩] (some ⟨80, .huwelijkseVoorwaarden⟩) = (160, 240) ∧ art1_103_aanwas 400 0 [⟨.eerste, 1, 2⟩, ⟨.eerste, 1, 2⟩] = (0, 400) ∧
      art1_103_aanwas g s [⟨.eerste, 1, 2⟩, ⟨.eerste, 1, 2⟩] a = (0, g - s) ∧ art1_103_aanwas g s [⟨.eerste, 1, 3⟩, ⟨.eerste, 1, 3⟩, ⟨.eerste, 1, 3⟩] a = (0, g - s) ∧
      art1_103_aanwas g s [⟨.tweede, 1, 2⟩, ⟨.tweede, 1, 4⟩, ⟨.tweede, 1, 4⟩] a = (g - s, 0) := by
  have h := art1_100_lid1_samen g s a none
  refine ⟨?_, ?_, by simp [art1_103_aanwas, afstandenMetAanwas, samenAfgestaan], by decide, by decide, by decide, ?_, ?_, ?_⟩ <;>
    simp only [art1_103_aanwas, afstandenMetAanwas, samenAfgestaan] <;> generalize art1_100_verdeling g s a = v at h ⊢ <;> rcases v with ⟨⟨x, y⟩, z⟩ <;> simp at h ⊢ <;> omega

/-- Wie de aanspraak op zijn bed en kleren uitoefent (art. 1:105 lid 2). -/
@[artikel "1:105" 2]
inductive Aanspraakhouder where
  | echtgenoot
  | erfgenaam
  /-- Iemand aan wie hij de aanspraak wil overdragen. -/
  | verkrijger
  deriving DecidableEq, Repr

/-- Wat iemand na afstand uit de gemeenschap terug wil (art. 1:103 lid 3). -/
@[artikel "1:103" 3]
inductive Terugvorderbaar where
  /-- "zijn bed met bijbehorend beddegoed" -/
  | bedEnBeddegoed
  /-- Kleren; `persoonlijkNodig`: "die hij voor zijn persoonlijk gebruik nodig heeft". -/
  | kleren (persoonlijkNodig : Bool)
  | ander
  deriving DecidableEq, Repr

/-- Art. 1:103 lid 3, eerste zin, 1:105 lid 2 en 1:108 lid 1: kan hij het terugvorderen? Alleen de echtgenoot zelf: de aanspraak "kan niet worden overgedragen en gaat ook niet over op zijn erfgenamen". Deed de ander al eerder afstand, dan geldt lid 3
niet. -/
@[artikel "1:103" 3, artikel "1:105" 2, artikel "1:108" 1]
def Terugvorderbaar.mag (t : Terugvorderbaar) (wie : Aanspraakhouder) (anderDeedAlAfstand : Bool) : Bool :=
  wie == .echtgenoot && !anderDeedAlAfstand && match t with
    | .bedEnBeddegoed => true
    | .kleren nodig => nodig
    | .ander => false

/-- Art. 1:103 lid 3, tweede zin, en 1:108 lid 1: wat hij na afstand nog kan overnemen: alleen "de papieren en gedenkstukken, tot zijn familie behorende, tegen de geschatte prijs", zoals bij art. 1:101. -/
@[artikel "1:103" 3, artikel "1:108" 1, artikel "1:101"]
def art1_103_overnameprijs (o : Overneembaar) (anderDeedAlAfstand : Bool) (geschat : Nat) : Option Nat :=
  if o == .familiepapierenEnGedenkstukken && !anderDeedAlAfstand then o.prijs true geschat else none

/-- **Wie afstand deed, houdt zijn bed, maar niet het gereedschap van zijn bedrijf**, dat hij anders volgens art. 1:101 had kunnen overnemen. Zijn erfgenaam krijgt het bed niet, en als tweede afstand doen geeft geen van deze rechten. Tijdens het
huwelijk kan niemand iets overnemen. -/
theorem art1_103_lid3_bed (o : Overneembaar) (t : Terugvorderbaar) (p : Nat) (b : Bool) :
    Terugvorderbaar.bedEnBeddegoed.mag .echtgenoot false = true ∧ Terugvorderbaar.bedEnBeddegoed.mag .erfgenaam b = false ∧ t.mag .verkrijger b = false ∧ t.mag .echtgenoot true = false ∧
      (Terugvorderbaar.kleren false).mag .echtgenoot false = false ∧ Terugvorderbaar.ander.mag .echtgenoot false = false ∧ Overneembaar.beroepsEnBedrijfsmiddelen.prijs true p = some p ∧ art1_103_overnameprijs .beroepsEnBedrijfsmiddelen b p = none ∧
      art1_103_overnameprijs .familiepapierenEnGedenkstukken false p = some p ∧ art1_103_overnameprijs o true p = none ∧ o.prijs false p = none ∧ Overneembaar.ander.prijs true p = none := by
  cases o <;> cases t <;> cases b <;> simp [Terugvorderbaar.mag, Overneembaar.prijs, art1_103_overnameprijs]

/-- Waardoor wie afstand deed, zijn bescherming tegen schulden verliest. -/
@[artikel "1:107" 2, artikel "1:108" 2]
structure Beschermingsverlies where
  /-- Art. 1:107 lid 2: "na gedane afstand" goederen weggemaakt of verduisterd. -/
  naAfstandWeggemaakt : Bool := false
  /-- Art. 1:108 lid 2: hij moest vereffenen en was "tot het afleggen van de rekening en verantwoording" aangemaand. -/
  aangemaandTotRekening : Bool := false
  /-- Hij bleef daarmee in gebreke. -/
  inGebreke : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:107 lid 2 en 1:108 lid 2: verliest hij "de bevoegdheid artikel 103 lid 4 van dit boek in te roepen"? -/
@[artikel "1:107" 2, artikel "1:108" 2]
def Beschermingsverlies.verloren (v : Beschermingsverlies) : Bool := v.naAfstandWeggemaakt || (v.aangemaandTotRekening && v.inGebreke)

/-- Art. 1:103 lid 4 en 5: blijft wie afstand deed aansprakelijk voor een gemeenschapsschuld? Voor een schuld waarvoor hij dat voor de ontbinding al was, en voor elke andere als hij zijn bescherming verliest. -/
@[artikel "1:103" 4, artikel "1:103" 5]
def art1_103_nogAansprakelijk (wasAlAansprakelijk : Bool) (v : Beschermingsverlies) : Bool := wasAlAansprakelijk || v.verloren

/-- Art. 1:103 lid 4, 5 en 6: hoeveel van een gemeenschapsschuld hij uiteindelijk zelf draagt. Van een schuld waarvoor hij niet aansprakelijk was, is hij ook "van [...] de draagplicht" ontheven; was alleen hij aansprakelijk, dan draagt hij haar
helemaal, en waren zij het allebei, dan voor de helft. Verliest hij zijn bescherming, dan draagt hij ook van de eerste de helft (art. 1:100 lid 2). -/
@[artikel "1:103" 4, artikel "1:103" 5, artikel "1:103" 6]
def art1_103_draagt (schuld : Nat) (wasAansprakelijk anderWasAansprakelijk : Bool) (v : Beschermingsverlies) : Nat :=
  if wasAansprakelijk then (if anderWasAansprakelijk then schuld / 2 else schuld) else if v.verloren then schuld / 2 else 0

/-- **Alleen een vereffenaar die na een aanmaning nog steeds geen rekening aflegt, verliest zijn bescherming**; zonder aanmaning niet. -/
theorem art1_108_lid2_aanmaning (s : Nat) (v : Beschermingsverlies) (h : v.naAfstandWeggemaakt = false) :
    art1_103_nogAansprakelijk false { v with aangemaandTotRekening := false } = false ∧ art1_103_nogAansprakelijk false { v with aangemaandTotRekening := true, inGebreke := true } = true ∧
      art1_103_draagt s false true { v with aangemaandTotRekening := false } = 0 ∧ art1_103_nogAansprakelijk false { v with naAfstandWeggemaakt := true } = true ∧
      art1_103_draagt s false true { v with naAfstandWeggemaakt := true } = (art1_100_verdeling 0 s).2.1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [art1_103_nogAansprakelijk, art1_103_draagt, Beschermingsverlies.verloren, h, art1_100_verdeling]
  omega

/-- De echtgenoot die afstand deed, of de andere. -/
@[artikel "1:103" 5, artikel "1:103" 6]
inductive Afstandsrol where
  | deedAfstand
  | andere
  deriving DecidableEq, Repr

/-- Art. 1:103 lid 5 en 6: wat de `betaler` op de ander kan verhalen. Waren beiden "voor het geheel aansprakelijk", dan elk alles boven de helft. Was de andere echtgenoot niet aansprakelijk, dan heeft die voor alles verhaal op wie afstand deed.
Voor zijn eigen schuld heeft niemand verhaal. Verloor wie afstand deed zijn bescherming (art. 1:107 lid 2 en 1:108 lid 2), dan is hij ook voor de schuld van de ander aansprakelijk en draagt hij de helft (`art1_103_draagt`); dan geldt hetzelfde als wanneer
beiden aansprakelijk waren. -/
@[artikel "1:103" 5, artikel "1:103" 6, artikel "1:107" 2, artikel "1:108" 2]
def art1_103_verhaal (betaald schuld : Nat) (betaler : Afstandsrol) (afstanddoenerAansprakelijk andereAansprakelijk : Bool) (v : Beschermingsverlies := {}) : Nat :=
  if art1_103_nogAansprakelijk afstanddoenerAansprakelijk v && andereAansprakelijk then betaald - schuld / 2
  else if betaler == .andere && !andereAansprakelijk then betaald else 0

/-- **Wie afstand deed en zijn eigen schuld betaalt, krijgt niets terug; betaalt de ander die schuld, dan krijgt die alles terug.** Na het verhaal draagt wie afstand deed precies zijn deel (behoudens de afronding bij een oneven bedrag),
ook van een schuld van de ander als hij goederen wegmaakte en zijn bescherming verloor. -/
theorem art1_103_verhaal_eigenSchuld (s : Nat) (v w : Beschermingsverlies) (hw : w.verloren = true) (r : Afstandsrol) :
    art1_103_verhaal s s .deedAfstand true false = 0 ∧ art1_103_verhaal s s .andere true false = s ∧ art1_103_verhaal s s .andere false true = 0 ∧
      art1_103_verhaal s s .deedAfstand true false v + art1_103_draagt s true false v = s ∧ art1_103_verhaal s s r true true v + art1_103_draagt s true true v = s ∧
      art1_103_verhaal s s r false true w + art1_103_draagt s false true w = s := by
  refine ⟨rfl, rfl, rfl, by simp [art1_103_verhaal, art1_103_draagt], ?_, ?_⟩ <;>
    simp [art1_103_verhaal, art1_103_draagt, art1_103_nogAansprakelijk, hw] <;> omega

/-- Art. 1:108 lid 1: doen beiden afstand, dan moeten zij die tot de gemeenschap zijn gerechtigd haar vereffenen, zoveel mogelijk volgens Boek 4 (titel 6, afdeling 3). -/
@[artikel "1:108" 1]
def art1_108_vereffenen (eenAfstand anderAfstand : Bool) : Bool := eenAfstand && anderAfstand

/-- **Doet maar één van beiden afstand, dan hoeft er niets te worden vereffend: de ander heeft dan alles.** Doen zij het allebei, dan moet er wel worden vereffend, maar **de tweede afstand en wat daarna
komt, verandert niets aan de verdeling**: wie als eerste afstand deed, krijgt zijn deel niet terug. -/
theorem art1_108_eenOfBeide (g s : Nat) (a : Option Aandeelafspraak) (een ander : Afstandsdaad) (h : een.kant ≠ ander.kant) (later : List Afstandsdaad) :
    art1_108_vereffenen true false = false ∧ (art1_103_aanwas g s [{ kant := .eerste }] a).1 = 0 ∧ art1_108_vereffenen true true = true ∧ art1_103_aanwas g s (een :: ander :: later) a = art1_103_aanwas g s [een] a ∧
      art1_103_aanwas 400 0 [{ kant := .eerste }, { kant := .tweede }] = (0, 400) := by
  refine ⟨rfl, by rw [(art1_103_lid2_alles g s a).1], rfl, ?_, by decide⟩
  simp [art1_103_aanwas, afstandenMetAanwas, List.takeWhile, beq_eq_false_iff_ne.2 (Ne.symm h)]

/-! ## Opheffing (art. 1:109–1:113) -/

/-- Art. 1:109: waarom een echtgenoot opheffing van de gemeenschap kan vragen. -/
@[artikel "1:109"]
inductive Opheffingsgrond where
  | lichtvaardigSchulden
  | verspilling
  | tegenBestuurVanAnder
  | weigertInlichtingen
  deriving DecidableEq, Repr

/-- Art. 1:109 en 1:110: het verzoek kan bij elk van de gronden, met bewarende maatregelen uit het Wetboek van Burgerlijke Rechtsvordering. -/
@[artikel "1:109", artikel "1:110"]
def art1_109_kan (gronden : List Opheffingsgrond) : Bool := !gronden.isEmpty

vereist WetboekVanBurgerlijkeRechtsvordering art "768" voor art1_109_kan omdat "art. 1:110: bewarende maatregelen"

/-- In welk geding een echtgenoot wordt aangesproken omdat hij de gemeenschap of het te verrekenen vermogen benadeelde. Art. 1:164 geldt ook na een geregistreerd partnerschap (art. 1:80d lid 2 en 1:80e lid 1). -/
@[artikel "1:111" 1, artikel "1:139" 2, artikel "1:164" 1, artikel "1:174" 1]
inductive Benadelingsgeding where
  /-- Art. 1:111: opheffing van de gemeenschap; `toegewezen`: "tegen wie het verzoek is toegewezen". -/
  | opheffingGemeenschap (toegewezen : Bool)
  /-- Art. 1:139 lid 2: opheffing van de plicht tot verrekening. Daar is genoeg dat "het verzoek zich richt" tegen hem. -/
  | opheffingVerrekening
  /-- Art. 1:164: echtscheiding, met de dag waarop de beschikking is ingeschreven. -/
  | echtscheiding (ingeschreven : Option Dag)
  /-- Art. 1:174: scheiding van tafel en bed, met de dag waarop de beschikking is ingeschreven. -/
  | tafelEnBed (ingeschreven : Option Dag)
  deriving DecidableEq, Repr

/-- Waarmee hij benadeelde. -/
@[artikel "1:111" 1, artikel "1:139" 2, artikel "1:164" 1, artikel "1:174" 1]
inductive Benadelingswijze where
  | lichtvaardigeSchulden
  /-- Van goederen der gemeenschap, of bij art. 1:139 van te verrekenen goederen. -/
  | verspilling
  /-- "een rechtshandeling als bedoeld in artikel 88". -/
  | handeling88 (h : Handeling88) (plicht : Option Handelingsplicht) (toestemming : Toestemming88)
  /-- Iets anders, zoals een belegging die tegenvalt. -/
  | anders
  deriving DecidableEq, Repr

/-- Art. 1:111 lid 1, 1:139 lid 2, 1:164 lid 1 en 1:174 lid 1: telt deze handeling? Een handeling van art. 1:88 alleen "zonder de vereiste toestemming of beslissing van de rechtbank". -/
@[artikel "1:111" 1, artikel "1:139" 2, artikel "1:164" 1, artikel "1:174" 1, artikel "1:88" 1, artikel "1:88" 6]
def Benadelingswijze.telt : Benadelingswijze → Bool
  | .lichtvaardigeSchulden | .verspilling => true
  | .handeling88 h plicht t => h.toestemmingNodig .gehuwd plicht && !t.inOrde
  | .anders => false

/-- Een benadeling, tussen echtgenoten. -/
@[artikel "1:111" 1, artikel "1:139" 2, artikel "1:164" 1, artikel "1:174" 1]
structure Benadeling where
  geding : Benadelingsgeding
  /-- De aanvang van het geding: de dag waarop het verzoek is ingediend. -/
  aanvang : Dag
  handeling : Benadelingswijze
  gedaan : Dag
  /-- Hij is degene tegen wie het verzoek is gericht. Bij art. 1:164 en 1:174 maakt dat niet uit: daar gaat het om "één van hen". -/
  isVerweerder : Bool := true
  /-- "de aangerichte schade". -/
  schade : Nat
  deriving DecidableEq, Repr

/-- Art. 1:111 lid 1, 1:139 lid 2, 1:164 lid 1 en 1:174 lid 1: is hij op deze dag, gelet op het geding, al gehouden te vergoeden? Bij een echtscheiding en een scheiding van tafel en bed pas "na de inschrijving van de beschikking". -/
@[artikel "1:111" 1, artikel "1:139" 2, artikel "1:164" 1, artikel "1:174" 1]
def Benadeling.gehouden (b : Benadeling) (op : Dag) : Bool := match b.geding with
  | .opheffingGemeenschap toegewezen => toegewezen && b.isVerweerder
  | .opheffingVerrekening => b.isVerweerder
  | .echtscheiding i | .tafelEnBed i => i.any (· ≤ op)

/-- Art. 1:111 lid 2, 1:164 lid 2 en 1:174 lid 2: tot en met welke dag de vordering kan worden ingesteld: drie jaar, bij opheffing nadat het verzoek is ingediend, bij de andere na de inschrijving. Art. 1:139 noemt geen termijn. -/
@[artikel "1:111" 2, artikel "1:164" 2, artikel "1:174" 2]
def Benadeling.uiterlijk (b : Benadeling) : Option Dag := match b.geding with
  | .opheffingGemeenschap _ => some (Kalender.jarenLater b.aanvang 3)
  | .opheffingVerrekening => none
  | .echtscheiding i | .tafelEnBed i => i.map (Kalender.jarenLater · 3)

/-- Art. 1:111, 1:139 lid 2, 1:164 en 1:174: wat hij moet vergoeden als dat op dag `op` wordt gevorderd: de schade, als de handeling "na de aanvang van het geding of binnen zes maanden daarvóór" is verricht, teruggerekend vanaf het geding. -/
@[artikel "1:111" 1, artikel "1:111" 2, artikel "1:139" 2, artikel "1:164" 1, artikel "1:164" 2, artikel "1:174" 1, artikel "1:174" 2]
def Benadeling.vergoeding (b : Benadeling) (op : Dag) : Nat :=
  if b.gehouden op && b.handeling.telt && decide (Kalender.maandenEerder b.aanvang 6 ≤ b.gedaan) && b.uiterlijk.all (op ≤ ·) then b.schade else 0

/-- Aan wie de vergoeding toekomt. -/
@[artikel "1:111" 1, artikel "1:139" 2, artikel "1:164" 1, artikel "1:174" 1]
inductive Vergoedingsgerechtigde where
  | gemeenschap
  | andereEchtgenoot
  deriving DecidableEq, Repr

/-- Aan wie hij vergoedt. Art. 1:139 lid 2 noemt niemand; het gaat daar om te verrekenen vermogen, dus het is de ander, met wie hij moet verrekenen. -/
@[artikel "1:111" 1, artikel "1:139" 2, artikel "1:164" 1, artikel "1:174" 1]
def Benadelingsgeding.vergoedenAan : Benadelingsgeding → Vergoedingsgerechtigde
  | .opheffingVerrekening => .andereEchtgenoot
  | _ => .gemeenschap

/-- **Wordt een verzoek om opheffing van de gemeenschap afgewezen, dan hoeft de verspiller niets te vergoeden; bij opheffing van een verrekenbeding maakt de toewijzing niet uit.** Bij een geding van 31 augustus 2023 telt wat op 28 februari is
gedaan nog mee, en wat op 27 februari is gedaan niet. -/
theorem art1_111_toegewezen :
    let b (g : Benadelingsgeding) (gedaan : Datum) : Benadeling := { geding := g, aanvang := Datum.nr ⟨2023, 8, 31⟩, handeling := .verspilling, gedaan := gedaan.nr, schade := 100 }
    let op := Datum.nr ⟨2024, 2, 9⟩
    (b (.opheffingGemeenschap false) ⟨2023, 9, 1⟩).vergoeding op = 0 ∧ (b (.opheffingGemeenschap true) ⟨2023, 2, 28⟩).vergoeding op = 100 ∧ (b (.opheffingGemeenschap true) ⟨2023, 2, 27⟩).vergoeding op = 0 ∧
      (b .opheffingVerrekening ⟨2023, 2, 28⟩).vergoeding op = 100 ∧ { b (.opheffingGemeenschap true) ⟨2023, 9, 1⟩ with isVerweerder := false }.vergoeding op = 0 ∧
      { b .opheffingVerrekening ⟨2023, 9, 1⟩ with isVerweerder := false }.vergoeding op = 0 := by decide +kernel

/-- **Trekt een van beiden het verzoek om echtscheiding in, dan is er op grond van art. 1:164 niets te vergoeden**, hoeveel er ook is verspild; pas na de inschrijving van de beschikking. Dat geldt voor allebei, ook voor wie zelf om de scheiding vroeg.
Bij scheiding van tafel en bed is het hetzelfde. -/
theorem art1_164_ingeschreven (b : Benadeling) (i op : Dag) (v : Bool) (h : op < i) :
    ({ b with geding := .echtscheiding none }.vergoeding op = 0 ∧ { b with geding := .echtscheiding (some i) }.vergoeding op = 0 ∧ { b with geding := .tafelEnBed none }.vergoeding op = 0 ∧ { b with geding := .tafelEnBed (some i) }.vergoeding op = 0) ∧
      { b with geding := .echtscheiding (some i), isVerweerder := v }.gehouden i = true ∧ { b with geding := .tafelEnBed (some i), isVerweerder := v }.gehouden i = true := by
  simp [Benadeling.vergoeding, Benadeling.gehouden, Nat.not_le.2 h]

/-- **Wie het huis zonder toestemming voor de volle prijs verkoopt, hoeft niets te vergoeden**, want er is geen schade; en met toestemming of bij pech met beleggen is er geen benadeling in de zin van de wet. -/
theorem art1_111_schade (b : Benadeling) (op : Dag) :
    let huis (t : Toestemming88) : Benadelingswijze := .handeling88 (.woningOfInboedel true) none t
    { b with schade := 0 }.vergoeding op = 0 ∧ { b with handeling := .anders }.vergoeding op = 0 ∧ { b with handeling := huis { gegeven := true } }.vergoeding op = 0 ∧ { b with handeling := huis { rechtbank := some true } }.vergoeding op = 0 ∧
      { b with handeling := huis {} }.vergoeding op = { b with handeling := .verspilling }.vergoeding op := by
  have e : ([{ gegeven := true }, { rechtbank := some true }, {}] : List Toestemming88).map (fun t => (Benadelingswijze.handeling88 (.woningOfInboedel true) none t).telt) = [false, false, true] := by decide
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at e
  refine ⟨by simp [Benadeling.vergoeding], by simp [Benadeling.vergoeding, Benadelingswijze.telt], by simp [Benadeling.vergoeding, e.1], by simp [Benadeling.vergoeding, e.2.1], ?_⟩
  simp only [Benadeling.vergoeding, e.2.2]
  rfl

/-- **Bij opheffing lopen de drie jaar vanaf het verzoek, bij een echtscheiding pas vanaf de inschrijving**: na een verzoek van 10 januari 2024 en een inschrijving op 1 augustus 2024 scheelt dat bijna zeven maanden. De laatste dag telt mee. -/
theorem art1_111_lid2_vanaf :
    let b (g : Benadelingsgeding) : Benadeling := { geding := g, aanvang := Datum.nr ⟨2024, 1, 10⟩, handeling := .lichtvaardigeSchulden, gedaan := Datum.nr ⟨2024, 1, 11⟩, schade := 100 }
    let i := some (Datum.nr ⟨2024, 8, 1⟩)
    (b (.opheffingGemeenschap true)).vergoeding (Datum.nr ⟨2027, 1, 10⟩) = 100 ∧ (b (.opheffingGemeenschap true)).vergoeding (Datum.nr ⟨2027, 1, 11⟩) = 0 ∧ (b (.echtscheiding i)).vergoeding (Datum.nr ⟨2027, 8, 1⟩) = 100 ∧
      (b (.echtscheiding i)).vergoeding (Datum.nr ⟨2027, 8, 2⟩) = 0 ∧ (b (.tafelEnBed i)).vergoeding (Datum.nr ⟨2027, 8, 1⟩) = 100 ∧ (b (.tafelEnBed i)).vergoeding (Datum.nr ⟨2027, 8, 2⟩) = 0 ∧
      (b .opheffingVerrekening).vergoeding (Datum.nr ⟨2034, 8, 1⟩) = 100 ∧ ([.echtscheiding i, .opheffingVerrekening] : List Benadelingsgeding).map (·.vergoedenAan) = [.gemeenschap, .andereEchtgenoot] := by decide +kernel

/-- Art. 1:113: na opheffing kan er alleen met huwelijkse voorwaarden weer een gemeenschap komen. -/
@[artikel "1:113"]
def art1_113_opnieuw (bijHuwelijkseVoorwaarden : Bool) : Bool := bijHuwelijkseVoorwaarden

/-- **Een opgeheven gemeenschap komt niet vanzelf terug, ook niet als de reden voor de opheffing weg is**: daarvoor zijn huwelijkse voorwaarden nodig. -/
theorem art1_113_nietVanzelf (t i u d : Dag) (h : i ≤ d) : art1_94_lid1_bestaat t false (some (.verzoek i u)) d = false ∧ art1_113_opnieuw false = false ∧ art1_113_opnieuw true = true := by
  simp [art1_94_lid1_bestaat, Gemeenschapseinde.ontbondenOp, Nat.not_lt.2 h, art1_113_opnieuw]

end Wetgeving.BurgerlijkWetboek
