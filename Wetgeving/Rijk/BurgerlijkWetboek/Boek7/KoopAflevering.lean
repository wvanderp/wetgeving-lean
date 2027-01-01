import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.OpenbareRegisters
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Consumenteninformatie
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Ontbinding
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.HuurGebreken
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Overeenkomsten

/-!
# Burgerlijk Wetboek Boek 7, titel 1, afdeling 2: aflevering, risico, kosten en lasten (art. 7:9–7:16, 7:45 en 7:46)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Bedragen in centen. Op de dertig dagen van art. 7:9 lid 4 is Verordening (EEG, Euratom) nr. 1182/71 van toepassing. Die is nog niet uitgewerkt; `verschuif` geeft de dag die zij aanwijst, en is standaard de dag zelf.
Of de zaak goed is, staat in `Conformiteit.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Afleveren (art. 7:9) -/

/-- Art. 7:9 lid 2 en 3: wat afleveren is: de zaak in het bezit van de koper stellen, of bij eigendomsvoorbehoud alleen in zijn macht. -/
@[artikel "7:9" 2, artikel "7:9" 3]
def art7_9_aflevering (eigendomsvoorbehoud : Bool) : Levering := if eigendomsvoorbehoud then .machtsverschaffing else .bezitsverschaffing

/-- **Wie een roerende zaak aflevert, levert haar ook goederenrechtelijk**: de aflevering van art. 7:9 is precies de levering van art. 3:90 en 3:91. Bij een huis niet: de sleutel is aflevering, de akte is levering. -/
theorem art7_9_alsLevering (o : Object) (v : Bool) (h : art3_3_onroerend o = false) : (Goed.zaak o false).levering { voorwaarde := art3_92_vermoedeVoorwaarde v true false } = [art7_9_aflevering v] ∧ (voorbeeldGrond.levering {}).contains (art7_9_aflevering v) = false := by
  exact ⟨by cases v <;> simp [Goed.levering, art7_9_aflevering, art3_92_vermoedeVoorwaarde, h], by cases v <;> decide⟩

/-- Wat de verkoper heeft gedaan (art. 7:9 lid 1). -/
@[artikel "7:9" 1]
structure Verkopersprestatie where
  eigendomOvergedragen : Bool := true
  afgeleverd : Bool := true
  /-- Met toebehoren, titelbewijzen en bescheiden inbegrepen. -/
  metToebehoren : Bool := true
  /-- De verkoper houdt een document omdat hij er zelf belang bij heeft. -/
  documentGehouden : Bool := false
  /-- De koper vroeg op eigen kosten om een afschrift of uittreksel; `some`: of hij dat kreeg. -/
  afschrift : Option Bool := none
  deriving DecidableEq, Repr

/-- Art. 7:9 lid 1: is de verkoper zijn hoofdplicht nagekomen? -/
@[artikel "7:9" 1]
def Verkopersprestatie.voldoet (p : Verkopersprestatie) : Bool := p.eigendomOvergedragen && p.afgeleverd && p.metToebehoren && (!p.documentGehouden || p.afschrift.all id)

/-- **Een auto zonder kentekenpapieren is niet compleet geleverd.** Een document dat de verkoper zelf nodig heeft, mag hij houden, maar dan geeft hij op verzoek een kopie. -/
theorem art7_9_papieren : ({} : Verkopersprestatie).voldoet = true ∧ ({ metToebehoren := false } : Verkopersprestatie).voldoet = false ∧ ({ eigendomOvergedragen := false } : Verkopersprestatie).voldoet = false ∧ ({ afgeleverd := false } : Verkopersprestatie).voldoet = false ∧
    ({ documentGehouden := true } : Verkopersprestatie).voldoet = true ∧ ({ documentGehouden := true, afschrift := some false } : Verkopersprestatie).voldoet = false ∧ ({ documentGehouden := true, afschrift := some true } : Verkopersprestatie).voldoet = true := by decide

/-- Art. 7:9 lid 4: de laatste dag om bij een consumentenkoop af te leveren: de afgesproken dag, of dertig dagen na het sluiten. -/
@[artikel "7:9" 4]
def art7_9_lid4_uiterlijk (gesloten : Dag) (afgesproken : Option Dag) (verschuif : Dag → Dag := id) : Dag := afgesproken.getD (verschuif (gesloten + 30))

/-- Art. 7:9 lid 4, eerste zin: de dag waarop de verkoper bij een consumentenkoop moet leveren: "onverwijld en in ieder geval binnen dertig dagen". `onverwijld`: de eerste dag waarop hij zonder onnodig wachten kan leveren (oordeel). Leeskeuze: een afgesproken termijn vervangt ook "onverwijld". Voor het verzuim
van art. 7:19a telt alleen de uiterste dag, `art7_9_lid4_uiterlijk`: dat artikel noemt de "gestelde of overeengekomen termijn". -/
@[artikel "7:9" 4]
def art7_9_lid4_leverdag (gesloten onverwijld : Dag) (afgesproken : Option Dag) (verschuif : Dag → Dag := id) : Dag := afgesproken.getD (min onverwijld (art7_9_lid4_uiterlijk gesloten none verschuif))

/-- **Ligt de bestelling klaar, dan mag de winkel haar niet dertig dagen laten liggen, en lukt het pas na veertig dagen, dan is dat te laat.** Spraken partijen een dag af, dan geldt die. -/
theorem art7_9_lid4_onverwijld (d a o : Dag) : art7_9_lid4_leverdag d (d + 2) none = d + 2 ∧ art7_9_lid4_leverdag d (d + 40) none = d + 30 ∧ art7_9_lid4_leverdag d o (some a) = a ∧ art7_9_lid4_leverdag d o none ≤ art7_9_lid4_uiterlijk d none ∧ art7_9_lid4_leverdag d (d + 40) none (· + 1) = d + 31 := by
  refine ⟨?_, ?_, rfl, Nat.min_le_right _ _, ?_⟩ <;> simp [art7_9_lid4_leverdag, art7_9_lid4_uiterlijk] <;> omega

/-- Art. 7:9 lid 5, 7:11 lid 3 en 7:19a lid 4: wie kan de consument aanspreken op de aflevering? Ook de bedrijfsmatige tussenpersoon die namens of voor rekening van de verkoper optrad, zoals in art. 6:230g lid 3. -/
@[artikel "7:9" 5, artikel "7:11" 3, artikel "7:19a" 4]
def koopTussenpersoonAanspreekbaar (inBedrijf namensOfVoorRekeningVerkoper : Bool) : Bool := (art6_230g_aanspreekbaar inBedrijf namensOfVoorRekeningVerkoper).contains "tussenpersoon"

/-- **Zonder afspraak heeft de webwinkel dertig dagen, en ook het platform dat namens hem verkocht, is aan te spreken.** Besteld op 2 maart 2026: uiterlijk 1 april. Een platform dat alleen advertenties toont, niet. -/
theorem art7_9_webwinkel (d a : Dag) : art7_9_lid4_uiterlijk (Datum.nr ⟨2026, 3, 2⟩) none = Datum.nr ⟨2026, 4, 1⟩ ∧ art7_9_lid4_uiterlijk d (some a) = a ∧ koopTussenpersoonAanspreekbaar true true = true ∧ koopTussenpersoonAanspreekbaar true false = false ∧ koopTussenpersoonAanspreekbaar false true = false :=
  ⟨by decide +kernel, rfl, by decide, by decide, by decide⟩

/-! ## Wie draagt het risico (art. 7:10, 7:11 en 7:46) -/

/-- Hoe de zaak bij een consument wordt bezorgd (art. 7:11). -/
@[artikel "7:11" 1, artikel "7:11" 2]
structure Bezorgkoop where
  /-- Lid 1: de dag waarop de koper, of een door hem aangewezen derde die niet de vervoerder is, de zaak ontving. -/
  ontvangen : Option Dag := none
  /-- Lid 2: de dag waarop een vervoerder haar kreeg die de koper aanwees en die de verkoper niet zelf aanbood. -/
  eigenVervoerder : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 7:11 lid 1 en 2: vanaf wanneer draagt de consument het risico? -/
@[artikel "7:11" 1, artikel "7:11" 2]
def Bezorgkoop.risicoVanaf (b : Bezorgkoop) : Option Dag := eerste b.eigenVervoerder b.ontvangen

/-- De feiten die het risico bepalen (art. 7:10, 7:11 en 7:46). -/
@[artikel "7:10" 1, artikel "7:10" 2, artikel "7:10" 3, artikel "7:46"]
structure Koopverloop where
  afgeleverd : Option Dag := none
  /-- Art. 7:11: een consumentenkoop met bezorging; dan telt dit in plaats van de aflevering. -/
  bezorging : Option Bezorgkoop := none
  /-- Lid 2: de dag waarop de koper in verzuim kwam met een handeling voor de aflevering. -/
  koperInVerzuim : Option Dag := none
  /-- Lid 2: bij zaken die naar de soort zijn bepaald: de dag waarop de verkoper ze had aangewezen en dat de koper had laten weten; het eerste `none`: geen soortzaak. -/
  soortzaakAangewezen : Option (Option Dag) := none
  /-- Lid 3: de koper beriep zich op goede gronden op ontbinding of vervanging. -/
  ontbindingOfVervanging : Bool := false
  /-- Art. 7:46: de dag waarop de koop definitief werd; het eerste `none`: het is geen koop op proef of onder voorwaarde. -/
  definitief : Option (Option Dag) := none
  deriving DecidableEq, Repr

namespace Koopverloop

/-- Art. 7:10 lid 1 en 2 en 7:11: de eerste dag waarop de koper het risico draagt, nog zonder lid 3. -/
@[artikel "7:10" 1, artikel "7:10" 2, artikel "7:11" 1]
def gaatOver (k : Koopverloop) : Option Dag :=
  let door := k.bezorging.elim k.afgeleverd (·.risicoVanaf)
  let verzuim := k.koperInVerzuim.bind fun v => k.soortzaakAangewezen.elim (some v) fun a => a.map (max v)
  eerste door verzuim

/-- Art. 7:10 en 7:46: draagt de koper op dag `d` het risico? -/
@[artikel "7:10" 1, artikel "7:10" 2, artikel "7:10" 3, artikel "7:46"]
def risicoKoper (k : Koopverloop) (d : Dag) : Bool := !k.ontbindingOfVervanging && k.definitief.all (·.any (· ≤ d)) && k.gaatOver.any (· ≤ d)

/-- Art. 7:10 lid 1: blijft de koper de prijs schuldig als de zaak op dag `d` verloren gaat? Alleen als hij het risico droeg en de oorzaak niet aan de verkoper is toe te rekenen (art. 6:75). -/
@[artikel "7:10" 1]
def prijsBlijft (k : Koopverloop) (d : Dag) (oorzaak : Oorzaak) : Bool := k.risicoKoper d && !oorzaak.toerekenbaar

end Koopverloop

/-- **Een pakket dat onderweg verdwijnt, is voor de winkel; een fiets die na het ophalen wordt gestolen, voor de koper**, ook als hij nog niet is betaald. Regelde de klant zelf de koerier, dan draagt hij het risico vanaf het meegeven. -/
theorem art7_11_pakket : let post : Koopverloop := { afgeleverd := some 10, bezorging := some { ontvangen := some 14 } }
    post.prijsBlijft 13 {} = false ∧ post.prijsBlijft 14 {} = true ∧ ({ afgeleverd := some 10 } : Koopverloop).prijsBlijft 10 {} = true ∧ ({ afgeleverd := some 10 } : Koopverloop).prijsBlijft 9 {} = false ∧
    ({ bezorging := some { ontvangen := some 14, eigenVervoerder := some 11 } } : Koopverloop).prijsBlijft 11 {} = true ∧ ({ afgeleverd := some 10 } : Koopverloop).prijsBlijft 12 { schuld := true } = false := by decide

/-- **Wie zijn bestelling niet ophaalt, draagt toch het risico, bij een partij uit voorraad pas als die is apart gezet en gemeld.** -/
theorem art7_10_lid2_nietOpgehaald : let k : Koopverloop := { koperInVerzuim := some 20 }
    k.risicoKoper 20 = true ∧ k.risicoKoper 19 = false ∧ { k with soortzaakAangewezen := some none }.risicoKoper 90 = false ∧ { k with soortzaakAangewezen := some (some 25) }.risicoKoper 24 = false ∧ { k with soortzaakAangewezen := some (some 25) }.risicoKoper 25 = true ∧
    { k with soortzaakAangewezen := some (some 5) }.risicoKoper 19 = false := by decide

/-- **Bij terechte ontbinding of vervanging en bij koop op proef is het risico steeds van de verkoper**, ook al staat de zaak bij de koper. -/
theorem art7_10_lid3_verkoper (k : Koopverloop) (d : Dag) : (k.ontbindingOfVervanging = true → k.risicoKoper d = false) ∧ (k.definitief = some none → k.risicoKoper d = false) ∧ ({ afgeleverd := some 1, definitief := some (some 8) } : Koopverloop).risicoKoper 7 = false ∧
    ({ afgeleverd := some 1, definitief := some (some 8) } : Koopverloop).risicoKoper 8 = true := by
  refine ⟨fun h => by simp [Koopverloop.risicoKoper, h], fun h => by simp [Koopverloop.risicoKoper, h], by decide, by decide⟩

/-- Art. 7:10 lid 4: wat de koper moet vergoeden als de zaak voor risico van de verkoper bleef en bij hem verloren ging. Niets, tot hij rekening moest houden met teruggave (als in art. 6:273); daarna moet hij zorgen als een zorgvuldig schuldenaar en geldt art. 6:78. -/
@[artikel "7:10" 4]
def art7_10_lid4_vergoeding (ontvangen : Dag) (rekeningHoudenVanaf : Option Dag) (d : Dag) (onzorgvuldig : Bool) (schade voordeel : Nat) : Nat :=
  art6_78_vergoeding (art6_273_zorgplicht ontvangen rekeningHoudenVanaf d && onzorgvuldig) schade voordeel

/-- **Wie een kapotte wasmachine al had gemeld en haar daarna in de regen zet, betaalt de schade; gebeurde het vóór hij iets wist, dan niet.** Kreeg hij er geld van een verzekeraar voor, dan komt dat wel aan de verkoper toe. -/
theorem art7_10_lid4_wasmachine (s : Nat) : art7_10_lid4_vergoeding 10 (some 20) 25 true s 0 = s ∧ art7_10_lid4_vergoeding 10 (some 20) 19 true s 0 = 0 ∧ art7_10_lid4_vergoeding 10 (some 20) 25 false s 0 = 0 ∧ art7_10_lid4_vergoeding 10 none 25 true 5000 3000 = 3000 := by
  simp [art7_10_lid4_vergoeding, art6_273_zorgplicht, art6_78_vergoeding, art6_212_vergoeding]

/-! ## Kosten en vruchten (art. 7:12–7:14) -/

/-- Kosten bij een koop (art. 7:12). -/
@[artikel "7:12" 1, artikel "7:12" 2]
inductive Koopkosten where
  /-- Lid 1: afleveren, met wegen en tellen. -/ | aflevering
  /-- Lid 2 -/ | afhalen
  /-- Lid 2 -/ | koopakte
  /-- Lid 2 -/ | overdracht
  deriving DecidableEq, Repr

/-- Art. 7:12: komen de kosten voor de koper, als niets anders is afgesproken? -/
@[artikel "7:12" 1, artikel "7:12" 2]
def Koopkosten.voorKoper (k : Koopkosten) : Bool := k != .aflevering

/-- Art. 7:13: wat een verkoper bij een consumentenkoop voor bezorgen of ander werk mag vragen. In de winkel alleen wat hij bij het sluiten apart opgaf of waarvoor hij de rekengegevens gaf; op afstand of buiten de verkoopruimte alleen wat volgens art. 6:230m en 6:230n was opgegeven. De derde zin vraagt alleen dat het contract aan de omschrijving daarvan voldoet, zodat de grens van € 50 van art. 6:230h hier niet telt. -/
@[artikel "7:13"]
def art7_13_bezorgkosten (s : Sluiting) (apartOpgegevenOfBerekenbaar : Bool) (v : Informatieverstrekking) (kosten : Nat) : Nat :=
  if s.opAfstand || s.buitenVerkoopruimte then (if v.kostenVerzwegen .prijs then 0 else kosten) else if apartOpgegevenOfBerekenbaar then kosten else 0

/-- **"Kosten koper" is de hoofdregel voor de akte, en bezorgkosten die pas achteraf blijken, betaal je nergens**, in de winkel niet en op internet niet. Weegkosten zijn voor de verkoper. -/
theorem art7_13_achteraf (k : Nat) (o : Bool) : let web : Sluiting := { afstandssysteem := true, opAfstandGesloten := true }; let winkel : Sluiting := { samenAanwezig := true, inVerkoopruimte := true }; let deur : Sluiting := { samenAanwezig := true }
    art7_13_bezorgkosten winkel false { gegeven := [.prijs] } k = 0 ∧ art7_13_bezorgkosten winkel true { gegeven := [] } k = k ∧ art7_13_bezorgkosten web o { gegeven := [] } k = 0 ∧ art7_13_bezorgkosten web o { gegeven := [.prijs] } k = 0 ∧ art7_13_bezorgkosten web o { gegeven := [.prijs], bijkomendOpgegeven := [.prijs] } k = k ∧ art7_13_bezorgkosten deur true { gegeven := [] } k = 0 ∧
    [Koopkosten.aflevering, .afhalen, .koopakte, .overdracht].map (·.voorKoper) = [false, true, true, true] := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Art. 7:14: komt een natuurlijke vrucht aan de koper toe? Vanaf de dag van de aflevering, ook als hij nog geen eigenaar is. -/
@[artikel "7:14"]
def art7_14_vruchtVoorKoper (afgeleverd : Option Dag) (d : Dag) : Bool := afgeleverd.any (· ≤ d)

/-- Art. 7:14: het deel van een burgerlijke vrucht, zoals huur, dat aan de koper toekomt, van dag tot dag berekend als in art. 7:202. `eerste` en `dagen`: het tijdvak waarover zij loopt. -/
@[artikel "7:14"]
def art7_14_burgerlijk (bedrag eerste dagen afgeleverd : Nat) : Nat := art7_202_burgerlijk bedrag eerste dagen afgeleverd

/-- **Wie op de elfde een verhuurd huis krijgt, krijgt twintig van de dertig dagen huur**, en het ei dat de kip op de dag van de aflevering legt, is voor de koper. -/
theorem art7_14_huur (d : Dag) : art7_14_burgerlijk 90000 100 30 110 = 60000 ∧ art7_14_burgerlijk 90000 100 30 100 = 90000 ∧ art7_14_vruchtVoorKoper (some d) d = true ∧ art7_14_vruchtVoorKoper (some (d + 1)) d = false ∧ art7_14_vruchtVoorKoper none d = false := by
  refine ⟨by decide, by decide, ?_, ?_, rfl⟩ <;> simp [art7_14_vruchtVoorKoper, Nat.not_succ_le_self]

/-! ## Lasten en beperkingen (art. 7:15 en 7:16) -/

/-- Een last of beperking op de verkochte zaak, zoals een hypotheek of erfdienstbaarheid (art. 7:15). -/
@[artikel "7:15" 1, artikel "7:15" 2]
structure Koopbelasting where
  /-- Lid 1: het is een "bijzondere" last of beperking, die op deze zaak rust. Wat voor elke zaak van die soort geldt, zoals de onroerendezaakbelasting, is dat niet. -/
  bijzonder : Bool := true
  /-- Lid 1: de koper heeft haar uitdrukkelijk aanvaard. -/
  uitdrukkelijkAanvaard : Bool := false
  /-- Lid 2: het feit waaruit zij voortvloeit, als dat vatbaar is voor inschrijving in de openbare registers. -/
  feit : Option InschrijfbaarFeit := none
  /-- Lid 2: een bijzondere wetsbepaling maakt dat feit vatbaar voor inschrijving (art. 3:17 lid 1, aanhef, en lid 2). -/
  bijzondereBepaling : Bool := false
  /-- Lid 2: dat feit stond bij het sluiten van de koop in het register. -/
  ingeschreven : Bool := false
  /-- Een beding dat de verkoper niet voor lasten instaat, als het geldt. Bij consumentenkoop is het vernietigbaar (art. 7:6 lid 1, `Koopbelasting.metBeding`). -/
  uitgesloten : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:15 lid 2: staat de verkoper hoe dan ook in voor de afwezigheid van deze last? Als zij uit een inschrijfbaar feit volgt dat niet was ingeschreven. -/
@[artikel "7:15" 2]
def Koopbelasting.altijdInstaan (l : Koopbelasting) : Bool := l.feit.any (·.inschrijfbaar l.bijzondereBepaling) && !l.ingeschreven

/-- Art. 7:15: had de zaak deze last of beperking niet mogen hebben? Leeskeuze: wat de koper uitdrukkelijk aanvaardde, mag er zijn, ook als het niet was ingeschreven; lid 2 zet alleen een algemeen beding opzij. Alleen lid 1 beperkt zich tot "bijzondere" lasten en beperkingen; lid 2 noemt dat woord niet. -/
@[artikel "7:15" 1, artikel "7:15" 2]
def Koopbelasting.magNiet (l : Koopbelasting) : Bool := !l.uitdrukkelijkAanvaard && ((l.bijzonder && !l.uitgesloten) || l.altijdInstaan)

/-- **"Verkocht met alle lasten" dekt geen verborgen erfdienstbaarheid.** Stond zij in het register of kon zij daar niet in, dan helpt het beding de verkoper wel. Zonder beding staat hij in voor alles wat de koper niet uitdrukkelijk aanvaardde. -/
theorem art7_15_verborgenLast (i u : Bool) : ({ feit := some .rechtshandeling, uitgesloten := true } : Koopbelasting).magNiet = true ∧ ({ feit := some .rechtshandeling, ingeschreven := true, uitgesloten := true } : Koopbelasting).magNiet = false ∧
    ({ feit := some .persoonlijkRecht, uitgesloten := true } : Koopbelasting).magNiet = false ∧ ({ uitgesloten := true } : Koopbelasting).magNiet = false ∧ ({ feit := some .rechtshandeling, ingeschreven := i } : Koopbelasting).magNiet = true ∧
    ({ uitdrukkelijkAanvaard := true, feit := some .rechtshandeling, ingeschreven := i, uitgesloten := u } : Koopbelasting).magNiet = false := by cases i <;> cases u <;> decide

/-- **Kan een persoonlijk recht door een bijzondere wet het register in, zoals een huurkoop (art. 7:102 lid 1), en stond het er niet, dan helpt "met alle lasten" de verkoper ook daar niet.** Zonder zo'n wet wel. -/
theorem art7_15_lid2_bijzondereWet (i : Bool) : let l : Koopbelasting := { feit := some .persoonlijkRecht, uitgesloten := true, ingeschreven := i }
    { l with bijzondereBepaling := true }.altijdInstaan = !i ∧ { l with bijzondereBepaling := true }.magNiet = !i ∧ l.magNiet = false := by cases i <;> decide

/-- **Voor de onroerendezaakbelasting staat de verkoper niet in, ook als niemand haar noemde**: dat is geen bijzondere last. Volgt een beperking uit een feit dat in het register hoorde en er niet stond, dan maakt "bijzonder" niet uit (lid 2). -/
theorem art7_15_lid1_bijzonder (u b : Bool) : ({ bijzonder := false, uitgesloten := u } : Koopbelasting).magNiet = false ∧ ({} : Koopbelasting).magNiet = true ∧ ({ bijzonder := b, feit := some .rechtshandeling, uitgesloten := u } : Koopbelasting).magNiet = true := by cases u <;> cases b <;> decide

/-- Art. 7:16: moet de verkoper in het geding komen om de koper te verdedigen? Als een ander de zaak opeist (uitwinning) of een recht laat erkennen dat er niet op had mogen rusten. -/
@[artikel "7:16"]
def art7_16_inGeding (vorderingIngesteld uitwinning : Bool) (last : Option Koopbelasting) : Bool := vorderingIngesteld && (uitwinning || last.any (·.magNiet))

/-- **Eist een vreemde de gekochte auto op, dan moet de verkoper meeprocederen; gaat het over een recht van overpad dat de koper kende en aanvaardde, dan niet.** Ook niet als de eis over iets anders gaat dan de zaak of een last daarop. -/
theorem art7_16_opgeeist (l : Option Koopbelasting) (u : Bool) : art7_16_inGeding true true l = true ∧ art7_16_inGeding true false (some { uitdrukkelijkAanvaard := true }) = false ∧ art7_16_inGeding true false (some {}) = true ∧ art7_16_inGeding false u l = false ∧ art7_16_inGeding true false none = false := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## Koop op proef (art. 7:45) -/

/-- Een koop op proef (art. 7:45). -/
@[artikel "7:45" 1, artikel "7:45" 2]
structure Proefkoop where
  /-- De laatste dag van een termijn die genoeg was om de zaak te beoordelen. -/
  beoordelenTot : Dag
  /-- De dag waarop de koper liet weten dat de zaak voldoet. -/
  goedgekeurd : Option Dag := none
  /-- De dag waarop hij liet weten dat hij haar weigert. -/
  geweigerd : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 7:45: de dag waarop de koop definitief wordt: bij goedkeuring, of de dag nadat de termijn zonder bericht voorbijging. `none`: op tijd geweigerd. Na een weigering kan de voorwaarde "dat de zaak de koper voldoet" niet meer worden vervuld; wie zich daarna bedenkt, heeft een nieuwe koop nodig. Wat het eerst komt, beslist. Leeskeuze: kwamen goedkeuring en weigering op dezelfde dag, dan telt hier de goedkeuring. De regel rekent in dagen; was de weigering eerder op die dag, vul de goedkeuring dan niet in. -/
@[artikel "7:45" 1, artikel "7:45" 2]
def Proefkoop.definitiefOp (p : Proefkoop) : Option Dag :=
  let vast := p.goedgekeurd.elim (p.beoordelenTot + 1) (min (p.beoordelenTot + 1))
  if p.geweigerd.any (· < vast) then none else some vast

/-- Art. 7:45 lid 1: een koop op proef is een koop onder opschortende voorwaarde (art. 3:38). -/
@[artikel "7:45" 1]
def Proefkoop.werkt (p : Proefkoop) (d : Dag) : Bool := Voorwaarde.opschortend.werkt p.definitiefOp d

/-- **Wie een matras op proef te lang houdt, heeft haar gekocht.** Tot dan is een ongeluk met het matras voor de winkel (art. 7:46). -/
theorem art7_45_matras : let p : Proefkoop := { beoordelenTot := 30 }; let v (p : Proefkoop) : Koopverloop := { afgeleverd := some 1, definitief := some p.definitiefOp }
    p.werkt 30 = false ∧ p.werkt 31 = true ∧ { p with geweigerd := some 30 }.werkt 99 = false ∧ { p with geweigerd := some 31 }.werkt 31 = true ∧ { p with goedgekeurd := some 5 }.werkt 5 = true ∧ { p with goedgekeurd := some 5 }.werkt 4 = false ∧ { p with goedgekeurd := some 40 }.werkt 31 = true ∧
    (v p).risicoKoper 30 = false ∧ (v p).risicoKoper 31 = true ∧ (v { p with geweigerd := some 20 }).risicoKoper 99 = false := by decide

/-- **Wie het matras op dag 10 weigert en er op dag 20 toch blij mee is, heeft het niet meer op proef gekocht.** Keurde hij het eerst goed, dan komt een weigering te laat. -/
theorem art7_45_bedacht : let p : Proefkoop := { beoordelenTot := 30 }
    { p with geweigerd := some 10, goedgekeurd := some 20 }.definitiefOp = none ∧ { p with goedgekeurd := some 10, geweigerd := some 20 }.definitiefOp = some 10 ∧ { p with goedgekeurd := some 20, geweigerd := some 20 }.definitiefOp = some 20 := by decide

end Wetgeving.BurgerlijkWetboek
