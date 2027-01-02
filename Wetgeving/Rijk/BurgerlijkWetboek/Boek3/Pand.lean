import Wetgeving.Rijk.BurgerlijkWetboek.Boek7A.Slotbepalingen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.ElektronischeVorm
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Zaakwaarneming
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verhaal
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Zekerheid

/-!
# Burgerlijk Wetboek Boek 3, titel 9, afdeling 2 en 3: pandrecht (art. 3:236–3:259)

Bron: BWBR0005291, toestand 1 juli 2025 (`BWBR0005291_2025-07-01_0.xml`).
<https://wetten.overheid.nl/BWBR0005291/2025-07-01>

Er zijn vier vormen: vuistpand en openbaar pand (art. 3:236), stil pand op zaken en papier (art. 3:237) en stil pand op vorderingen (art. 3:239). `Pandvestiging.geldig` toetst de vorm bij het goed. Daarna volgen de bescherming, de inning, de verkoop en de verdeling van de opbrengst.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Vestiging (art. 3:236, 3:237, 3:239 en 3:240) -/

/-- Hoe het pandrecht is gevestigd. -/
@[artikel "3:236" 1, artikel "3:236" 2, artikel "3:237" 1, artikel "3:239" 1]
inductive Pandvestiging where
  /-- Art. 3:236 lid 1: de zaak of het papier in de macht van de pandhouder of een afgesproken derde; `endossement`: bij orderpapier. -/
  | inMacht (endossement : Bool)
  /-- Art. 3:236 lid 2: op de wijze waarop het goed wordt geleverd. -/
  | zoalsLevering (l : Levering)
  /-- Art. 3:237 lid 1 en 3:239 lid 1: een authentieke of geregistreerde onderhandse akte, zonder afgifte of mededeling. -/
  | stil
  deriving DecidableEq, Repr

/-- "Een tegen een of meer bepaalde personen uit te oefenen recht dat niet aan toonder of order luidt, of … het vruchtgebruik van een zodanig recht" (art. 3:239 lid 1), en een aandeel erin (art. 3:240). Ook huur, pacht en bruikleen zijn zulke rechten. Een ander beperkt recht op een vordering, zoals een pandrecht, noemt de wet niet. -/
@[artikel "3:239" 1, artikel "3:240"]
def Goed.pandAlsVordering : Goed → Bool
  | .beperktRecht .vruchtgebruik g | .aandeel g => g.pandAlsVordering
  | .beperktRecht r _ => r.soort != .zakelijk
  | g => g == .vordering .opNaam

/-- Is het papier een orderpapier? Daarvoor kan stil pand niet: art. 3:237 noemt het recht aan order niet. -/
def Goed.aanOrder (g : Goed) : Bool := g.kern == .vordering .aanOrder

/-- Art. 3:236, 3:237, 3:239 en 3:240: past deze vestiging bij dit goed? Op een registergoed kan geen pand (art. 3:227). `bestaatOfUitBestaandeVerhouding`: voor stil pand op een vordering (art. 3:239 lid 1). -/
@[artikel "3:236" 1, artikel "3:236" 2, artikel "3:237" 1, artikel "3:239" 1, artikel "3:240"]
def Pandvestiging.geldig (v : Pandvestiging) (g : Goed) (o : Leveringsomstandigheden := {}) : Bool := !g.registergoed && match v with
  | .inMacht endossement => g.pandAlsZaak && (!g.aanOrder || endossement)
  | .zoalsLevering l => !g.pandAlsZaak && l != .authentiekeOfGeregistreerdeAkte && (g.levering o).contains l
  | .stil => (g.pandAlsZaak && !g.aanOrder) || (g.pandAlsVordering && o.bestaatOfUitBestaandeVerhouding)

/-- **Een registergoed is met geen enkele vorm te verpanden.** -/
theorem art3_236_registergoed (v : Pandvestiging) (g : Goed) (o : Leveringsomstandigheden) (h : g.registergoed = true) : v.geldig g o = false := by simp [Pandvestiging.geldig, h]

/-- **Een bank kan een voorraad verpanden met alleen een akte, een wissel niet**: orderpapier moet worden overhandigd en geëndosseerd. -/
theorem art3_237_voorraadEnWissel : Pandvestiging.stil.geldig voorbeeldFiets = true ∧ Pandvestiging.stil.geldig (.vordering .aanOrder) = false ∧ (Pandvestiging.inMacht true).geldig (.vordering .aanOrder) = true := by decide

/-- **Stil pand kan op een vordering, op het vruchtgebruik daarvan en op een aandeel erin, maar niet op een pandrecht daarop** (art. 3:239 lid 1 en 3:240). Daarvoor is de vorm van de levering nodig (art. 3:236 lid 2). Een huurrecht is een recht tegen een bepaalde persoon en kan wel. -/
theorem art3_239_welkRecht : let klant : Goed := .vordering .opNaam; let stil (g : Goed) := Pandvestiging.stil.geldig g
    stil klant = true ∧ stil (.beperktRecht .vruchtgebruik klant) = true ∧ stil (.aandeel klant) = true ∧ stil (.beperktRecht .huur voorbeeldGrond) = true ∧ stil (.beperktRecht .pand klant) = false ∧ stil (.anderRecht false) = false ∧
    (Pandvestiging.zoalsLevering .akteEnMededeling).geldig (.beperktRecht .pand klant) = true := by decide

/-- **Een zaak of papier gaat in de macht van de pandhouder, een ander goed volgt zijn levering** (art. 3:236). Ook voor het vruchtgebruik van een wissel is endossement nodig, voor toonderpapier niet. De akte zonder mededeling telt als stil pand en niet als levering. -/
theorem art3_236_vormen : let klant : Goed := .vordering .opNaam; let wissel : Goed := .vordering .aanOrder; let inMacht (e : Bool) (g : Goed) := (Pandvestiging.inMacht e).geldig g; let als (l : Levering) (g : Goed) := (Pandvestiging.zoalsLevering l).geldig g
    inMacht false voorbeeldFiets = true ∧ inMacht false (.vordering .aanToonder) = true ∧ inMacht false wissel = false ∧ inMacht false (.beperktRecht .vruchtgebruik wissel) = false ∧ inMacht true (.beperktRecht .vruchtgebruik wissel) = true ∧ inMacht true klant = false ∧
    als .akteEnMededeling klant = true ∧ als .authentiekeOfGeregistreerdeAkte klant = false ∧ als .akte klant = false ∧ als .bezitsverschaffing voorbeeldFiets = false := by decide

/-- **Vorderingen op klanten die er nog niet zijn, kan men niet stil verpanden**: daarvoor moet de rechtsverhouding al bestaan (art. 3:239 lid 1). -/
theorem art3_239_toekomstigeKlanten : Pandvestiging.stil.geldig (.vordering .opNaam) { bestaatOfUitBestaandeVerhouding := false } = false ∧ Pandvestiging.stil.geldig (.vordering .opNaam) = true := by decide

/-- Art. 3:237 lid 2 en 3:239 lid 2: wat de pandgever in de akte van stil pand verklaart. -/
@[artikel "3:237" 2, artikel "3:239" 2]
structure Pandverklaring where
  bevoegd : Bool := true
  /-- De beperkte rechten die er volgens hem op rusten; `some []`: geen. `none`: hij zegt er niets over. -/
  beperkteRechten : Option (List Recht) := some []
  deriving DecidableEq, Repr

/-- Voldoet de pandgever aan zijn plicht? Hij verklaart dat hij bevoegd is "alsmede hetzij dat op het goed geen beperkte rechten rusten, hetzij welke rechten daarop rusten". Leeskeuze: de verklaring moet kloppen met `isBevoegd` en `rusten`, zoals het werkelijk is. De tekst stelt geen gevolg op een onjuiste of ontbrekende verklaring; `Pandvestiging.geldig` vraagt er dus niet naar. -/
@[artikel "3:237" 2, artikel "3:239" 2]
def Pandverklaring.voldoet (p : Pandverklaring) (isBevoegd : Bool) (rusten : List Recht) : Bool :=
  p.bevoegd && isBevoegd && p.beperkteRechten.any fun l => rusten.all l.contains && l.all rusten.contains

/-- **Wie in de akte een vruchtgebruik verzwijgt, schendt zijn plicht, maar het pandrecht is er.** Ook een recht noemen dat er niet is, of niets zeggen, is niet genoeg. -/
theorem art3_237_lid2_verzwegen : let p (rechten : Option (List Recht)) : Pandverklaring := { beperkteRechten := rechten }
    (p (some [])).voldoet true [] = true ∧ (p (some [])).voldoet true [.vruchtgebruik] = false ∧ (p (some [.vruchtgebruik])).voldoet true [.vruchtgebruik] = true ∧ (p (some [.vruchtgebruik])).voldoet true [] = false ∧ (p none).voldoet true [] = false ∧
    { p (some []) with bevoegd := false }.voldoet true [] = false ∧ (p (some [])).voldoet false [] = false ∧ Pandvestiging.stil.geldig voorbeeldFiets = true := by decide

/-- Art. 3:237 lid 3 en 3:239 lid 3: mag de stille pandhouder de zaak opeisen of het pand meedelen? Bij tekortschieten of goede grond om dat te vrezen. Voor de mededeling kan een ander moment zijn afgesproken (`afgesprokenMoment`); voor de afgifte noemt de wet dat niet. -/
@[artikel "3:237" 3, artikel "3:239" 3]
def pandOpenbaarMaken (tekortgeschoten goedeVrees : Bool) (vordering : Bool) (afgesprokenMoment : Option Bool := none) : Bool :=
  if vordering then afgesprokenMoment.getD (tekortgeschoten || goedeVrees) else tekortgeschoten || goedeVrees

/-- **Voor de mededeling kan men een ander moment afspreken, voor de afgifte van de zaak niet.** Zonder afspraak is tekortschieten genoeg, en goede vrees daarvoor ook. -/
theorem art3_239_lid3_moment (t v b : Bool) : pandOpenbaarMaken t v true = (t || v) ∧ pandOpenbaarMaken t v true (some b) = b ∧ pandOpenbaarMaken t v false (some b) = (t || v) := ⟨rfl, rfl, rfl⟩

/-- In wiens macht de stil verpande zaak of het toonderpapier moet komen (art. 3:237 lid 3). -/
@[artikel "3:237" 3]
inductive Pandafgifte where
  /-- In de macht van de eiser zelf. -/
  | aanZichzelf
  /-- In die van een derde die de eiser aanwijst. -/
  | aanDerde
  /-- Aan de pandhouder of derde die de gezamenlijke pandhouders overeenkwamen of die de rechter aanwees. -/
  | aanAangewezene
  deriving DecidableEq, Repr

/-- Art. 3:237 lid 3: kan de pandhouder met deze rang (0 is de hoogste) deze afgifte vorderen? Is er één pandrecht, dan beslist `pandOpenbaarMaken`. Zijn er meer, dan alleen "iedere pandhouder jegens wie de pandgever of de schuldenaar tekortschiet", en een andere dan de hoogste alleen aan de aangewezene.
Leeskeuze: bij meer pandrechten is goede vrees niet genoeg, ook niet voor de hoogste, want de tweede zin noemt haar niet. Andere lezing: voor de hoogste blijft de eerste zin gelden. -/
@[artikel "3:237" 3]
def Pandafgifte.magVorderen (a : Pandafgifte) (tekortgeschoten goedeVrees : Bool) (aantalPandrechten rang : Nat) : Bool :=
  if aantalPandrechten ≤ 1 then pandOpenbaarMaken tekortgeschoten goedeVrees false else tekortgeschoten && (rang == 0 || a == .aanAangewezene)

/-- **Een tweede pandhouder kan de zaak niet voor zichzelf opeisen, en op vrees alleen helemaal niet.** De hoogste kan haar bij zichzelf of bij een derde laten brengen. Met één pandrecht is goede vrees wel genoeg. -/
theorem art3_237_lid3_tweede (a : Pandafgifte) (t v : Bool) (r : Nat) : a.magVorderen t v 1 r = (t || v) ∧ a.magVorderen false v 2 r = false ∧ a.magVorderen true v 2 0 = true ∧
    Pandafgifte.aanZichzelf.magVorderen true v 2 1 = false ∧ Pandafgifte.aanDerde.magVorderen true v 2 1 = false ∧ Pandafgifte.aanAangewezene.magVorderen true v 2 1 = true := by
  cases a <;> simp [Pandafgifte.magVorderen, pandOpenbaarMaken]

/-- Een verzoek aan de kantonrechter om zelf te mogen oogsten (art. 3:237 lid 4). -/
@[artikel "3:237" 4]
structure Oogstverzoek where
  /-- Een bij voorbaat gevestigd pandrecht op te velde staande vruchten of beplantingen. -/
  bijVoorbaatTeVelde : Bool := true
  tekortgeschoten : Bool := true
  doorPandhouder : Bool := true
  /-- De pandgever is eigenaar van de grond. -/
  eigenaarGrond : Bool := false
  /-- Of hij ontleent zijn recht op het gewas aan een beperkt recht op de grond, zoals erfpacht. -/
  uitBeperktRecht : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3:237 lid 4: kan de kantonrechter de machtiging geven? Hij "kan"; het hoeft niet. -/
@[artikel "3:237" 4]
def Oogstverzoek.toewijsbaar (o : Oogstverzoek) : Bool := o.bijVoorbaatTeVelde && o.tekortgeschoten && o.doorPandhouder

/-- Art. 3:237 lid 4, tweede zin: kan de beschikking in de openbare registers? Alleen als het verzoek is toegewezen, en niet bij een pachter. -/
@[artikel "3:237" 4]
def Oogstverzoek.inschrijfbaar (o : Oogstverzoek) (toegewezen : Bool) : Bool := o.toewijsbaar && toegewezen && (o.eigenaarGrond || o.uitBeperktRecht)

/-- Art. 3:237 lid 5: tegen de beschikking, ook een afwijzing, staat geen hogere voorziening open. -/
@[artikel "3:237" 5]
def art3_237_lid5_gevolgen (beschikt : Bool) : List Verzoekgevolg := if beschikt then [.geenHogereVoorziening] else []

/-- **Vrees dat de boer niet betaalt, is genoeg om de verpande tractor op te eisen, niet om zijn gewas te oogsten.** De machtiging om te oogsten is in te schrijven als de boer eigenaar of erfpachter is, niet als hij pacht. Tegen de beschikking is geen hoger beroep. -/
theorem art3_237_lid4_oogst : let boer : Oogstverzoek := { eigenaarGrond := true }; let pachter : Oogstverzoek := {}
    pandOpenbaarMaken false true false = true ∧ { boer with tekortgeschoten := false }.toewijsbaar = false ∧ { boer with bijVoorbaatTeVelde := false }.toewijsbaar = false ∧ { boer with doorPandhouder := false }.toewijsbaar = false ∧ pachter.toewijsbaar = true ∧
    boer.inschrijfbaar true = true ∧ boer.inschrijfbaar false = false ∧ { pachter with uitBeperktRecht := true }.inschrijfbaar true = true ∧ pachter.inschrijfbaar true = false ∧ { boer with tekortgeschoten := false }.inschrijfbaar true = false ∧
    art3_237_lid5_gevolgen true = [.geenHogereVoorziening] ∧ art3_237_lid5_gevolgen false = [] := by decide

/-! ## Bescherming van de pandhouder (art. 3:238 en 3:239 lid 4) -/

/-- Art. 3:238 lid 1: pand van een onbevoegde is geldig als de pandhouder te goeder trouw is op het moment dat hij of een derde de zaak of "het toonder- of geëndosseerde orderpapier" in handen krijgt. `inMacht`: zijn wetenschap op dat moment; `none` zolang het pand stil is. `endossement`: doet er alleen bij orderpapier toe. -/
@[artikel "3:238" 1]
def art3_238_beschermd (g : Goed) (endossement : Bool) (inMacht : Option Wetenschap) : Bool := (Pandvestiging.inMacht endossement).geldig g && inMacht.any (·.teGoederTrouw)

/-- **Een stil pandrecht van een onbevoegde is niets waard, hoe goed het vertrouwen van de bank ook was.** Eerst moet de zaak worden afgegeven, en dan moet zij nog steeds te goeder trouw zijn. -/
theorem art3_238_stil (g : Goed) (e : Bool) : art3_238_beschermd g e none = false := by simp [art3_238_beschermd]

/-- **Een wissel zonder endossement beschermt de pandhouder niet, hoe goed zijn vertrouwen ook was**, en geeft ook geen voorrang boven een ouder recht. Bij een fiets of toonderpapier doet endossement er niet toe. -/
theorem art3_238_wissel (e : Bool) : let wissel : Goed := .vordering .aanOrder
    art3_238_beschermd wissel false (some {}) = false ∧ art3_238_beschermd wissel true (some {}) = true ∧ art3_238_beschermd wissel true (some { kende := true }) = false ∧ art3_238_beschermd voorbeeldFiets e (some {}) = true ∧ art3_238_beschermd (.vordering .aanToonder) e (some {}) = true ∧
    art3_238_beschermd (.vordering .opNaam) e (some {}) = false := by cases e <;> decide

/-- **Voor pand op een pandrecht geldt art. 3:238 niet, ook al rust dat op een fiets**: lid 1 noemt alleen het vruchtgebruik van een zaak of papier. Dan kan art. 3:86 of 3:88 beschermen (art. 3:98). -/
theorem art3_238_pandOpPand (e : Bool) (w : Option Wetenschap) : let op (r : Recht) : Goed := .beperktRecht r voorbeeldFiets
    art3_238_beschermd (op .pand) e w = false ∧ (Goed.beperktRecht .pand (op .pand)).pandVolgensArt3_238 = false ∧ (Goed.beperktRecht .pand (op .vruchtgebruik)).pandVolgensArt3_238 = true ∧ art3_238_beschermd (op .vruchtgebruik) e (some {}) = true := by
  refine ⟨?_, by decide, by decide, by cases e <;> decide⟩
  cases e <;> simp [art3_238_beschermd, Pandvestiging.geldig, Goed.pandAlsZaak, Goed.roerendOfToonder]

/-- **Voor een vuistpand op een geleende fiets beslist art. 3:238 en niet art. 3:86 of 3:88**: `Overdracht.verkrijgt` zegt daar dus nee, terwijl de pandhouder te goeder trouw wel een geldig pandrecht heeft. -/
theorem art3_238_nietArt86 (v : Verkrijgerspositie) : Overdracht.verkrijgt { goed := .beperktRecht .pand voorbeeldFiets, handeling := .vestiging, bevoegd := false, levering := .bezitsverschaffing } v = false ∧ art3_238_beschermd voorbeeldFiets false (some {}) = true := by
  have h : (Goed.beperktRecht .pand voorbeeldFiets).pandVolgensArt3_238 = true := by decide
  refine ⟨?_, by decide⟩
  simp [Overdracht.verkrijgt, Overdracht.geldig, Overdracht.beschermd86, Overdracht.beschermd88, Overdracht.valtOnderArt86, h]

/-- Art. 3:238 lid 2: een ouder beperkt recht dat hij op dat moment "kent noch behoort te kennen", komt in rang na zijn pand. Wie goede reden tot twijfel had, geldt als iemand die het behoorde te kennen (art. 3:11). Bij eigendomsoverdracht vervalt zo'n recht (art. 3:86 lid 2), hier zakt het alleen. -/
@[artikel "3:238" 2]
def art3_238_gaatVoor (g : Goed) (endossement : Bool) (kendeRecht : Option Wetenschap) : Bool := (Pandvestiging.inMacht endossement).geldig g && kendeRecht.any (·.teGoederTrouw)

/-- **Een bank die een ouder vruchtgebruik kon vermoeden en niets onderzocht, krijgt geen voorrang**, ook niet als onderzoek onmogelijk was. Wist zij van niets, dan gaat haar pand voor; zolang het pand stil is, nog niet. -/
theorem art3_238_lid2_twijfel (g : Goed) (e : Bool) (w : Wetenschap) (h : w.redenTotTwijfel = true) (hn : w.twijfelWeggenomen = false ∨ w.onderzoekOnmogelijk = true) : art3_238_gaatVoor g e (some w) = false ∧
    art3_238_gaatVoor voorbeeldFiets e (some {}) = true ∧ art3_238_gaatVoor voorbeeldFiets e (some { kende := true }) = false ∧ art3_238_gaatVoor voorbeeldFiets e (some { behoordeTeKennen := true }) = false ∧ art3_238_gaatVoor g e none = false ∧
    art3_238_gaatVoor (.vordering .aanOrder) false (some {}) = false ∧ art3_238_gaatVoor (.vordering .aanOrder) true (some {}) = true := by
  refine ⟨?_, by cases e <;> decide, by cases e <;> decide, by cases e <;> decide, by simp [art3_238_gaatVoor], by decide, by decide⟩
  rcases hn with hn | hn <;> simp [art3_238_gaatVoor, Wetenschap.teGoederTrouw, h, hn]

/-- Art. 3:238 lid 3: een gestolen zaak kan drie jaar worden opgeëist, ook bij de pandhouder. Alleen de uitzondering voor geld en toonderpapier geldt; die voor de consument in de winkel (art. 3:86 lid 3 onder a) is niet overgenomen. -/
@[artikel "3:238" 3]
def art3_238_diefstalOpeisbaar (d : Diefstal) (op : Dag) : Bool := { d with winkelkoop := none }.opeisbaar op

/-- **Voor de pandhouder is geen zaak veilig omdat hij uit een winkel kwam.** -/
theorem art3_238_winkel (d op : Dag) (h : op ≤ termijnEinde d 3) : let g : Diefstal := { gestolenOp := d, winkelkoop := some {} }
    g.opeisbaar op = false ∧ art3_238_diefstalOpeisbaar g op = true := by
  simp [art3_238_diefstalOpeisbaar, Diefstal.opeisbaar, Winkelkoop.veilig, Diefstal.geldigeStuitingen, stuitingenVan, isVerjaard, verjaringMet, verlengMet, Nat.not_lt.2 h]

/-- Wie de verpande zaak bij de pandhouder opeist, en waarop hij dat grondt (art. 3:238 lid 3 en 4). -/
@[artikel "3:238" 3, artikel "3:238" 4]
inductive Pandzaakeiser where
  /-- De eigenaar. `diefstal`: hoe hij het bezit verloor, als dat door diefstal was. -/
  | eigenaar (diefstal : Option Diefstal)
  /-- Een eiser van art. 3:86a lid 1 en 2 of 3:86b lid 1. -/
  | cultuurgoed (e : Cultuurgoedeiser)
  /-- De minister; `voldaan`: zijn vordering beantwoordt aan art. 6.15 Erfgoedwet. -/
  | minister (voldaan : Bool)
  deriving DecidableEq, Repr

/-- Art. 3:238 lid 4: kan dit hele artikel hem niet worden tegengeworpen? -/
@[artikel "3:238" 4]
def Pandzaakeiser.doorbreektArt3_238 : Pandzaakeiser → Bool
  | .eigenaar _ => false
  | .cultuurgoed e => e.doorbreektBescherming
  | .minister voldaan => voldaan

/-- Art. 3:238 lid 1, 3 en 4 samen: kan de pandhouder zijn pandrecht van een onbevoegde op dag `op` aan deze eiser tegenwerpen? De bestolen eigenaar kan drie jaar opeisen; lid 3 geldt alleen voor een roerende zaak en een vruchtgebruik daarop, niet voor papier. -/
@[artikel "3:238" 1, artikel "3:238" 3, artikel "3:238" 4]
def art3_238_tegenwerpbaar (g : Goed) (endossement : Bool) (inMacht : Option Wetenschap) (eiser : Pandzaakeiser) (op : Dag) : Bool :=
  art3_238_beschermd g endossement inMacht && !eiser.doorbreektArt3_238 && match eiser, g.kern with
    | .eigenaar (some d), .zaak .. => !art3_238_diefstalOpeisbaar d op
    | _, _ => true

/-- **De pandhouder te goeder trouw wint van de eigenaar die zijn fiets uitleende, maar drie jaar lang niet van de eigenaar die werd bestolen**, en nooit van een EU-staat die een onrechtmatig uitgevoerd cultuurgoed opeist of van de minister. Wie bij het in handen krijgen niet te goeder trouw was, wint van geen enkele eiser, op geen enkele dag en bij geen enkel goed. -/
theorem art3_238_tegenWie (op : Dag) : let kan (w : Wetenschap) (e : Pandzaakeiser) (op : Dag) := art3_238_tegenwerpbaar voorbeeldFiets false (some w) e op; let gestolen : Pandzaakeiser := .eigenaar (some { gestolenOp := 100 })
    kan {} (.eigenaar none) op = true ∧ kan {} gestolen (termijnEinde 100 3) = false ∧ kan {} gestolen (termijnEinde 100 3 + 1) = true ∧ art3_238_tegenwerpbaar (.vordering .aanToonder) false (some {}) gestolen 200 = true ∧
    kan {} (.cultuurgoed (.eerStaat true true)) op = false ∧ kan {} (.cultuurgoed (.eerStaat true false)) op = true ∧ kan {} (.cultuurgoed (.unesco true)) op = false ∧ kan {} (.cultuurgoed (.eigenaarErfgoedwet true)) op = false ∧ kan {} (.minister true) op = false ∧ kan {} (.minister false) op = true ∧
    ∀ (g : Goed) (e : Bool) (w : Wetenschap) (eiser : Pandzaakeiser), w.teGoederTrouw = false → art3_238_tegenwerpbaar g e (some w) eiser op = false :=
  ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, rfl, rfl, rfl, rfl, rfl, rfl, fun g e w eiser h => by simp [art3_238_tegenwerpbaar, art3_238_beschermd, h]⟩

vereist Erfgoedwet art "6.15" voor Pandzaakeiser.doorbreektArt3_238 omdat "art. 3:238 lid 4: de vordering van de minister"

/-- Art. 3:239 lid 4: bij stil pand op een vordering beschermt art. 3:88 alleen wie ook bij de mededeling nog te goeder trouw is. Leeskeuze: dat komt bij de goede trouw die art. 3:88 zelf al bij de vestiging vraagt, net als bij stille cessie (`art3_94_goedeTrouwBeslissend`). Andere lezing: alleen het tijdstip van de mededeling telt.
`bijMededeling`: `none` zolang er geen mededeling is die telt (`Pandmededeling.wetenschap`). -/
@[artikel "3:239" 4]
def art3_239_lid4_beschermd (bijVestiging : Wetenschap) (bijMededeling : Option Wetenschap) (oorzaak : OorzaakOnbevoegdheid) : Bool := bijVestiging.teGoederTrouw && bijMededeling.any (·.teGoederTrouw) && oorzaak == .gebrekInVroegereTitelOfLevering

/-- **Wist de bank bij de akte al dat de vordering niet van de pandgever was, dan helpt het niet dat zij bij de mededeling te goeder trouw lijkt**; hoort zij het tussen akte en mededeling, dan is zij ook niet beschermd. -/
theorem art3_239_lid4_tweeTijdstippen : let f (a : Wetenschap) (b : Option Wetenschap) := art3_239_lid4_beschermd a b .gebrekInVroegereTitelOfLevering
    f {} (some {}) = true ∧ f { kende := true } (some {}) = false ∧ f {} (some { kende := true }) = false ∧ f {} none = false ∧ art3_239_lid4_beschermd {} (some {}) .anders = false := by decide

/-- **Wie een vordering stil koopt, is op dezelfde momenten en onder dezelfde voorwaarden beschermd als wie haar stil in pand neemt**: art. 3:94 lid 3 en 3:239 lid 4 vragen allebei goede trouw bij de akte en bij de mededeling. -/
theorem art3_239_lid4_alsCessie (v : Verkrijgerspositie) : Overdracht.verkrijgt { goed := .vordering .opNaam, bevoegd := false, levering := .authentiekeOfGeregistreerdeAkte } v = art3_239_lid4_beschermd v.wetenschap v.bijMededeling v.oorzaak := by
  have h1 : Overdracht.valtOnderArt86 { goed := .vordering .opNaam, bevoegd := false, levering := .authentiekeOfGeregistreerdeAkte } = false := by decide
  have h2 : Overdracht.inOrdeBuitenBevoegdheid { goed := .vordering .opNaam, bevoegd := false, levering := .authentiekeOfGeregistreerdeAkte } false = true := by decide
  simp [Overdracht.verkrijgt, Overdracht.geldig, Overdracht.beschermd86, Overdracht.beschermd88, Overdracht.voorwaardeLaatToe, art3_84_lid4_isRechthebbende, art3_94_goedeTrouwBeslissend, art3_239_lid4_beschermd, Goed.pandVolgensArt3_238, h1, h2]

/-- De mededeling van een pandrecht aan de schuldenaar van de verpande vordering (art. 3:239 lid 3 en 5 en 3:246 lid 1). -/
@[artikel "3:239" 3, artikel "3:239" 5, artikel "3:246" 1]
structure Pandmededeling where
  gedaan : Bool := true
  schriftelijk : Bool := true
  soort : Vorderingssoort := .gewoon
  /-- Stil gevestigd volgens art. 3:239 lid 1. Nee: openbaar pand, waarbij de mededeling al bij de vestiging hoort (art. 3:236 lid 2 met 3:94 lid 1). -/
  stil : Bool := true
  tekortgeschoten : Bool := false
  goedeVrees : Bool := false
  /-- Lid 3, tweede zin: het andere moment dat is afgesproken; is het er al? -/
  afgesprokenMoment : Option Bool := none
  deriving DecidableEq, Repr

/-- Art. 3:239 lid 3 en 5: telt de mededeling? Bij een handelsvordering alleen op schrift, en bij stil pand alleen als de pandhouder al mocht meedelen. Leeskeuze: een mededeling zonder die bevoegdheid geeft geen inningsbevoegdheid, want lid 3 zegt wanneer de pandhouder "bevoegd" is mededeling te doen. Andere lezing: art. 3:246 lid 1 vraagt alleen dát is meegedeeld. -/
@[artikel "3:239" 3, artikel "3:239" 5]
def Pandmededeling.telt (m : Pandmededeling) : Bool := m.gedaan && m.soort.mededelingTelt m.schriftelijk && (!m.stil || pandOpenbaarMaken m.tekortgeschoten m.goedeVrees true m.afgesprokenMoment)

/-- **Een brief van de bank terwijl de klant gewoon betaalt, telt niet**, tenzij is afgesproken dat zij al mocht meedelen. Bij openbaar pand hoort de mededeling bij de vestiging, dus daar hoeft niemand tekort te schieten. -/
theorem art3_239_lid3_teVroeg : ({} : Pandmededeling).telt = false ∧ ({ tekortgeschoten := true } : Pandmededeling).telt = true ∧ ({ goedeVrees := true } : Pandmededeling).telt = true ∧ ({ afgesprokenMoment := some true } : Pandmededeling).telt = true ∧ ({ tekortgeschoten := true, afgesprokenMoment := some false } : Pandmededeling).telt = false ∧
    ({ stil := false } : Pandmededeling).telt = true ∧ ({ stil := false, gedaan := false } : Pandmededeling).telt = false ∧ ({ tekortgeschoten := true, gedaan := false } : Pandmededeling).telt = false ∧
    ({ tekortgeschoten := true, soort := .handel none, schriftelijk := false } : Pandmededeling).telt = false ∧ ({ tekortgeschoten := true, soort := .handel none } : Pandmededeling).telt = true ∧ ({ tekortgeschoten := true, schriftelijk := false } : Pandmededeling).telt = true := by decide

/-- Wat de pandhouder wist "op het tijdstip van de in lid 3 bedoelde mededeling", voor `art3_239_lid4_beschermd`. -/
@[artikel "3:239" 4]
def Pandmededeling.wetenschap (m : Pandmededeling) (w : Wetenschap) : Option Wetenschap := if m.telt then some w else none

/-- **Een telefoontje over een verpande factuur beschermt de bank niet tegen een gebrek in de titel van de pandgever; een brief wel** (art. 3:239 lid 4 en 5). -/
theorem art3_239_lid4_telefoon : let m : Pandmededeling := { soort := .handel none, tekortgeschoten := true }; let beschermd (m : Pandmededeling) (w : Wetenschap) := art3_239_lid4_beschermd {} (m.wetenschap w) .gebrekInVroegereTitelOfLevering
    beschermd m {} = true ∧ beschermd { m with schriftelijk := false } {} = false ∧ beschermd { m with tekortgeschoten := false } {} = false ∧ beschermd m { kende := true } = false := by decide

/-! ## Rechten en plichten (art. 3:241–3:247) -/

/-- De verklaring van de pandhouder over de gedekte vordering (art. 3:241). -/
@[artikel "3:241"]
structure Vorderingsverklaring where
  schriftelijk : Bool := true
  aardVermeld : Bool := true
  bedragVermeld : Bool := true
  deriving DecidableEq, Repr

/-- Art. 3:241: kwam de pandhouder zijn plicht na? Alleen als de pandgever erom vraagt, en het bedrag alleen "voor zover mogelijk". `verklaring`: `none` als hij niets afgaf. -/
@[artikel "3:241"]
def art3_241_nagekomen (gevorderdDoorPandgever bedragMogelijk : Bool) (verklaring : Option Vorderingsverklaring) : Bool :=
  !gevorderdDoorPandgever || verklaring.any fun v => v.schriftelijk && v.aardVermeld && (v.bedragVermeld || !bedragMogelijk)

/-- **De bank die het bedrag kent, moet het ook opschrijven.** Staat het nog niet vast, dan is de aard van de vordering genoeg. Vraagt de pandgever niets, dan hoeft zij niets. -/
theorem art3_241_bedrag (b : Bool) : let na := art3_241_nagekomen true
    na true (some {}) = true ∧ na true (some { bedragVermeld := false }) = false ∧ na false (some { bedragVermeld := false }) = true ∧ na b (some { schriftelijk := false }) = false ∧ na b (some { aardVermeld := false }) = false ∧ na b none = false ∧ art3_241_nagekomen false b none = true := by cases b <;> decide

/-- Art. 3:242: herverpanden mag alleen als dat ondubbelzinnig is toegestaan. -/
@[artikel "3:242"]
def art3_242_herverpanden (ondubbelzinnigToegekend : Bool) : Bool := ondubbelzinnigToegekend

/-- Kosten die de pandhouder maakte (art. 3:243 lid 2). -/
@[artikel "3:243" 2]
inductive Pandkosten where
  /-- Behoud, onderhoud en lasten: altijd terug, en ook door het pand gedekt. -/
  | behoudOnderhoudOfLasten
  /-- Andere kosten ten behoeve van het pand: met toestemming terug, en anders alleen uit zaakwaarneming of ongerechtvaardigde verrijking. -/
  | andere (toestemming : Bool)
  deriving DecidableEq, Repr

/-- Art. 3:243 lid 2: hoeveel van `bedrag` betaalt de pandgever terug? Zonder zijn toestemming blijft hij aansprakelijk uit zaakwaarneming (art. 6:200, `waarneming`) en ongerechtvaardigde verrijking (art. 6:212). `verrijking`: waarmee hij is verrijkt, voor zover vergoeding redelijk is. -/
@[artikel "3:243" 2]
def Pandkosten.terug (k : Pandkosten) (bedrag : Nat) (waarneming : Option Belangenbehartiging := none) (verrijking : Nat := 0) : Nat := match k with
  | .behoudOnderhoudOfLasten | .andere true => bedrag
  | .andere false => max (waarneming.elim 0 (·.vergoeding bedrag false 0 0)) (art6_212_vergoeding bedrag verrijking)

/-- Alleen de eerste soort valt onder de zekerheid zelf. -/
@[artikel "3:243" 2]
def Pandkosten.gedektDoorPand (k : Pandkosten) : Bool := k == .behoudOnderhoudOfLasten

/-- **De pandhouder die de verpande auto zonder overleg laat overspuiten, krijgt niets terug, tenzij het zaakwaarneming was of de pandgever er beter van werd.** Met toestemming krijgt hij alles, maar alleen behoud, onderhoud en lasten worden ook door het pand gedekt. -/
theorem art3_243_vergoedingEnDekking : let zonder := Pandkosten.andere false
    Pandkosten.behoudOnderhoudOfLasten.terug 100 = 100 ∧ Pandkosten.behoudOnderhoudOfLasten.gedektDoorPand = true ∧ (Pandkosten.andere true).terug 100 = 100 ∧ (Pandkosten.andere true).gedektDoorPand = false ∧
    zonder.terug 100 = 0 ∧ zonder.terug 100 (some {}) = 100 ∧ zonder.terug 100 (some { redelijkeGrond := false }) = 0 ∧ zonder.terug 100 (some { naarBehoren := false }) = 0 ∧ zonder.terug 100 none 30 = 30 ∧ zonder.terug 100 none 300 = 100 ∧ zonder.gedektDoorPand = false := by decide

/-- Hoe wie uit hoofde van een pandrecht een zaak onder zich heeft, voor haar zorgt (art. 3:243 lid 1 en 3:257). -/
@[artikel "3:243" 1, artikel "3:257"]
inductive Pandzorg where
  /-- Lid 1: "als een goed pandhouder". -/
  | goed
  | tekort
  /-- Art. 3:257: "in ernstige mate" tekort. -/
  | ernstigTekort
  deriving DecidableEq, Repr

@[artikel "3:243" 1]
def Pandzorg.nagekomen (z : Pandzorg) : Bool := z == .goed

/-- Wie iets vraagt of krijgt rond het pand (art. 3:251 lid 1 en 3:257). -/
@[artikel "3:251" 1, artikel "3:257"]
inductive Pandpartij where
  | pandgever
  /-- De pandhouder, of een van de pandhouders. -/
  | pandhouder
  /-- Een ander, zoals een beslaglegger. -/
  | ander
  deriving DecidableEq, Repr

/-- Wat er na slechte zorg met de zaak kan gebeuren (art. 3:257). -/
@[artikel "3:257"]
inductive Pandzaakbevel where
  | afgifteAan (p : Pandpartij)
  /-- Gerechtelijke bewaring door een derde. -/
  | bewaring
  deriving DecidableEq, Repr

/-- Art. 3:257: kan de rechtbank dit bevelen, op vordering van `eiser`? Alleen de pandgever of een pandhouder kan het vorderen, en alleen "een van hen" kan de zaak krijgen. -/
@[artikel "3:257"]
def Pandzaakbevel.mogelijk (b : Pandzaakbevel) (zorg : Pandzorg) (eiser : Pandpartij) : Bool := zorg == .ernstigTekort && eiser != .ander && b != .afgifteAan .ander

/-- **Laat de bank het verpande schilderij verstoffen, dan schiet zij tekort; pas als het ernstig is, kan de rechtbank het bij haar weghalen.** Een beslaglegger kan dat niet vragen en het schilderij ook niet krijgen. -/
theorem art3_257_schilderij : Pandzorg.goed.nagekomen = true ∧ Pandzorg.tekort.nagekomen = false ∧ Pandzorg.ernstigTekort.nagekomen = false ∧
    (Pandzaakbevel.afgifteAan .pandgever).mogelijk .ernstigTekort .pandgever = true ∧ (Pandzaakbevel.afgifteAan .pandhouder).mogelijk .ernstigTekort .pandgever = true ∧ Pandzaakbevel.bewaring.mogelijk .ernstigTekort .pandhouder = true ∧
    Pandzaakbevel.bewaring.mogelijk .tekort .pandgever = false ∧ Pandzaakbevel.bewaring.mogelijk .goed .pandgever = false ∧ Pandzaakbevel.bewaring.mogelijk .ernstigTekort .ander = false ∧ (Pandzaakbevel.afgifteAan .ander).mogelijk .ernstigTekort .pandgever = false := by decide

/-- Achterstallige rente over een gedekte vordering, per jaar (art. 3:244 en 3:263). -/
@[artikel "3:244", artikel "3:263" 1]
structure Zekerheidsrente where
  /-- Verschuldigd krachtens overeenkomst. -/
  overeengekomen : Nat := 0
  /-- Verschuldigd krachtens de wet, zoals bij verzuim (art. 6:119). -/
  wettelijk : Nat := 0
  /-- Hoeveel jaar zij openstaat. -/
  jaren : Nat
  deriving DecidableEq, Repr

/-- Art. 3:244: voor hoeveel dekt een pandrecht deze vordering? Naast de hoofdsom drie jaar rente "krachtens overeenkomst of wet". `bedongenJaren`: is anders bedongen, dan dat aantal; nul is geen rente, en `r.jaren` is alle rente. Strekt het pand niet tot zekerheid van bepaalde vorderingen maar bijvoorbeeld van alles wat de klant
schuldig wordt, dan geeft dit artikel geen rente en beslist het beding. Voor hypotheek: `art3_263_dekking`. -/
@[artikel "3:244"]
def art3_244_dekking (hoofdsom : Nat) (r : Zekerheidsrente) (bepaaldeVordering : Bool := true) (bedongenJaren : Option Nat := none) : Nat :=
  hoofdsom + (r.overeengekomen + r.wettelijk) * min r.jaren (bedongenJaren.getD (if bepaaldeVordering then 3 else 0))

/-- **Wie een schuld vijf jaar laat oplopen, heeft voor twee van die jaren rente geen voorrang, tenzij meer is bedongen.** Rente uit overeenkomst en uit de wet tellen allebei. Is minder of niets bedongen, dan geldt dat. -/
theorem art3_244_vijfJaar : let r (jaren : Nat) : Zekerheidsrente := { overeengekomen := 10, jaren }
    art3_244_dekking 1000 (r 5) = 1030 ∧ art3_244_dekking 1000 (r 3) = 1030 ∧ art3_244_dekking 1000 (r 2) = 1020 ∧ art3_244_dekking 1000 (r 5) true (some 5) = 1050 ∧ art3_244_dekking 1000 (r 5) true (some 1) = 1010 ∧ art3_244_dekking 1000 (r 5) true (some 0) = 1000 ∧
    art3_244_dekking 1000 { wettelijk := 7, jaren := 5 } = 1021 ∧ art3_244_dekking 1000 (r 5) false = 1000 ∧ art3_244_dekking 1000 (r 5) false (some 2) = 1020 := by decide

/-- Art. 3:245: pandhouder en pandgever kunnen allebei tegen derden procederen om het goed te beschermen, als de ander op tijd wordt opgeroepen. -/
@[artikel "3:245"]
def art3_245_magProcederen (eiser : Pandpartij) (anderOpgeroepen : Bool) : Bool := eiser != .ander && anderOpgeroepen

/-- **Wordt het verpande goed beschadigd, dan kan zowel de bank als de eigenaar naar de rechter, mits de ander erbij wordt geroepen.** -/
theorem art3_245_allebei (o : Bool) : art3_245_magProcederen .pandgever o = o ∧ art3_245_magProcederen .pandhouder o = o ∧ art3_245_magProcederen .ander o = false := by cases o <;> decide

/-- Wie een verpande vordering wil innen of opzeggen (art. 3:246). -/
@[artikel "3:246" 1, artikel "3:246" 2, artikel "3:246" 3, artikel "3:246" 4]
inductive Inner where
  /-- De pandhouder met deze rang; 0 is de hoogste. -/
  | pandhouder (rang : Nat)
  /-- De pandgever; `toestemmingOfMachtiging`: van de pandhouder of de kantonrechter. -/
  | pandgever (toestemmingOfMachtiging : Bool)
  deriving DecidableEq, Repr

/-- Art. 3:246 lid 1, 3 en 4: mag hij nakoming eisen en betaling ontvangen? `mededelingen`: per pandrecht de mededeling, de hoogste rang eerst; is er niets meegedeeld, dan `gedaan := false`.
Leeskeuze: de bevoegdheid gaat over als het hoogste pandrecht is meegedeeld. Lid 3 geeft haar "alleen aan de hoogst gerangschikte pandhouder"; deelt alleen een lagere mee, dan blijft de pandgever innen. Andere lezing: dan int de hoogste van hen die wel meedeelden. -/
@[artikel "3:246" 1, artikel "3:246" 3, artikel "3:246" 4]
def Inner.magInnen (i : Inner) (mededelingen : List Pandmededeling) : Bool :=
  let meegedeeld := mededelingen.head?.any (·.telt)
  match i with
  | .pandhouder rang => meegedeeld && rang == 0
  | .pandgever toestemming => !meegedeeld || toestemming

/-- **De schuldenaar betaalt vóór de mededeling aan de pandgever en erna aan de hoogste pandhouder**: zonder toestemming of machtiging mag steeds precies een van die twee innen, en een lagere pandhouder nooit. Met toestemming mag de pandgever het ook na de mededeling, naast de pandhouder. -/
theorem art3_246_een (ms : List Pandmededeling) (rang : Nat) : (Inner.pandhouder 0).magInnen ms = !(Inner.pandgever false).magInnen ms ∧ (Inner.pandhouder (rang + 1)).magInnen ms = false ∧ (Inner.pandgever true).magInnen ms = true ∧
    (Inner.pandhouder 0).magInnen [{ tekortgeschoten := true }] = true := by simp [Inner.magInnen]; decide

/-- **Deelt alleen de tweede pandhouder mee, dan mag de pandgever blijven innen**; na de mededeling van de eerste niet meer. -/
theorem art3_246_tweede : let stil : Pandmededeling := { gedaan := false }; let mee : Pandmededeling := { tekortgeschoten := true }
    [Inner.pandhouder 0, .pandhouder 1, .pandgever false].map (·.magInnen [stil, mee]) = [false, false, true] ∧ [Inner.pandhouder 0, .pandhouder 1, .pandgever false].map (·.magInnen [mee, stil]) = [true, false, false] ∧
    [Inner.pandhouder 0, .pandgever false].map (·.magInnen []) = [false, true] := by decide

/-- **Belt de bank de klant alleen op, dan mag zij de verpande factuur nog niet innen en de ondernemer nog wel.** -/
theorem art3_239_lid5_mondeling (m : Pandmededeling) (h : m.soort.lid3Geldt = true) (hs : m.schriftelijk = false) (rang : Nat) (ms : List Pandmededeling) :
    (Inner.pandhouder rang).magInnen (m :: ms) = false ∧ (Inner.pandgever false).magInnen (m :: ms) = true := by
  simp [Inner.magInnen, Pandmededeling.telt, Vorderingssoort.mededelingTelt, h, hs]

/-- Wat het opzeggen van de verpande vordering oplevert (art. 3:246 lid 2). -/
@[artikel "3:246" 2]
structure Pandopzegging where
  /-- Hij mocht opzeggen. -/
  bevoegd : Bool
  /-- Hij schond zijn plicht jegens de ander: hij deed het nodeloos. Aan de bevoegdheid doet dat niet af. -/
  plichtGeschonden : Bool
  deriving DecidableEq, Repr

/-- Art. 3:246 lid 2: opzeggen kan wie mag innen, als de vordering niet opeisbaar is en dat door opzegging kan worden. -/
@[artikel "3:246" 2]
def Inner.opzeggen (i : Inner) (mededelingen : List Pandmededeling) (opeisbaar kanDoorOpzegging nodeloos : Bool) : Pandopzegging :=
  let bevoegd := i.magInnen mededelingen && !opeisbaar && kanDoorOpzegging
  { bevoegd, plichtGeschonden := bevoegd && nodeloos }

/-- **De bank die een verpande lening nodeloos opzegt, zegt geldig op, maar moet zich tegenover de pandgever verantwoorden.** Is de vordering al opeisbaar of helpt opzeggen niet, dan valt er niets op te zeggen, en wie niet mag innen, mag ook niet opzeggen. -/
theorem art3_246_lid2_nodeloos (n : Bool) : let mee : List Pandmededeling := [{ tekortgeschoten := true }]; let bank := Inner.pandhouder 0
    bank.opzeggen mee false true n = ⟨true, n⟩ ∧ bank.opzeggen mee true true n = ⟨false, false⟩ ∧ bank.opzeggen mee false false n = ⟨false, false⟩ ∧ (Inner.pandgever false).opzeggen mee false true n = ⟨false, false⟩ ∧ (Inner.pandgever false).opzeggen [] false true n = ⟨true, n⟩ := by cases n <;> decide

/-- Art. 3:246 lid 5: op het geïnde geld komen de pandrechten te rusten als de pandhouder int, of de pandgever met machtiging van de kantonrechter. Niet als de pandgever int met toestemming van de pandhouder, of voordat het pand was meegedeeld. -/
@[artikel "3:246" 5]
def art3_246_lid5_pandOpGeinde (doorPandhouder metMachtigingKantonrechter : Bool) : Bool := doorPandhouder || metMachtigingKantonrechter

/-- **Een stille pandhouder die wacht met meedelen, verliest zijn zekerheid op elke betaling die intussen binnenkomt.** -/
theorem art3_246_wachten : (Inner.pandgever false).magInnen [{ gedaan := false }] = true ∧ art3_246_lid5_pandOpGeinde false false = false ∧ art3_246_lid5_pandOpGeinde true false = true ∧ art3_246_lid5_pandOpGeinde false true = true := by decide

/-- Art. 3:247: het stemrecht blijft bij de pandgever, tenzij anders is bedongen. Voor aandelen gelden art. 2:89 en 2:198. -/
@[artikel "3:247"]
def art3_247_stemrechtPandhouder (andersBedongen : Bool) : Bool := andersBedongen

/-! ## Verkoop (art. 3:248–3:252 en 3:254) -/

/-- Art. 3:248 lid 1 en 2: mag de pandhouder verkopen? Bij verzuim, zonder rechter; tenzij is bedongen dat de rechter het verzuim eerst vaststelt. -/
@[artikel "3:248" 1, artikel "3:248" 2]
def art3_248_magVerkopen (verzuim eerstRechterBedongen verzuimVastgesteld : Bool) : Bool := verzuim && (!eerstRechterBedongen || verzuimVastgesteld)

/-- Art. 3:248 lid 3: verkoopt een lagere pandhouder of beslaglegger, dan blijven de hogere pandrechten op het goed rusten. Gelijke of lagere rechten vallen weg. -/
@[artikel "3:248" 3]
def art3_248_blijftRusten (rangRecht rangVerkoper : Nat) : Bool := decide (rangRecht < rangVerkoper)

/-- **Zonder verzuim geen verkoop, en met een beding pas als de rechter het verzuim heeft vastgesteld** (art. 3:248 lid 1 en 2). Verkoopt de tweede pandhouder, dan blijft het eerste pandrecht rusten; het eigen en elk lager recht vervalt (lid 3). -/
theorem art3_248_wanneer (b v : Bool) (r n : Nat) : art3_248_magVerkopen false b v = false ∧ art3_248_magVerkopen true false v = true ∧ art3_248_magVerkopen true true v = v ∧ art3_248_blijftRusten r (r + 1) = true ∧ art3_248_blijftRusten (r + n) r = false := by simp [art3_248_magVerkopen, art3_248_blijftRusten]

/-- Een bericht over de verkoop van het pand aan één betrokkene: vooraf (art. 3:249) of achteraf (art. 3:252). -/
@[artikel "3:249" 1, artikel "3:249" 2, artikel "3:252"]
structure Pandbericht where
  gedaanOp : Dag
  /-- Op de wijze van de algemene maatregel van bestuur. -/
  voorgeschrevenWijze : Bool := true
  /-- Art. 3:249 lid 1: met plaats en tijd van de verkoop. -/
  plaatsEnTijd : Bool := true
  /-- Art. 3:249 lid 2: met, zo nauwkeurig mogelijk, de som waarvoor het pand kan worden gelost. -/
  lossingssom : Bool := true
  deriving DecidableEq, Repr

/-- Wat één betrokkene kreeg. -/
@[artikel "3:249" 1, artikel "3:252"]
structure Berichtstand where
  bericht : Option Pandbericht := none
  /-- "Voor zover hem dit redelijkerwijze mogelijk is": kon de pandhouder deze betrokkene zo op tijd berichten? -/
  redelijkerwijsMogelijk : Bool := true
  deriving DecidableEq, Repr

/-- Aan wie de pandhouder bericht moet geven: de schuldenaar, de pandgever, en ieder die op het goed een beperkt recht of beslag heeft (art. 3:249 lid 1 en 3:252). -/
@[artikel "3:249" 1, artikel "3:252"]
structure Pandberichten where
  schuldenaar : Berichtstand := {}
  pandgever : Berichtstand := {}
  beperktGerechtigden : List Berichtstand := []
  beslagleggers : List Berichtstand := []
  deriving DecidableEq, Repr

/-- Kreeg ieder die redelijkerwijs te bereiken was een bericht dat `goed` is? -/
@[artikel "3:249" 1, artikel "3:252"]
def Pandberichten.elk (p : Pandberichten) (goed : Pandbericht → Bool) : Bool :=
  (p.schuldenaar :: p.pandgever :: (p.beperktGerechtigden ++ p.beslagleggers)).all fun s => !s.redelijkerwijsMogelijk || s.bericht.any goed

/-- "Tenzij anders is bedongen" (art. 3:249 lid 1 en 3:252). -/
@[artikel "3:249" 1, artikel "3:252"]
inductive Berichtbeding where
  /-- Niets bedongen: de termijn van de wet. -/
  | wettelijk
  /-- Een ander aantal dagen. Bij art. 3:249 zijn dat volle dagen tussen bericht en verkoop, zodat ook bij 0 het bericht een dag eerder moet komen; het beding dat aankondigen op de dag van de verkoop zelf genoeg is, past hier niet in. -/
  | termijn (dagen : Nat)
  /-- Er hoeft geen bericht te komen. -/
  | geenBericht
  deriving DecidableEq, Repr

/-- Art. 3:249: is de verkoop naar behoren aangekondigd? Ten minste drie dagen tevoren, of zoals is bedongen. Leeskeuze: drie volle dagen ertussen; andere lezing: drie dagen terugtellen, dan is een dag later nog op tijd. -/
@[artikel "3:249" 1, artikel "3:249" 2]
def art3_249_aangekondigd (p : Pandberichten) (verkoop : Dag) (beding : Berichtbeding := .wettelijk) : Bool :=
  let opTijd (dagen : Nat) := p.elk fun b => b.voorgeschrevenWijze && b.plaatsEnTijd && b.lossingssom && decide (b.gedaanOp + dagen < verkoop)
  match beding with
  | .wettelijk => opTijd 3
  | .termijn dagen => opTijd dagen
  | .geenBericht => true

/-- **Weet alleen de schuldenaar van de verkoop, dan is er niet goed aangekondigd**: ook de pandgever, een beperkt gerechtigde en een beslaglegger horen het, met plaats, tijd en lossingssom. Wie redelijkerwijs niet te bereiken was, telt niet mee. Verkoop op dag 14: bericht op dag 10 is op tijd, op dag 11 niet, tenzij twee dagen zijn bedongen. -/
theorem art3_249_ieder : let wel (d : Dag) : Berichtstand := { bericht := some { gedaanOp := d } }; let allen : Pandberichten := { schuldenaar := wel 10, pandgever := wel 10 }; let kort : Pandberichten := { allen with pandgever := wel 11 }; let met (b : Pandbericht) := art3_249_aangekondigd { allen with pandgever := { bericht := some b } } 14
    art3_249_aangekondigd allen 14 = true ∧ art3_249_aangekondigd kort 14 = false ∧ art3_249_aangekondigd kort 14 (.termijn 2) = true ∧ art3_249_aangekondigd kort 14 (.termijn 3) = false ∧ art3_249_aangekondigd allen 14 (.termijn 7) = false ∧ art3_249_aangekondigd {} 14 .geenBericht = true ∧
    art3_249_aangekondigd { allen with schuldenaar := {} } 14 = false ∧ art3_249_aangekondigd { allen with pandgever := {} } 14 = false ∧ art3_249_aangekondigd { allen with pandgever := { redelijkerwijsMogelijk := false } } 14 = true ∧
    art3_249_aangekondigd { allen with beslagleggers := [{}] } 14 = false ∧ art3_249_aangekondigd { allen with beperktGerechtigden := [{}] } 14 = false ∧ art3_249_aangekondigd { allen with beslagleggers := [wel 10], beperktGerechtigden := [wel 9] } 14 = true ∧
    met { gedaanOp := 10, plaatsEnTijd := false } = false ∧ met { gedaanOp := 10, lossingssom := false } = false ∧ met { gedaanOp := 10, voorgeschrevenWijze := false } = false := by decide

/-- Art. 3:249 lid 2 en 3:269: lossen kan tot de verkoop (bij hypotheek tot de toewijzing ter veiling of de goedkeuring van de onderhandse verkoop), door alles te betalen met de executiekosten. -/
@[artikel "3:249" 2, artikel "3:269"]
def gelost (betaald verschuldigd executiekosten : Nat) (voorVerkoop : Bool) : Bool := voorVerkoop && decide (verschuldigd + executiekosten ≤ betaald)

/-- **Betaalt de schuldenaar zijn hele schuld maar niet de executiekosten, dan is er niet gelost.** Schuld en kosten samen zijn precies genoeg, tot de verkoop; daarna helpt betalen niet meer. -/
theorem art3_249_kosten (v k : Nat) : (0 < k → gelost v v k true = false) ∧ gelost (v + k) v k true = true ∧ gelost (v + k) v k false = false := by
  refine ⟨fun h => ?_, by simp [gelost], by simp [gelost]⟩
  simp [gelost]; omega

/-- Hoe het pand wordt verkocht (art. 3:250 en 3:251). -/
@[artikel "3:250" 1, artikel "3:250" 2, artikel "3:250" 3, artikel "3:251" 1, artikel "3:251" 2]
inductive Pandverkoop where
  /-- Art. 3:250 lid 1: in het openbaar; `gebruikelijk`: naar de plaatselijke gewoonten en op de gebruikelijke voorwaarden. -/
  | openbaar (gebruikelijk : Bool)
  /-- Art. 3:250 lid 2: op een markt waar de goederen verhandelbaar zijn, door een tussenpersoon in het vak, volgens de regels en gebruiken daar. -/
  | markt (verhandelbaar tussenpersoonInHetVak volgensGebruik : Bool)
  /-- Art. 3:250 lid 2: hetzelfde ter beurze, door een bevoegde tussenpersoon. -/
  | beurs (verhandelbaar bevoegdeTussenpersoon volgensRegels : Bool)
  /-- Art. 3:251 lid 1: de voorzieningenrechter bepaalt een andere wijze; `uitgesloten`: dat was anders bedongen. -/
  | doorRechterBepaald (opVerzoekVan : Pandpartij) (uitgesloten : Bool)
  /-- Art. 3:251 lid 1: de pandhouder houdt het voor een door de rechter bepaald bedrag. -/
  | verblijfBijPandhouder (opVerzoekVan : Pandpartij) (uitgesloten : Bool)
  /-- Art. 3:251 lid 2: een afspraak met de pandgever; `naVerzuim`: gemaakt nadat de pandhouder mocht verkopen (`art3_248_magVerkopen`); `anderenWerkenMee`: beperkt gerechtigden en beslagleggers, als die er zijn. -/
  | afgesproken (naVerzuim anderenWerkenMee : Bool)
  deriving DecidableEq, Repr

@[artikel "3:250" 1, artikel "3:250" 2, artikel "3:251" 1, artikel "3:251" 2]
def Pandverkoop.toegestaan : Pandverkoop → Bool
  | .openbaar gebruikelijk => gebruikelijk
  | .markt verhandelbaar tussenpersoon regels | .beurs verhandelbaar tussenpersoon regels => verhandelbaar && tussenpersoon && regels
  | .doorRechterBepaald van uitgesloten => van != .ander && !uitgesloten
  | .verblijfBijPandhouder van uitgesloten => van == .pandhouder && !uitgesloten
  | .afgesproken na mee => na && mee

/-- **Vooraf afspreken dat het pand onderhands mag worden verkocht, werkt niet; achteraf wel.** Zo kan een pandhouder de zwakke positie van de pandgever bij het sluiten van de lening niet gebruiken (vergelijk art. 3:235). -/
theorem art3_251_vooraf (m : Bool) : (Pandverkoop.afgesproken false m).toegestaan = false ∧ (Pandverkoop.afgesproken true true).toegestaan = true ∧ (Pandverkoop.afgesproken true false).toegestaan = false := ⟨rfl, rfl, rfl⟩

/-- **De bank mag het verpande graan niet zelf op de markt verkopen**: daarvoor is een tussenpersoon nodig, en de regels van die markt of beurs gelden (art. 3:250 lid 2). -/
theorem art3_250_tussenpersoon (v t g : Bool) : (Pandverkoop.markt v false g).toegestaan = false ∧ (Pandverkoop.beurs v false g).toegestaan = false ∧ (Pandverkoop.markt v t g).toegestaan = (v && t && g) ∧ (Pandverkoop.beurs v t g).toegestaan = (v && t && g) ∧ (Pandverkoop.openbaar g).toegestaan = g := by cases v <;> cases t <;> decide +revert

/-- **Ook de pandgever kan de rechter om een andere wijze van verkoop vragen, maar het pand laten houden kan alleen op verzoek van de pandhouder zelf** (art. 3:251 lid 1). Een ander kan geen van beide vragen, en een beding kan beide uitsluiten. -/
theorem art3_251_verzoek (p : Pandpartij) : [Pandpartij.pandgever, .pandhouder, .ander].map (fun v => ((Pandverkoop.doorRechterBepaald v false).toegestaan, (Pandverkoop.verblijfBijPandhouder v false).toegestaan)) = [(true, false), (true, true), (false, false)] ∧
    (Pandverkoop.doorRechterBepaald p true).toegestaan = false ∧ (Pandverkoop.verblijfBijPandhouder p true).toegestaan = false := by cases p <;> decide

/-- Art. 3:250 lid 3: mag de pandhouder meebieden? Bij een verkoop volgens art. 3:250 wel. `none`: bij een andere wijze (art. 3:251) zegt dit lid het niet; dan beslissen de rechter of de afspraak. -/
@[artikel "3:250" 3]
def Pandverkoop.pandhouderBiedtMee : Pandverkoop → Option Bool
  | .openbaar .. | .markt .. | .beurs .. => some true
  | _ => none

/-- **De pandhouder mag het pand niet zomaar houden, maar het op de veiling wel kopen** (art. 3:235 tegenover 3:250 lid 3). Bepaalt de rechter of een afspraak een andere wijze, dan volgt uit dit lid geen bevoegdheid en ook geen verbod. -/
theorem art3_250_lid3_meebieden (a b c : Bool) (p : Pandpartij) : art3_235_toeeigeningsbeding = .nietig ∧ (Pandverkoop.openbaar a).pandhouderBiedtMee = some true ∧ (Pandverkoop.markt a b c).pandhouderBiedtMee = some true ∧ (Pandverkoop.beurs a b c).pandhouderBiedtMee = some true ∧
    (Pandverkoop.afgesproken a b).pandhouderBiedtMee = none ∧ (Pandverkoop.doorRechterBepaald p a).pandhouderBiedtMee = none ∧ (Pandverkoop.verblijfBijPandhouder p a).pandhouderBiedtMee = none := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Art. 3:252 (ook bij art. 3:255 lid 2): de laatste dag om te melden dat er is verkocht: de volgende dag. De Algemene termijnenwet geldt hier niet (art. 7A:2031 lid 1), dus ook op zondag of een feestdag. `none`: er hoeft niets te worden gemeld. -/
@[artikel "3:252", artikel "3:255" 2]
def art3_252_meldenTot (verkoop : Dag) (beding : Berichtbeding := .wettelijk) : Option Dag := match beding with
  | .wettelijk => art7A_2031_einddag .art3_252 verkoop (.dagen 1)
  | .termijn dagen => some (verkoop + dagen)
  | .geenBericht => none

/-- **Verkocht op vrijdag 9 februari 2024: melden kan tot en met zaterdag**, niet tot maandag. Is een week bedongen, dan tot en met de volgende vrijdag. -/
theorem art3_252_weekend : let vrijdag := Datum.nr ⟨2024, 2, 9⟩
    art3_252_meldenTot vrijdag = some (Datum.nr ⟨2024, 2, 10⟩) ∧ art3_252_meldenTot vrijdag (.termijn 7) = some (Datum.nr ⟨2024, 2, 16⟩) ∧ art3_252_meldenTot vrijdag .geenBericht = none := by decide +kernel

/-- Art. 3:252: is de verkoop naar behoren gemeld? Aan dezelfde personen als vooraf, op de voorgeschreven wijze, vanaf de verkoop tot en met de laatste dag. Bij geld (art. 3:255 lid 2) is `verkoop` de dag waarop de pandhouder zich uit het pand voldeed. -/
@[artikel "3:252", artikel "3:255" 2]
def art3_252_gemeld (p : Pandberichten) (verkoop : Dag) (beding : Berichtbeding := .wettelijk) : Bool :=
  (art3_252_meldenTot verkoop beding).all fun laatste => p.elk fun b => b.voorgeschrevenWijze && decide (verkoop ≤ b.gedaanOp) && decide (b.gedaanOp ≤ laatste)

/-- **Ook de beslaglegger hoort uiterlijk de volgende dag dat het pand is verkocht**, tenzij een week is bedongen of hij niet te bereiken was. De aankondiging van voor de verkoop telt niet als melding. Verkoop op dinsdag 6 februari 2024. -/
theorem art3_252_volgendeDag : let v := Datum.nr ⟨2024, 2, 6⟩; let op (d : Dag) (wijze : Bool) : Berichtstand := { bericht := some { gedaanOp := d, voorgeschrevenWijze := wijze, plaatsEnTijd := false, lossingssom := false } }; let met (s : Berichtstand) : Pandberichten := { schuldenaar := op v true, pandgever := op (v + 1) true, beslagleggers := [s] }
    art3_252_gemeld (met (op (v + 1) true)) v = true ∧ art3_252_gemeld (met (op (v + 2) true)) v = false ∧ art3_252_gemeld (met (op (v + 2) true)) v (.termijn 7) = true ∧ art3_252_gemeld (met (op (v - 1) true)) v = false ∧ art3_252_gemeld (met (op v false)) v = false ∧
    art3_252_gemeld (met {}) v = false ∧ art3_252_gemeld (met { redelijkerwijsMogelijk := false }) v = true ∧ art3_252_gemeld {} v .geenBericht = true := by decide +kernel

/-- Een zaak die samen met een verhypothekeerd goed kan worden verkocht (art. 3:254 lid 1). -/
@[artikel "3:254" 1]
inductive Hypotheekhulpzaak where
  /-- Volgens verkeersopvatting bestemd om een bepaalde onroerende zaak duurzaam te dienen, en door haar vorm als zodanig te herkennen. -/
  | dientOnroerendeZaak (bestemd vormHerkenbaar : Bool)
  /-- Een machine of werktuig, bestemd om daarmee een bedrijf uit te oefenen in een bepaalde fabriek of werkplaats, die daartoe is ingericht. -/
  | bedrijfsmachine (bestemd fabriekIngericht : Bool)
  deriving DecidableEq, Repr

@[artikel "3:254" 1]
def Hypotheekhulpzaak.voldoet : Hypotheekhulpzaak → Bool
  | .dientOnroerendeZaak bestemd vorm => bestemd && vorm
  | .bedrijfsmachine bestemd ingericht => bestemd && ingericht

/-- Art. 3:254 lid 1: kan de schuldeiser pand en hypotheek samen volgens de hypotheekregels executeren? Als dat is bedongen, de zaak volgens art. 3:237 stil is verpand, en voor dezelfde vordering ook hypotheek rust op die onroerende zaak, fabriek of werkplaats, of op een beperkt recht daarop (`hypotheekZelfdeVordering`). -/
@[artikel "3:254" 1]
def art3_254_magSamen (z : Hypotheekhulpzaak) (stilPand hypotheekZelfdeVordering bedongen : Bool) : Bool := z.voldoet && stilPand && hypotheekZelfdeVordering && bedongen

/-- Volgens welke regels het pand wordt uitgewonnen (art. 3:254 lid 2). -/
@[artikel "3:254" 2]
inductive Pandexecutieregels where
  /-- Art. 3:248–3:253. -/
  | pand
  /-- Art. 3:268–3:273, van overeenkomstige toepassing. -/
  | hypotheek
  deriving DecidableEq, Repr

/-- Art. 3:254 lid 2: "Executeert de schuldeiser overeenkomstig het beding", dan gelden de hypotheekregels. Het beding geeft een bevoegdheid: verkoopt hij alleen het pand, dan blijven de pandregels gelden. -/
@[artikel "3:254" 2]
def art3_254_regels (magSamen volgensBeding : Bool) : Pandexecutieregels := if magSamen && volgensBeding then .hypotheek else .pand

/-- Art. 3:254 lid 3: kan het beding in de registers waarin de hypotheek staat? Alleen "onder vermelding van de pandrechten waarop het betrekking heeft". -/
@[artikel "3:254" 3]
def art3_254_inschrijfbaar (magSamen pandrechtenVermeld : Bool) : Bool := magSamen && pandrechtenVermeld

/-- **De bank mag de verpande machines met de fabriek meeverkopen, maar het hoeft niet**: verkoopt zij alleen de machines, dan gelden de gewone pandregels. Een machine zonder daartoe ingerichte fabriek, een zaak die niet aan haar vorm te herkennen is, vuistpand, een andere vordering of geen beding: dan kan het niet. -/
theorem art3_254_machines (b v : Bool) : let machine := Hypotheekhulpzaak.bedrijfsmachine true true; let mag := art3_254_magSamen machine true true true
    mag = true ∧ art3_254_magSamen (.dientOnroerendeZaak true true) true true true = true ∧ art3_254_regels mag true = .hypotheek ∧ art3_254_regels mag false = .pand ∧ art3_254_regels false b = .pand ∧ art3_254_inschrijfbaar mag v = v ∧ art3_254_inschrijfbaar false v = false ∧
    [Hypotheekhulpzaak.bedrijfsmachine true false, .bedrijfsmachine false true, .dientOnroerendeZaak true false, .dientOnroerendeZaak false true].any (art3_254_magSamen · true true true) = false ∧
    art3_254_magSamen machine false true true = false ∧ art3_254_magSamen machine true false true = false ∧ art3_254_magSamen machine true true false = false := by cases b <;> cases v <;> decide

/-! ## De opbrengst (art. 3:253 en 3:255) -/

/-- De verkoop van een pand door een van de pandhouders (art. 3:253 lid 1). -/
@[artikel "3:253" 1]
structure Pandexecutie where
  opbrengst : Nat
  kosten : Nat := 0
  /-- Per pandhouder het bedrag waarvoor hij pandrecht heeft, de hoogste rang eerst. -/
  pandhouders : List Nat
  /-- De rang van wie verkoopt; 0 is de hoogste. -/
  verkoper : Nat := 0
  /-- Er is een ander beperkt recht dat door de executie vervalt, of beslag op het goed of de opbrengst. -/
  anderRechtOfBeslag : Bool := false
  deriving DecidableEq, Repr

/-- De netto-opbrengst: na de kosten van executie. -/
@[artikel "3:253" 1]
def Pandexecutie.netto (e : Pandexecutie) : Nat := e.opbrengst - e.kosten

/-- De verkoper en de lagere pandhouders, "wier recht op het goed door de executie is vervallen". Hogere pandrechten blijven op het goed rusten (art. 3:248 lid 3) en delen dus niet mee. -/
@[artikel "3:253" 1, artikel "3:248" 3]
def Pandexecutie.vervallen (e : Pandexecutie) : List Nat := (e.pandhouders.zipIdx.filter fun p => !art3_248_blijftRusten p.2 e.verkoper).map (·.1)

/-- Wat de verkoper mag afhouden, en wat daarna al volgt voor de lagere pandhouders. Zijn er alleen lagere pandhouders, dan volgt wat hun volgens hun rang toekomt.
Is er ook beslag of een ander beperkt recht, dan staat hier alleen wat de verkoper voorlopig afhoudt; de rest wacht op overeenstemming of een rangregeling (art. 490b lid 1 en 2 Rv). Ook zijn deel staat dan niet vast: hem komt toe wat "krachtens zijn rang" van hem is, en gaat het beslag of het andere recht voor, dan moet hij na tegenspraak terugbetalen wat hij te veel afhield (lid 4). -/
@[artikel "3:253" 1]
def Pandexecutie.verdeling (e : Pandexecutie) : List Nat := (verdeelOpbrengst e.netto ((if e.anderRechtOfBeslag then e.vervallen.take 1 else e.vervallen).map ([·]))).map List.sum

/-- Wat er overblijft als de verkoper het zijne heeft afgehouden. -/
@[artikel "3:253" 1]
def Pandexecutie.overschot (e : Pandexecutie) : Nat := e.netto - e.verdeling.headD 0

/-- Wat de verkoper aan de pandgever uitkeert. `none`: er zijn lagere pandhouders, andere gerechtigden of beslagleggers; dan verdeelt hij het overschot volgens art. 490b Rv: zoals zij het met de pandgever eens worden, en anders stort hij het bij een bewaarder. -/
@[artikel "3:253" 1]
def Pandexecutie.voorPandgever (e : Pandexecutie) : Option Nat := if e.anderRechtOfBeslag || decide (1 < e.vervallen.length) then none else some e.overschot

/-- **Verkoopt de tweede pandhouder, dan krijgt de eerste niets uit de opbrengst: diens pandrecht blijft op het goed rusten.** Een pand brengt 1000 op, met 100 kosten; de eerste heeft 700 te vorderen, de tweede 500. Verkoopt de eerste, dan krijgt hij 700 en de tweede 200. -/
theorem art3_253_tweedeVerkoopt : let e : Pandexecutie := { opbrengst := 1000, kosten := 100, pandhouders := [700, 500] }
    e.verdeling = [700, 200] ∧ e.overschot = 200 ∧ e.voorPandgever = none ∧ { e with verkoper := 1 }.verdeling = [500] ∧ { e with verkoper := 1 }.voorPandgever = some 400 := by decide

/-- **Ligt er beslag, dan gaat het overschot niet zomaar naar de pandgever.** Is er verder niemand, dan wel. -/
theorem art3_253_beslag : let e : Pandexecutie := { opbrengst := 1000, kosten := 100, pandhouders := [700] }
    e.voorPandgever = some 200 ∧ { e with anderRechtOfBeslag := true }.voorPandgever = none ∧ { e with anderRechtOfBeslag := true }.overschot = 200 ∧ { e with opbrengst := 500 }.voorPandgever = some 0 ∧ { e with opbrengst := 500 }.verdeling = [400] := by decide

/-- **Ligt er beslag, dan staat niet vast dat de tweede pandhouder krijgt wat de eerste overlaat**: het beslag kan ouder zijn dan zijn pandrecht. De verkoper mag voorlopig 700 afhouden, en minder als na tegenspraak blijkt dat het beslag ook voor hem gaat (art. 490b lid 4 Rv); de andere 200 worden volgens art. 490b Rv verdeeld. -/
theorem art3_253_beslagVoorTweede : let e : Pandexecutie := { opbrengst := 1000, kosten := 100, pandhouders := [700, 500], anderRechtOfBeslag := true }
    e.verdeling = [700] ∧ e.overschot = 200 ∧ e.voorPandgever = none ∧ { e with anderRechtOfBeslag := false }.verdeling = [700, 200] ∧ { e with verkoper := 1 }.verdeling = [500] := by decide

/-- **Wie geen pandrecht heeft, houdt niets af**: alles is dan overschot. -/
theorem art3_253_zonderPand (o k : Nat) (b : Bool) : ({ opbrengst := o, kosten := k, pandhouders := [], anderRechtOfBeslag := b } : Pandexecutie).overschot = o - k := by
  cases b <;> simp [Pandexecutie.overschot, Pandexecutie.verdeling, Pandexecutie.vervallen, Pandexecutie.netto, verdeelOpbrengst]

/-- **De volgorde beslist**: had de pandhouder met 500 de hoogste rang, dan kreeg hij alles, en die met 700 nog 400 in plaats van 700. -/
theorem art3_253_andersom : ({ opbrengst := 1000, kosten := 100, pandhouders := [500, 700] } : Pandexecutie).verdeling = [500, 400] := by decide

/-- **Er wordt nooit meer verdeeld dan de netto-opbrengst.** -/
theorem art3_253_nietMeer (e : Pandexecutie) : e.verdeling.sum ≤ e.netto := art3_277_nietMeer e.netto _

vereist WetboekVanBurgerlijkeRechtsvordering art "490b" voor Pandexecutie.verdeling omdat "art. 3:253 lid 1: het deel van lagere pandhouders als er ook beslag of een ander recht is, en terugbetalen wat de verkoper te veel afhield (lid 4)"
vereist WetboekVanBurgerlijkeRechtsvordering art "490b" voor Pandexecutie.voorPandgever omdat "art. 3:253 lid 1: handelen bij andere gerechtigden en beslagleggers"

/-- Mag de pandhouder een uitkering verrekenen met wat hij nog te vorderen heeft (art. 3:253 lid 2)? -/
@[artikel "3:253" 2]
structure Pandverrekening where
  /-- De uitkering gaat naar de pandgever, niet naar een andere gerechtigde. -/
  aanPandgever : Bool
  /-- Faillissement, surseance of vereffening van zijn nalatenschap. -/
  failliet : Bool := false
  schuldsanering : Bool := false
  /-- Pand, vordering en schuld zijn van na de uitspraak tot schuldsanering. -/
  allesNaSchuldsanering : Bool := false
  deriving DecidableEq, Repr

@[artikel "3:253" 2]
def Pandverrekening.toegestaan (p : Pandverrekening) : Bool := p.aanPandgever && !p.failliet && (!p.schuldsanering || p.allesNaSchuldsanering)

/-- **Verrekenen kan alleen met wat de pandgever zelf krijgt, en bij schuldsanering alleen als alles van daarna is.** -/
theorem art3_253_lid2_verrekenen (n : Bool) : ({ aanPandgever := true, allesNaSchuldsanering := n } : Pandverrekening).toegestaan = true ∧ ({ aanPandgever := false } : Pandverrekening).toegestaan = false ∧ ({ aanPandgever := true, schuldsanering := true, allesNaSchuldsanering := n } : Pandverrekening).toegestaan = n := by cases n <;> decide

/-- **De bank mag het overschot niet houden voor een andere lening als de klant failliet is.** -/
theorem art3_253_faillissement (p : Pandverrekening) (h : p.failliet = true) : p.toegestaan = false := by simp [Pandverrekening.toegestaan, h]

/-- Art. 3:255 lid 1: bestaat het pand uit geld, dan mag de pandhouder zich meteen voldoen zodra zijn vordering opeisbaar is, zonder aankondiging en zonder verzuim. Hij moet het als de pandgever het vraagt en in die valuta mag betalen. -/
@[artikel "3:255" 1]
def art3_255_magNemen (geld opeisbaar : Bool) : Bool := geld && opeisbaar

@[artikel "3:255" 1]
def art3_255_moetNemen (geld opeisbaar pandgeverVordert valutaBevoegd : Bool) : Bool := art3_255_magNemen geld opeisbaar && pandgeverVordert && valutaBevoegd

/-- **Is geld verpand, dan hoeft de bank niets vooraf aan te kondigen, maar achteraf moet zij het wel melden** (art. 3:255). Zij mag het nemen zodra haar vordering opeisbaar is, en moet dat als de pandgever het vraagt en in die valuta mag betalen. -/
theorem art3_255_geld (g o v b : Bool) : art3_255_magNemen g o = (g && o) ∧ art3_255_moetNemen true true v b = (v && b) ∧ art3_255_moetNemen true false v b = false ∧ art3_255_moetNemen false o v b = false ∧ art3_252_gemeld {} 10 = false := ⟨rfl, by cases v <;> cases b <;> rfl, rfl, by cases o <;> rfl, by decide +kernel⟩

/-! ## Einde en misbruik (art. 3:256–3:258) -/

/-- Wat na het einde van het pandrecht moet gebeuren (art. 3:256). -/
@[artikel "3:256"]
inductive Pandeindeplicht where
  /-- Doen wat nodig is opdat de pandgever de hem toekomende feitelijke macht herkrijgt. -/
  | machtTeruggeven
  /-- Een schriftelijk bewijs dat het pandrecht is geëindigd. -/
  | schriftelijkBewijs
  deriving DecidableEq, Repr

/-- Art. 3:256: wat moet de pandhouder doen? Het bewijs alleen "desverlangd". Heeft iemand een beperkt recht op de gedekte vordering, dan rust op hem een overeenkomstige verplichting: `opVordering`. -/
@[artikel "3:256"]
def art3_256_plichten (tenietgegaan bewijsVerlangd : Bool) (wie : Pandpartij) (opVordering : Bool := false) : List Pandeindeplicht :=
  if tenietgegaan && (wie == .pandhouder || opVordering) then .machtTeruggeven :: if bewijsVerlangd then [.schriftelijkBewijs] else [] else []

/-- **Is de lening afbetaald, dan geeft de bank het horloge terug, en een bewijs als de klant daarom vraagt.** Ook wie een pandrecht op de vordering van de bank had, moet meewerken. Zolang het pand er is, geldt dit niet, en voor een buitenstaander nooit. -/
theorem art3_256_afbetaald (b o : Bool) : art3_256_plichten true true .pandhouder = [.machtTeruggeven, .schriftelijkBewijs] ∧ art3_256_plichten true false .pandhouder = [.machtTeruggeven] ∧ art3_256_plichten true true .ander true = [.machtTeruggeven, .schriftelijkBewijs] ∧
    art3_256_plichten true b .ander = [] ∧ art3_256_plichten false b .pandhouder o = [] := by cases b <;> cases o <;> decide

/-- Hoe een pandrecht eindigt, naast art. 3:81 lid 2 (art. 3:258). -/
@[artikel "3:258" 1, artikel "3:258" 2]
inductive Pandeinde where
  /-- Lid 1: het goed, dat zo was verpand, komt in de macht van de pandgever. -/
  | terugBijPandgever (g : Goed) (vestiging : Pandvestiging)
  /-- Lid 2: afstand bij overeenkomst; de toestemming van de pandhouder blijkt uit een schriftelijke verklaring, of uit een elektronische volgens art. 6:227a lid 1. -/
  | afstand (schriftelijk : Bool) (elektronisch : Option ElektronischeVorm := none)
  deriving DecidableEq, Repr

/-- Eindigt het pandrecht? Lid 1 geldt alleen voor "een in pand gegeven goed als bedoeld in artikel 236 lid 1", en niet als het stil werd gevestigd. -/
@[artikel "3:258" 1, artikel "3:258" 2]
def Pandeinde.eindigt : Pandeinde → Bool
  | .terugBijPandgever g vestiging => g.pandAlsZaak && vestiging != .stil
  | .afstand schriftelijk elektronisch => Afstandsverklaring.voldoet { schriftelijk, elektronisch }

/-- **Mondeling een pandrecht prijsgeven kan niet, per e-mail alleen als aan alle eisen van art. 6:227a is voldaan.** -/
theorem art3_258_lid2_vorm (e : ElektronischeVorm) : (Pandeinde.afstand false).eindigt = false ∧ (Pandeinde.afstand true).eindigt = true ∧
    ((Pandeinde.afstand false (some e)).eindigt = true ↔ e = ⟨true, true, true, true⟩) := by
  obtain ⟨a, b, c, d⟩ := e
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- **Afstand van pand volgens art. 3:258 lid 2 is ook afstand volgens art. 3:81 lid 2 onder c**, op welk goed het pand ook rust. Is er niet zo geleverd als art. 3:98 vraagt, dan hangt alles van de verklaring af. -/
theorem art3_258_lid2_alsTenietgaan (g : Goed) (s : Bool) (e : Option ElektronischeVorm) : let o (g : Goed) : Overdracht := { goed := .beperktRecht .pand g, handeling := .afstand, levering := .akte }
    ((Pandeinde.afstand s e).eindigt = true → (Tenietgaan.afstand (o g) {} (some ⟨s, e⟩)).voltooid = true) ∧ (Tenietgaan.afstand (o voorbeeldFiets) {} (some ⟨s, e⟩)).voltooid = (Pandeinde.afstand s e).eindigt := by
  have h : Overdracht.geldig { goed := .beperktRecht .pand voorbeeldFiets, handeling := .afstand, levering := .akte } = false := by decide
  refine ⟨fun hv => ?_, ?_⟩ <;>
    simp_all [Tenietgaan.voltooid, Pandeinde.eindigt, Overdrachtstitel.geldig, Overdracht.voorwaardeLaatToe, art3_84_lid4_isRechthebbende]

/-- **Geeft de bank van lening het horloge "even" terug, dan is zij haar pand kwijt; een stil pand gaat daardoor niet verloren.** Dat laatste moet ook wel: bij stil pand heeft de pandgever de zaak de hele tijd. Voor openbaar pand op een vordering geldt lid 1 niet. -/
theorem art3_258_horloge (e : Bool) : (Pandeinde.terugBijPandgever voorbeeldFiets (.inMacht e)).eindigt = true ∧ (Pandeinde.terugBijPandgever voorbeeldFiets .stil).eindigt = false ∧ (Pandeinde.terugBijPandgever (.vordering .opNaam) (.zoalsLevering .akteEnMededeling)).eindigt = false := by cases e <;> decide

/-! ## Certificaathouders (art. 3:259) -/

/-- Hoe de certificaten zijn uitgegeven (art. 3:259 lid 2). -/
@[artikel "3:259" 1, artikel "3:259" 2]
inductive Certificering where
  /-- Van aandelen op naam; met medewerking van de vennootschap of met vergaderrecht volgens de statuten. -/
  | aandelenOpNaam (medewerking vergaderrecht : Bool)
  /-- Van schuldvorderingen op naam; met medewerking van de schuldenaar of met mededeling aan hem. -/
  | vorderingenOpNaam (medewerking meegedeeld : Bool)
  | aanToonder
  deriving DecidableEq, Repr

/-- Hebben de certificaathouders naast hun vordering op de uitgever (`Certificering.rechten`) samen een pandrecht op de onderliggende aandelen of vorderingen? -/
@[artikel "3:259" 1, artikel "3:259" 2]
def Certificering.pandrecht : Certificering → Bool
  | .aandelenOpNaam a b | .vorderingenOpNaam a b => a || b
  | .aanToonder => true

/-- Wat certificaathouders hebben (art. 3:259 lid 1 en 2). -/
@[artikel "3:259" 1, artikel "3:259" 2]
inductive Certificaatrecht where
  /-- Lid 1: een vordering op de uitgever van de certificaten tot uitkering van wat is toegezegd. -/
  | vorderingOpUitgever
  /-- Lid 2: "tevens gezamenlijk" een pandrecht. -/
  | gezamenlijkPandrecht
  deriving DecidableEq, Repr

@[artikel "3:259" 1, artikel "3:259" 2]
def Certificering.rechten (c : Certificering) : List Certificaatrecht := .vorderingOpUitgever :: if c.pandrecht then [.gezamenlijkPandrecht] else []

/-- **Elke certificaathouder heeft een vordering op de uitgever, ook zonder pandrecht.** Certificaten van aandelen op naam zonder medewerking en vergaderrecht geven alleen die vordering. Mededeling helpt daar niet; de tweede zin van lid 2 geldt alleen voor schuldvorderingen. -/
theorem art3_259_zonderMedewerking (c : Certificering) : c.rechten.contains .vorderingOpUitgever = true ∧ (Certificering.aandelenOpNaam false false).rechten = [.vorderingOpUitgever] ∧ (Certificering.vorderingenOpNaam false false).rechten = [.vorderingOpUitgever] ∧
    [Certificering.aandelenOpNaam true false, .aandelenOpNaam false true, .vorderingenOpNaam true false, .vorderingenOpNaam false true, .aanToonder].all (·.pandrecht) = true ∧ Certificering.aanToonder.rechten = [.vorderingOpUitgever, .gezamenlijkPandrecht] := ⟨by simp [Certificering.rechten], by decide⟩

/-- Wat een pandhouder met zijn pand kan doen; het pandrecht van certificaathouders geeft "alleen" het laatste (art. 3:259 lid 3). -/
@[artikel "3:259" 3]
inductive Certificaatpandbevoegdheid where
  | innen
  | zelfVerkopen
  /-- Het pand doen verkopen door een bewindvoerder. -/
  | doenVerkopen
  deriving DecidableEq, Repr

/-- Een verkoop van de onderliggende aandelen of vorderingen voor de certificaathouders (art. 3:259 lid 3). De voorzieningenrechter kan ook andere maatregelen bevelen in het belang van wie niet instemde, op verlangen van elke houder of ambtshalve. -/
@[artikel "3:259" 3]
structure Certificaatverkoop where
  certificering : Certificering
  nietUitbetaald : Bool := true
  /-- Op verzoek van een certificaathouder benoemd door de voorzieningenrechter van het arrondissement waar de uitgever woont. -/
  bewindvoerderBenoemd : Bool := true
  /-- Bepaalde de voorzieningenrechter dat hij de verkoop moet goedkeuren, dan of hij dat deed; `none`: niet bepaald. -/
  goedkeuring : Option Bool := none
  /-- De omvang van het pand, in willekeurige eenheden. -/
  pand : Nat
  /-- Hoeveel van de `totaal` certificaten bij houders zijn die met de verkoop instemmen. -/
  instemmend : Nat
  totaal : Nat
  deriving DecidableEq, Repr

/-- Art. 3:259 lid 3: wat kan er namens de certificaathouders met het pand gebeuren? Zonder "dit pandrecht" niets. -/
@[artikel "3:259" 3]
def Certificaatverkoop.mag (v : Certificaatverkoop) (b : Certificaatpandbevoegdheid) : Bool := b == .doenVerkopen && v.certificering.pandrecht && v.nietUitbetaald && v.bewindvoerderBenoemd && v.goedkeuring.getD true

/-- Hoeveel van het pand kan ten hoogste worden verkocht? Een kleiner deel mag ook: "geheel of gedeeltelijk". Stemmen niet alle houders in, dan alleen het deel dat met het recht van de anderen overeenkomt. -/
@[artikel "3:259" 3]
def Certificaatverkoop.teVerkopen (v : Certificaatverkoop) : Nat := if v.mag .doenVerkopen then v.pand * v.instemmend / v.totaal else 0

/-- Hoeveel certificaten blijven er over als alles is verkocht wat kan (`teVerkopen`)? Bij verkoop van een kleiner deel zegt dit niets. Na de verdeling van de opbrengst zijn de rechten van wie instemde teniet; wie niet instemde, houdt de zijne. -/
@[artikel "3:259" 3]
def Certificaatverkoop.overblijvend (v : Certificaatverkoop) (opbrengstVerdeeld : Bool) : Nat := if v.mag .doenVerkopen && opbrengstVerdeeld then v.totaal - v.instemmend else v.totaal

/-- **Zonder pandrecht valt er voor certificaathouders niets te verkopen, ook al betaalt de uitgever niet uit.** Met pandrecht wordt bij drie van de vier certificaten ten hoogste driekwart van 200 aandelen verkocht, en alleen de vierde houder houdt zijn recht. Betaalt de uitgever wel, is er geen bewindvoerder of weigert de voorzieningenrechter zijn goedkeuring, dan gebeurt er niets.
Innen of zelf verkopen kunnen de houders nooit. -/
theorem art3_259_lid3_verkoop : let v : Certificaatverkoop := { certificering := .aanToonder, pand := 200, instemmend := 3, totaal := 4 }; let geen : List Certificaatverkoop := [{ v with certificering := .aandelenOpNaam false false }, { v with nietUitbetaald := false }, { v with bewindvoerderBenoemd := false }, { v with goedkeuring := some false }]
    v.teVerkopen = 150 ∧ v.overblijvend true = 1 ∧ v.overblijvend false = 4 ∧ { v with goedkeuring := some true }.teVerkopen = 150 ∧ { v with instemmend := 4 }.teVerkopen = 200 ∧ geen.map (·.teVerkopen) = [0, 0, 0, 0] ∧ geen.map (·.overblijvend true) = [4, 4, 4, 4] ∧
    v.mag .innen = false ∧ v.mag .zelfVerkopen = false := by decide

end Wetgeving.BurgerlijkWetboek
