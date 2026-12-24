import Wetgeving.Rijk.BurgerlijkWetboek.Boek5.Rechten

/-!
# Burgerlijk Wetboek Boek 3, titel 1, afdeling 1: begripsbepalingen (art. 3:1 en 3:4–3:15)

Bron: BWBR0005291, toestand 25 juni 2023 (`BWBR0005291_2023-06-25_0.xml`), geldend op de
peildatum 9 februari 2024. <https://wetten.overheid.nl/BWBR0005291/2024-02-09>

`Goed` is het gedeelde begrip van Boek 3: een zaak of een vermogensrecht, waarbij een beperkt recht en een aandeel zelf weer op een
goed rusten. Of iets een registergoed is, volgt daaruit (`Goed.registergoed`). Zaken en onroerend staan in `Zaken.lean`, de
soorten rechten in `Boek5/Rechten.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Goederen (art. 3:1, 3:6 en 3:10) -/

/-- Hoe een vordering luidt (art. 3:93 en 3:94). -/
inductive Vorderingsvorm where
  | opNaam
  | aanToonder
  | aanOrder
  deriving DecidableEq, Repr

/-- Art. 3:1: een goed is een zaak of een vermogensrecht. -/
@[artikel "3:1"]
inductive Goed where
  /-- Een zaak. `teboekgesteld`: een roerende zaak die in een register staat, zoals een teboekgesteld schip of luchtvaartuig (Boek 8). -/
  | zaak (o : Object) (teboekgesteld : Bool)
  | vordering (vorm : Vorderingsvorm)
  /-- Een beperkt recht op een ander goed (art. 3:8). -/
  | beperktRecht (r : Recht) (op : Goed)
  /-- Een aandeel in een gemeenschappelijk goed (art. 3:166). -/
  | aandeel (inGoed : Goed)
  /-- Een ander vermogensrecht, zoals een octrooi; `inschrijvingNodig`: de wet eist inschrijving voor overdracht of vestiging. -/
  | anderRecht (inschrijvingNodig : Bool)
  deriving DecidableEq, Repr

/-- Het goed waar een beperkt recht of aandeel uiteindelijk op rust. -/
def Goed.kern : Goed → Goed
  | .beperktRecht _ g | .aandeel g => g.kern
  | g => g

/-- Art. 3:10: een registergoed is een goed waarvan de overdracht of vestiging inschrijving vraagt. Voor onroerende zaken volgt dat uit art. 3:89 lid 1, voor een
aandeel uit art. 3:96 en voor een beperkt recht uit art. 3:98. -/
@[artikel "3:10"]
def Goed.registergoed : Goed → Bool
  | .zaak o teboekgesteld => art3_3_onroerend o || teboekgesteld
  | .vordering _ => false
  | .beperktRecht _ g | .aandeel g => g.registergoed
  | .anderRecht inschrijving => inschrijving

/-- **Of iets een registergoed is, beslist alleen het goed waar het op rust.** Een hypotheek op een aandeel in erfpacht op grond is een registergoed omdat grond dat is. -/
theorem Goed.registergoed_kern (g : Goed) : g.registergoed = g.kern.registergoed := by
  induction g with
  | beperktRecht _ _ ih | aandeel _ ih => simpa [registergoed, kern] using ih
  | _ => rfl

def voorbeeldGrond : Goed := .zaak { grond := true } false
def voorbeeldFiets : Goed := .zaak {} false

/-- **Onroerend en registergoed zijn niet hetzelfde**: een teboekgesteld schip is roerend en toch een registergoed; erfpacht is geen zaak, dus niet onroerend, en toch een registergoed. -/
theorem art3_10_nietOnroerend : (Goed.zaak {} true).registergoed = true ∧ art3_3_lid2_roerend {} = true ∧
    (Goed.beperktRecht .erfpacht voorbeeldGrond).registergoed = true := by decide

/-- "Een roerende zaak, niet-registergoed, of een recht aan toonder of order": de goederen van art. 3:86, 3:99, 3:236–3:238 en 3:291. Dieren vallen eronder door art. 3:2a lid 2. -/
def Goed.roerendOfToonder : Goed → Bool
  | .zaak o teboekgesteld => art3_2a_zaakbepalingenGelden o && !art3_3_onroerend o && !teboekgesteld
  | .vordering v => v != .opNaam
  | _ => false

/-- Art. 3:6: wanneer een recht een vermogensrecht is. Een van de drie is genoeg. -/
@[artikel "3:6"]
def art3_6_vermogensrecht (overdraagbaar stoffelijkVoordeel inRuilVoorVoordeel : Bool) : Bool := overdraagbaar || stoffelijkVoordeel || inRuilVoorVoordeel

/-- Een recht dat niet kan worden overgedragen, kan toch een vermogensrecht zijn: een recht van gebruik en bewoning (art. 3:226 lid 4) geeft stoffelijk voordeel. -/
theorem art3_6_nietOverdraagbaar : art3_6_vermogensrecht false true false = true := rfl

/-! ## Bestanddelen, inboedel en vruchten (art. 3:4, 3:5 en 3:9) -/

/-- De band tussen twee zaken (art. 3:4). -/
@[artikel "3:4" 1, artikel "3:4" 2]
structure Zaakverband where
  /-- Lid 1: volgens verkeersopvatting onderdeel van de zaak. -/
  onderdeelNaarVerkeersopvatting : Bool := false
  /-- Lid 2: met de hoofdzaak verbonden. -/
  verbonden : Bool := false
  /-- Lid 2: afscheiden geeft beschadiging van betekenis aan een van de zaken. -/
  afscheidenBeschadigt : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3:4: bestanddeel door verkeersopvatting (lid 1) of door een hechte verbinding (lid 2). -/
@[artikel "3:4" 1, artikel "3:4" 2]
def art3_4_bestanddeel (z : Zaakverband) : Bool := z.onderdeelNaarVerkeersopvatting || (z.verbonden && z.afscheidenBeschadigt)

/-- **Loszitten helpt niet**: wat volgens verkeersopvatting onderdeel is, is bestanddeel, ook als het zonder schade te verwijderen is (een motor die zo uit de auto kan). -/
theorem art3_4_los (verbonden : Bool) : art3_4_bestanddeel { onderdeelNaarVerkeersopvatting := true, verbonden := verbonden } = true := by cases verbonden <;> rfl

/-- Art. 3:5: inboedel: roerende zaken die dienen tot huisraad, stoffering of meubilering van een woning, zonder boekerijen en verzamelingen van kunst, wetenschap of geschiedenis. -/
@[artikel "3:5"]
def art3_5_inboedel (o : Object) (huisraadStofferingOfMeubilering boekerijOfVerzameling : Bool) : Bool :=
  art3_3_lid2_roerend o && huisraadStofferingOfMeubilering && !boekerijOfVerzameling

/-- Art. 3:9 lid 1–3: vruchten. -/
@[artikel "3:9" 1, artikel "3:9" 2, artikel "3:9" 3]
inductive Vruchtsoort where
  /-- Lid 1: een zaak, zoals appels. -/
  | natuurlijk
  /-- Lid 2: een recht, zoals huur of rente. -/
  | burgerlijk
  /-- Lid 3: een termijn van een lijfrente geldt als vrucht van het recht op de lijfrente. -/
  | lijfrentetermijn
  deriving DecidableEq, Repr

/-- Art. 3:9 lid 4: een natuurlijke vrucht wordt zelfstandig door afscheiding, een burgerlijke door opeisbaar te worden. Een lijfrentetermijn is een recht en volgt de burgerlijke vruchten. -/
@[artikel "3:9" 3, artikel "3:9" 4]
def Vruchtsoort.zelfstandig (v : Vruchtsoort) (afgescheiden opeisbaar : Bool) : Bool := match v with
  | .natuurlijk => afgescheiden
  | .burgerlijk | .lijfrentetermijn => opeisbaar

/-! ## Afhankelijke rechten (art. 3:7) -/

/-- Art. 3:7: een recht dat niet zonder een ander recht kan bestaan. Pand en hypotheek hangen aan de vordering, een erfdienstbaarheid aan het heersende erf. Opstal en erfpacht kunnen afhankelijk zijn gemaakt; dat is hier
niet het geval. Art. 3:8 staat in `Boek5/Rechten.lean` (`art3_8_beperkt`). -/
@[artikel "3:7"]
def art3_7_afhankelijk : Recht → Bool
  | .pand | .hypotheek | .erfdienstbaarheid => true
  | _ => false

/-- Elk afhankelijk recht uit deze lijst is ook een beperkt recht, maar niet omgekeerd: vruchtgebruik staat op zichzelf. -/
theorem art3_7_ookBeperkt (r : Recht) (h : art3_7_afhankelijk r = true) : art3_8_beperkt r = true ∧ art3_7_afhankelijk .vruchtgebruik = false := by
  cases r <;> simp_all [art3_7_afhankelijk, art3_8_beperkt]

/-! ## Goede trouw, redelijkheid en misbruik (art. 3:11–3:15) -/

/-- Wat iemand wist of behoorde te weten (art. 3:11). -/
@[artikel "3:11"]
structure Wetenschap where
  /-- Hij kende de feiten of het recht. -/
  kende : Bool := false
  /-- Hij behoorde ze in de omstandigheden te kennen. -/
  behoordeTeKennen : Bool := false
  /-- Hij had goede reden tot twijfel. -/
  redenTotTwijfel : Bool := false
  /-- Onderzoek was onmogelijk. -/
  onderzoekOnmogelijk : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3:11: goede trouw ontbreekt wie het wist, wie het behoorde te weten, en wie goede reden tot twijfel had. -/
@[artikel "3:11"]
def Wetenschap.teGoederTrouw (w : Wetenschap) : Bool := !(w.kende || w.behoordeTeKennen || w.redenTotTwijfel)

/-- **Niet kunnen uitzoeken is geen excuus**: wie twijfelde en geen onderzoek kon doen, is niet te goeder trouw. -/
theorem art3_11_onderzoekOnmogelijk (w : Wetenschap) (h : w.redenTotTwijfel = true) (b : Bool) : { w with onderzoekOnmogelijk := b }.teGoederTrouw = false := by
  simp [Wetenschap.teGoederTrouw, h]

/-- Art. 3:12: waarmee rekening wordt gehouden bij wat redelijkheid en billijkheid eisen. De weging is aan de rechter. -/
@[artikel "3:12"]
inductive RedelijkheidEnBillijkheid where
  | erkendeRechtsbeginselen
  | levendeRechtsovertuigingen
  | maatschappelijkeEnPersoonlijkeBelangen
  deriving DecidableEq, Repr

/-- Art. 3:13 lid 2: drie voorbeelden van misbruik van bevoegdheid; "onder meer" laat andere toe. -/
@[artikel "3:13" 2]
inductive Misbruikgrond where
  | alleenOmTeSchaden
  | anderDoelDanVerleend
  /-- Bij afweging had men in redelijkheid niet tot uitoefening kunnen komen. -/
  | onevenredig
  | anders
  deriving DecidableEq, Repr

/-- Art. 3:13 lid 1 en 3: een bevoegdheid kan niet worden ingeroepen voor zover zij wordt misbruikt, tenzij zij naar haar aard niet kan worden misbruikt. Art. 3:14: ook niet in strijd met geschreven of ongeschreven publiekrecht.
Dat laatste kent geen uitzondering naar de aard van de bevoegdheid. -/
@[artikel "3:13" 1, artikel "3:13" 3, artikel "3:14"]
def art3_13_inroepbaar (misbruik : Option Misbruikgrond) (aardSluitMisbruikUit strijdMetPubliekrecht : Bool) : Bool :=
  (misbruik.isNone || aardSluitMisbruikUit) && !strijdMetPubliekrecht

/-- Ook een bevoegdheid die niet kan worden misbruikt, wijkt voor het publiekrecht. -/
theorem art3_14_publiekrecht (m : Option Misbruikgrond) (a : Bool) : art3_13_inroepbaar m a true = false := by simp [art3_13_inroepbaar]

/-- Vijf artikelen verklaren een deel van Boek 3 "van (overeenkomstige) toepassing" buiten het vermogensrecht, zoals in het familierecht. -/
@[artikel "3:15", artikel "3:15c", artikel "3:59", artikel "3:79", artikel "3:326"]
inductive Schakelbepaling where
  /-- Art. 3:15: art. 3:11–3:14. -/
  | begrippen
  /-- Art. 3:15c: art. 3:15a. -/
  | elektronischeHandtekening
  /-- Art. 3:59: titel 2. -/
  | rechtshandelingen
  /-- Art. 3:79: titel 3. -/
  | volmacht
  /-- Art. 3:326: titel 11. -/
  | rechtsvorderingen
  deriving DecidableEq, Repr

/-- Waar die schakels naar kijken. De tekst noemt niet steeds hetzelfde: art. 3:15 en 3:326 alleen de rechtsbetrekking of rechtsverhouding, de andere drie ook de rechtshandeling. -/
@[artikel "3:15", artikel "3:15c", artikel "3:59", artikel "3:79", artikel "3:326"]
def Schakelbepaling.geldtBuitenVermogensrecht (s : Schakelbepaling) (aardRechtsbetrekkingVerzet aardRechtshandelingVerzet : Bool) : Bool := match s with
  | .begrippen | .rechtsvorderingen => !aardRechtsbetrekkingVerzet
  | .elektronischeHandtekening | .rechtshandelingen | .volmacht => !(aardRechtsbetrekkingVerzet || aardRechtshandelingVerzet)

end Wetgeving.BurgerlijkWetboek
