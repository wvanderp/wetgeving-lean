import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.HerstructureringBesluit
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Splitsing
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Ontbinding
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Verbintenissen

/-!
# Burgerlijk Wetboek Boek 2, titel 7 afdeling 4: wat een splitsing betekent voor contracten, rechten en schulden (art. 2:334j en 2:334o–2:334t)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

Vervolg op `Splitsing.lean`. Wie wat krijgt, volgt steeds uit de beschrijving van het vermogen (`Splitsing.beschrijving`); de naam van een vermogensbestanddeel komt daarin één keer voor.

Gekozen lezingen, één plek. De andere lezing staat erbij.
- Art. 2:334j lid 1: een rechtsverhouding mag in haar geheel naar elke rechtspersoon, ook naar een die het bijbehorende goed niet krijgt. Andere lezing: zij moet het goed volgen; maar dat staat er niet, en de wederpartij kan altijd nog een beroep doen op art. 2:334k en 2:334r (lid 4).
- Art. 2:334j lid 2: wie haar splitst, doet dat over "alle betrokken" rechtspersonen en precies naar het verband. Hoe sterk een verband is, is een oordeel (een gewicht per bestanddeel). Andere lezing: ongeveer naar verhouding is genoeg.
- Art. 2:334j lid 2: hoort een rechtsverhouding ook bij iets wat in de beschrijving is vergeten, dan telt dat verband mee bij wie het volgens art. 2:334s krijgt, naar zijn deel. Andere lezing: het voorstel kon daar geen rekening mee houden, dus het telt niet.
- Art. 2:334o lid 2: alleen "aandelen" vervallen zo. Voor een lidmaatschap noemt het lid geen vervanging. Andere lezing: lid 1 noemt ook "een recht van lidmaatschap", dus lid 2 geldt daar ook.
- Art. 2:334p lid 1: wie een bijzonder recht heeft, krijgt ten minste ook een recht in een verkrijgende rechtspersoon, of geld. Alleen zijn oude recht houden is niet genoeg. Andere lezing: wel, als dat alleen al gelijkwaardig is.
- Art. 2:334q lid 1: nemen de verkrijgers de cijfers vanaf verschillende dagen over, dan eindigt het laatste boekjaar bij de laatste daarvan: pas dan zijn de gegevens over het hele vermogen elders verantwoord. Andere lezing: bij de eerste.
- Art. 2:334q lid 4: elke verkrijger vormt de wettelijke reserves die horen bij wat hij kreeg. Zijn deel van een reserve bij iets wat is vergeten, gaat in hele centen naar boven, zodat er samen nooit te weinig is. Andere lezing: zij moeten samen genoeg vormen, en het maakt niet uit wie.
- Art. 2:334r lid 2 en 2:334u lid 3: de zes maanden lopen vanaf de laatste nederlegging bij de rechtspersonen die er na de splitsing nog zijn. Is de gesplitste rechtspersoon verdwenen, dan vraagt art. 2:334n lid 3 alleen van de verkrijgers nog een inschrijving met de akte. Andere lezing
  (letterlijk): ook het register van "de gesplitste rechtspersoon" telt als hij er niet meer is; legt niemand de akte daar neer, dan vervalt de vordering nooit.
- Art. 2:334r lid 3: "de betrokken rechtspersoon" is wie na de splitsing partij bij de overeenkomst is. Andere lezing: de partij bij de splitsing van wie de overeenkomst was (lid 1), ook als een ander haar kreeg.
- Art. 2:334s lid 2: is het deel van een verkrijger (een nv of bv) minder dan nul waard, dan telt het als nul. Is geen enkel deel iets waard, dan geeft de wet geen verdeling. Andere lezing: dan delen zij gelijk.
- Art. 2:334t lid 3: "de waarde van het vermogen dat hij … heeft verkregen of behouden" is de waarde na aftrek van de schulden die erbij horen, zoals in art. 2:334d. Andere lezing: alleen de goederen tellen. Wat is vergeten, telt mee (kop van `Splitsing.lean`).
- Art. 2:334t lid 3: de aandelen die de gesplitste rechtspersoon in een verkrijger krijgt, tellen niet mee: art. 2:334d noemt die apart en dit lid niet. Andere lezing: ook die aandelen heeft hij "bij de splitsing … verkregen"; dan staat een bv die alles in een dochter onderbrengt, in tot de waarde van de aandelen in
  die dochter, en nu tot nul.
- Art. 2:334t lid 4: "in de nakoming … is tekortgeschoten" is een tekortkoming die ook tot ontbinding kan leiden (art. 6:265): er is verzuim, of nakomen kan blijvend niet meer. Andere lezing: niet betalen op de dag zelf is genoeg, zoals art. 7:855 lid 1 bij borgtocht is gelezen. Dan had dit lid bijna geen
  betekenis: zodra de schuld opeisbaar is, kon de schuldeiser ieder aanspreken.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Contracten gaan in hun geheel over (art. 2:334j) -/

/-- Een rechtsverhouding, zoals een huurcontract, van de splitsende rechtspersoon. -/
@[artikel "2:334j" 1, artikel "2:334j" 2]
structure Splitsingsverhouding where
  naam : String
  /-- De wederpartij; personen en rechtspersonen zijn nummers. -/
  wederpartij : Nat
  /-- Met welke vermogensbestanddelen zij is verbonden, en hoe sterk (een gewicht). -/
  verbondenMet : List (String × Nat)
  /-- Hoe het voorstel haar verdeelt: per rechtspersoon een aantal delen. Eén rechtspersoon: zij blijft heel. -/
  verdeling : List (Nat × Nat)
  deriving DecidableEq, Repr

/-- Het aantal delen dat rechtspersoon `n` volgens het voorstel krijgt. -/
@[artikel "2:334j" 1]
def Splitsingsverhouding.delenVan (r : Splitsingsverhouding) (n : Nat) : Nat := ((r.verdeling.filter (·.1 == n)).map (·.2)).sum

/-- Art. 2:334j lid 2 en 3: "het verband dat de rechtsverhouding heeft met de vermogensbestanddelen" die rechtspersoon `n` krijgt of houdt, ook met zijn deel van wat is vergeten. Alleen de verhouding tussen de rechtspersonen telt: elk gewicht is hier met `Splitsing.geheel` vermenigvuldigd. -/
@[artikel "2:334j" 2, artikel "2:334j" 3]
def Splitsing.verband (s : Splitsing) (r : Splitsingsverhouding) (n : Nat) : Nat :=
  (s.beschrijving.flatMap fun b => (r.verbondenMet.filter (·.1 == b.naam)).map fun (_, gewicht) => gewicht * s.deelVan b n).sum

/-- Art. 2:334j lid 1: zij gaat "in haar geheel" naar één van de rechtspersonen die er na de splitsing zijn, of blijft daar. -/
@[artikel "2:334j" 1]
def Splitsing.blijftHeel (s : Splitsing) (r : Splitsingsverhouding) : Bool := r.verdeling.all (s.overgebleven.contains ·.1) && (s.overgebleven.filter (0 < r.delenVan ·)).length == 1

/-- Art. 2:334j lid 2 en 3: zij is verbonden met bestanddelen die "op onderscheiden" rechtspersonen overgaan of bij de splitsende rechtspersoon blijven, en gaat over "op alle betrokken" rechtspersonen "naar evenredigheid van het verband". -/
@[artikel "2:334j" 2, artikel "2:334j" 3]
def Splitsing.naarVerbandVerdeeld (s : Splitsing) (r : Splitsingsverhouding) : Bool :=
  let wie := s.overgebleven
  let alleDelen := (wie.map r.delenVan).sum; let alVerband := (wie.map (s.verband r)).sum
  r.verdeling.all (wie.contains ·.1) && decide (2 ≤ (wie.filter (0 < s.verband r ·)).length) && decide (0 < alleDelen) && wie.all fun n => r.delenVan n * alVerband == s.verband r n * alleDelen

/-- Art. 2:334j lid 1–3: de verdeling in het voorstel is in strijd met dit artikel. Het gevolg is dat een verzet van de wederpartij gegrond is (art. 2:334l lid 1), niet dat de splitsing nietig is. -/
@[artikel "2:334j" 1, artikel "2:334j" 2, artikel "2:334j" 3]
def Splitsing.strijdigMet334j (s : Splitsing) (r : Splitsingsverhouding) : Bool := !s.blijftHeel r && !s.naarVerbandVerdeeld r

/-- **Een huurcontract gaat heel over, tenzij het bij dingen hoort die naar verschillende bv's gaan.** Hoort een verzekering voor drie delen bij het pand (naar bv 2) en voor één deel bij de voorraad (naar bv 3), dan mag zij ook in die verhouding worden gesplitst, maar niet half om half, en niet met een bv die er
niets mee te maken heeft. Hoort zij alleen bij het pand, dan mag zij niet worden gesplitst. Houdt de oude bv de voorraad zelf, dan deelt zij mee. -/
theorem art2_334j_verzekering : let z : Splitsing := { splitsingZuiver with verkrijgers := splitsingZuiver.verkrijgers ++ [splitsingNieuw 4 .beslotenVennootschap .aanHouders], beschrijving := { splitsingVoorraad (some 4) with naam := "auto" } :: splitsingZuiver.beschrijving }
    let r (verband : List (String × Nat)) (v : List (Nat × Nat)) : Splitsingsverhouding := { naam := "verzekering", wederpartij := 20, verbondenMet := verband, verdeling := v }; let beide := [("pand", 3), ("voorraad", 1)]
    z.strijdigMet334j (r beide [(2, 1)]) = false ∧ z.strijdigMet334j (r beide [(4, 1)]) = false ∧ z.strijdigMet334j (r beide [(2, 3), (3, 1)]) = false ∧ z.strijdigMet334j (r beide [(2, 6), (3, 2)]) = false ∧ z.strijdigMet334j (r beide [(2, 1), (3, 1)]) = true ∧
    z.strijdigMet334j (r beide [(2, 3), (4, 1)]) = true ∧ z.strijdigMet334j (r beide [(2, 3), (3, 1), (4, 1)]) = true ∧ z.strijdigMet334j (r [("pand", 3)] [(2, 3), (3, 1)]) = true ∧ z.strijdigMet334j (r [] [(2, 1), (3, 1)]) = true ∧ z.strijdigMet334j (r beide []) = true ∧
    z.strijdigMet334j (r beide [(1, 1)]) = true ∧ z.strijdigMet334j (r beide [(2, 1), (1, 1)]) = true ∧ z.strijdigMet334j (r beide [(2, 3), (3, 1), (9, 1)]) = true ∧
    splitsingUitzakking.strijdigMet334j (r beide [(2, 3), (1, 1)]) = false ∧ splitsingUitzakking.strijdigMet334j (r beide [(2, 1), (1, 1)]) = true ∧ splitsingUitzakking.strijdigMet334j (r beide [(1, 1)]) = false := by decide

/-- **Hoort een verzekering bij het pand en bij een vergeten machine, dan telt de machine mee bij wie haar krijgt.** Houdt de oude bv iets, dan is de machine van haar en mag de verzekering over haar en bv 2 worden verdeeld; zonder de machine niet. Gaat alles over, dan delen de twee nieuwe bv's de machine als 30 staat tot 50: bij
gelijke gewichten hoort dan 110 delen bij bv 2 en 50 bij bv 3. -/
theorem art2_334j_vergeten : let machine := { splitsingPand none with naam := "machine" }; let met (s : Splitsing) := { s with beschrijving := machine :: s.beschrijving }; let r (v : List (Nat × Nat)) : Splitsingsverhouding := { naam := "verzekering", wederpartij := 20, verbondenMet := [("pand", 1), ("machine", 1)], verdeling := v }
    (met splitsingUitzakking).strijdigMet334j (r [(2, 1), (1, 1)]) = false ∧ splitsingUitzakking.strijdigMet334j (r [(2, 1), (1, 1)]) = true ∧
    (met splitsingZuiver).strijdigMet334j (r [(2, 110), (3, 50)]) = false ∧ (met splitsingZuiver).strijdigMet334j (r [(2, 1), (3, 1)]) = true ∧ splitsingZuiver.strijdigMet334j (r [(2, 110), (3, 50)]) = true := by decide

/-! ## Pandrecht en vruchtgebruik op aandelen (art. 2:334o) -/

/-- Wat een pandhouder of vruchtgebruiker na de splitsing heeft. -/
@[artikel "2:334o" 1, artikel "2:334o" 2, artikel "2:334p" 3]
structure Splitsingsbeperktrecht where
  /-- Lid 1, tweede zin: "blijft daarnaast het bestaande pandrecht of recht van vruchtgebruik in stand". -/
  bestaandeBlijft : Bool
  /-- Lid 1, eerste zin: waarop hij "eenzelfde recht" krijgt. -/
  daarnaastOp : List FusieInDePlaats
  /-- Lid 2: wie hem "een gelijkwaardige vervanging" moeten geven. -/
  vervangingDoor : List Nat
  deriving DecidableEq, Repr

/-- Art. 2:334o lid 1 en 2: het oude recht blijft of niet, er komt iets bij of niet; blijft er niets over en komt er niets bij, dan moeten "de verkrijgende rechtspersonen" iets gelijkwaardigs geven. -/
@[artikel "2:334o" 1, artikel "2:334o" 2, artikel "2:334p" 3]
def splitsingBeperktRecht (blijft vervanging : Bool) (nieuw : List FusieInDePlaats) (ontvangers : List Nat) : Splitsingsbeperktrecht :=
  { bestaandeBlijft := blijft, daarnaastOp := nieuw, vervangingDoor := if !blijft && nieuw.isEmpty && vervanging then ontvangers else [] }

/-- Art. 2:334o: wat er gebeurt met een pandrecht of vruchtgebruik op dit belang in de splitsende rechtspersoon. `geld`: wat de houder aan geld krijgt. `none`: hij heeft dat belang niet. De aandelen vervallen als de splitsende rechtspersoon ophoudt te bestaan, of als de houder er volgens
art. 2:334ee1 voor is schadeloosgesteld (lid 3 daarvan). Wie volgens art. 2:334qq uittreedt, krijgt alleen geen aandelen in de buitenlandse verkrijger; zijn oude aandelen houdt hij. `bekend`: wat er verder van de houders bekend is. -/
@[artikel "2:334o" 1, artikel "2:334o" 2]
def Splitsing.beperktRecht (s : Splitsing) (bekend : List Splitsingsbelang) (b : Splitsingsbelang) (geld : Nat) : Option Splitsingsbeperktrecht :=
  if s.splitser.zekerGeenHouder b.houder then none
  else some (splitsingBeperktRecht (!s.houdtOp && !b.uitkomst.schadeloos334ee1) (titel7NvOfBv s.splitser.vorm)
    ((s.nieuweBelangen bekend b).map .lidmaatschapOfAandelen ++ if geld = 0 then [] else [.geld geld]) s.ontvangers)

/-- **Had de bank pandrecht op de aandelen in de gesplitste bv, dan krijgt zij het op de aandelen in beide nieuwe bv's.** Blijft de oude bv bestaan, dan houdt zij daarnaast haar oude pandrecht, ook op een leeggehaalde bv. Vervallen de aandelen zonder dat er iets voor terugkomt, dan zijn alle verkrijgers haar iets
gelijkwaardigs schuldig; is er geld betaald, dan rust het pandrecht daarop. Treedt hij alleen uit bij een buitenlandse bv, dan houdt hij zijn oude aandelen, met het pandrecht. Bij een vereniging geldt dat laatste niet. Bij een fusie blijft het oude recht nooit bestaan (`art2_319_beperktRecht`). -/
theorem art2_334o_bank : let z := splitsingZuiver; let b := splitsingBelang 9; let weinig : Splitsingsbelang := { b with aandelen := some 1, ruil := [(2, (1, 3)), (3, (1, 3))] }; let uit (s : Splitsing) (g : Nat) := s.beperktRecht [] { b with uitkomst := { splitsingGewoneUitkomst with schadeloos334ee1 := true } } g
    let half := { z with beschrijving := splitsingPand (some 1) :: z.beschrijving }; let v : Splitsing := { z with splitser := fusiePartij 1 .vereniging [9], verkrijgers := [splitsingNieuw 2 .vereniging .aanHouders, splitsingNieuw 3 .vereniging .aanHouders] }
    z.beperktRecht [] b 0 = some ⟨false, [.lidmaatschapOfAandelen 2, .lidmaatschapOfAandelen 3], []⟩ ∧ half.beperktRecht [] b 0 = some ⟨true, [.lidmaatschapOfAandelen 2, .lidmaatschapOfAandelen 3], []⟩ ∧ splitsingUitzakking.beperktRecht [] b 0 = some ⟨true, [], []⟩ ∧
    z.beperktRecht [] weinig 0 = some ⟨false, [], [2, 3]⟩ ∧ z.beperktRecht [] weinig 50 = some ⟨false, [.geld 50], []⟩ ∧ uit half 0 = some ⟨false, [], [2, 3]⟩ ∧ uit half 80 = some ⟨false, [.geld 80], []⟩ ∧ z.beperktRecht [] (splitsingBelang 7) 0 = none ∧
    half.beperktRecht [] { b with uitkomst := { splitsingGewoneUitkomst with uitgetreden334qq := [3] } } 80 = some ⟨true, [.lidmaatschapOfAandelen 2, .geld 80], []⟩ ∧ v.beperktRecht [] { b with uitkomst := { splitsingGewoneUitkomst with schadeloos334ee1 := true } } 0 = some ⟨false, [], []⟩ ∧ v.beperktRecht [] b 0 = some ⟨false, [.lidmaatschapOfAandelen 2, .lidmaatschapOfAandelen 3], []⟩ := by decide

/-! ## Bijzondere rechten (art. 2:334p) -/

/-- Wat iemand met een bijzonder recht wordt aangeboden. -/
@[artikel "2:334p" 1]
structure Splitsingsaanbod where
  /-- De verkrijgers waarin hij rechten krijgt. -/
  rechtenIn : List Nat
  /-- Die rechten zijn op zichzelf "gelijkwaardig … aan zijn recht voor de splitsing" (oordeel). -/
  opZichGelijkwaardig : Bool
  /-- Zij zijn dat "samen met het recht dat hij jegens de voortbestaande splitsende rechtspersoon heeft" (oordeel). -/
  samenGelijkwaardig : Bool
  schadeloosstelling : Option Nat
  deriving DecidableEq, Repr

/-- Art. 2:334p lid 2: de hoogte van de schadeloosstelling: wat is afgesproken, en anders wat onafhankelijke deskundigen bepalen. Dat gaat als bij een fusie (art. 2:320 lid 2), maar de voorzieningenrechter is die van de woonplaats van "de splitsende rechtspersoon" (`arrondissementSplitser`), niet die van de
verkrijger: wat `d` over dat laatste zegt, telt niet. -/
@[artikel "2:334p" 2]
def art2_334p_lid2_bedrag (overeengekomen : Option Nat) (d : Option Fusiedeskundigen) (arrondissementSplitser : Bool) : Option Nat :=
  art2_320_lid2_bedrag overeengekomen (d.map fun d => { d with arrondissementVerkrijger := arrondissementSplitser })

/-- Art. 2:334p lid 1: dit aanbod aan `wie` voldoet, en wat hij dan krijgt: rechten in verkrijgers die gelijkwaardig zijn, zo nodig samen met het recht dat hij houdt als de splitsende rechtspersoon blijft bestaan, "hetzij schadeloosstelling" van ten minste het vastgestelde bedrag. `none`: hij heeft geen bijzonder
recht, of het aanbod voldoet niet. -/
@[artikel "2:334p" 1, artikel "2:334p" 2]
def Splitsing.bijzonderRecht (s : Splitsing) (wie : Nat) (a : Splitsingsaanbod) (vastgesteld : Option Nat) : Option FusieInDePlaats :=
  if !s.splitser.bijzonderGerechtigden.contains wie then none
  else ((Fusieaanbod.recht (!a.rechtenIn.isEmpty && a.rechtenIn.all s.ontvangers.contains && (a.opZichGelijkwaardig || (!s.houdtOp && a.samenGelijkwaardig)))).inDePlaats vastgesteld).or
    (a.schadeloosstelling.bind fun b => (Fusieaanbod.schadeloosstelling b).inDePlaats vastgesteld)

/-- Art. 2:334p lid 3: "Artikel 334o is van overeenkomstige toepassing" op een pandrecht of vruchtgebruik op het bijzondere recht. -/
@[artikel "2:334p" 3]
def Splitsing.beperktRechtOpBijzonder (s : Splitsing) (inDePlaats : Option FusieInDePlaats) : Splitsingsbeperktrecht := splitsingBeperktRecht (!s.houdtOp) true inDePlaats.toList s.ontvangers

/-- **Wie een winstrecht in de gesplitste bv had, mag er niet op achteruitgaan.** Blijft de bv bestaan, dan telt wat hij daar houdt mee; houdt zij op, dan niet. Anders krijgt hij geld, zoveel als de deskundigen vaststellen; zij worden benoemd in het arrondissement van de bv die splitst. Een pandrecht op
het winstrecht gaat mee, en het oude blijft als de bv blijft. -/
theorem art2_334p_winstrecht : let d : Fusiedeskundigen := { onafhankelijk := [true], opVerzoekVanPartij := true, doorVoorzieningenrechter := true, arrondissementVerkrijger := false, bedrag := 800 }; let r (s : Splitsing) : Splitsing := { s with splitser := { s.splitser with bijzonderGerechtigden := [5] } }
    let z := r splitsingZuiver; let u := r splitsingUitzakking; let a : Splitsingsaanbod := { rechtenIn := [2], opZichGelijkwaardig := false, samenGelijkwaardig := true, schadeloosstelling := none }
    u.bijzonderRecht 5 a none = some .bijzonderRecht ∧ z.bijzonderRecht 5 a none = none ∧ z.bijzonderRecht 5 { a with opZichGelijkwaardig := true } none = some .bijzonderRecht ∧ u.bijzonderRecht 5 { a with samenGelijkwaardig := false } none = none ∧ u.bijzonderRecht 5 { a with rechtenIn := [] } none = none ∧
    u.bijzonderRecht 5 { a with rechtenIn := [1] } none = none ∧ u.bijzonderRecht 9 a none = none ∧ z.bijzonderRecht 5 { a with schadeloosstelling := some 800 } (some 800) = some (.geld 800) ∧ z.bijzonderRecht 5 { a with schadeloosstelling := some 799 } (some 800) = none ∧
    art2_334p_lid2_bedrag none (some d) true = some 800 ∧ art2_334p_lid2_bedrag none (some { d with arrondissementVerkrijger := true }) false = none ∧ art2_334p_lid2_bedrag (some 500) (some d) true = some 500 ∧
    z.beperktRechtOpBijzonder (some .bijzonderRecht) = ⟨false, [.bijzonderRecht], []⟩ ∧ u.beperktRechtOpBijzonder (some .bijzonderRecht) = ⟨true, [.bijzonderRecht], []⟩ ∧ z.beperktRechtOpBijzonder none = ⟨false, [], [2, 3]⟩ := by decide

/-! ## Van wie is wat in de beschrijving is vergeten? (art. 2:334s) -/

/-- **Vergat de notaris een machine, dan is die van beide nieuwe bv's samen**, naar de waarde van wat zij kregen: van 80 krijgt de bv met 30 er 30 en die met 50 er 50. Had de oude bv iets gehouden, dan is de machine van haar. Een lege houdster die alles overdroeg, krijgt haar niet. -/
theorem art2_334s_machine : let m := splitsingPand none; let z := splitsingZuiver; let u := { splitsingUitzakking with beschrijving := [splitsingPand (some 2), m] }
    z.rechthebbenden m = [2, 3] ∧ z.aandeelVan m 2 80 = 30 ∧ z.aandeelVan m 3 80 = 50 ∧ z.aandeelVan m 1 80 = 0 ∧ splitsingUitzakking.rechthebbenden m = [1] ∧ splitsingUitzakking.aandeelVan m 1 80 = 80 ∧ splitsingUitzakking.aandeelVan m 2 80 = 0 ∧
    u.houdtOp = false ∧ u.rechthebbenden m = [2] ∧ u.aandeelVan m 2 80 = 80 ∧ z.rechthebbenden (splitsingPand (some 2)) = [2] ∧ z.aandeelVan (splitsingPand (some 2)) 2 80 = 80 ∧ z.aandeelVan (splitsingPand (some 2)) 3 80 = 0 := by decide

/-- **Delen drie bv's een machine van 80, dan krijgt ieder 26 en blijven er hooguit een paar centen over.** Voor wat zij samen moeten dragen, telt ieders deel naar boven: 27. Samen krijgen zij nooit meer dan er is, en dragen zij nooit te weinig. -/
theorem art2_334s_afronding (w : Nat) : let z : Splitsing := { splitsingZuiver with verkrijgers := splitsingZuiver.verkrijgers ++ [splitsingNieuw 4 .beslotenVennootschap .aanHouders], beschrijving := [splitsingVoorraad (some 2), splitsingVoorraad (some 3), splitsingVoorraad (some 4)] }; let m := splitsingPand none
    z.ontvangers.map (z.aandeelVan m · 80) = [26, 26, 26] ∧ z.ontvangers.map (z.aandeelNaarBoven m · 80) = [27, 27, 27] ∧ (z.ontvangers.map (z.aandeelVan m · w)).sum ≤ w ∧ w ≤ (z.ontvangers.map (z.aandeelNaarBoven m · w)).sum := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · show w * 50 / 150 + (w * 50 / 150 + (w * 50 / 150 + 0)) ≤ w
    omega
  · show w ≤ (w * 50 + 150 - 1) / 150 + ((w * 50 + 150 - 1) / 150 + ((w * 50 + 150 - 1) / 150 + 0))
    omega

/-! ## Wie betaalt de oude schulden? (art. 2:334t) -/

/-- Art. 2:334s lid 4 en 2:334t lid 1–3: tot welk bedrag rechtspersoon `n` voor deze verbintenis kan worden aangesproken. Is zij ondeelbaar, of ging zij op hem over (of bleef zij bij hem), dan voor het geheel; anders tot de waarde van wat hij kreeg of hield. Is een schuld door art. 2:334s lid 2 van alle verkrijgers samen, dan is ieder hoofdelijk
verbonden. De verdeling is een afwijking "uit de wet" van art. 6:6 lid 1. -/
@[artikel "2:334t" 1, artikel "2:334t" 2, artikel "2:334t" 3, artikel "2:334t" 5, artikel "2:334s" 4]
def Splitsing.aansprakelijkTot (s : Splitsing) (b : Splitsingsbestanddeel) (n : Nat) : Nat := match b.inhoud with
  | .goed _ => 0
  | .schuld ondeelbaar =>
    let volgensWet := if (s.rechthebbenden b).contains n then VerdelingAansprakelijkheid.hoofdelijk else .ongelijk (min b.waarde (s.waardeNa n).toNat)
    if s.overgebleven.contains n then ((art6_6_verdeling ondeelbaar (some volgensWet) none false).teVorderen b.waarde s.overgebleven.length).1 else 0

/-- Een betaling aan de schuldeiser na de splitsing. Wat daarvoor al was betaald, is van de schuld af (`Splitsingsbestanddeel.waarde`). -/
@[artikel "2:334t" 5]
structure Splitsingsbetaling where
  door : Nat
  bedrag : Nat
  op : Dag
  deriving DecidableEq, Repr

/-- Art. 2:334t lid 1 en 4: wat de schuldeiser op dag `d` bij rechtspersoon `n` kan vorderen. Het gaat om verbintenissen "ten tijde van de splitsing", dus van voor de dag waarop zij werkt. Een ander dan wie de schuld heeft, hoeft pas te betalen als die "in de nakoming van de verbintenis is tekortgeschoten"
(`Tekortkoming.magOntbinden`: verzuim of blijvende onmogelijkheid). `t`: hoe het met de nakoming staat. Betaalt de een, dan zijn de anderen in zoverre bevrijd (lid 5 met art. 6:7 lid 2), en niemand betaalt meer dan waarvoor hij aansprakelijk is. Voor de dag van de splitsing is alleen de splitsende rechtspersoon de
schuldenaar. -/
@[artikel "2:334t" 1, artikel "2:334t" 4, artikel "2:334t" 5]
def Splitsing.teVorderenVan (s : Splitsing) (b : Splitsingsbestanddeel) (n : Nat) (ontstaanOp vanKracht : Dag) (betaald : List Splitsingsbetaling) (t : Tekortkoming) (d : Dag) : Nat :=
  let tot (ps : List Splitsingsbetaling) := (ps.map (·.bedrag)).sum
  let na := betaald.filter fun p => decide (vanKracht ≤ p.op) && decide (p.op ≤ d)
  if !(t.openstaand d && decide (t.opeisbaar ≤ d)) then 0
  else if d < vanKracht then match b.inhoud with
    | .schuld _ => if n == s.splitser.nummer then b.waarde else 0
    | .goed _ => 0
  else if decide (ontstaanOp < vanKracht) && ((s.rechthebbenden b).contains n || t.magOntbinden d true) then min (s.aansprakelijkTot b n - tot (na.filter (·.door == n))) (b.waarde - tot na) else 0

/-- Art. 2:334t lid 5 met art. 6:10: wat rechtspersoon `betaler`, die `gedelgd` aan de schuldeiser betaalde, nog bij ieder van de anderen kan terughalen. De schuld gaat alleen aan wie haar volgens de beschrijving of art. 2:334s heeft. Ieder draagt ten hoogste bij wat hem aangaat (art. 6:10 lid 2), en samen nooit meer
dan wat de betaler te veel betaalde. `terug`: van wie hij al hoeveel terugkreeg. -/
@[artikel "2:334t" 5]
def Splitsing.verhaalOp (s : Splitsing) (b : Splitsingsbestanddeel) (betaler gedelgd : Nat) (terug : List (Nat × Nat)) : List (Nat × Nat) :=
  ((s.rechthebbenden b).filter (· != betaler)).map fun m => (m, min ((art6_10_bijdrage gedelgd (s.aandeelVan b betaler b.waarde) (s.aandeelVan b m b.waarde) b.waarde 0 true).1 - ((terug.filter (·.1 == m)).map (·.2)).sum)
    (gedelgd - s.aandeelVan b betaler b.waarde - (terug.map (·.2)).sum))

/-- **De bank kan haar lening van 70 helemaal bij bv 2 halen, en bij bv 3 tot wat die kreeg: 50.** Moest de bv iets leveren dat niet in stukken kan, dan staat ook bv 3 voor alles in. Is de schuld vergeten, dan zijn zij allebei voor het geheel aansprakelijk. Blijft de oude bv bestaan, dan blijft zij meebetalen, tot wat zij hield; een
deel dat niets waard is, geeft geen aansprakelijkheid. De bv die is verdwenen, betaalt niets, en voor een goed is niemand aansprakelijk. -/
theorem art2_334t_lid1_3_lening : let l := splitsingLening (some 2); let huis : Splitsingsbestanddeel := { l with inhoud := .schuld true }; let z := splitsingZuiver; let u := splitsingUitzakking; let arm : Splitsing := { z with beschrijving := [splitsingPand (some 2), splitsingVoorraad (some 3), splitsingLening (some 3)] }
    let klein : Splitsingsbestanddeel := { l with waarde := 40 }
    z.aansprakelijkTot l 2 = 70 ∧ z.aansprakelijkTot l 3 = 50 ∧ z.aansprakelijkTot l 1 = 0 ∧ z.aansprakelijkTot huis 3 = 70 ∧ z.aansprakelijkTot (splitsingLening none) 2 = 70 ∧ z.aansprakelijkTot (splitsingLening none) 3 = 70 ∧ z.aansprakelijkTot klein 3 = 40 ∧
    u.aansprakelijkTot l 1 = 50 ∧ u.aansprakelijkTot (splitsingLening (some 1)) 1 = 70 ∧ u.aansprakelijkTot (splitsingLening (some 1)) 2 = 30 ∧ u.aansprakelijkTot (splitsingLening none) 1 = 70 ∧ u.aansprakelijkTot (splitsingLening none) 2 = 30 ∧
    arm.aansprakelijkTot l 3 = 0 ∧ z.aansprakelijkTot (splitsingPand (some 2)) 2 = 0 := by decide

/-- **Eerst bv 2, dan pas bv 3.** De lening is opeisbaar op dag 100. Vanaf die dag kan de bank bij bv 2 terecht. Bij bv 3 kan zij pas aankloppen als bv 2 in verzuim is, hier na een aanmaning tot en met dag 110, of als nakomen blijvend niet meer kan. Is er betaald, of is de schuld pas na de splitsing ontstaan, dan
geldt dit artikel niet. Van een vergeten schuld kan de bank ieder meteen aanspreken. -/
theorem art2_334t_lid4_eerstDeEen : let z := splitsingZuiver; let t : Tekortkoming := { opeisbaar := 100, oorzaak := { schuld := true }, gronden := [.termijn 110] }; let bij (n : Nat) (t : Tekortkoming) (d : Dag) := z.teVorderenVan (splitsingLening (some 2)) n 20 50 [] t d
    bij 2 t 100 = 70 ∧ bij 2 t 99 = 0 ∧ bij 3 t 110 = 0 ∧ bij 3 t 111 = 50 ∧ bij 3 { t with gronden := [] } 300 = 0 ∧ bij 3 { t with gronden := [], onmogelijk := some { sinds := 120 } } 120 = 50 ∧ bij 3 { t with gronden := [], onmogelijk := some { sinds := 120 } } 119 = 0 ∧
    bij 2 { t with nagekomen := some 105 } 106 = 0 ∧ bij 3 { t with nagekomen := some 115 } 116 = 0 ∧ z.teVorderenVan (splitsingLening (some 2)) 2 50 50 [] t 100 = 0 ∧ z.teVorderenVan (splitsingLening (some 2)) 2 49 50 [] t 100 = 70 ∧ z.teVorderenVan (splitsingLening none) 3 20 50 [] t 100 = 70 := by decide

/-- **Betaalt bv 3 voor bv 2, dan krijgt zij alles terug van bv 2.** Betaalt bv 2 haar eigen schuld, dan krijgt zij niets. Een vergeten schuld delen zij naar de waarde van wat zij kregen: van 80 draagt bv 2 er 30 en bv 3 er 50. -/
theorem art2_334t_lid5_verhaal : let z := splitsingZuiver; let l := splitsingLening (some 2); let v : Splitsingsbestanddeel := { splitsingLening none with waarde := 80 }
    z.verhaalOp l 3 50 [] = [(2, 50)] ∧ z.verhaalOp l 2 70 [] = [] ∧ z.verhaalOp v 3 80 [] = [(2, 30)] ∧ z.verhaalOp v 2 80 [] = [(3, 50)] ∧ z.verhaalOp v 2 30 [] = [(3, 0)] := by decide

/-- **Wie te veel betaalde, krijgt dat één keer terug.** Delen drie bv's een vergeten schuld van 90 en betaalt bv 2 er 50, dan betaalde zij 20 te veel. Zij kan die 20 bij bv 3 of bij bv 4 halen, maar niet bij allebei: na 5 van bv 3 is er nog 15 over, en na 20 niets. Algemeen: wat hij al terugkreeg en wat hij nog bij een
ander kan halen, is samen nooit meer dan wat hij te veel betaalde. -/
theorem art2_334t_lid5_nietDubbel (s : Splitsing) (b : Splitsingsbestanddeel) (betaler gedelgd : Nat) (terug : List (Nat × Nat)) (h : (terug.map (·.2)).sum ≤ gedelgd - s.aandeelVan b betaler b.waarde) :
    (∀ x ∈ s.verhaalOp b betaler gedelgd terug, (terug.map (·.2)).sum + x.2 ≤ gedelgd - s.aandeelVan b betaler b.waarde) ∧
    (let z : Splitsing := { splitsingZuiver with verkrijgers := splitsingZuiver.verkrijgers ++ [splitsingNieuw 4 .beslotenVennootschap .aanHouders], beschrijving := [splitsingVoorraad (some 2), splitsingVoorraad (some 3), splitsingVoorraad (some 4)] }; let v : Splitsingsbestanddeel := { splitsingLening none with waarde := 90 }
      z.verhaalOp v 2 50 [] = [(3, 20), (4, 20)] ∧ z.verhaalOp v 2 50 [(3, 5)] = [(3, 15), (4, 15)] ∧ z.verhaalOp v 2 50 [(3, 20)] = [(3, 0), (4, 0)] ∧ z.verhaalOp v 2 90 [(3, 20)] = [(3, 10), (4, 30)]) := by
  refine ⟨fun x hx => ?_, by decide⟩
  obtain ⟨m, _, rfl⟩ := List.mem_map.1 hx
  simp only
  omega

/-- **Betaalt bv 2 er 60 van de 70, dan kan de bank bij bv 3 nog 10 halen.** Betaalde bv 3 haar hele 50, dan hoeft zij niets meer en is bij bv 2 nog 20 over. Een betaling van later telt nog niet. Zolang de splitsing niet werkt, kan de bank alleen bij de oude bv terecht, en daarna niet meer bij haar. -/
theorem art2_334t_lid5_gedeeltelijk : let z := splitsingZuiver; let t : Tekortkoming := { opeisbaar := 30, oorzaak := { schuld := true }, gronden := [.termijn 35] }; let bij (n : Nat) (ps : List Splitsingsbetaling) (d : Dag) := z.teVorderenVan (splitsingLening (some 2)) n 20 50 ps t d
    bij 3 [⟨2, 60, 55⟩] 60 = 10 ∧ bij 2 [⟨2, 60, 55⟩] 60 = 10 ∧ bij 3 [⟨3, 50, 55⟩] 60 = 0 ∧ bij 2 [⟨3, 50, 55⟩] 60 = 20 ∧ bij 3 [⟨3, 15, 55⟩] 60 = 35 ∧ bij 3 [⟨2, 60, 61⟩] 60 = 50 ∧ bij 3 [⟨2, 70, 60⟩] 60 = 0 ∧
    [1, 2, 3].map (bij · [] 40) = [70, 0, 0] ∧ [1, 2, 3].map (bij · [] 49) = [70, 0, 0] ∧ [1, 2, 3].map (bij · [] 50) = [0, 70, 50] ∧ bij 1 [] 29 = 0 ∧ z.teVorderenVan (splitsingPand (some 2)) 1 20 50 [] t 40 = 0 := by decide

/-- **Wie een vergeten machine krijgt, staat ook tot die waarde in.** Houdt de oude bv de voorraad van 50, dan is een vergeten machine van 100 ook van haar, en is zij voor de hele lening van 70 van bv 2 aansprakelijk. Gaat alles over, dan krijgt bv 3 er 62 van, en geldt hetzelfde voor haar. -/
theorem art2_334t_lid3_vergeten : let machine := { splitsingPand none with naam := "machine" }; let met (s : Splitsing) := { s with beschrijving := machine :: s.beschrijving }; let l := splitsingLening (some 2)
    splitsingUitzakking.aansprakelijkTot l 1 = 50 ∧ (met splitsingUitzakking).aansprakelijkTot l 1 = 70 ∧ splitsingZuiver.aansprakelijkTot l 3 = 50 ∧ (met splitsingZuiver).aansprakelijkTot l 3 = 70 ∧ (met splitsingZuiver).waardeNa 3 = 112 ∧
    (met splitsingUitzakking).aansprakelijkTot { l with waarde := 200 } 1 = 150 := by decide

/-- **Niemand die na de splitsing overblijft, ontloopt een ondeelbare schuld, en wie een schuld overneemt, staat er helemaal voor in.** Voor de anderen is een deelbare schuld nooit hoger dan wat zij kregen. -/
theorem art2_334t_altijdGeheel (s : Splitsing) (b : Splitsingsbestanddeel) (ondeelbaar : Bool) (h : b.inhoud = .schuld ondeelbaar) (n : Nat) (hn : s.overgebleven.contains n = true) :
    (ondeelbaar = true ∨ (s.rechthebbenden b).contains n = true → s.aansprakelijkTot b n = b.waarde) ∧
    (ondeelbaar = false → (s.rechthebbenden b).contains n = false → s.aansprakelijkTot b n ≤ (s.waardeNa n).toNat ∧ s.aansprakelijkTot b n ≤ b.waarde) := by
  constructor
  · intro ho
    cases ondeelbaar <;> simp_all [Splitsing.aansprakelijkTot, art6_6_verdeling, VerdelingAansprakelijkheid.teVorderen]
  · intro ho hr
    subst ho
    simp only [Splitsing.aansprakelijkTot, h, hn, hr, art6_6_verdeling, VerdelingAansprakelijkheid.teVorderen, Option.getD_some, ite_true, Bool.false_eq_true, ite_false]
    exact ⟨Nat.min_le_right _ _, Nat.min_le_left _ _⟩

/-! ## De jaarrekening (art. 2:334q) -/

/-- Art. 2:334q lid 1: houdt de gesplitste rechtspersoon op te bestaan, dan eindigt zijn laatste boekjaar als de verkrijgers zijn cijfers overnemen. Uitkomst: de laatste dag. `none`: hij blijft bestaan, en zijn boekjaar loopt door. -/
@[artikel "2:334q" 1]
def Splitsing.eindeLaatsteBoekjaar (s : Splitsing) : Option Dag := if s.houdtOp then ((s.verkrijgers.map (·.cijfersVanaf)).max?).map art2_321_lid1_eindeBoekjaar else none

/-- Art. 2:334q lid 2: wie op dag `op` de verplichtingen rond zijn jaarrekening heeft: "de gezamenlijke verkrijgende rechtspersonen", als hij ophield te bestaan, en anders hijzelf. -/
@[artikel "2:334q" 2]
def Splitsing.jaarrekeningplichtigen (s : Splitsing) (vanKracht op : Dag) : List Nat := if s.houdtOp && decide (vanKracht ≤ op) then s.ontvangers else [s.splitser.nummer]

attribute [artikel "2:334q" 3] titel7ToeTeLichtenVerschillen
attribute [artikel "2:334q" 4] Titel7WettelijkeReserve titel7WettelijkeReserves titel7ReservesGevormd

/-- Art. 2:334q lid 3: welke waarderingsverschillen verkrijger `n` toelicht: die in wat hij kreeg. Per post: naam, laatste waarde bij de gesplitste rechtspersoon, en zijn eigen eerste waarde. -/
@[artikel "2:334q" 3]
def Splitsing.toeTeLichten (s : Splitsing) (n : Nat) (posten : List (String × Int × Int)) : List String :=
  titel7ToeTeLichtenVerschillen (posten.filter fun (naam, _) => s.beschrijving.any fun b => b.naam == naam && (s.rechthebbenden b).contains n)

/-- Art. 2:334q lid 4: de wettelijke reserves die verkrijger `n` moet vormen: die horen bij wat hij kreeg, bij een vergeten bestanddeel naar zijn deel, naar boven afgerond. `reserves`: per reserve het bestanddeel waarbij zij hoort. -/
@[artikel "2:334q" 4]
def Splitsing.reservesVan (s : Splitsing) (n : Nat) (reserves : List (String × Titel7WettelijkeReserve)) : List Titel7WettelijkeReserve :=
  reserves.flatMap fun (naam, r) => (s.beschrijving.filter fun b => b.naam == naam && (s.rechthebbenden b).contains n).map fun b => { r with bedrag := s.aandeelNaarBoven b n r.bedrag }

/-- Art. 2:334q lid 4: elke verkrijger vormde zijn wettelijke reserves. -/
@[artikel "2:334q" 4]
def Splitsing.reservesGevormd (s : Splitsing) (reserves : List (String × Titel7WettelijkeReserve)) (gevormd : Nat → List (String × Nat)) : Bool := s.ontvangers.all fun n => titel7ReservesGevormd (s.reservesVan n reserves) (gevormd n)

/-- **Na een zuivere splitsing maken de nieuwe bv's samen de laatste jaarrekening van de oude.** Dat kan pas vanaf de dag waarop de splitsing werkt. Nemen zij de cijfers over vanaf 1 januari 2026, dan liep het laatste boekjaar tot en met 31 december; begint een van hen later, dan telt die. Blijft de oude bv bestaan, dan
loopt haar boekjaar door en maakt zij haar jaarrekening zelf. -/
theorem art2_334q_lid1_2_boekjaar (d : Dag) : let z := splitsingZuiver; let bv := Rechtsvorm.beslotenVennootschap
    z.eindeLaatsteBoekjaar = some (Datum.nr ⟨2025, 12, 31⟩) ∧ splitsingUitzakking.eindeLaatsteBoekjaar = none ∧
    ({ z with verkrijgers := [{ splitsingNieuw 2 bv .aanHouders with cijfersVanaf := Datum.nr ⟨2026, 3, 1⟩ }, splitsingNieuw 3 bv .aanHouders] } : Splitsing).eindeLaatsteBoekjaar = some (Datum.nr ⟨2026, 2, 28⟩) ∧
    z.jaarrekeningplichtigen d d = [2, 3] ∧ z.jaarrekeningplichtigen (d + 1) d = [1] ∧ splitsingUitzakking.jaarrekeningplichtigen d d = [1] := by
  refine ⟨by decide +kernel, by decide, by decide +kernel, ?_, ?_, ?_⟩
  · simp [Splitsing.jaarrekeningplichtigen, show splitsingZuiver.houdtOp = true by decide, show splitsingZuiver.ontvangers = [2, 3] by decide]
  · simp [Splitsing.jaarrekeningplichtigen, Nat.not_succ_le_self d, show splitsingZuiver.splitser.nummer = 1 by decide]
  · simp [Splitsing.jaarrekeningplichtigen, show splitsingUitzakking.houdtOp = false by decide, show splitsingUitzakking.splitser.nummer = 1 by decide]

/-- **De bv die het pand krijgt, neemt ook de reserve voor het pand over, en legt de nieuwe waarde uit.** De andere bv hoeft dat niet. Is de grond voor de reserve weg, dan hoeft niemand haar te vormen. Een reserve bij iets wat is vergeten, verdelen zij. -/
theorem art2_334q_lid3_4_reserve : let z := splitsingZuiver; let r (v : Bool) := [("pand", Titel7WettelijkeReserve.mk "herwaardering" 40 v)]; let g (a b : Nat) (n : Nat) := if n = 2 then [("herwaardering", a)] else [("herwaardering", b)]; let vergeten := { z with beschrijving := { splitsingPand none with naam := "machine" } :: z.beschrijving }
    let m := [("machine", Titel7WettelijkeReserve.mk "herwaardering" 80 false)]
    z.toeTeLichten 2 [("pand", 90, 100), ("voorraad", 60, 50), ("lening", -80, -80)] = ["pand"] ∧ z.toeTeLichten 3 [("pand", 90, 100), ("voorraad", 60, 50)] = ["voorraad"] ∧ z.reservesGevormd (r false) (g 40 0) = true ∧ z.reservesGevormd (r false) (g 39 40) = false ∧ z.reservesGevormd (r true) (g 0 0) = true ∧
    vergeten.reservesGevormd m (g 30 50) = true ∧ vergeten.reservesGevormd m (g 29 51) = false ∧ vergeten.reservesGevormd m (g 31 49) = false := by decide

/-- **Drie bv's die een reserve van 80 delen, vormen ieder ten minste 27.** Met driemaal 26 zou er samen 2 te weinig zijn. -/
theorem art2_334q_lid4_afronding : let z : Splitsing := { splitsingZuiver with verkrijgers := splitsingZuiver.verkrijgers ++ [splitsingNieuw 4 .beslotenVennootschap .aanHouders], beschrijving := [splitsingVoorraad (some 2), splitsingVoorraad (some 3), splitsingVoorraad (some 4), { splitsingPand none with naam := "machine" }] }
    let g (bedrag : Nat) := z.reservesGevormd [("machine", Titel7WettelijkeReserve.mk "herwaardering" 80 false)] fun _ => [("herwaardering", bedrag)]
    g 27 = true ∧ g 26 = false := by decide

/-! ## Een contract wijzigen of ontbinden (art. 2:334r) -/

attribute [artikel "2:334r" 1, artikel "2:334r" 2] Titel7Overeenkomst Titel7Overeenkomst.toewijsbaar
attribute [artikel "2:334r" 1, artikel "2:334r" 3] Titel7Overeenkomst.gevolg
attribute [artikel "2:334r" 2, artikel "2:334u" 3] titel7ZesMaandenVerlopen

/-- Art. 2:334r lid 2 en 2:334u lid 3: de dagen waarop de akte is neergelegd bij de registers van de verkrijgers en de gesplitste rechtspersoon, voor zover die er na de splitsing nog zijn. De laatste telt (`titel7ZesMaandenVerlopen`). -/
@[artikel "2:334r" 2, artikel "2:334u" 3]
def Splitsing.akteNeergelegd (s : Splitsing) (neergelegd : Nat → Option Dag) : List (Option Dag) := s.overgebleven.map neergelegd

/-- Art. 2:334r lid 1 en 2: de vordering om een overeenkomst van rechtspersoon `van` te wijzigen of te ontbinden. Alleen die van "een partij bij de splitsing" telt, dus ook die van een groepsmaatschappij die aandelen toekent (art. 2:334ii lid 3), maar niet die van een nieuw opgerichte rechtspersoon. Of de overeenkomst volgens art. 2:334j goed overging, maakt niet uit (lid 4 daarvan). -/
@[artikel "2:334j" 4, artikel "2:334r" 1, artikel "2:334r" 2]
def Splitsing.overeenkomst (s : Splitsing) (van : Nat) (nietOngewijzigd doorSplitsing doorContractpartij : Bool) (gevorderdOp : Dag) (neergelegd : Nat → Option Dag) : Titel7Overeenkomst :=
  { vanPartij := s.deelnemers.any (·.nummer == van), nietOngewijzigd, doorFusie := doorSplitsing, doorContractpartij, gevorderdOp, akteNeergelegd := s.akteNeergelegd neergelegd }

/-- Art. 2:334r lid 3: "de betrokken rechtspersoon": wie na de splitsing partij is bij deze overeenkomst, die voor de splitsing van rechtspersoon `van` was. Was zij van de splitsende rechtspersoon, dan is dat wie haar volgens het voorstel kreeg of hield; zegt het voorstel er niets over, dan geldt art. 2:334s. -/
@[artikel "2:334r" 3, artikel "2:334s" 2, artikel "2:334s" 3]
def Splitsing.contractpartijNa (s : Splitsing) (van : Nat) (r : Splitsingsverhouding) : List Nat :=
  let wie := s.overgebleven.filter (0 < r.delenVan ·)
  if van != s.splitser.nummer then [van] else if !wie.isEmpty then wie else if s.allesGaatOver then s.ontvangers else [s.splitser.nummer]

/-- Art. 2:334r lid 1 en 3: wat er gebeurt als de rechter de vordering `o` toewijst: vanaf wanneer de wijziging of ontbinding werkt, wie de schade van de wederpartij vergoedt, en hoeveel. `none`: er verandert niets. -/
@[artikel "2:334r" 1, artikel "2:334r" 3]
def Splitsing.contractgevolg (s : Splitsing) (van : Nat) (r : Splitsingsverhouding) (o : Titel7Overeenkomst) (uitspraak : Dag) (terugTot : Option Dag) (schadeWederpartij : Nat) : Option (Dag × List Nat × Nat) :=
  (o.gevolg uitspraak terugTot schadeWederpartij).map fun (vanaf, bedrag) => (vanaf, s.contractpartijNa van r, bedrag)

/-- **De bv die het contract kreeg, betaalt de schade.** Ging de huur naar bv 2, dan is dat bv 2, ook als de oude bv nog bestaat; hield die de huur zelf, dan betaalt zij. Is het contract gesplitst of vergeten, dan zijn allebei de nieuwe bv's erbij betrokken. Ging het om een contract dat een bestaande verkrijger al
had, dan betaalt die. Wijst de rechter niets toe, dan betaalt niemand. -/
theorem art2_334r_lid3_betrokken : let d := Datum.nr ⟨2027, 8, 31⟩; let huur (v : List (Nat × Nat)) : Splitsingsverhouding := { naam := "huur", wederpartij := 20, verbondenMet := [("pand", 1)], verdeling := v }; let o : Nat → Option Dag := fun _ => some d
    let wie (s : Splitsing) (van : Nat) (v : List (Nat × Nat)) (op : Dag) : Option (Nat × List Nat × Nat) := s.contractgevolg van (huur v) (s.overeenkomst van true true true op o) (d + 90) none 500; let naar2 : Splitsing := { splitsingZuiver with verkrijgers := [splitsingBestaand 2 .beslotenVennootschap [8] .aanHouders, splitsingNieuw 3 .beslotenVennootschap .aanHouders] }
    [wie splitsingZuiver 1 [(2, 1)] d, wie splitsingUitzakking 1 [(2, 1)] d, wie splitsingUitzakking 1 [(1, 1)] d, wie splitsingZuiver 1 [(2, 1), (3, 1)] d, wie splitsingZuiver 1 [] d, wie splitsingUitzakking 1 [] d, wie naar2 2 [(3, 1)] d, wie splitsingZuiver 1 [(2, 1)] (d + 200)] =
      [[2], [2], [1], [2, 3], [2, 3], [1], [2]].map (fun w => some (d + 90, w, 500)) ++ [none] := by decide +kernel

/-- **Wie na de splitsing van zijn contract af wil, heeft zes maanden vanaf de laatste nederlegging.** Ligt de akte van bv 2 er op 31 augustus 2027 maar die van de oude bv pas later, dan telt die later; is de oude bv verdwenen, dan telt zij niet mee, en loopt de termijn ook als de akte daar
nooit wordt neergelegd. Dat het contract netjes in zijn geheel overging, maakt niet uit (art. 2:334j lid 4). Het moet
wel een contract zijn van een rechtspersoon die partij was. De schade van de ander wordt vergoed. -/
theorem art2_334r_zesMaanden : let z := splitsingZuiver; let d := Datum.nr ⟨2027, 8, 31⟩; let e := Datum.nr ⟨2028, 2, 29⟩; let o (van : Nat) (op : Dag) (n : Nat → Option Dag) := z.overeenkomst van true true true op n; let alle : Nat → Option Dag := fun _ => some d
    let huur : Splitsingsverhouding := { naam := "huur", wederpartij := 20, verbondenMet := [("pand", 1)], verdeling := [(2, 1)] }
    z.strijdigMet334j huur = false ∧ (o 1 e alle).toewijsbaar = true ∧ (o 1 (e + 1) alle).toewijsbaar = false ∧ (o 1 (e + 1) fun n => if n = 1 then some (d + 30) else some d).toewijsbaar = false ∧ (o 1 (e + 1) fun n => if n = 1 then none else some d).toewijsbaar = false ∧
    (splitsingUitzakking.overeenkomst 1 true true true (e + 1) fun n => if n = 1 then some (d + 30) else some d).toewijsbaar = true ∧ (splitsingUitzakking.overeenkomst 1 true true true (e + 1) alle).toewijsbaar = false ∧ (o 1 (e + 1) fun n => if n = 3 then none else some d).toewijsbaar = true ∧ (o 2 e alle).toewijsbaar = false ∧
    (z.overeenkomst 1 false true true e alle).toewijsbaar = false ∧ (z.overeenkomst 1 true false true e alle).toewijsbaar = false ∧ (z.overeenkomst 1 true true false e alle).toewijsbaar = false ∧ (o 1 e alle).gevolg (e + 90) (some d) 500 = some (d, 500) := by decide +kernel

end Wetgeving.BurgerlijkWetboek
