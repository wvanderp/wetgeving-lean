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
- Art. 2:334o lid 2: alleen "aandelen" vervallen zo. Voor een lidmaatschap noemt het lid geen vervanging. Andere lezing: lid 1 noemt ook "een recht van lidmaatschap", dus lid 2 geldt daar ook.
- Art. 2:334p lid 1: wie een bijzonder recht heeft, krijgt ten minste ook een recht in een verkrijgende rechtspersoon, of geld. Alleen zijn oude recht houden is niet genoeg. Andere lezing: wel, als dat alleen al gelijkwaardig is.
- Art. 2:334q lid 1: nemen de verkrijgers de cijfers vanaf verschillende dagen over, dan eindigt het laatste boekjaar bij de laatste daarvan: pas dan zijn de gegevens over het hele vermogen elders verantwoord. Andere lezing: bij de eerste.
- Art. 2:334q lid 4: elke verkrijger vormt de wettelijke reserves die horen bij wat hij kreeg. Andere lezing: zij moeten samen genoeg vormen, en het maakt niet uit wie.
- Art. 2:334s lid 2: is het deel van een verkrijger (een nv of bv) minder dan nul waard, dan telt het als nul. Is geen enkel deel iets waard, dan geeft de wet geen verdeling. Andere lezing: dan delen zij gelijk.
- Art. 2:334t lid 3: "de waarde van het vermogen dat hij … heeft verkregen of behouden" is de waarde na aftrek van de schulden die erbij horen, zoals in art. 2:334d. Andere lezing: alleen de goederen tellen. De aandelen die de gesplitste rechtspersoon krijgt, tellen niet mee: art. 2:334d noemt die apart en dit lid niet.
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

/-- Art. 2:334j lid 2 en 3: "het verband dat de rechtsverhouding heeft met de vermogensbestanddelen" die rechtspersoon `n` krijgt of houdt. -/
@[artikel "2:334j" 2, artikel "2:334j" 3]
def Splitsing.verband (s : Splitsing) (r : Splitsingsverhouding) (n : Nat) : Nat :=
  ((r.verbondenMet.filter fun (naam, _) => s.beschrijving.any fun b => b.naam == naam && b.naar == some n).map (·.2)).sum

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

/-- Art. 2:334o: wat er gebeurt met een pandrecht of vruchtgebruik op dit belang in de splitsende rechtspersoon. `geld`: wat de houder aan geld krijgt. `none`: hij heeft dat belang niet. De aandelen vervallen als de splitsende rechtspersoon ophoudt te bestaan, of als de houder ervoor is schadeloosgesteld. -/
@[artikel "2:334o" 1, artikel "2:334o" 2]
def Splitsing.beperktRecht (s : Splitsing) (b : Splitsingsbelang) (geld : Nat) : Option Splitsingsbeperktrecht :=
  if s.splitser.zekerGeenHouder b.houder then none
  else some (splitsingBeperktRecht (!s.houdtOp && !b.uitkomst.schadeloos334ee1 && !b.uitkomst.uitgetreden334qq) (titel7NvOfBv s.splitser.vorm)
    ((s.nieuweBelangen b).map .lidmaatschapOfAandelen ++ if geld = 0 then [] else [.geld geld]) s.ontvangers)

/-- **Had de bank pandrecht op de aandelen in de gesplitste bv, dan krijgt zij het op de aandelen in beide nieuwe bv's.** Blijft de oude bv bestaan, dan houdt zij daarnaast haar oude pandrecht, ook op een leeggehaalde bv. Vervallen de aandelen zonder dat er iets voor terugkomt, dan zijn alle verkrijgers haar iets
gelijkwaardigs schuldig; is er geld betaald, dan rust het pandrecht daarop. Bij een vereniging geldt dat laatste niet. Bij een fusie blijft het oude recht nooit bestaan (`art2_319_beperktRecht`). -/
theorem art2_334o_bank : let z := splitsingZuiver; let b := splitsingBelang 9; let weinig : Splitsingsbelang := { b with aandelen := some 1, ruil := [(2, (1, 3)), (3, (1, 3))] }; let uit (s : Splitsing) (g : Nat) := s.beperktRecht { b with uitkomst := { splitsingGewoneUitkomst with schadeloos334ee1 := true } } g
    let half := { z with beschrijving := splitsingPand (some 1) :: z.beschrijving }; let v : Splitsing := { z with splitser := fusiePartij 1 .vereniging [9], verkrijgers := [splitsingNieuw 2 .vereniging .aanHouders, splitsingNieuw 3 .vereniging .aanHouders] }
    z.beperktRecht b 0 = some ⟨false, [.lidmaatschapOfAandelen 2, .lidmaatschapOfAandelen 3], []⟩ ∧ half.beperktRecht b 0 = some ⟨true, [.lidmaatschapOfAandelen 2, .lidmaatschapOfAandelen 3], []⟩ ∧ splitsingUitzakking.beperktRecht b 0 = some ⟨true, [], []⟩ ∧
    z.beperktRecht weinig 0 = some ⟨false, [], [2, 3]⟩ ∧ z.beperktRecht weinig 50 = some ⟨false, [.geld 50], []⟩ ∧ uit half 0 = some ⟨false, [], [2, 3]⟩ ∧ uit half 80 = some ⟨false, [.geld 80], []⟩ ∧ z.beperktRecht (splitsingBelang 7) 0 = none ∧
    half.beperktRecht { b with uitkomst := { splitsingGewoneUitkomst with uitgetreden334qq := true } } 0 = some ⟨false, [], [2, 3]⟩ ∧ v.beperktRecht { b with uitkomst := { splitsingGewoneUitkomst with schadeloos334ee1 := true } } 0 = some ⟨false, [], []⟩ ∧ v.beperktRecht b 0 = some ⟨false, [.lidmaatschapOfAandelen 2, .lidmaatschapOfAandelen 3], []⟩ := by decide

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

/-- Art. 2:334s lid 1–3: van wie dit vermogensbestanddeel na de splitsing is: van wie de beschrijving aanwijst. Blijkt dat er niet uit, dan is het van alle verkrijgers samen als het gehele vermogen overging, en anders van de gesplitste rechtspersoon. -/
@[artikel "2:334s" 1, artikel "2:334s" 2, artikel "2:334s" 3]
def Splitsing.rechthebbenden (s : Splitsing) (b : Splitsingsbestanddeel) : List Nat := match b.naar with
  | some n => [n]
  | none => if s.allesGaatOver then s.ontvangers else [s.splitser.nummer]

/-- Art. 2:334s lid 2, tweede zin: hoeveel van `bedrag` rechtspersoon `n` aangaat. Bij een vergeten bestanddeel deelt elke verkrijger "naar evenredigheid van de waarde van het deel van het vermogen … dat hij verkrijgt" (`evenredig`, afgerond naar beneden). -/
@[artikel "2:334s" 2]
def Splitsing.aandeelVan (s : Splitsing) (b : Splitsingsbestanddeel) (n bedrag : Nat) : Nat := match b.naar with
  | some m => if m == n then bedrag else 0
  | none => if s.allesGaatOver then ((s.ontvangers.zip (evenredig bedrag (s.ontvangers.map fun m => (s.waardeVan m false).toNat))).lookup n).getD 0
    else if n == s.splitser.nummer then bedrag else 0

/-- **Vergat de notaris een machine, dan is die van beide nieuwe bv's samen**, naar de waarde van wat zij kregen: van 80 krijgt de bv met 30 er 30 en die met 50 er 50. Had de oude bv iets gehouden, dan is de machine van haar. Een lege houdster die alles overdroeg, krijgt haar niet. -/
theorem art2_334s_machine : let m := splitsingPand none; let z := splitsingZuiver; let u := { splitsingUitzakking with beschrijving := [splitsingPand (some 2), m] }
    z.rechthebbenden m = [2, 3] ∧ z.aandeelVan m 2 80 = 30 ∧ z.aandeelVan m 3 80 = 50 ∧ z.aandeelVan m 1 80 = 0 ∧ splitsingUitzakking.rechthebbenden m = [1] ∧ splitsingUitzakking.aandeelVan m 1 80 = 80 ∧ splitsingUitzakking.aandeelVan m 2 80 = 0 ∧
    u.houdtOp = false ∧ u.rechthebbenden m = [2] ∧ u.aandeelVan m 2 80 = 80 ∧ z.rechthebbenden (splitsingPand (some 2)) = [2] ∧ z.aandeelVan (splitsingPand (some 2)) 2 80 = 80 ∧ z.aandeelVan (splitsingPand (some 2)) 3 80 = 0 := by decide

/-! ## Wie betaalt de oude schulden? (art. 2:334t) -/

/-- Art. 2:334s lid 4 en 2:334t lid 1–3: tot welk bedrag rechtspersoon `n` voor deze verbintenis kan worden aangesproken. Is zij ondeelbaar, of ging zij op hem over (of bleef zij bij hem), dan voor het geheel; anders tot de waarde van wat hij kreeg of hield. Is een schuld door art. 2:334s lid 2 van alle verkrijgers samen, dan is ieder hoofdelijk
verbonden. De verdeling is een afwijking "uit de wet" van art. 6:6 lid 1. -/
@[artikel "2:334t" 1, artikel "2:334t" 2, artikel "2:334t" 3, artikel "2:334t" 5, artikel "2:334s" 4]
def Splitsing.aansprakelijkTot (s : Splitsing) (b : Splitsingsbestanddeel) (n : Nat) : Nat := match b.inhoud with
  | .goed _ => 0
  | .schuld ondeelbaar =>
    let volgensWet := if (s.rechthebbenden b).contains n then VerdelingAansprakelijkheid.hoofdelijk else .ongelijk (min b.waarde (s.waardeVan n false).toNat)
    if s.overgebleven.contains n then ((art6_6_verdeling ondeelbaar (some volgensWet) none false).teVorderen b.waarde s.overgebleven.length).1 else 0

/-- Art. 2:334t lid 1 en 4: wat de schuldeiser op dag `d` bij rechtspersoon `n` kan vorderen. Het gaat om verbintenissen "ten tijde van de splitsing", dus van voor de dag waarop zij werkt. Een ander dan wie de schuld heeft, hoeft pas te betalen als die "in de nakoming van de verbintenis is tekortgeschoten"
(`Tekortkoming.magOntbinden`: verzuim of blijvende onmogelijkheid). `t`: hoe het met de nakoming staat. -/
@[artikel "2:334t" 1, artikel "2:334t" 4]
def Splitsing.teVorderenVan (s : Splitsing) (b : Splitsingsbestanddeel) (n : Nat) (ontstaanOp vanKracht : Dag) (t : Tekortkoming) (d : Dag) : Nat :=
  if decide (ontstaanOp < vanKracht) && t.openstaand d && decide (t.opeisbaar ≤ d) && ((s.rechthebbenden b).contains n || t.magOntbinden d true) then s.aansprakelijkTot b n else 0

/-- Art. 2:334t lid 5 met art. 6:10: wat rechtspersoon `betaler`, die `gedelgd` aan de schuldeiser betaalde, daarvan kan terughalen, en bij wie. De schuld gaat alleen aan wie haar volgens de beschrijving of art. 2:334s heeft. -/
@[artikel "2:334t" 5]
def Splitsing.verhaalOp (s : Splitsing) (b : Splitsingsbestanddeel) (betaler gedelgd : Nat) : List (Nat × Nat) :=
  ((s.rechthebbenden b).filter (· != betaler)).map fun m => (m, (art6_10_bijdrage gedelgd (s.aandeelVan b betaler b.waarde) (s.aandeelVan b m b.waarde) b.waarde 0 true).1)

/-- **De bank kan haar lening van 70 helemaal bij bv 2 halen, en bij bv 3 tot wat die kreeg: 50.** Moest de bv iets leveren dat niet in stukken kan, dan staat ook bv 3 voor alles in. Is de schuld vergeten, dan zijn zij allebei voor het geheel aansprakelijk. Blijft de oude bv bestaan, dan blijft zij meebetalen, tot wat zij hield; een
deel dat niets waard is, geeft geen aansprakelijkheid. De bv die is verdwenen, betaalt niets, en voor een goed is niemand aansprakelijk. -/
theorem art2_334t_lid1_3_lening : let l := splitsingLening (some 2); let huis : Splitsingsbestanddeel := { l with inhoud := .schuld true }; let z := splitsingZuiver; let u := splitsingUitzakking; let arm : Splitsing := { z with beschrijving := [splitsingPand (some 2), splitsingVoorraad (some 3), splitsingLening (some 3)] }
    let klein : Splitsingsbestanddeel := { l with waarde := 40 }
    z.aansprakelijkTot l 2 = 70 ∧ z.aansprakelijkTot l 3 = 50 ∧ z.aansprakelijkTot l 1 = 0 ∧ z.aansprakelijkTot huis 3 = 70 ∧ z.aansprakelijkTot (splitsingLening none) 2 = 70 ∧ z.aansprakelijkTot (splitsingLening none) 3 = 70 ∧ z.aansprakelijkTot klein 3 = 40 ∧
    u.aansprakelijkTot l 1 = 50 ∧ u.aansprakelijkTot (splitsingLening (some 1)) 1 = 70 ∧ u.aansprakelijkTot (splitsingLening (some 1)) 2 = 30 ∧ u.aansprakelijkTot (splitsingLening none) 1 = 70 ∧ u.aansprakelijkTot (splitsingLening none) 2 = 30 ∧
    arm.aansprakelijkTot l 3 = 0 ∧ z.aansprakelijkTot (splitsingPand (some 2)) 2 = 0 := by decide

/-- **Eerst bv 2, dan pas bv 3.** De lening is opeisbaar op dag 100. Vanaf die dag kan de bank bij bv 2 terecht. Bij bv 3 kan zij pas aankloppen als bv 2 in verzuim is, hier na een aanmaning tot en met dag 110, of als nakomen blijvend niet meer kan. Is er betaald, of is de schuld pas na de splitsing ontstaan, dan
geldt dit artikel niet. Van een vergeten schuld kan de bank ieder meteen aanspreken. -/
theorem art2_334t_lid4_eerstDeEen : let z := splitsingZuiver; let t : Tekortkoming := { opeisbaar := 100, oorzaak := { schuld := true }, gronden := [.termijn 110] }; let bij (n : Nat) (t : Tekortkoming) (d : Dag) := z.teVorderenVan (splitsingLening (some 2)) n 20 50 t d
    bij 2 t 100 = 70 ∧ bij 2 t 99 = 0 ∧ bij 3 t 110 = 0 ∧ bij 3 t 111 = 50 ∧ bij 3 { t with gronden := [] } 300 = 0 ∧ bij 3 { t with gronden := [], onmogelijk := some { sinds := 120 } } 120 = 50 ∧ bij 3 { t with gronden := [], onmogelijk := some { sinds := 120 } } 119 = 0 ∧
    bij 2 { t with nagekomen := some 105 } 106 = 0 ∧ bij 3 { t with nagekomen := some 115 } 116 = 0 ∧ z.teVorderenVan (splitsingLening (some 2)) 2 50 50 t 100 = 0 ∧ z.teVorderenVan (splitsingLening (some 2)) 2 49 50 t 100 = 70 ∧ z.teVorderenVan (splitsingLening none) 3 20 50 t 100 = 70 := by decide

/-- **Betaalt bv 3 voor bv 2, dan krijgt zij alles terug van bv 2.** Betaalt bv 2 haar eigen schuld, dan krijgt zij niets. Een vergeten schuld delen zij naar de waarde van wat zij kregen: van 80 draagt bv 2 er 30 en bv 3 er 50. -/
theorem art2_334t_lid5_verhaal : let z := splitsingZuiver; let l := splitsingLening (some 2); let v : Splitsingsbestanddeel := { splitsingLening none with waarde := 80 }
    z.verhaalOp l 3 50 = [(2, 50)] ∧ z.verhaalOp l 2 70 = [] ∧ z.verhaalOp v 3 80 = [(2, 30)] ∧ z.verhaalOp v 2 80 = [(3, 50)] ∧ z.verhaalOp v 2 30 = [(3, 0)] := by decide

/-- **Niemand die na de splitsing overblijft, ontloopt een ondeelbare schuld, en wie een schuld overneemt, staat er helemaal voor in.** Voor de anderen is een deelbare schuld nooit hoger dan wat zij kregen. -/
theorem art2_334t_altijdGeheel (s : Splitsing) (b : Splitsingsbestanddeel) (ondeelbaar : Bool) (h : b.inhoud = .schuld ondeelbaar) (n : Nat) (hn : s.overgebleven.contains n = true) :
    (ondeelbaar = true ∨ (s.rechthebbenden b).contains n = true → s.aansprakelijkTot b n = b.waarde) ∧
    (ondeelbaar = false → (s.rechthebbenden b).contains n = false → s.aansprakelijkTot b n ≤ (s.waardeVan n false).toNat ∧ s.aansprakelijkTot b n ≤ b.waarde) := by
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

/-- Art. 2:334q lid 4: de wettelijke reserves die verkrijger `n` moet vormen: die horen bij wat hij kreeg, bij een vergeten bestanddeel naar zijn deel. `reserves`: per reserve het bestanddeel waarbij zij hoort. -/
@[artikel "2:334q" 4]
def Splitsing.reservesVan (s : Splitsing) (n : Nat) (reserves : List (String × Titel7WettelijkeReserve)) : List Titel7WettelijkeReserve :=
  reserves.flatMap fun (naam, r) => (s.beschrijving.filter fun b => b.naam == naam && (s.rechthebbenden b).contains n).map fun b => { r with bedrag := s.aandeelVan b n r.bedrag }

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

/-! ## Een contract wijzigen of ontbinden (art. 2:334r) -/

attribute [artikel "2:334r" 1, artikel "2:334r" 2] Titel7Overeenkomst Titel7Overeenkomst.toewijsbaar
attribute [artikel "2:334r" 1, artikel "2:334r" 3] Titel7Overeenkomst.gevolg
attribute [artikel "2:334r" 2, artikel "2:334u" 3] titel7ZesMaandenVerlopen

/-- Art. 2:334r lid 2 en 2:334u lid 3: de dagen waarop de akte is neergelegd bij de registers "van de woonplaatsen van de verkrijgende rechtspersonen en de gesplitste rechtspersoon", ook als die er niet meer is. De laatste telt (`titel7ZesMaandenVerlopen`). -/
@[artikel "2:334r" 2, artikel "2:334u" 3]
def Splitsing.akteNeergelegd (s : Splitsing) (neergelegd : Nat → Option Dag) : List (Option Dag) := (s.ontvangers ++ [s.splitser.nummer]).map neergelegd

/-- Art. 2:334r lid 1 en 2: de vordering om een overeenkomst van rechtspersoon `van` te wijzigen of te ontbinden. Alleen die van "een partij bij de splitsing" telt, dus niet die van een nieuw opgerichte rechtspersoon. Of de overeenkomst volgens art. 2:334j goed overging, maakt niet uit (lid 4 daarvan). -/
@[artikel "2:334j" 4, artikel "2:334r" 1, artikel "2:334r" 2]
def Splitsing.overeenkomst (s : Splitsing) (van : Nat) (nietOngewijzigd doorSplitsing doorContractpartij : Bool) (gevorderdOp : Dag) (neergelegd : Nat → Option Dag) : Titel7Overeenkomst :=
  { vanPartij := s.partijen.any (·.nummer == van), nietOngewijzigd, doorFusie := doorSplitsing, doorContractpartij, gevorderdOp, akteNeergelegd := s.akteNeergelegd neergelegd }

/-- **Wie na de splitsing van zijn contract af wil, heeft zes maanden vanaf de laatste nederlegging.** Liggen de akten van bv 2 en 3 er op 31 augustus 2027 maar die van de oude bv pas later, dan telt die later. Dat het contract netjes in zijn geheel overging, maakt niet uit (art. 2:334j lid 4). Het moet
wel een contract zijn van een rechtspersoon die partij was. De schade van de ander wordt vergoed. -/
theorem art2_334r_zesMaanden : let z := splitsingZuiver; let d := Datum.nr ⟨2027, 8, 31⟩; let e := Datum.nr ⟨2028, 2, 29⟩; let o (van : Nat) (op : Dag) (n : Nat → Option Dag) := z.overeenkomst van true true true op n; let alle : Nat → Option Dag := fun _ => some d
    let huur : Splitsingsverhouding := { naam := "huur", wederpartij := 20, verbondenMet := [("pand", 1)], verdeling := [(2, 1)] }
    z.strijdigMet334j huur = false ∧ (o 1 e alle).toewijsbaar = true ∧ (o 1 (e + 1) alle).toewijsbaar = false ∧ (o 1 (e + 1) fun n => if n = 1 then some (d + 30) else some d).toewijsbaar = true ∧ (o 1 (e + 1) fun n => if n = 3 then none else some d).toewijsbaar = true ∧ (o 2 e alle).toewijsbaar = false ∧
    (z.overeenkomst 1 false true true e alle).toewijsbaar = false ∧ (z.overeenkomst 1 true false true e alle).toewijsbaar = false ∧ (z.overeenkomst 1 true true false e alle).toewijsbaar = false ∧ (o 1 e alle).gevolg (e + 90) (some d) 500 = some (d, 500) := by decide +kernel

end Wetgeving.BurgerlijkWetboek
