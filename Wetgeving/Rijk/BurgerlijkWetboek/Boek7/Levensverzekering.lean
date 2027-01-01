import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Vermissing
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Ontbinding
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Sommenverzekering

/-!
# Burgerlijk Wetboek Boek 7, titel 17, afdeling 3, paragraaf 2: levensverzekering (art. 7:975–7:986)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Wie begunstigde of pandhouder is, volgt uit `Sommenpolis` in `Sommenverzekering.lean`.

**Geen regel.** De maatregelen van bestuur van 7:976 (maatstaven voor uitvaartverzekeringen) en 7:978 lid 2 (de grens bij premievrij maken) zijn niet opgezocht; wat zij bepalen, is invoer.

**Lezingen.**
1. *Lijkbezorging (7:976).* Alleen 7:978 lid 1, 7:980 lid 1 en 7:981 vervallen, met 7:986 voor zover het daarover gaat. 7:979 staat er niet bij: belenen kan, als de polis stellig in een uitkering voorziet. Andere lezing: 7:979 verwijst naar 7:978 lid 1 en vervalt dus ook.
   Omdat 7:980 lid 1 niet geldt, geldt voor de aanmaning weer 7:934. Afkopen en opeisen na overlijden door een uitgesloten oorzaak kan alleen als de polis dat zegt.
2. *Elders in deze titel (7:977 lid 1).* Dat zijn bepalingen die de verzekeraar zelf een recht geven: 7:929 lid 2, 7:938 lid 2 en 7:980 lid 2. Art. 7:940 geeft hem dat niet: lid 1 noemt alleen een termijn, lid 2 zondert de persoonsverzekering uit en lid 3 veronderstelt een beding. Andere lezing: met een beding volgens 7:940 lid 3 kan de verzekeraar
   ook een levensverzekering opzeggen; dan blijft van 7:977 weinig over.
3. *Niet langer waarde (7:977 lid 1, tweede zin).* "niet langer premievrije waarde of afkoopwaarde heeft": beide ontbreken. Andere lezing: het is genoeg dat een van de twee ontbreekt.
4. *Na het aangaan (7:977 lid 2).* Medewerking van de dag van het sluiten zelf telt niet: op hele dagen is niet te zien wat eerst kwam.
5. *Afkopen in delen (7:978 lid 1).* De polis bestaat uit delen die elk wel of niet stellig in een uitkering voorzien. Het recht ziet op de stellige delen; wat niet is afgekocht, loopt door. Kent de polis zelf een recht op afkoop, dan geldt dat voor alle delen.
6. *Waarschuwen (7:980 lid 1).* Ieder die moet worden gewaarschuwd, krijgt ten minste een maand, en het gevolg komt pas na de laatste termijn. Wie dat zijn, wordt bepaald op de dag waarop de waarschuwing de verzekeringnemer bereikt. Eindigt de minimale maand in een weekend of op een feestdag, dan loopt zij door tot de eerstvolgende
   werkdag (Algemene termijnenwet art. 1). Dit lid gaat als bijzondere regel voor 7:934, ook als de schuldenaar al liet weten dat hij niet betaalt. Andere lezing: dan is waarschuwen ook hier niet nodig.
7. *Doorgaan na wanbetaling (7:980 lid 2).* Verrekenen met de afkoopwaarde gaat voor als de polis dat zegt, en beide vormen vragen premievrije waarde: "de verzekering die premievrije waarde heeft, … voortgezet of …". Is premievrij voortzetten geldig uitgesloten (7:978 lid 2, tweede zin), dan bestaat daarop "geen recht" en eindigt de verzekering.
   Andere lezing: de afkoopwaarde alleen is genoeg om te verrekenen.
8. *Uitgesloten oorzaak (7:981).* De laatste zin vraagt alleen premievrije waarde, geen recht om premievrij te maken: de verzekeringnemer "wordt … geacht" dat recht te hebben uitgeoefend, ook als het was uitgesloten. Andere lezing: wie dat recht niet had, kan ook niet worden geacht het te hebben uitgeoefend.
9. *In zoverre (7:982).* 7:929, 7:930 en 7:983 gelden niet voor de onjuiste leeftijd of het onjuiste geslacht, maar wel voor andere verzwegen feiten.
10. *Op gelijke wijze (7:983 lid 2).* De begunstigde krijgt de afkoopwaarde alleen als de verzekeringnemer de verzekering krachtens wet of overeenkomst kon doen afkopen, zoals in lid 1. Ook na opzet (7:930 lid 5) houdt hij dat bedrag. Of iemand voor een afkoop had moeten toestemmen (7:972), is hier niet van belang: er wordt niet afgekocht.
11. *De bevoegdheid missen (7:984 lid 1).* De verzekeringnemer mist haar als afkoop is uitgesloten, als 7:976 geldt en de polis er niet in voorziet, en als een ander die moet toestemmen (7:972) dat niet deed. 7:986 lid 4 helpt de pandhouder niet: bij de beslaglegger zegt art. 479m lid 1 Rv uitdrukkelijk dat een uitsluiting niet telt, hier niet.
    Andere lezing: is de pandhouder ook schuldeiser van de verzekeringnemer, dan kan de uitsluiting ook hem niet worden tegengeworpen.
12. *Vier weken (7:984 lid 1).* Er zitten 28 dagen tussen de mededeling en de afkoop, zonder verschuiving: de termijn wordt teruggerekend. De eisen van de derde zin gelden voor afkopen; voor het wijzigen van de begunstiging noemt de tekst ze niet. Het afschrift voor de verzekeraar is een plicht, maar geen voorwaarde.
13. *Verjaring (7:985).* Dit artikel vervangt alleen 7:942 lid 1. Een claimbrief stuit dus volgens 7:942 lid 2, en daarna loopt een nieuwe termijn van drie jaar, zoals dat lid zegt; na een stuiting volgens Boek 3 is het vijf jaar (3:319 lid 2). Andere lezing: ook na een claimbrief is de nieuwe termijn vijf jaar.
    Een kortere termijn kan niet worden bedongen, al noemt 7:986 dit artikel niet: 7:985 laat alleen een langere toe.
14. *Voor zover (7:986 lid 4).* Was een deel van de premies aftrekbaar, dan kan de uitsluiting voor datzelfde deel van de afkoopwaarde wel worden tegengeworpen.

**Invoer.** Open normen zoals "gebruikelijke voorwaarden", en wat de verzekeraar had gedaan. Bedragen in centen; personen zijn genummerd.
-/

namespace Wetgeving.BurgerlijkWetboek

open AlgemeneTermijnenwet (verschuif)

/-! ## Wat levensverzekering is (art. 7:975 en 7:976) -/

/-- In verband waarmee de verzekering is gesloten (art. 7:975). -/
@[artikel "7:975"]
inductive Levensgrond where
  /-- "het leven of de dood" -/
  | levenOfDood
  /-- Ziekte of invaliditeit, zonder verband met leven of dood. -/
  | gezondheid
  /-- Een ongevallenverzekering, ook als zij bij een dodelijk ongeval uitkeert. -/
  | ongeval
  /-- Iets anders dan een mens, zoals het weer. -/
  | anders
  deriving DecidableEq, Repr

/-- Een verzekering, met wat deze paragraaf erover vraagt. -/
@[artikel "7:975", artikel "7:976"]
structure Levenspolis where
  soort : Verzekeringssoort := .sommen
  grond : Levensgrond := .levenOfDood
  herverzekering : Bool := false
  nemer : Partij := ⟨true, false⟩
  /-- 7:976: zij strekt "tot voorziening in de kosten van lijkbezorging". -/
  lijkbezorging : Bool := false
  /-- 7:976, tweede zin: voldoet zij aan de maatstaven van de algemene maatregel van bestuur? `none`: die zijn er niet. -/
  binnenMaatstaven : Option Bool := none
  deriving DecidableEq, Repr

namespace Levenspolis

/-- De polis als verzekering van afdeling 1. -/
@[artikel "7:925" 2]
def verzekering (p : Levenspolis) : Verzekering := { soort := p.soort, levenOfGezondheid := p.grond != .anders, herverzekering := p.herverzekering, nemer := p.nemer }

/-- Art. 7:975: is dit een levensverzekering? Een sommenverzekering die is gesloten in verband met het leven of de dood, en geen ongevallenverzekering. -/
@[artikel "7:975"]
def isLeven (p : Levenspolis) : Bool := p.soort == .sommen && p.grond == .levenOfDood

/-- Geldt deze paragraaf? Voor een levensverzekering, maar niet bij herverzekering (7:927). -/
@[artikel "7:975", artikel "7:927"]
def onderParagraaf (p : Levenspolis) : Bool := p.isLeven && p.verzekering.onderTitel

/-- Art. 7:976: is dit een uitvaartverzekering waarvoor de uitzonderingen gelden? -/
@[artikel "7:976"]
def isUitvaart (p : Levenspolis) : Bool := p.lijkbezorging && p.binnenMaatstaven.getD true

/-- Art. 7:976, eerste zin: "De artikelen 978 lid 1, 980 lid 1 en 981, en artikel 986 voor zover het op deze bepalingen betrekking heeft, missen toepassing". -/
@[artikel "7:976"]
def uitgezonderd (p : Levenspolis) (b : Verzekeringsbepaling) : Bool := p.isUitvaart && match b.artikel, b.lid with
  | 978, 1 | 980, 1 | 981, _ => true
  | _, _ => false

/-- Geldt deze bepaling van de paragraaf voor de polis? -/
@[artikel "7:975", artikel "7:976"]
def geldt (p : Levenspolis) (b : Verzekeringsbepaling) : Bool := p.onderParagraaf && !p.uitgezonderd b

end Levenspolis

/-- **Een polis die uitkeert bij overlijden is een levensverzekering, een ongevallenpolis niet, ook al keert die uit bij een dodelijk ongeval.** Een invaliditeitspolis en een schadeverzekering zijn het evenmin. Een levensverzekering is altijd een persoonsverzekering en is dus toegelaten (7:964). Bij herverzekering geldt de paragraaf niet. -/
theorem art7_975_en_964 (a : Option Sommenaanwijzing) : ([.levenOfDood, .gezondheid, .ongeval, .anders] : List Levensgrond).map (fun g => ({ grond := g } : Levenspolis).isLeven) = [true, false, false, false] ∧ ({ soort := .schade } : Levenspolis).isLeven = false ∧
    ({ herverzekering := true } : Levenspolis).isLeven = true ∧ ({ herverzekering := true } : Levenspolis).onderParagraaf = false ∧ ({} : Levenspolis).onderParagraaf = true ∧
    (∀ p : Levenspolis, p.isLeven = true → p.verzekering.persoonsverzekering = true ∧ art7_964_toegelaten p.verzekering a = true) ∧ ({ grond := .anders } : Levenspolis).verzekering.persoonsverzekering = false ∧ ({ grond := .ongeval } : Levenspolis).verzekering.persoonsverzekering = true := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, by decide, by decide⟩
  intro p h
  have hg : p.grond = .levenOfDood := by simp only [Levenspolis.isLeven, Bool.and_eq_true, beq_iff_eq] at h; exact h.2
  simp [Levenspolis.verzekering, Verzekering.persoonsverzekering, art7_964_toegelaten, hg]

/-- De bepalingen van afdeling 3, paragraaf 2, per lid. -/
@[artikel "7:986" 1, artikel "7:986" 2, artikel "7:986" 3]
def verzekeringsafdeling3_2 : List Verzekeringsbepaling :=
  let leden (a n : Nat) := (List.range n).map fun i => ({ artikel := a, lid := i + 1 } : Verzekeringsbepaling)
  [{ artikel := 975 }, { artikel := 976 }] ++ leden 977 2 ++ leden 978 2 ++ leden 979 2 ++ leden 980 3 ++ [{ artikel := 981 }] ++ leden 982 2 ++ leden 983 3 ++ leden 984 4 ++ [{ artikel := 985 }] ++ leden 986 4

/-- **Bij een uitvaartverzekering vervallen precies drie bepalingen**: het recht op afkoop, de ruime waarschuwing bij wanbetaling en de uitkering na een uitgesloten oorzaak. Voldoet de polis niet aan de maatstaven van de maatregel van bestuur, dan geldt alles. Buiten de levensverzekering geldt niets uit deze paragraaf. -/
theorem art7_976_drie : let mist (p : Levenspolis) := (verzekeringsafdeling3_2.filter fun b => !p.geldt b).map fun b => (b.artikel, b.lid); let u : Levenspolis := { lijkbezorging := true }
    mist u = [(978, 1), (980, 1), (981, 0)] ∧ mist { u with binnenMaatstaven := some true } = mist u ∧ mist { u with binnenMaatstaven := some false } = [] ∧ mist {} = [] ∧ (mist { grond := .ongeval }).length = verzekeringsafdeling3_2.length ∧ verzekeringsafdeling3_2.length = 26 := by decide +kernel

/-- Hoe schuldeisers of een vereffenaar zich op een polis kunnen verhalen (art. 7:976, derde zin). -/
@[artikel "7:976"]
inductive Polisverhaal where
  /-- Beslag, door welke schuldeiser ook. -/
  | beslag
  /-- Het faillissement van de verzekeringnemer, of van een ander. -/
  | faillissement (vanNemer : Bool)
  | schuldsanering (vanNemer : Bool)
  /-- Surseance van betaling; die noemt 7:976 niet. -/
  | surseance
  /-- De vereffening van de nalatenschap van de verzekeringnemer, of van een ander. -/
  | vereffening (vanNemer : Bool)
  deriving DecidableEq, Repr

/-- Art. 7:976, derde zin: blijven de waarde van de uitvaartverzekering en de rechten eruit hierbuiten? Zij zijn "niet vatbaar voor beslag en blijven buiten het faillissement van of de toepassing van de schuldsaneringsregeling op de verzekeringnemer en vereffening van zijn nalatenschap". -/
@[artikel "7:976"]
def art7_976_blijftBuiten (p : Levenspolis) (v : Polisverhaal) : Bool := p.onderParagraaf && p.isUitvaart && match v with
  | .beslag => true
  | .faillissement n | .schuldsanering n | .vereffening n => n
  | .surseance => false

vereist Faillissementswet art "21" voor art7_976_blijftBuiten omdat "art. 7:976: wat buiten het faillissement van de verzekeringnemer blijft"
vereist Faillissementswet art "295" voor art7_976_blijftBuiten omdat "art. 7:976: wat buiten de schuldsaneringsregeling blijft"
vereist WetboekVanBurgerlijkeRechtsvordering art "479l" voor art7_976_blijftBuiten omdat "art. 7:976: beslag op de rechten uit een levensverzekering"

/-- **Het geld voor de begrafenis is veilig voor schuldeisers**, voor de curator en voor de vereffenaar. Een gewone levensverzekering is dat niet. De tekst beschermt niet bij het faillissement van iemand anders, zoals een begunstigde, en noemt surseance niet. -/
theorem art7_976_veilig : let vs : List Polisverhaal := [.beslag, .faillissement true, .schuldsanering true, .vereffening true, .surseance, .faillissement false, .schuldsanering false, .vereffening false]; let u : Levenspolis := { lijkbezorging := true }
    vs.map (art7_976_blijftBuiten u) = [true, true, true, true, false, false, false, false] ∧ vs.any (art7_976_blijftBuiten {}) = false ∧ vs.any (art7_976_blijftBuiten { u with binnenMaatstaven := some false }) = false ∧ vs.any (art7_976_blijftBuiten { u with herverzekering := true }) = false := by decide

/-! ## Afwijken bij overeenkomst (art. 7:986 lid 1 tot en met 3) -/

/-- Art. 7:986 lid 1 tot en met 3: hoe dwingend is deze bepaling van paragraaf 2? Gaat het beding over heel 7:978 (lid 0), dan raakt het ook het beschermde lid 2. -/
@[artikel "7:986" 1, artikel "7:986" 2, artikel "7:986" 3]
def art7_986_dwang (b : Verzekeringsbepaling) : Verzekeringsdwang := match b.artikel, b.lid with
  | 984, _ => .volledig
  | 977, _ | 981, _ | 982, _ => .tenGunsteVan [.verzekeringnemer, .begunstigde, .pandhouder] false
  | 978, 0 | 978, 2 | 980, _ | 983, _ => .tenGunsteVan [.verzekeringnemer, .begunstigde, .pandhouder, .beslaglegger] true
  | _, _ => .regelend

/-- Art. 7:986 lid 1 tot en met 3 met 7:976: het gevolg van een beding dat afwijkt van bepaling `b`. Geldt die bepaling niet voor deze polis, dan valt er niets van af te wijken. -/
@[artikel "7:986" 1, artikel "7:986" 2, artikel "7:986" 3, artikel "7:976"]
def art7_986_beding (p : Levenspolis) (b : Verzekeringsbepaling) (nadeelVoor : List Verzekeringsbetrokkene) : Geldigheid := if p.geldt b then (art7_986_dwang b).gevolg p.nemer nadeelVoor else .geldig

/-- **De tabel van 7:986.** Van 7:984 kan nooit worden afgeweken, van 7:977, 7:981 en 7:982 niet ten nadele van de verzekeringnemer, de begunstigde of de pandhouder. Bij een particulier is daarnaast niet af te wijken van 7:978 lid 2, 7:980 en 7:983, en daar telt ook nadeel voor de beslaglegger. De rest is regelend, ook het recht op afkoop (7:978 lid 1)
en op belening. -/
theorem art7_986_tabel : let drie := [Verzekeringsbetrokkene.verzekeringnemer, .begunstigde, .pandhouder]; let lijst (d : Verzekeringsdwang) := (verzekeringsafdeling3_2.filter fun b => art7_986_dwang b == d).map fun b => (b.artikel, b.lid)
    lijst .volledig = [(984, 1), (984, 2), (984, 3), (984, 4)] ∧ lijst (.tenGunsteVan drie false) = [(977, 1), (977, 2), (981, 0), (982, 1), (982, 2)] ∧
    lijst (.tenGunsteVan (drie ++ [.beslaglegger]) true) = [(978, 2), (980, 1), (980, 2), (980, 3), (983, 1), (983, 2), (983, 3)] ∧
    lijst .regelend = [(975, 0), (976, 0), (978, 1), (979, 1), (979, 2), (985, 0), (986, 1), (986, 2), (986, 3), (986, 4)] ∧ [0, 1, 2].map (fun l => art7_986_dwang { artikel := 978, lid := l } == .regelend) = [false, true, false] := by decide +kernel

/-- **Met een bedrijf als verzekeringnemer kan de verzekeraar afspreken dat hij bij wanbetaling niet waarschuwt, met een particulier niet, maar zomaar opzeggen kan hij met geen van beiden bedingen.** Nadeel voor alleen een beslaglegger telt bij 7:980, niet bij 7:977. Bij een uitvaartverzekering kan over 7:981 alles worden afgesproken, over 7:977 niet. -/
theorem art7_986_bedrijf : let bedrijf : Levenspolis := { nemer := ⟨true, true⟩ }; let uitvaart : Levenspolis := { lijkbezorging := true }; let n := [Verzekeringsbetrokkene.verzekeringnemer]; let g (p : Levenspolis) (a l : Nat) (w : List Verzekeringsbetrokkene) := art7_986_beding p { artikel := a, lid := l } w
    g {} 980 1 n = .vernietigbaar ∧ g bedrijf 980 1 n = .geldig ∧ g {} 977 1 n = .vernietigbaar ∧ g bedrijf 977 1 n = .vernietigbaar ∧ g {} 980 1 [.beslaglegger] = .vernietigbaar ∧ g {} 977 1 [.beslaglegger] = .geldig ∧ g {} 977 1 [.verzekeraar] = .geldig ∧
    g bedrijf 984 1 [] = .nietig ∧ g uitvaart 981 0 n = .geldig ∧ g {} 981 0 n = .vernietigbaar ∧ g uitvaart 977 1 n = .vernietigbaar ∧ g uitvaart 978 0 n = .vernietigbaar ∧ g {} 978 1 n = .geldig ∧ g { grond := .ongeval } 984 1 n = .geldig := by decide +kernel

/-! ## Afkopen (art. 7:978 lid 1) -/

/-- Een deel van de verzekering, zoals een spaardeel of een dekking bij vroeg overlijden (lezing 5). -/
@[artikel "7:978" 1]
structure Polisdeel where
  nummer : Nat := 0
  /-- Dit deel voorziet "stellig" in een of meer uitkeringen: het staat vast dat er wordt uitgekeerd. -/
  stellig : Bool := true
  /-- De afkoopwaarde van dit deel. -/
  waarde : Nat
  deriving DecidableEq, Repr

/-- Wat de polis over afkoop zegt. -/
@[artikel "7:978" 1, artikel "7:983" 1, artikel "7:986" 4]
inductive Afkoopafspraak where
  /-- Niets bijzonders: het recht van 7:978 lid 1. -/
  | volgensWet
  /-- Afkoop is uitgesloten. -/
  | uitgesloten
  /-- De polis geeft zelf een recht op afkoop. -/
  | bedongen
  deriving DecidableEq, Repr

/-- Art. 7:978 lid 1 met 7:976: de delen die de verzekeringnemer krachtens wet of overeenkomst kan doen afkopen. Volgens de wet alleen de stellige, en bij een uitvaartverzekering geen. -/
@[artikel "7:978" 1, artikel "7:976"]
def Levenspolis.afkoopbaar (p : Levenspolis) (a : Afkoopafspraak) (delen : List Polisdeel) : List Polisdeel := if !p.onderParagraaf then [] else match a with
  | .volgensWet => if p.geldt { artikel := 978, lid := 1 } then delen.filter (·.stellig) else []
  | .uitgesloten => []
  | .bedongen => delen

/-- De afkoopwaarde van de delen die kunnen worden afgekocht. -/
@[artikel "7:978" 1]
def Levenspolis.afkoopwaarde (p : Levenspolis) (a : Afkoopafspraak) (delen : List Polisdeel) : Nat := ((p.afkoopbaar a delen).map (·.waarde)).sum

/-- Art. 7:978 lid 1 met 7:972: kan de verzekeringnemer op dag `op` de verzekering doen afkopen? Er is iets af te kopen, en ieder wiens toestemming nodig is, gaf haar schriftelijk. -/
@[artikel "7:978" 1, artikel "7:972" 1]
def Levenspolis.kanAfkopen (p : Levenspolis) (a : Afkoopafspraak) (delen : List Polisdeel) (betrokkenen : List Polistoestemming) (op : Dag) : Bool := !(p.afkoopbaar a delen).isEmpty && art7_972_mag betrokkenen op

/-- Art. 7:978 lid 1: wat de verzekeringnemer bij afkoop krijgt, en wat er van de verzekering overblijft. `gevraagd`: voor welk bedrag hij elk deel wil afkopen; `none`: niet. Een deel dat geheel is afgekocht, is er niet meer; blijft er niets over, dan is de verzekering geëindigd. -/
@[artikel "7:978" 1]
def Levenspolis.naAfkoop (p : Levenspolis) (a : Afkoopafspraak) (delen : List Polisdeel) (gevraagd : Nat → Option Nat) : Nat × List Polisdeel :=
  let wil (d : Polisdeel) : Option Nat := if (p.afkoopbaar a delen).contains d then gevraagd d.nummer else none
  ((delen.map fun d => (wil d).elim 0 (min d.waarde)).sum,
    delen.filterMap fun d => match wil d with
      | none => some d
      | some b => if d.waarde ≤ b then none else some { d with waarde := d.waarde - b })

/-- **Van een polis met een spaardeel en een losse dekking bij vroeg overlijden kan alleen het spaardeel worden afgekocht; de dekking loopt door.** Ook een stuk van het spaardeel kan. Bestaat de polis alleen uit sparen, dan eindigt zij met de afkoop. Is afkoop uitgesloten of is het een uitvaartverzekering, dan is er niets af te kopen, tenzij de
uitvaartpolis het toelaat. -/
theorem art7_978_lid1_delen : let sparen : Polisdeel := { waarde := 500 }; let risico : Polisdeel := { nummer := 1, stellig := false, waarde := 40 }; let alles (_ : Nat) := some 1000; let uitvaart : Levenspolis := { lijkbezorging := true }; let p : Levenspolis := {}
    p.naAfkoop .volgensWet [sparen, risico] alles = (500, [risico]) ∧ p.naAfkoop .volgensWet [sparen] alles = (500, []) ∧ p.naAfkoop .volgensWet [sparen, risico] (fun _ => some 200) = (200, [{ sparen with waarde := 300 }, risico]) ∧
    p.naAfkoop .volgensWet [sparen, risico] (fun n => if n = 1 then some 40 else none) = (0, [sparen, risico]) ∧ p.naAfkoop .volgensWet [sparen] (fun _ => some 500) = (500, []) ∧ p.naAfkoop .bedongen [sparen, risico] alles = (540, []) ∧ p.naAfkoop .uitgesloten [sparen] alles = (0, [sparen]) ∧
    uitvaart.naAfkoop .volgensWet [sparen] alles = (0, [sparen]) ∧ uitvaart.naAfkoop .bedongen [sparen] alles = (500, []) ∧ p.afkoopwaarde .volgensWet [sparen, risico] = 500 ∧ ({ grond := .ongeval } : Levenspolis).afkoopwaarde .bedongen [sparen] = 0 := by decide +kernel

/-- **Heeft Anna haar aanwijzing aanvaard, dan kan haar man de polis niet meer zonder haar handtekening afkopen**, en daarvoor wel. Ook de bank met een pandrecht moet toestemmen. Zonder stellig deel valt er niets af te kopen, wie er ook tekent. -/
theorem art7_978_en_972 : let b := some (Polisverklaring.brief 20); let anna := { voorbeeldaanwijzing with aanvaarding := b, toestemmingNemer := b }; let kan (s : Bool) (t : List Polistoestemming) := ({} : Levenspolis).kanAfkopen .volgensWet [{ stellig := s, waarde := 500 }] t 25
    let rol (op : Dag) (g : Option Polisinstemming) : Polistoestemming := { rol := anna.alsBetrokkene {} op, gegeven := g }
    kan true [rol 25 none] = false ∧ kan true [rol 25 (some { op := 25 })] = true ∧ kan true [rol 19 none] = true ∧ kan true [{ rol := .beperktGerechtigde }] = false ∧ kan true [] = true ∧ kan false [] = false := by decide +kernel

/-! ## Premievrij maken (art. 7:978 lid 2) -/

/-- De waarde van een polis op een dag. -/
@[artikel "7:977" 1, artikel "7:978" 2, artikel "7:980" 2, artikel "7:981"]
structure Poliswaarde where
  premievrij : Nat := 0
  afkoop : Nat := 0
  deriving DecidableEq, Repr

/-- Heeft de polis nog premievrije waarde of afkoopwaarde? -/
@[artikel "7:977" 1]
def Poliswaarde.heeftWaarde (w : Poliswaarde) : Bool := decide (0 < w.premievrij) || decide (0 < w.afkoop)

/-- Wat de polis over premievrij maken zegt (art. 7:978 lid 2, tweede zin). -/
@[artikel "7:978" 2]
inductive Premievrijbeding where
  | geen
  /-- Uitgesloten als de verminderde uitkering onder de grens van de maatregel van bestuur blijft. -/
  | onderGrens
  /-- Altijd uitgesloten. -/
  | altijd
  deriving DecidableEq, Repr

/-- Hoe een verzekering zonder verdere premie kan doorgaan (art. 7:978 lid 2 en 7:980 lid 2). -/
@[artikel "7:978" 2, artikel "7:980" 2]
structure Polisvoortzetting where
  waarde : Poliswaarde := {}
  beding : Premievrijbeding := .geen
  /-- De hoogte van de verminderde uitkering of uitkeringen na premievrij maken. -/
  verminderd : Nat := 0
  /-- De grens van de algemene maatregel van bestuur; `none`: die is er niet. -/
  grens : Option Nat := none
  /-- 7:980 lid 2: de overeenkomst voorziet in verrekening van premie, rente en kosten met de afkoopwaarde. -/
  verrekeningBedongen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:978 lid 2 met 7:986 lid 3: heeft de verzekeringnemer het recht de verzekering premievrij te doen voortzetten? Als zij premievrije waarde heeft. Een uitsluiting werkt als de verminderde uitkering "beneden" de grens blijft; een ruimere uitsluiting alleen als 7:986 haar toelaat (is zij vernietigbaar, dan gaan wij ervan uit dat zij
is vernietigd). -/
@[artikel "7:978" 2, artikel "7:986" 3]
def Levenspolis.rechtPremievrij (p : Levenspolis) (v : Polisvoortzetting) : Bool :=
  let onder := v.grens.any (v.verminderd < ·)
  p.geldt { artikel := 978, lid := 2 } && decide (0 < v.waarde.premievrij) && !(match v.beding with
    | .geen => false
    | .onderGrens => onder
    | .altijd => onder || art7_986_beding p { artikel := 978, lid := 2 } [.verzekeringnemer] == .geldig)

/-- Art. 7:978 lid 2 met 7:972: kan de verzekeringnemer op dag `op` van dat recht gebruikmaken? -/
@[artikel "7:978" 2, artikel "7:972" 1]
def Levenspolis.kanPremievrijMaken (p : Levenspolis) (v : Polisvoortzetting) (betrokkenen : List Polistoestemming) (op : Dag) : Bool := p.rechtPremievrij v && art7_972_mag betrokkenen op

/-- **Wie de premie niet meer wil betalen, kan de polis premievrij maken zolang er waarde in zit.** De verzekeraar kan dat uitsluiten voor heel kleine uitkeringen: blijft er minder over dan de grens, dan houdt het op; op de grens zelf niet. Een particulier kan hij het niet altijd weigeren, een bedrijf wel. Ook bij een uitvaartverzekering bestaat het recht. -/
theorem art7_978_lid2_grens : let v (b : Premievrijbeding) (u : Nat) : Polisvoortzetting := { waarde := { premievrij := 1 }, beding := b, verminderd := u, grens := some 100 }; let p : Levenspolis := {}; let bedrijf : Levenspolis := { nemer := ⟨true, true⟩ }
    [99, 100].map (fun u => p.rechtPremievrij (v .onderGrens u)) = [false, true] ∧ [99, 100].map (fun u => p.rechtPremievrij (v .geen u)) = [true, true] ∧ [99, 100].map (fun u => p.rechtPremievrij (v .altijd u)) = [false, true] ∧ bedrijf.rechtPremievrij (v .altijd 100) = false ∧ bedrijf.rechtPremievrij (v .onderGrens 100) = true ∧
    p.rechtPremievrij { v .onderGrens 99 with grens := none } = true ∧ p.rechtPremievrij { v .geen 100 with waarde := { afkoop := 5 } } = false ∧ ({ lijkbezorging := true } : Levenspolis).rechtPremievrij (v .geen 100) = true ∧ ({ grond := .ongeval } : Levenspolis).rechtPremievrij (v .geen 100) = false ∧
    p.kanPremievrijMaken (v .geen 100) [] 5 = true ∧ p.kanPremievrijMaken (v .geen 100) [{ rol := .beperktGerechtigde }] 5 = false ∧ p.kanPremievrijMaken (v .onderGrens 99) [] 5 = false := by decide +kernel

/-! ## Belenen (art. 7:979) -/

/-- Een belening die de verzekeringnemer bij de verzekeraar vraagt (art. 7:979 lid 1). -/
@[artikel "7:979" 1]
structure Beleningsverzoek where
  bedrag : Nat
  /-- Wat hij al eerder op de polis leende en nog niet terugbetaalde. -/
  alGeleend : Nat := 0
  /-- Hij aanvaardt de voorwaarden die bij deze verzekeraar gebruikelijk zijn. -/
  gebruikelijkeVoorwaarden : Bool := true
  /-- De polis sluit belenen uit; dat kan, want 7:986 noemt 7:979 niet (zie ook 7:984 lid 2). -/
  uitgesloten : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:979 lid 1 met 7:972: kan de verzekeringnemer de polis voor dit bedrag belenen? "tot het bedrag van de afkoopwaarde" van de delen die stellig in een uitkering voorzien. Dat geldt ook bij een uitvaartverzekering (lezing 1). -/
@[artikel "7:979" 1, artikel "7:972" 1]
def Levenspolis.kanBelenen (p : Levenspolis) (delen : List Polisdeel) (b : Beleningsverzoek) (betrokkenen : List Polistoestemming) (op : Dag) : Bool :=
  p.geldt { artikel := 979, lid := 1 } && !b.uitgesloten && b.gebruikelijkeVoorwaarden && decide (b.alGeleend + b.bedrag ≤ ((delen.filter (·.stellig)).map (·.waarde)).sum) && art7_972_mag betrokkenen op

/-- **Belenen kan tot en met de afkoopwaarde van het spaardeel, samen met wat al is geleend, en op de gewone voorwaarden van de verzekeraar.** Belenen kan ook waar afkopen niet kan, bij een uitvaartverzekering, maar niet als de polis het uitsluit of als een pandhouder niet toestemt. -/
theorem art7_979_lid1_grens : let delen : List Polisdeel := [{ waarde := 500 }, { nummer := 1, stellig := false, waarde := 40 }]; let kan (p : Levenspolis) (b : Beleningsverzoek) := p.kanBelenen delen b [] 5; let uitvaart : Levenspolis := { lijkbezorging := true }
    kan {} { bedrag := 500 } = true ∧ kan {} { bedrag := 501 } = false ∧ kan {} { bedrag := 400, alGeleend := 100 } = true ∧ kan {} { bedrag := 401, alGeleend := 100 } = false ∧ kan {} { bedrag := 1, uitgesloten := true } = false ∧ kan {} { bedrag := 1, gebruikelijkeVoorwaarden := false } = false ∧
    kan uitvaart { bedrag := 500 } = true ∧ uitvaart.kanAfkopen .volgensWet delen [] 5 = false ∧ kan { grond := .ongeval } { bedrag := 1 } = false ∧ ({} : Levenspolis).kanBelenen delen { bedrag := 1 } [{ rol := .beperktGerechtigde }] 5 = false := by decide +kernel

/-- Een lening op de polis (art. 7:979 lid 2). -/
@[artikel "7:979" 2]
structure Polislening where
  bedrag : Nat
  rente : Nat := 0
  kosten : Nat := 0
  terugbetaald : Nat := 0
  deriving DecidableEq, Repr

/-- Wat van de lening, "vermeerderd met rente en kosten", nog niet is terugbetaald. -/
@[artikel "7:979" 2]
def Polislening.open_ (l : Polislening) : Nat := l.bedrag + l.rente + l.kosten - l.terugbetaald

/-- Art. 7:979 lid 2: wat na aftrek van de lening overblijft van een bedrag, en wat daarna nog open staat. Het bedrag is de contante waarde van periodieke uitkeringen, of een betaling uit hoofde of ten laste van de verzekering, aan wie dan ook. -/
@[artikel "7:979" 2]
def Polislening.inhouden (l : Polislening) (bedrag : Nat) : Nat × Nat := (bedrag - l.open_, l.open_ - bedrag)

/-- **De verzekeraar houdt de lening met rente en kosten in op de uitkering, en niet meer dan dat.** Van € 1.000 met een lening van € 300, € 20 rente en € 10 kosten, waarvan € 100 is terugbetaald, blijft € 770 over. Is de lening groter dan de uitkering, dan blijft de rest open. Uitbetaling en afgeloste schuld zijn samen altijd het hele bedrag. -/
theorem art7_979_lid2_inhouding (l : Polislening) (b : Nat) : let x : Polislening := { bedrag := 30000, rente := 2000, kosten := 1000, terugbetaald := 10000 }
    x.inhouden 100000 = (77000, 0) ∧ x.inhouden 20000 = (0, 3000) ∧ { x with terugbetaald := 33000 }.inhouden 20000 = (20000, 0) ∧ (l.inhouden b).1 + (l.open_ - (l.inhouden b).2) = b := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  simp only [Polislening.inhouden]; omega

/-! ## De vervolgpremie blijft uit (art. 7:980) -/

/-- Een beslag op de polis onder de verzekeraar. -/
@[artikel "7:980" 1, artikel "7:983" 3]
structure Polisbeslag where
  wie : Nat
  /-- De dag waarop de verzekeraar de verklaring van art. 476a lid 1 Rv deed; `none`: nog niet. -/
  verklaringOp : Option Dag := none
  deriving DecidableEq, Repr

/-- Wie iets met de polis te maken heeft (art. 7:980 lid 1 en 7:983 lid 3). -/
@[artikel "7:980" 1, artikel "7:983" 3]
structure Polishouding where
  polis : Sommenpolis := {}
  /-- De nummers van de uitkeringen waarin de polis voorziet. -/
  uitkeringen : List Nat := [0]
  /-- Wie een pandrecht op rechten uit de polis heeft (7:971), naast wie als begunstigde tot zekerheid is aangewezen (7:966 lid 4). -/
  pandhouders : List Nat := []
  beslagen : List Polisbeslag := []
  deriving DecidableEq, Repr

/-- Aan wie de verzekeraar een mededeling moet doen. -/
@[artikel "7:980" 1, artikel "7:983" 3]
inductive Polisgeadresseerde where
  | nemer
  | begunstigde (wie : Nat)
  | pandhouder (wie : Nat)
  | beslaglegger (wie : Nat)
  deriving DecidableEq, Repr

namespace Polishouding

/-- De begunstigden die op dag `op` hun aanwijzing hebben aanvaard en nog recht hebben. Wie alleen tot zekerheid is aangewezen, telt als pandhouder (7:966 lid 4). -/
@[artikel "7:980" 1, artikel "7:983" 3, artikel "7:969" 1]
def begunstigden (h : Polishouding) (op : Dag) : List Nat := (h.uitkeringen.flatMap fun n => ((h.polis.metGevolg op n).filter fun a => (a.aanvaardOp h.polis.verloop).any (· ≤ op) && (h.polis.rechtVan a op n).geldtAls != .beperktGerechtigde .pand).map (·.wie)).eraseDups

/-- De pandhouders op dag `op`. -/
@[artikel "7:980" 1, artikel "7:983" 3, artikel "7:966" 4]
def alPandhouders (h : Polishouding) (op : Dag) : List Nat := (h.pandhouders ++ h.uitkeringen.flatMap fun n => ((h.polis.beperktGerechtigden op n).filter (·.2 == .beperktGerechtigde .pand)).map (·.1)).eraseDups

/-- Art. 7:980 lid 1: wie de verzekeraar moet wijzen op het gevolg van niet betalen: "de verzekeringnemer, de begunstigde, indien deze zijn aanwijzing heeft aanvaard, de pandhouder en de beslaglegger". -/
@[artikel "7:980" 1]
def teWaarschuwen (h : Polishouding) (op : Dag) : List Polisgeadresseerde := .nemer :: (h.begunstigden op).map .begunstigde ++ (h.alPandhouders op).map .pandhouder ++ h.beslagen.map (.beslaglegger ·.wie)

end Polishouding

/-- Een mededeling van de verzekeraar over het gevolg van niet betalen (art. 7:980 lid 1). -/
@[artikel "7:980" 1]
structure Premiewaarschuwing where
  aan : Polisgeadresseerde := .nemer
  mededeling : Verzekeraarsmededeling
  /-- Zij wijst op het gevolg. -/
  gevolgVermeld : Bool := true
  /-- De laatste dag van de gestelde termijn. -/
  uiterlijk : Dag
  deriving DecidableEq, Repr

/-- Art. 7:980 lid 1: de laatste dag om na deze mededeling te betalen; `none`: zij telt niet. Zij moet na de vervaldag zijn gedaan, schriftelijk (7:933), op het gevolg wijzen en een termijn van "ten minste één maand" stellen (lezing 6). -/
@[artikel "7:980" 1, artikel "7:933" 1]
def Premiewaarschuwing.laatsteDag (w : Premiewaarschuwing) (vervaldag : Dag) : Option Dag :=
  if w.gevolgVermeld then (w.mededeling.werktOp.filter fun d => decide (vervaldag < d) && decide (termijnEindeMaanden d 1 ≤ w.uiterlijk)).map fun d => max w.uiterlijk (verschuif (termijnEindeMaanden d 1)) else none

/-- Art. 7:980 lid 1: de laatste dag waarop betalen het gevolg nog voorkomt; `none`: niet ieder die moest worden gewaarschuwd, is dat. Wie dat zijn, volgt uit de dag waarop de verzekeringnemer is gewaarschuwd; de laatste termijn telt (lezing 6). -/
@[artikel "7:980" 1]
def art7_980_lid1_laatsteDag (h : Polishouding) (vervaldag : Dag) (ws : List Premiewaarschuwing) : Option Dag :=
  let voor (g : Polisgeadresseerde) : List Premiewaarschuwing := ws.filter fun w => w.aan == g && (w.laatsteDag vervaldag).isSome
  let termijn (g : Polisgeadresseerde) : Option Dag := (voor g).foldr (fun w e => eerste (w.laatsteDag vervaldag) e) none
  ((voor .nemer).foldr (fun w e => eerste w.mededeling.werktOp e) none).bind fun peil =>
    (h.teWaarschuwen peil).foldr (fun g uit => uit.bind fun e => (termijn g).map (max e)) (some 0)

/-- Art. 7:980 lid 1, en anders 7:934: heeft het niet betalen van de premie op dag `d` gevolg? `t`: de premieschuld, opeisbaar op de vervaldag. Bij vervolgpremie moet ieder zijn gewaarschuwd en moet de termijn zonder betaling voorbij zijn; daarna betalen neemt het gevolg niet weg. Bij de eerste premie en bij een uitvaartverzekering geldt alleen 7:934, met `aanmaningen`. -/
@[artikel "7:980" 1, artikel "7:976", artikel "7:934"]
def Levenspolis.nietBetalenHeeftGevolg (p : Levenspolis) (h : Polishouding) (t : Tekortkoming) (vervolgpremie : Bool) (ws : List Premiewaarschuwing) (aanmaningen : List Premieaanmaning) (d : Dag) : Bool :=
  if vervolgpremie && p.geldt { artikel := 980, lid := 1 } then (art7_980_lid1_laatsteDag h t.opeisbaar ws).any (fun e => decide (e < d) && t.openstaand e) else art7_934_magStoppen t vervolgpremie aanmaningen d

/-- **Een levensverzekering stopt pas als iedereen die er belang bij heeft, is gewaarschuwd en een maand kreeg.** De premie verviel op 1 juni 2026 en op 8 juni kwamen er brieven met een termijn tot en met 8 juli: pas op 9 juli heeft het uitblijven gevolg. Heeft Anna aanvaard, is er een pandhouder of ligt er beslag, dan moet ook die een brief
krijgen; zolang Anna niet aanvaardde, hoeft dat niet. Kreeg de bank later een brief, dan telt haar termijn. -/
theorem art7_980_lid1_wie : let j (m n : Nat) := Datum.nr ⟨2026, m, n⟩; let t : Tekortkoming := { opeisbaar := j 6 1 }; let w (g : Polisgeadresseerde) : Premiewaarschuwing := { aan := g, mededeling := .brief (j 6 8), uiterlijk := j 7 8 }
    let b := some (Polisverklaring.brief 20); let anna := { voorbeeldaanwijzing with aanvaarding := b, toestemmingNemer := b }; let gevolg (h : Polishouding) (ws : List Premiewaarschuwing) (d : Dag) := ({} : Levenspolis).nietBetalenHeeftGevolg h t true ws [] d
    let alles : Polishouding := { polis := { derden := [anna] }, pandhouders := [9], beslagen := [{ wie := 8 }] }; let vier := [w .nemer, w (.begunstigde 1), w (.pandhouder 9), w (.beslaglegger 8)]
    gevolg {} [w .nemer] (j 7 8) = false ∧ gevolg {} [w .nemer] (j 7 9) = true ∧ gevolg {} [] (j 12 1) = false ∧ gevolg alles vier (j 7 9) = true ∧ (List.range 4).map (fun n => gevolg alles (vier.eraseIdx n) (j 12 1)) = [false, false, false, false] ∧
    gevolg { polis := { derden := [voorbeeldaanwijzing] } } [w .nemer] (j 7 9) = true ∧ gevolg { pandhouders := [9] } [w .nemer, { w (.pandhouder 9) with mededeling := .brief (j 6 20), uiterlijk := j 7 20 }] (j 7 20) = false ∧
    gevolg { pandhouders := [9] } [w .nemer, { w (.pandhouder 9) with mededeling := .brief (j 6 20), uiterlijk := j 7 20 }] (j 7 21) = true ∧ ({} : Levenspolis).nietBetalenHeeftGevolg {} { t with nagekomen := some (j 7 8) } true [w .nemer] [] (j 7 9) = false ∧
    ({} : Levenspolis).nietBetalenHeeftGevolg {} { t with nagekomen := some (j 7 9) } true [w .nemer] [] (j 7 10) = true := by decide +kernel

/-- **De maand is een minimum, en de brief moet kloppen.** Een termijn van een dag korter, een brief op de vervaldag zelf, een telefoontje of een brief zonder het gevolg telt niet. Een langere termijn bindt de verzekeraar. Eindigt de maand op een zondag, dan kan er maandag nog worden betaald; na een brief van 30 juni loopt de maand tot en met 31 juli. -/
theorem art7_980_lid1_maand : let j (m n : Nat) := Datum.nr ⟨2026, m, n⟩; let w (m n : Nat) (e : Dag) : Premiewaarschuwing := { mededeling := .brief (j m n), uiterlijk := e }; let l (w : Premiewaarschuwing) := w.laatsteDag (j 6 1)
    l (w 6 8 (j 7 8)) = some (j 7 8) ∧ l (w 6 8 (j 7 7)) = none ∧ l (w 6 8 (j 7 31)) = some (j 7 31) ∧ l (w 6 1 (j 7 31)) = none ∧ l (w 6 2 (j 7 31)) = some (j 7 31) ∧ l { w 6 8 (j 7 8) with gevolgVermeld := false } = none ∧
    l { w 6 8 (j 7 8) with mededeling := { Verzekeraarsmededeling.brief (j 6 8) with vorm := .mondeling } } = none ∧ l (w 6 12 (j 7 12)) = some (j 7 13) ∧ l (w 6 30 (j 7 30)) = none ∧ l (w 6 30 (j 7 31)) = some (j 7 31) := by decide +kernel

/-- **De bank die als begunstigde tot zekerheid is aangewezen, wordt als pandhouder gewaarschuwd, ook als zij niet heeft aanvaard.** Is Anna voor twee uitkeringen aangewezen, dan krijgt zij één brief. Wie is uitgesloten omdat zij de verzekerde doodde (7:973), hoeft geen brief te krijgen. Is zij alleen voor een andere uitkering aangewezen,
dan telt dat als de polis die uitkering kent. -/
theorem art7_980_lid1_lijst : let b := some (Polisverklaring.brief 20); let anna := { voorbeeldaanwijzing with aanvaarding := b, toestemmingNemer := b }; let bank : Polisaanwijzing := { voorbeeldaanwijzing with wie := 9, recht := .hoofdgerechtigde .zekerheid }; let s (h : Polishouding) := h.teWaarschuwen 30
    s {} = [.nemer] ∧ s { polis := { derden := [anna, bank] }, uitkeringen := [0, 1], beslagen := [{ wie := 8 }] } = [.nemer, .begunstigde 1, .pandhouder 9, .beslaglegger 8] ∧ s { polis := { derden := [bank] }, pandhouders := [9] } = [.nemer, .pandhouder 9] ∧
    s { polis := { derden := [{ bank with aanvaarding := b, toestemmingNemer := b }] } } = [.nemer, .pandhouder 9] ∧ s { polis := { derden := [anna], veroordelingen := [{ wie := 1 }] } } = [.nemer] ∧ s { polis := { derden := [{ anna with betreft := some [1] }] } } = [.nemer] ∧
    s { polis := { derden := [{ anna with betreft := some [1] }] }, uitkeringen := [0, 1] } = [.nemer, .begunstigde 1] ∧ ({ polis := { derden := [anna] } } : Polishouding).teWaarschuwen 19 = [.nemer] ∧ ({ polis := { derden := [anna] } } : Polishouding).teWaarschuwen 20 = [.nemer, .begunstigde 1] ∧
    s { polis := { derden := [{ anna with recht := .beperktGerechtigde .vruchtgebruik }] } } = [.nemer, .begunstigde 1] := by decide +kernel

/-- **Bij een levensverzekering is de drempel hoger dan bij een andere verzekering.** Waar elders een aanmaning met veertien dagen genoeg is (7:934), is dat hier niet zo. Ook wie zelf laat weten dat hij niet betaalt (6:83 onder c), moet hier nog worden gewaarschuwd (lezing 6). Voor een uitvaartverzekering en voor de eerste premie geldt 7:934 gewoon. -/
theorem art7_980_lid1_en_934 : let j (m n : Nat) := Datum.nr ⟨2026, m, n⟩; let t : Tekortkoming := { opeisbaar := j 6 1 }; let a : Premieaanmaning := { mededeling := .brief (j 6 8) }; let weigert : Tekortkoming := { t with gronden := [.mededeling (j 6 1)] }; let uitvaart : Levenspolis := { lijkbezorging := true }
    art7_934_magStoppen t true [a] (j 6 23) = true ∧ ({} : Levenspolis).nietBetalenHeeftGevolg {} t true [] [a] (j 6 23) = false ∧ uitvaart.nietBetalenHeeftGevolg {} t true [] [a] (j 6 23) = true ∧ uitvaart.nietBetalenHeeftGevolg {} t true [] [a] (j 6 22) = false ∧
    art7_934_magStoppen weigert true [] (j 6 10) = true ∧ ({} : Levenspolis).nietBetalenHeeftGevolg {} weigert true [] [] (j 6 10) = false ∧ ({} : Levenspolis).nietBetalenHeeftGevolg {} t false [] [] (j 6 2) = true := by decide +kernel

/-- Hoe het na wanbetaling met de verzekering afloopt (art. 7:980 lid 2). -/
@[artikel "7:980" 2]
inductive Premiegevolg where
  /-- Zij gaat zonder premie door, met een lagere uitkering. -/
  | premievrij
  /-- Zij gaat door, en premie, rente en kosten gaan van de afkoopwaarde af. -/
  | verrekening
  /-- Zij eindigt, en de verzekeringnemer heeft recht op de afkoopwaarde. -/
  | eindigt (afkoopwaarde : Nat)
  deriving DecidableEq, Repr

/-- Art. 7:980 lid 2: wat er gebeurt als de betaling is uitgebleven (lezing 7); `none`: dit lid geldt niet. -/
@[artikel "7:980" 2, artikel "7:978" 2]
def Levenspolis.naUitblijven (p : Levenspolis) (v : Polisvoortzetting) : Option Premiegevolg :=
  if !p.geldt { artikel := 980, lid := 2 } then none
  else if v.verrekeningBedongen && decide (0 < v.waarde.premievrij) && decide (0 < v.waarde.afkoop) then some .verrekening
  else if p.rechtPremievrij v then some .premievrij else some (.eindigt v.waarde.afkoop)

/-- **Wie stopt met betalen, is zijn polis meestal niet kwijt: zij gaat premievrij door**, of ten laste van de afkoopwaarde als de polis dat zegt. Alleen zonder premievrije waarde, of als premievrij maken geldig is uitgesloten, eindigt zij, en dan krijgt de verzekeringnemer de afkoopwaarde. Dat geldt ook voor een uitvaartverzekering. -/
theorem art7_980_lid2_afloop : let v : Polisvoortzetting := { waarde := ⟨900, 700⟩ }; let p : Levenspolis := {}
    p.naUitblijven v = some .premievrij ∧ p.naUitblijven { v with verrekeningBedongen := true } = some .verrekening ∧ p.naUitblijven { v with waarde := ⟨0, 700⟩ } = some (.eindigt 700) ∧ p.naUitblijven { v with waarde := ⟨0, 700⟩, verrekeningBedongen := true } = some (.eindigt 700) ∧
    p.naUitblijven { v with waarde := ⟨900, 0⟩, verrekeningBedongen := true } = some .premievrij ∧ p.naUitblijven { v with waarde := ⟨0, 0⟩ } = some (.eindigt 0) ∧ p.naUitblijven { v with beding := .onderGrens, verminderd := 50, grens := some 100 } = some (.eindigt 700) ∧
    ({ lijkbezorging := true } : Levenspolis).naUitblijven v = some .premievrij ∧ ({ grond := .ongeval } : Levenspolis).naUitblijven v = none := by decide +kernel

/-- Art. 7:980 lid 3: vanaf welke dag rente en kosten over de premie zijn verschuldigd; `none`: niet. Is dat bedongen, dan "van de vervaldag af". Anders is ook dat een gevolg van niet betalen, en moeten eerst de waarschuwingen van lid 1 zijn uitgewerkt en moet er verzuim zijn. -/
@[artikel "7:980" 3, artikel "7:980" 1]
def Levenspolis.renteVanaf (p : Levenspolis) (h : Polishouding) (t : Tekortkoming) (ws : List Premiewaarschuwing) (bedongen : Bool) : Option Dag :=
  if bedongen then some t.opeisbaar
  else if p.geldt { artikel := 980, lid := 1 } then t.eersteVerzuimdag.bind fun v => (art7_980_lid1_laatsteDag h t.opeisbaar ws).map fun e => max v (e + 1) else t.eersteVerzuimdag

/-- **Rente loopt alleen vanaf de vervaldag als dat is afgesproken; anders pas na de waarschuwing en haar maand**, ook al is de schuldenaar volgens 6:83 onder a al eerder in verzuim. Bij een uitvaartverzekering geldt dat uitstel niet. -/
theorem art7_980_lid3_rente : let j (m n : Nat) := Datum.nr ⟨2026, m, n⟩; let t : Tekortkoming := { opeisbaar := j 6 1, oorzaak := { schuld := true }, gronden := [.termijn (j 6 1)] }; let w : Premiewaarschuwing := { mededeling := .brief (j 6 8), uiterlijk := j 7 8 }; let p : Levenspolis := {}
    p.renteVanaf {} t [] true = some (j 6 1) ∧ p.renteVanaf {} t [w] false = some (j 7 9) ∧ p.renteVanaf {} t [] false = none ∧ t.inVerzuim (j 6 2) = true ∧ ({ lijkbezorging := true } : Levenspolis).renteVanaf {} t [] false = some (j 6 2) ∧
    p.renteVanaf {} { t with gronden := [.mededeling (j 8 1)] } [w] false = some (j 8 1) ∧ p.renteVanaf {} { t with gronden := [] } [w] false = none := by decide +kernel

/-! ## De verzekeraar kan er niet af (art. 7:977) -/

/-- Een beding dat de verzekering eindigt of kan worden opgezegd als zij geen waarde meer heeft (art. 7:977 lid 1, tweede zin). -/
@[artikel "7:977" 1]
structure Waardebeding where
  /-- De polis bevat dit beding. -/
  bedongen : Bool := true
  /-- De waarde verdween door verrekening van premie, bedongen rente en kosten waarin de overeenkomst voorziet. -/
  doorVoorzieneVerrekening : Bool := true
  eerder : Poliswaarde := { premievrij := 1, afkoop := 1 }
  nu : Poliswaarde := {}
  deriving DecidableEq, Repr

/-- Art. 7:977 lid 1, tweede zin: mag de verzekering door dit beding eindigen of worden opgezegd? Zij heeft "niet langer premievrije waarde of afkoopwaarde" (lezing 3). -/
@[artikel "7:977" 1]
def Waardebeding.werkt (b : Waardebeding) : Bool := b.bedongen && b.doorVoorzieneVerrekening && b.eerder.heeftWaarde && !b.nu.heeftWaarde

/-- Hoe de verzekeraar van de verzekering af wil (art. 7:977 lid 1). -/
@[artikel "7:977" 1]
inductive Verzekeraarsuitweg where
  /-- 7:929 lid 2: opzeggen na verzwijging. -/
  | verzwijging (a : Verzekeringsaanvraag) (w : WareStand) (g : Verzwijgingsgrond) (ontdekt : Dag) (opzegging : Verzekeraarsmededeling)
  /-- 7:938 lid 2: opzeggen na een jaar zonder risico. -/
  | leegJaar (deel : Verzekeringsdeel) (jaar : Verzekeringsjaar) (op : Dag) (wegensGezondheid : Bool)
  /-- 7:980: niet betalen. `gevolg`: of dat al gevolg heeft (`Levenspolis.nietBetalenHeeftGevolg`). -/
  | wanbetaling (gevolg : Bool) (v : Polisvoortzetting)
  /-- 7:940: opzeggen tegen het einde van een periode of tussentijds. -/
  | opzegging (o : Verzekeringsopzegging)
  /-- 6:265: ontbinden. -/
  | ontbinding
  /-- De polis zegt dat zij in een bepaald geval vervalt. -/
  | vervalbeding
  | waardebeding (b : Waardebeding)
  deriving DecidableEq, Repr

/-- Art. 7:977 lid 1: staat dit lid eraan in de weg dat de verzekering langs deze weg eindigt? Ja, tenzij de titel de verzekeraar zelf dat recht geeft (lezing 2) of het beding van de tweede zin werkt. -/
@[artikel "7:977" 1, artikel "7:929" 2, artikel "7:938" 2, artikel "7:980" 2]
def art7_977_lid1_belet (p : Levenspolis) (u : Verzekeraarsuitweg) : Bool := p.geldt { artikel := 977, lid := 1 } && !(match u with
  | .verzwijging a w g ontdekt opzegging => (art7_929_lid2_eindigt { a with verzekering := p.verzekering } w g ontdekt opzegging).isSome
  | .leegJaar deel jaar op gezondheid => (deel.opzeggingNaLeegJaar jaar op p.verzekering true gezondheid).isSome
  | .wanbetaling gevolg v => gevolg && (match p.naUitblijven v with | some (.eindigt _) => true | _ => false)
  | .opzegging _ | .ontbinding | .vervalbeding => false
  | .waardebeding b => b.werkt)

/-- **Een verzekeraar kan een levensverzekering niet opzeggen of ontbinden, wat de polis ook zegt.** Wie opzettelijk iets verzweeg, loopt dat risico wel (7:929 lid 2), en na wanbetaling eindigt een polis zonder premievrije waarde (7:980 lid 2). Ook na een jaar zonder risico kan hij weg, maar niet omdat iemand ziek werd. -/
theorem art7_977_lid1_uitwegen : let p : Levenspolis := {}; let o := Datum.nr ⟨2026, 1, 15⟩; let a := voorbeeldaanvraag { opzetNemer := true }; let jaar : Verzekeringsjaar := ⟨Datum.nr ⟨2025, 1, 1⟩, Datum.nr ⟨2025, 12, 31⟩, 100⟩
    art7_977_lid1_belet p .ontbinding = true ∧ art7_977_lid1_belet p .vervalbeding = true ∧ art7_977_lid1_belet p (.verzwijging a {} .opzetNemer o (.brief o)) = false ∧ art7_977_lid1_belet p (.verzwijging (voorbeeldaanvraag {}) {} .opzetNemer o (.brief o)) = true ∧
    art7_977_lid1_belet p (.leegJaar {} jaar o false) = false ∧ art7_977_lid1_belet p (.leegJaar {} jaar o true) = true ∧ art7_977_lid1_belet p (.wanbetaling true {}) = false ∧ art7_977_lid1_belet p (.wanbetaling false {}) = true ∧ art7_977_lid1_belet p (.wanbetaling true { waarde := ⟨900, 700⟩ }) = true ∧
    art7_977_lid1_belet { p with grond := .ongeval } .ontbinding = false ∧ art7_977_lid1_belet { p with lijkbezorging := true } .ontbinding = true := by decide +kernel

/-- **Wat bij een andere verzekering een geldige opzegging is (7:940), helpt de verzekeraar bij een levensverzekering niet**, en een tekortkoming die elders ontbinding rechtvaardigt (6:265) ook niet. -/
theorem art7_977_lid1_en_940 : let o : Verzekeringsopzegging := { door := voorbeeldopzegger true (Datum.nr ⟨2026, 10, 31⟩), tegen := Datum.nr ⟨2026, 12, 31⟩, weg := .eindePeriode (Datum.nr ⟨2026, 12, 31⟩), verzekering := ({} : Levenspolis).verzekering }
    let t : Tekortkoming := { opeisbaar := 10, oorzaak := { schuld := true }, gronden := [.termijn 10] }
    o.geldig = true ∧ art7_977_lid1_belet {} (.opzegging o) = true ∧ art7_977_lid1_belet { grond := .gezondheid } (.opzegging o) = false ∧ t.magOntbinden 20 true = true ∧ art7_977_lid1_belet {} .ontbinding = true := by decide +kernel

/-- **Is de polis leeg omdat premie en kosten er volgens afspraak van af gingen, dan mag zij eindigen.** Zolang er nog premievrije waarde of afkoopwaarde is, niet; en ook niet als de waarde om een andere reden verdween, er nooit waarde was of de polis niets regelt. -/
theorem art7_977_lid1_leeg : let b : Waardebeding := {}; let belet (b : Waardebeding) := art7_977_lid1_belet {} (.waardebeding b)
    belet b = false ∧ belet { b with nu := { premievrij := 1 } } = true ∧ belet { b with nu := { afkoop := 1 } } = true ∧ belet { b with bedongen := false } = true ∧ belet { b with doorVoorzieneVerrekening := false } = true ∧ belet { b with eerder := {} } = true ∧
    belet { b with eerder := { afkoop := 1 } } = false ∧ belet { b with eerder := { premievrij := 1 } } = false := by decide +kernel

/-- Wat de verzekeraar uit zichzelf met de polis wil doen (art. 7:977 lid 2). -/
@[artikel "7:977" 2]
inductive Verzekeraarsingreep where
  | afkopen
  | premievrijVoortzetten
  deriving DecidableEq, Repr

/-- Art. 7:977 lid 2: mag de verzekeraar dit op dag `op` doen? Alleen met medewerking van de verzekeringnemer, "verkregen na het aangaan van de overeenkomst" (lezing 4), of als de afdeling het zelf bepaalt: premievrij voortzetten na wanbetaling (7:980 lid 2). `naWanbetaling`: wat daaruit volgt. -/
@[artikel "7:977" 2, artikel "7:980" 2]
def art7_977_lid2_mag (p : Levenspolis) (i : Verzekeraarsingreep) (naWanbetaling : Option Premiegevolg) (gesloten : Dag) (medewerking : Option Dag) (op : Dag) : Bool :=
  !p.geldt { artikel := 977, lid := 2 } || (i == .premievrijVoortzetten && naWanbetaling == some .premievrij) || medewerking.any fun m => decide (gesloten < m) && decide (m ≤ op)

/-- **De verzekeraar kan de polis niet op eigen houtje afkopen, ook niet met een vinkje bij het sluiten.** De klant moet later instemmen. Na wanbetaling mag de verzekeraar de polis wel premievrij maken, maar nog steeds niet afkopen. -/
theorem art7_977_lid2_later : let mag (i : Verzekeraarsingreep) (g : Option Premiegevolg) (m : Option Dag) := art7_977_lid2_mag {} i g 10 m 30
    mag .afkopen none none = false ∧ mag .afkopen none (some 10) = false ∧ mag .afkopen none (some 11) = true ∧ mag .afkopen none (some 30) = true ∧ mag .afkopen none (some 31) = false ∧ mag .premievrijVoortzetten (({} : Levenspolis).naUitblijven { waarde := ⟨900, 700⟩ }) none = true ∧
    mag .afkopen (some .premievrij) none = false ∧ mag .premievrijVoortzetten (some .verrekening) none = false ∧ mag .premievrijVoortzetten none none = false ∧ art7_977_lid2_mag { grond := .ongeval } .afkopen none 10 none 30 = true := by decide +kernel

/-! ## Overlijden door een uitgesloten oorzaak (art. 7:981) -/

/-- Wat bij overlijden van de verzekerde wordt uitgekeerd, en aan wie. -/
@[artikel "7:981", artikel "7:965"]
structure Overlijdensuitkering where
  soort : Polisbedrag
  bedrag : Nat
  aan : List Nat
  deriving DecidableEq, Repr

/-- Art. 7:981: wat de verzekeraar bij het overlijden op dag `overleden` verschuldigd is; `none`: niets. Bij een oorzaak die van het risico is uitgesloten, is dat de afkoopwaarde "berekend naar de dag voorafgaande aan het overlijden", en zonder afkoopwaarde maar met premievrije waarde de uitkering die na premievrij maken zou gelden
(`verminderd`, lezing 8). `waarde`: de waarde op elke dag; `som`: de verzekerde som. Het bedrag komt de begunstigde toe, en zonder begunstigde de verzekeringnemer (7:967 lid 8). -/
@[artikel "7:981", artikel "7:967" 8, artikel "7:973"]
def Levenspolis.bijOverlijden (p : Levenspolis) (s : Sommenpolis) (oorzaakUitgesloten : Bool) (waarde : Dag → Poliswaarde) (overleden : Dag) (som verminderd : Nat) : Option Overlijdensuitkering :=
  let aan := s.gerechtigden overleden
  let w := waarde (overleden - 1)
  if !oorzaakUitgesloten then some ⟨.verzekerdeSom, som, aan⟩
  else if !p.geldt { artikel := 981 } then none
  else if 0 < w.afkoop then some ⟨.uitgeslotenOorzaak, w.afkoop, aan⟩
  else if 0 < w.premievrij then some ⟨.premievrijVoortgezet, verminderd, aan⟩ else none

/-- **Sterft iemand door een oorzaak die de polis uitsluit, dan is de waarde die erin zat niet weg.** Anna krijgt de afkoopwaarde van de dag vóór het overlijden. Heeft de polis alleen premievrije waarde, dan krijgt zij de lagere uitkering die zonder verdere premie zou gelden. Is er geen van beide, of gaat het om een uitvaartverzekering, dan geeft
7:981 niets. Zonder begunstigde gaat het bedrag naar de verzekeringnemer. -/
theorem art7_981_waarde : let s : Sommenpolis := { derden := [voorbeeldaanwijzing] }; let w (d : Dag) : Poliswaarde := if d = 49 then ⟨900, 700⟩ else ⟨1, 1⟩; let u (p : Levenspolis) (x : Bool) (w : Dag → Poliswaarde) := p.bijOverlijden s x w 50 100000 30000
    u {} true w = some ⟨.uitgeslotenOorzaak, 700, [1]⟩ ∧ u {} false w = some ⟨.verzekerdeSom, 100000, [1]⟩ ∧ u {} true (fun _ => ⟨900, 0⟩) = some ⟨.premievrijVoortgezet, 30000, [1]⟩ ∧ u {} true (fun _ => ⟨0, 0⟩) = none ∧ u { lijkbezorging := true } true w = none ∧ u { lijkbezorging := true } false w = some ⟨.verzekerdeSom, 100000, [1]⟩ ∧
    ({} : Levenspolis).bijOverlijden {} true w 50 100000 30000 = some ⟨.uitgeslotenOorzaak, 700, [0]⟩ := by decide +kernel

/-- **Alles wat 7:981 oplevert, is een uitkering in de zin van 7:965.** Gaat de afkoopwaarde na een uitgesloten oorzaak naar Anna, dan telt zij voor de kinderen en schuldeisers als legaat (4:126), net als de gewone uitkering. Wat de verzekeringnemer bij leven door afkoop krijgt, is geen uitkering. -/
theorem art7_981_en_965_4_126 (p : Levenspolis) (s : Sommenpolis) (x : Bool) (w : Dag → Poliswaarde) (d : Dag) (som verminderd : Nat) : (p.bijOverlijden s x w d som verminderd).all (·.soort.isUitkering) = true ∧ Polisbedrag.afkoop.isUitkering = false ∧
    (let v : Polisverloop := { verzekerdeOverledenOp := some 50, uitkeringen := [{ opeisbaarOp := 50 }] }; let s : Sommenpolis := { derden := [voorbeeldaanwijzing], verloop := v }
      ((({} : Levenspolis).bijOverlijden s true (fun _ => ⟨900, 700⟩) 50 100000 30000).map fun u => (s.alsGiftBijDode voorbeeldaanwijzing 60 u.bedrag false).bedragAlsLegaat u.bedrag 0) = some 700) := by
  refine ⟨?_, rfl, by decide +kernel⟩
  simp only [Levenspolis.bijOverlijden]
  repeat' split
  all_goals rfl

/-- **Eén cent waarde is al waarde**: 7:980 lid 2 en 7:981 vragen alleen dat de polis premievrije waarde of afkoopwaarde heeft, niet hoeveel. -/
theorem art7_980_981_eenCent : let p : Levenspolis := {}; let s : Sommenpolis := {}
    p.naUitblijven { waarde := ⟨1, 1⟩, verrekeningBedongen := true } = some .verrekening ∧ p.bijOverlijden s true (fun _ => ⟨1, 1⟩) 50 100000 30000 = some ⟨.uitgeslotenOorzaak, 1, [0]⟩ ∧ p.bijOverlijden s true (fun _ => ⟨1, 0⟩) 50 100000 30000 = some ⟨.premievrijVoortgezet, 30000, [0]⟩ := by decide +kernel

/-! ## Onjuiste leeftijd of onjuist geslacht (art. 7:982) -/

/-- Een onjuiste opgave van de leeftijd of het geslacht van de verzekerde (art. 7:982). -/
@[artikel "7:982" 1, artikel "7:982" 2]
structure Persoonsopgave where
  leeftijdOnjuist : Bool := false
  geslachtOnjuist : Bool := false
  /-- Lid 2: de verzekeraar zou ook bij kennis van de juiste leeftijd of het juiste geslacht een verzekering hebben gesloten. -/
  zouSluiten : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:982 lid 1 en 2: wordt de verzekering geacht met een aangepaste uitkering te zijn gesloten? -/
@[artikel "7:982" 1, artikel "7:982" 2]
def Levenspolis.pastAan (p : Levenspolis) (o : Persoonsopgave) : Bool := p.geldt { artikel := 982, lid := 1 } && (o.leeftijdOnjuist || o.geslachtOnjuist) && o.zouSluiten

/-- Art. 7:982 lid 1: waarvoor de verzekering geacht wordt te zijn gesloten: (uitkering, premie). De uitkering past zich aan, de premie blijft. `aangepast`: de uitkering die voor deze premie bij de juiste gegevens hoort. -/
@[artikel "7:982" 1]
def Levenspolis.geslotenTot (p : Levenspolis) (o : Persoonsopgave) (uitkering aangepast premie : Nat) : Nat × Nat := (if p.pastAan o then aangepast else uitkering, premie)

/-- Art. 7:982 lid 1, tweede zin: de aanvraag waarmee 7:929, 7:930 en 7:983 rekenen. Die "missen in zoverre toepassing": de onjuiste leeftijd of het onjuiste geslacht telt niet mee (lezing 9). `overPersoon`: gaat dit feit daarover? -/
@[artikel "7:982" 1, artikel "7:982" 2]
def Levenspolis.aanvraagZonder (p : Levenspolis) (o : Persoonsopgave) (overPersoon : Verzekeringsfeit → Bool) (a : Verzekeringsaanvraag) : Verzekeringsaanvraag :=
  { a with verzekering := p.verzekering, feiten := if p.pastAan o then a.feiten.filter (!overPersoon ·) else a.feiten }

/-- **Wie zich op de polis vijf jaar jonger voordoet, krijgt de uitkering die bij zijn echte leeftijd en zijn premie hoort, meer niet en minder niet.** De verzekeraar kan de polis daarom niet opzeggen en de uitkering niet verder verlagen, ook niet bij opzet. Had hij iemand van die leeftijd nooit verzekerd, dan gelden de gewone regels over
verzwijging wel. -/
theorem art7_982_leeftijd : let o : Persoonsopgave := { leeftijdOnjuist := true }; let a := voorbeeldaanvraag { opzetNemer := true }; let p : Levenspolis := {}; let b := Datum.nr ⟨2026, 7, 1⟩
    let na (o : Persoonsopgave) := p.aanvraagZonder o (fun _ => true) a; let eindigt (o : Persoonsopgave) := art7_929_lid2_eindigt (na o) {} .opzetNemer b (.brief b); let uit (o : Persoonsopgave) := (na o).uitkering { premie := 1, premieDan := 2 } (fun _ => true) .nemer 1000
    p.geslotenTot o 1000 800 50 = (800, 50) ∧ p.geslotenTot { geslachtOnjuist := true } 1000 1200 50 = (1200, 50) ∧ p.geslotenTot {} 1000 800 50 = (1000, 50) ∧ p.geslotenTot { o with zouSluiten := false } 1000 800 50 = (1000, 50) ∧ ({ grond := .ongeval } : Levenspolis).geslotenTot o 1000 800 50 = (1000, 50) ∧
    eindigt o = none ∧ uit o = 1000 ∧ eindigt { o with zouSluiten := false } = some b ∧ uit { o with zouSluiten := false } = 0 ∧ (na o).verzekering = p.verzekering := by decide +kernel

/-- **Verzweeg hij ook zijn hartklachten, dan gelden daarvoor de gewone regels van 7:930**, over de al aangepaste uitkering. -/
theorem art7_982_enHart : let hart : Verzekeringsfeit := {}; let leeftijd : Verzekeringsfeit := { opzetNemer := true }; let a : Verzekeringsaanvraag := { voorbeeldaanvraag hart with feiten := [hart, leeftijd] }; let p : Levenspolis := {}; let o : Persoonsopgave := { leeftijdOnjuist := true }
    (p.aanvraagZonder o (· == leeftijd) a).verzwegen = [hart] ∧ (p.aanvraagZonder o (· == leeftijd) a).uitkering { premie := 1, premieDan := 2 } (fun _ => true) .nemer (p.geslotenTot o 1000 800 50).1 = 400 ∧ a.uitkering { premie := 1, premieDan := 2 } (fun _ => true) .nemer 1000 = 0 := by decide +kernel

/-! ## De afkoopwaarde na verzwijging (art. 7:983) -/

/-- Art. 7:983 lid 1: waarop de verzekeringnemer recht heeft als de verzekering overeenkomstig 7:929 wordt opgezegd en op dag `eindigtOp` eindigt: de afkoopwaarde "van de dag vóór haar beëindiging", als hij haar krachtens wet of overeenkomst kon doen afkopen. `delen`: de delen met hun waarde op elke dag. -/
@[artikel "7:983" 1, artikel "7:929" 2, artikel "7:929" 3, artikel "7:978" 1]
def art7_983_lid1 (p : Levenspolis) (a : Afkoopafspraak) (delen : Dag → List Polisdeel) (eindigtOp : Option Dag) : Nat := eindigtOp.elim 0 fun d => p.afkoopwaarde a (delen (d - 1))

/-- **Ook wie liegt om een polis te krijgen, houdt bij opzegging de afkoopwaarde.** Het is de waarde van de dag vóór het einde. Kan de polis niet worden afgekocht of eindigt zij niet volgens 7:929, dan geeft dit lid niets. -/
theorem art7_983_lid1_opzet : let o := Datum.nr ⟨2026, 7, 1⟩; let delen (d : Dag) : List Polisdeel := [{ waarde := if d = o - 1 then 700 else 1 }]; let eindigt (f : Verzekeringsfeit) := art7_929_lid2_eindigt (voorbeeldaanvraag f) {} .opzetNemer o (.brief o)
    art7_983_lid1 {} .volgensWet delen (eindigt { opzetNemer := true }) = 700 ∧ art7_983_lid1 {} .volgensWet delen (eindigt {}) = 0 ∧ art7_983_lid1 {} .uitgesloten delen (some o) = 0 ∧ art7_983_lid1 { lijkbezorging := true } .volgensWet delen (some o) = 0 ∧ art7_983_lid1 { lijkbezorging := true } .bedongen delen (some o) = 700 := by decide +kernel

/-- Art. 7:983 lid 2: wat de begunstigde krijgt als het risico op dag `einde` eindigt. Beroept de verzekeraar zich op verzwegen feiten, dan is dat de afkoopwaarde van de dag ervoor (lezing 10), of de uitkering volgens 7:930 als die hoger is. Kan hij zich op geen feit beroepen, dan is het de bedongen uitkering. -/
@[artikel "7:983" 2, artikel "7:930" 2, artikel "7:930" 3]
def art7_983_lid2 (p : Levenspolis) (afspraak : Afkoopafspraak) (delen : Dag → List Polisdeel) (einde : Dag) (a : Verzekeringsaanvraag) (w : WareStand) (inroepbaar : Verzekeringsfeit → Bool) (voor : Uitkeringsontvanger) (bedongen : Nat) : Nat :=
  let volgens930 := { a with verzekering := p.verzekering }.uitkering w inroepbaar voor bedongen
  if p.geldt { artikel := 983, lid := 2 } && ({ a with verzekering := p.verzekering } : Verzekeringsaanvraag).verzwegen.any inroepbaar then max (p.afkoopwaarde afspraak (delen (einde - 1))) volgens930 else volgens930

/-- **Na verzwijging krijgt Anna het hoogste van twee: de afkoopwaarde of wat 7:930 nog geeft.** Had de verzekeraar nooit verzekerd, dan blijft de afkoopwaarde van € 700; was alleen de premie de helft te laag, dan de halve uitkering als die hoger is. Had het feit niets met de dood te maken (7:930 lid 2), dan krijgt zij alles. Wees de verzekeraar er
te laat op, dan ook. -/
theorem art7_983_lid2_hoogste : let delen (d : Dag) : List Polisdeel := [{ waarde := if d = 49 then 700 else 1 }]; let u (p : Levenspolis) (f : Verzekeringsfeit) (w : WareStand) (i : Bool) (b : Nat) := art7_983_lid2 p .volgensWet delen 50 (voorbeeldaanvraag f) w (fun _ => i) .ander b; let duurder : WareStand := { premie := 1, premieDan := 2 }
    u {} {} { zouSluiten := false } true 10000 = 700 ∧ u {} {} duurder true 10000 = 5000 ∧ u {} {} duurder true 1000 = 700 ∧ u {} { vanBelangVoorRisico := false } duurder true 10000 = 10000 ∧ u {} {} { zouSluiten := false } false 600 = 600 ∧
    u { lijkbezorging := true } {} { zouSluiten := false } true 10000 = 0 ∧ art7_983_lid2 {} .uitgesloten delen 50 (voorbeeldaanvraag {}) { zouSluiten := false } (fun _ => true) .ander 10000 = 0 ∧ u { soort := .schade } {} { zouSluiten := false } true 10000 = 0 ∧
    art7_983_lid2 {} .volgensWet delen 50 (voorbeeldaanvraag { opzetNemer := true }) {} (fun _ => true) .nemer 10000 = 700 := by decide +kernel

/-- **Kan de verzekeraar zich op één van twee verzwegen feiten beroepen, dan is dat genoeg voor de afkoopwaarde van 7:983 lid 2.** Wees hij op geen van beide op tijd, dan geldt de bedongen uitkering. -/
theorem art7_983_lid2_eenFeit : let roken : Verzekeringsfeit := {}; let hart : Verzekeringsfeit := { opzetDerde := true }; let a : Verzekeringsaanvraag := { voorbeeldaanvraag roken with feiten := [roken, hart] }
    let u (i : Verzekeringsfeit → Bool) := art7_983_lid2 {} .volgensWet (fun _ => [{ waarde := 700 }]) 50 a { zouSluiten := false } i .ander 10000
    u (· == hart) = 700 ∧ u (fun _ => true) = 700 ∧ u (fun _ => false) = 10000 := by decide +kernel

/-- Art. 7:983 lid 3: wie de verzekeraar op dag `op` in kennis moet stellen als hij de verzekeringnemer onder voorbehoud van zijn rechten op de niet-nakoming wijst, of de gevolgen ervan inroept: de begunstigde die heeft aanvaard, de pandhouder, en de beslaglegger als de verklaring van art. 476a lid 1 Rv is gedaan. -/
@[artikel "7:983" 3]
def art7_983_lid3_inKennis (h : Polishouding) (op : Dag) (wijstOnderVoorbehoud roeptIn : Bool) : List Polisgeadresseerde :=
  if wijstOnderVoorbehoud || roeptIn then (h.begunstigden op).map .begunstigde ++ (h.alPandhouders op).map .pandhouder ++ (h.beslagen.filter (·.verklaringOp.any (· ≤ op))).map (.beslaglegger ·.wie) else []

vereist WetboekVanBurgerlijkeRechtsvordering art "476a" lid 1 voor art7_983_lid3_inKennis omdat "art. 7:983 lid 3: de verklaring van de derde-beslagene"

/-- **Wie een verzwijging inroept, moet dat ook de vaste begunstigde, de pandhouder en de beslaglegger laten weten.** Anders dan bij wanbetaling (7:980 lid 1) hoeft de beslaglegger pas bericht te krijgen als de verzekeraar in het beslag heeft verklaard. Wie niets inroept en geen voorbehoud maakt, hoeft niemand iets te zeggen. -/
theorem art7_983_lid3_beslag : let b := some (Polisverklaring.brief 20); let anna := { voorbeeldaanwijzing with aanvaarding := b, toestemmingNemer := b }; let h (v : Option Dag) : Polishouding := { polis := { derden := [anna] }, pandhouders := [9], beslagen := [{ wie := 8, verklaringOp := v }] }
    let drie : List Polisgeadresseerde := [.begunstigde 1, .pandhouder 9, .beslaglegger 8]
    art7_983_lid3_inKennis (h (some 30)) 30 true false = drie ∧ art7_983_lid3_inKennis (h (some 30)) 30 false true = drie ∧ art7_983_lid3_inKennis (h (some 31)) 30 true true = [.begunstigde 1, .pandhouder 9] ∧ art7_983_lid3_inKennis (h none) 30 true false = [.begunstigde 1, .pandhouder 9] ∧
    (h none).teWaarschuwen 30 = .nemer :: drie ∧ art7_983_lid3_inKennis (h (some 30)) 30 false false = [] ∧ art7_983_lid3_inKennis { polis := { derden := [voorbeeldaanwijzing] } } 30 true true = [] := by decide +kernel

/-! ## De pandhouder (art. 7:984) -/

/-- Hoe de pandhouder zijn voornemen meedeelt (art. 7:984 lid 1, derde zin). -/
@[artikel "7:984" 1]
inductive Voornemensvorm where
  | aangetekendeBrief
  | deurwaardersexploot
  | gewoneBrief
  | mondeling
  deriving DecidableEq, Repr

/-- Art. 7:984 lid 1: "bij aangetekende brief of bij deurwaardersexploit". -/
@[artikel "7:984" 1]
def Voornemensvorm.telt : Voornemensvorm → Bool
  | .aangetekendeBrief | .deurwaardersexploot => true
  | .gewoneBrief | .mondeling => false

/-- Een pandhouder met een pandrecht op de rechten van de verzekeringnemer, die de verzekering wil doen afkopen (art. 7:984 lid 1 en 2). -/
@[artikel "7:984" 1, artikel "7:984" 2]
structure Pandafkoop where
  vestiging : Pandvestiging := .zoalsLevering .akteEnMededeling
  levering : Polislevering := { akteOp := 0, mededeling := some { op := 0 } }
  afspraak : Afkoopafspraak := .volgensWet
  delen : List Polisdeel := [{ waarde := 50000 }]
  /-- 7:972: wie behalve de pandhouder zelf voor een afkoop door de verzekeringnemer moet toestemmen. -/
  anderen : List Polistoestemming := []
  /-- De schuld waarvoor het pandrecht is gevestigd. -/
  schuld : Tekortkoming
  vorm : Voornemensvorm := .aangetekendeBrief
  /-- De mededeling van het voornemen aan de verzekeringnemer. -/
  voornemen : Bezorging
  /-- Lid 2: de verzekeringnemer kan volgens de polis niet belenen. -/
  beleningUitgesloten : Bool := false
  /-- Lid 2: de mededeling zegt dat de verzekeringnemer binnen die vier weken kan belenen om de pandhouder te betalen. -/
  beleenkansVermeld : Bool := true
  /-- De dag waarop de verzekeringnemer de verzekering beleende om de pandhouder te betalen. -/
  beleendOp : Option Dag := none
  /-- Lid 1, laatste zin: de verzekeraar kreeg een afschrift van de brief of het exploot. -/
  afschriftAanVerzekeraar : Bool := true
  deriving DecidableEq, Repr

namespace Pandafkoop

/-- De dag waarop de pandhouder zijn voornemen op de juiste wijze meedeelde, met de vermelding van lid 2. Hij moet dan pandhouder zijn (7:971 lid 1). -/
@[artikel "7:984" 1, artikel "7:984" 2, artikel "7:971" 1]
def medegedeeldOp (x : Pandafkoop) : Option Dag := if x.vorm.telt && (x.beleningUitgesloten || x.beleenkansVermeld) then x.voornemen.werktOp.filter fun m => (art7_971_lid1_gevestigdOp x.vestiging x.levering).any (· ≤ m) else none

/-- Art. 7:984 lid 2 en 3: heeft de verzekeringnemer uiterlijk op dag `op` overeenkomstig lid 2 beleend, binnen vier weken na de mededeling? -/
@[artikel "7:984" 2, artikel "7:984" 3]
def isBeleend (x : Pandafkoop) (op : Dag) : Bool := !x.beleningUitgesloten && x.beleendOp.any fun b => decide (b ≤ op) && x.medegedeeldOp.any fun m => decide (m ≤ b) && decide (b ≤ m + 7 * 4)

/-- Art. 7:984 lid 1: mag de verzekeraar op dag `op` aan de afkoop meewerken? Hij is "niet gehouden te onderzoeken of de schuldenaar in verzuim is". De verzekeringnemer moet tot afkoop bevoegd zijn (lezing 11), en de mededeling moet ten minste vier weken oud zijn. Is er beleend, dan rust het pandrecht nog slechts op de vordering daaruit (lid 3). -/
@[artikel "7:984" 1, artikel "7:984" 2, artikel "7:984" 3, artikel "7:978" 1, artikel "7:972" 1]
def verzekeraarMagMeewerken (x : Pandafkoop) (p : Levenspolis) (op : Dag) : Bool :=
  p.geldt { artikel := 984, lid := 1 } && p.kanAfkopen x.afspraak x.delen x.anderen op && x.medegedeeldOp.any (fun m => decide (m + 7 * 4 ≤ op)) && !x.isBeleend op

/-- Art. 7:984 lid 1 en 2: kan de pandhouder de verzekering op dag `op` doen afkopen? Daarvoor moet de schuldenaar ook in verzuim zijn, en al zijn geweest toen het voornemen werd meegedeeld ("nadat hij daarna"). -/
@[artikel "7:984" 1, artikel "7:984" 2]
def kan (x : Pandafkoop) (p : Levenspolis) (op : Dag) : Bool := x.verzekeraarMagMeewerken p op && x.schuld.inVerzuim op && x.medegedeeldOp.any x.schuld.inVerzuim

/-- Art. 7:984 lid 1: heeft de pandhouder bij de afkoop op dag `op` alles gedaan wat het lid van hem vraagt, ook het afschrift aan de verzekeraar? Zonder afschrift kan hij wel afkopen (lezing 12). -/
@[artikel "7:984" 1]
def naarBehoren (x : Pandafkoop) (p : Levenspolis) (op : Dag) : Bool := x.kan p op && x.afschriftAanVerzekeraar

end Pandafkoop

/-- Een pandhouder wiens schuldenaar op dag 101 in verzuim raakt, en die op dag 110 zijn voornemen aangetekend meedeelt. -/
def voorbeeldpandafkoop : Pandafkoop := { schuld := { opeisbaar := 100, oorzaak := { schuld := true }, gronden := [.termijn 100] }, voornemen := { bereikt := some 110, zouBereikt := 110 } }

/-- **De bank kan een verpande polis pas laten afkopen vier weken nadat zij dat per aangetekende brief of exploot heeft gezegd, en alleen als de schuldenaar toen al in verzuim was.** In die brief moet staan dat de klant nog kan belenen, tenzij dat volgens de polis niet kan. Betaalt of beleent de klant op tijd, dan gaat de afkoop niet door. -/
theorem art7_984_lid1_2_vierWeken : let x := voorbeeldpandafkoop; let k (x : Pandafkoop) := x.kan {} 138; let b (d : Dag) : Bezorging := { bereikt := some d, zouBereikt := d }
    [137, 138].map (x.kan {}) = [false, true] ∧ ([.aangetekendeBrief, .deurwaardersexploot, .gewoneBrief, .mondeling] : List Voornemensvorm).map (fun v => k { x with vorm := v }) = [true, true, false, false] ∧ [100, 101].map (fun d => k { x with voornemen := b d }) = [false, true] ∧
    k { x with beleenkansVermeld := false } = false ∧ k { x with beleenkansVermeld := false, beleningUitgesloten := true } = true ∧ k { x with schuld := { x.schuld with nagekomen := some 138 } } = false ∧ k { x with beleendOp := some 138 } = false ∧ k { x with beleendOp := some 109 } = true ∧
    k { x with beleendOp := some 110 } = false ∧ { x with beleendOp := some 139 }.kan {} 150 = true ∧ k { x with beleendOp := some 120, beleningUitgesloten := true } = true ∧ { x with beleendOp := some 120 }.isBeleend 119 = false ∧ { x with beleendOp := some 120 }.isBeleend 120 = true := by decide +kernel

/-- **De pandhouder kan niet meer dan de verzekeringnemer zelf.** Is afkoop uitgesloten, is het een uitvaartverzekering of weigert een vaste begunstigde, dan kan ook de bank niet afkopen. Een stil pandrecht is er geen (7:971 lid 1). -/
theorem art7_984_lid1_bevoegdheid : let x := voorbeeldpandafkoop; let k (x : Pandafkoop) (p : Levenspolis) := x.kan p 138
    k { x with afspraak := .uitgesloten } {} = false ∧ k x { lijkbezorging := true } = false ∧ k { x with afspraak := .bedongen } { lijkbezorging := true } = true ∧ k { x with anderen := [{ rol := .begunstigde true }] } {} = false ∧ k { x with anderen := [{ rol := .begunstigde false }] } {} = true ∧ k { x with vestiging := .stil } {} = false ∧
    k { x with levering := { akteOp := 0 } } {} = false ∧ k { x with levering := { akteOp := 110, mededeling := some { op := 110 } } } {} = true ∧ k { x with levering := { akteOp := 111, mededeling := some { op := 111 } } } {} = false ∧ k { x with delen := [{ stellig := false, waarde := 500 }] } {} = false ∧ k x { grond := .ongeval } = false := by decide +kernel

/-- **De verzekeraar hoeft niet uit te zoeken of de klant zijn lening echt niet betaalt**: dat blijft voor rekening van de bank. De vier weken en de vorm ziet hij in het afschrift, en zonder die brief mag hij niet meewerken. Vergeet de bank het afschrift, dan heeft zij niet gedaan wat zij moest. -/
theorem art7_984_lid1_verzekeraar : let x := voorbeeldpandafkoop; let zonder := { x with schuld := { x.schuld with gronden := [] } }
    zonder.verzekeraarMagMeewerken {} 138 = true ∧ zonder.kan {} 138 = false ∧ x.verzekeraarMagMeewerken {} 137 = false ∧ { x with vorm := .mondeling }.verzekeraarMagMeewerken {} 138 = false ∧ x.naarBehoren {} 138 = true ∧ { x with afschriftAanVerzekeraar := false }.naarBehoren {} 138 = false ∧
    { x with afschriftAanVerzekeraar := false }.kan {} 138 = true ∧ zonder.naarBehoren {} 138 = false := by decide +kernel

/-- Art. 7:984 lid 1, tweede zin: kan de pandhouder deze aanwijzing op dag `op` wijzigen? Alleen "ten behoeve van de verzekeringnemer" en zolang zij niet onherroepelijk is. -/
@[artikel "7:984" 1, artikel "7:968"]
def art7_984_lid1_magWijzigen (p : Levenspolis) (a : Polisaanwijzing) (v : Polisverloop) (op : Dag) (tenBehoeveVanNemer : Bool) (nummer : Nat := 0) : Bool := p.geldt { artikel := 984, lid := 1 } && tenBehoeveVanNemer && !a.isOnherroepelijk v op nummer

/-- **De bank kan de begunstiging terughalen naar haar klant, maar niet naar zichzelf**, en niet meer als Anna heeft aanvaard of de verzekerde is overleden. -/
theorem art7_984_lid1_begunstiging : let b := some (Polisverklaring.brief 20); let anna := { voorbeeldaanwijzing with aanvaarding := b, toestemmingNemer := b }; let mag (a : Polisaanwijzing) (v : Polisverloop) (op : Dag) := art7_984_lid1_magWijzigen {} a v op true
    mag voorbeeldaanwijzing {} 30 = true ∧ art7_984_lid1_magWijzigen {} voorbeeldaanwijzing {} 30 false = false ∧ mag anna {} 19 = true ∧ mag anna {} 20 = false ∧ mag voorbeeldaanwijzing { verzekerdeOverledenOp := some 30 } 30 = false ∧ art7_984_lid1_magWijzigen { grond := .ongeval } voorbeeldaanwijzing {} 30 true = false := by decide +kernel

/-- Waarop het pandrecht rust (art. 7:984 lid 3). -/
@[artikel "7:984" 3]
inductive Pandvoorwerp where
  | rechtenVanNemer
  /-- "nog slechts op de vordering ter zake van die afkoop" -/
  | vorderingUitAfkoop
  /-- "of die belening" -/
  | vorderingUitBelening
  deriving DecidableEq, Repr

/-- Art. 7:984 lid 3: waarop het pandrecht op dag `op` rust, als de pandhouder de verzekering op dag `afgekochtOp` wilde doen afkopen. -/
@[artikel "7:984" 3]
def art7_984_lid3_rustOp (x : Pandafkoop) (p : Levenspolis) (afgekochtOp : Option Dag) (op : Dag) : Pandvoorwerp :=
  if x.isBeleend op then .vorderingUitBelening else if afgekochtOp.any fun d => decide (d ≤ op) && x.kan p d then .vorderingUitAfkoop else .rechtenVanNemer

/-- **Na afkoop of belening heeft de bank alleen nog pand op het geld dat daaruit komt, niet meer op de polis.** Een afkoop die te vroeg kwam, telt niet. -/
theorem art7_984_lid3_geld : let x := voorbeeldpandafkoop; let r (x : Pandafkoop) (a : Option Dag) (op : Dag) := art7_984_lid3_rustOp x {} a op
    r x none 150 = .rechtenVanNemer ∧ r x (some 140) 139 = .rechtenVanNemer ∧ r x (some 140) 140 = .vorderingUitAfkoop ∧ r x (some 137) 150 = .rechtenVanNemer ∧ r { x with beleendOp := some 120 } none 120 = .vorderingUitBelening ∧ r { x with beleendOp := some 120 } (some 140) 150 = .vorderingUitBelening := by decide +kernel

/-- **Zonder goede mededeling van de bank is een belening geen belening volgens 7:984 lid 2**, en blijft het pandrecht op de polis rusten. -/
theorem art7_984_lid3_zonderMededeling : let x := { voorbeeldpandafkoop with beleendOp := some 120 }
    x.isBeleend 120 = true ∧ { x with vorm := .gewoneBrief }.isBeleend 120 = false ∧ art7_984_lid3_rustOp { x with vorm := .gewoneBrief } {} none 120 = .rechtenVanNemer := by decide +kernel

/-- Art. 7:984 lid 4: mag de pandhouder verkopen volgens 3:248? Niet als het pandrecht op de rechten van de verzekeringnemer uit een levensverzekering rust. -/
@[artikel "7:984" 4, artikel "3:248" 1, artikel "3:248" 2]
def art7_984_lid4_magVerkopen (p : Levenspolis) (verzuim eerstRechterBedongen verzuimVastgesteld : Bool) : Bool := !p.geldt { artikel := 984, lid := 4 } && art3_248_magVerkopen verzuim eerstRechterBedongen verzuimVastgesteld

/-- **Een verpande levensverzekering kan de bank niet verkopen, alleen laten afkopen.** Bij ander pand mag zij na verzuim verkopen, ook bij een ongevallenpolis. -/
theorem art7_984_lid4_en_3_248 (a b c : Bool) : art7_984_lid4_magVerkopen {} a b c = false ∧ art7_984_lid4_magVerkopen { grond := .ongeval } a b c = art3_248_magVerkopen a b c ∧ art3_248_magVerkopen true false false = true := by cases a <;> cases b <;> cases c <;> decide

/-! ## Verjaring (art. 7:985) -/

/-- Zet een stuiting op volgorde van dag in de reeks. -/
private def voegStuitingIn (s : Dag × Uitkeringsstuiting) : List (Dag × Uitkeringsstuiting) → List (Dag × Uitkeringsstuiting)
  | [] => [s]
  | t :: rest => if s.1 ≤ t.1 then s :: t :: rest else t :: voegStuitingIn s rest

/-- Art. 7:985: hoe lang de termijn duurt: vijf jaar, "tenzij een langere termijn is bedongen". Een kortere telt niet (lezing 13). -/
@[artikel "7:985"]
def art7_985_jaren (bedongen : Option Nat) : Nat := max 5 (bedongen.getD 5)

/-- Hoeveel jaar na deze stuiting opnieuw lopen: drie na een claimbrief (7:942 lid 2), en na een stuiting volgens Boek 3 de oorspronkelijke termijn, met een maximum van vijf jaar (3:319 lid 2; `Stuiting.verwerk`). -/
@[artikel "7:942" 2, artikel "7:985"]
def Uitkeringsstuiting.nieuweJaren (s : Uitkeringsstuiting) (oorspronkelijk : Nat) : Nat := match s with
  | .boek3 _ => oorspronkelijk
  | .mededeling .. | .onderhandeling _ => 3

/-- Art. 7:985: de laatste dag waarop de vordering op een levensverzekeraar niet is verjaard. De termijn loopt vanaf de dag na die waarop de vordering opeisbaar werd, ook als de begunstigde dat niet wist. Voor het stuiten geldt 7:942 lid 2 (lezing 13). Voor een andere verzekering geldt 7:942. -/
@[artikel "7:985", artikel "7:942" 2, artikel "3:319" 2]
def Levenspolis.laatsteDag (p : Levenspolis) (u : Uitkeringsvordering) (bedongen : Option Nat) : Option Dag :=
  let v := { u with verzekering := p.verzekering }
  if p.geldt { artikel := 985 } then
    (u.stuitingen.foldr voegStuitingIn []).foldl (fun e s => Stuiting.verwerk (s.2.nieuweJaren (art7_985_jaren bedongen)) u.verlengingen e { op := s.1, gevolg := s.2.gevolg p.verzekering u.reacties s.1 }) (verlengMet u.verlengingen (termijnEinde u.opeisbaar (art7_985_jaren bedongen)))
  else v.laatsteDag

/-- **Een vergeten levensverzekering verjaart na vijf jaar, ook als de begunstigde van niets wist.** Bij een andere verzekering zijn het drie jaar, maar pas vanaf het moment dat hij het weet (7:942). Een langere termijn kan worden afgesproken, een kortere niet. -/
theorem art7_985_vijfJaar : let d (j : Nat) := Datum.nr ⟨j, 3, 10⟩; let u : Uitkeringsvordering := { opeisbaar := d 2026 }; let l (b : Option Nat) := ({} : Levenspolis).laatsteDag u b
    l none = some (d 2031) ∧ isVerjaard (l none) (d 2031) = false ∧ isVerjaard (l none) (d 2031 + 1) = true ∧ l (some 10) = some (d 2036) ∧ l (some 3) = some (d 2031) ∧ ({ grond := .ongeval } : Levenspolis).laatsteDag u none = none ∧
    ({ grond := .ongeval } : Levenspolis).laatsteDag { u with bekend := some (d 2026) } none = some (d 2029) ∧ ({} : Levenspolis).laatsteDag { u with bekend := some (d 2028) } none = some (d 2031) ∧ ({} : Levenspolis).laatsteDag { opeisbaar := Datum.nr ⟨2024, 2, 29⟩ } none = some (Datum.nr ⟨2029, 2, 28⟩) ∧
    ({ herverzekering := true } : Levenspolis).laatsteDag u (some 10) = some (d 2031) := by decide +kernel

/-- **Na een claimbrief en een afwijzing heeft de begunstigde nog maar drie jaar, geen vijf** (7:942 lid 2, lezing 13). Zonder reactie van de verzekeraar loopt er geen termijn. Erkent hij de vordering zonder brief vooraf (3:318), dan zijn er weer vijf jaar, ook als tien jaar was bedongen. Een nieuwe termijn eindigt nooit eerder dan de oude. -/
theorem art7_985_en_942 : let d (j : Nat) := Datum.nr ⟨j, 3, 10⟩; let brief := Uitkeringsstuiting.mededeling true true; let af (j : Nat) := Verzekeraarsreactie.wijstAf (.brief (d j)); let l (s : List (Dag × Uitkeringsstuiting)) (r : List Verzekeraarsreactie) (b : Option Nat) := ({} : Levenspolis).laatsteDag { opeisbaar := d 2026, stuitingen := s, reacties := r } b
    l [(d 2030, brief)] [] none = none ∧ l [(d 2030, brief)] [af 2031] none = some (d 2034) ∧ l [(d 2027, brief)] [af 2027] none = some (d 2031) ∧ l [(d 2030, .boek3 .erkenning)] [] none = some (d 2035) ∧ l [(d 2035, .boek3 .erkenning)] [] (some 10) = some (d 2040) ∧ l [(d 2031 + 1, brief)] [] none = some (d 2031) ∧
    l [(d 2033, brief), (d 2030, brief)] [af 2031, af 2033] none = some (d 2036) ∧ l [(d 2030, .mededeling false true)] [] none = some (d 2031) ∧ l [(d 2030, .onderhandeling .gerechtigde)] [] none = some (d 2031) ∧ l [(d 2030, .boek3 .erkenning), (d 2034, brief)] [af 2034] none = some (d 2037) := by decide +kernel

/-! ## Uitsluiting van afkoop werkt niet tegen schuldeisers (art. 7:986 lid 4) -/

/-- Wie de afkoopwaarde wil (art. 7:986 lid 4). -/
@[artikel "7:986" 4]
inductive Afkoopgegadigde where
  | verzekeringnemer
  /-- Een schuldeiser van de verzekeringnemer. -/
  | schuldeiser
  | curator
  | bewindvoerderSurseance
  | bewindvoerderSchuldsanering
  /-- De vereffenaar van de nalatenschap van de verzekeringnemer. -/
  | vereffenaar
  /-- Een schuldeiser van een ander, zoals van de begunstigde. -/
  | schuldeiserVanAnder
  deriving DecidableEq, Repr

/-- Art. 7:986 lid 4, eerste zin: kan een uitsluiting van afkoop niet aan deze worden tegengeworpen? -/
@[artikel "7:986" 4]
def Afkoopgegadigde.beschermd : Afkoopgegadigde → Bool
  | .schuldeiser | .curator | .bewindvoerderSurseance | .bewindvoerderSchuldsanering | .vereffenaar => true
  | .verzekeringnemer | .schuldeiserVanAnder => false

/-- De premies van een verzekering die recht geeft op periodieke uitkeringen of verstrekkingen (art. 7:986 lid 4, tweede zin). -/
@[artikel "7:986" 4]
structure Periodiekepremies where
  voldaan : Nat
  /-- Het deel dat voor de heffing van de inkomstenbelasting in aanmerking kon worden genomen voor het belastbaar inkomen uit werk en woning. Dat kan mede zijn omdat de polis niet kan worden afgekocht. -/
  aftrekbaar : Nat
  deriving DecidableEq, Repr

/-- Art. 7:986 lid 4: op welke afkoopwaarde deze gegadigde kan rekenen. Is afkoop uitgesloten, dan heeft de verzekeringnemer niets, maar kan dat aan zijn schuldeisers niet worden tegengeworpen; behalve bij periodieke uitkeringen voor het deel waarvoor de premies aftrekbaar waren (lezing 14). `periodiek`: `none` als de verzekering geen recht op
periodieke uitkeringen of verstrekkingen geeft. -/
@[artikel "7:986" 4, artikel "7:978" 1, artikel "7:976"]
def art7_986_lid4_afkoopwaarde (p : Levenspolis) (wie : Afkoopgegadigde) (a : Afkoopafspraak) (delen : List Polisdeel) (periodiek : Option Periodiekepremies) : Nat :=
  if a == .uitgesloten && wie.beschermd then
    let w := p.afkoopwaarde .volgensWet delen
    w - periodiek.elim 0 fun r => w * r.aftrekbaar / r.voldaan
  else p.afkoopwaarde a delen

vereist Faillissementswet art "22a" voor art7_986_lid4_afkoopwaarde omdat "art. 7:986 lid 4: wanneer de curator of bewindvoerder de verzekering kan doen afkopen"
vereist WetboekVanBurgerlijkeRechtsvordering art "479m" lid 1 voor art7_986_lid4_afkoopwaarde omdat "art. 7:986 lid 4: afkoop door de beslaglegger, ook als de polis haar uitsluit"
vereist WetInkomstenbelasting2001 art "3.1" voor art7_986_lid4_afkoopwaarde omdat "art. 7:986 lid 4: premies die het belastbaar inkomen uit werk en woning verlagen"

/-- **Spreekt iemand met zijn verzekeraar af dat zijn polis niet kan worden afgekocht, dan houdt dat zijn schuldeisers niet tegen**, ook de curator, de bewindvoerder en de vereffenaar niet. Alleen bij een lijfrentepolis waarvan de premies aftrekbaar waren, staan zij met lege handen; was de helft aftrekbaar, dan krijgen zij de helft. Bij een
uitvaartverzekering is er geen recht op afkoop dat kon worden uitgesloten. -/
theorem art7_986_lid4_schuldeisers : let allen : List Afkoopgegadigde := [.verzekeringnemer, .schuldeiser, .curator, .bewindvoerderSurseance, .bewindvoerderSchuldsanering, .vereffenaar, .schuldeiserVanAnder]; let w (p : Levenspolis) (a : Afkoopafspraak) (r : Option Periodiekepremies) (g : Afkoopgegadigde) := art7_986_lid4_afkoopwaarde p g a [{ waarde := 1000 }] r
    allen.map (w {} .uitgesloten none) = [0, 1000, 1000, 1000, 1000, 1000, 0] ∧ allen.map (w {} .volgensWet none) = [1000, 1000, 1000, 1000, 1000, 1000, 1000] ∧ w {} .uitgesloten (some ⟨400, 400⟩) .curator = 0 ∧ w {} .uitgesloten (some ⟨400, 200⟩) .curator = 500 ∧ w {} .uitgesloten (some ⟨400, 0⟩) .curator = 1000 ∧
    w { lijkbezorging := true } .uitgesloten none .curator = 0 ∧ w {} .volgensWet (some ⟨400, 400⟩) .curator = 1000 := by decide +kernel

/-- **Wat de schuldeiser kan, kan de pandhouder niet**: een uitsluiting van afkoop houdt de pandhouder wel tegen (7:984 lid 1, lezing 11). -/
theorem art7_986_lid4_en_984 : art7_986_lid4_afkoopwaarde {} .schuldeiser .uitgesloten voorbeeldpandafkoop.delen none = 50000 ∧ { voorbeeldpandafkoop with afspraak := .uitgesloten }.kan {} 138 = false ∧ voorbeeldpandafkoop.kan {} 138 = true := by decide +kernel

/-! ## De verzekering op het leven van een vermiste (art. 1:422 lid 3) -/

/-- Art. 1:422 lid 3: hoe een levensverzekering op het leven van een vermiste ervoor staat als hij op dag `terug` terugkeert. -/
@[artikel "1:422" 3, artikel "7:975"]
def standBijTerugkeer (opeisbaar uitbetaald : Option Dag) (terug : Dag) : Uitkeringsstand := if uitbetaald.any (· ≤ terug) then .uitbetaald else if opeisbaar.any (· ≤ terug) then .opeisbaarVerschuldigd else .nietOpeisbaar

/-- **Keert de vermiste terug nadat de uitkering opeisbaar was geworden, dan houdt de begunstigde zijn vordering, maar de vijf jaar van 7:985 lopen gewoon door.** De uitkering werd op 10 maart 2026 opeisbaar en hij kwam in 2028 terug: vorderen kan tot en met 10 maart 2031. Was er nog niets opeisbaar, dan loopt de verzekering door. -/
theorem art7_985_en_1_422 : let d (j : Nat) := Datum.nr ⟨j, 3, 10⟩; let s (o u : Option Dag) := standBijTerugkeer o u (d 2028); let l := ({} : Levenspolis).laatsteDag { opeisbaar := d 2026 } none
    (s (some (d 2026)) none).begunstigdeHoudt = true ∧ isVerjaard l (d 2031) = false ∧ isVerjaard l (d 2031 + 1) = true ∧ s (some (d 2026)) (some (d 2027)) = .uitbetaald ∧ (s (some (d 2029)) none).begunstigdeHoudt = false ∧ (s none none).andereRechten = true ∧
    s (some (d 2028)) none = .opeisbaarVerschuldigd ∧ s (some (d 2026)) (some (d 2028)) = .uitbetaald ∧ s (some (d 2026)) (some (d 2029)) = .opeisbaarVerschuldigd := by decide +kernel

end Wetgeving.BurgerlijkWetboek
