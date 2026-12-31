import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Afstamming
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Echtscheiding
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.VoogdijBewind

/-!
# Burgerlijk Wetboek Boek 1, titel 17: levensonderhoud (art. 1:392–1:408)

Bron: BWBR0002656, toestand 5 juli 2025 (`BWBR0002656_2025-07-05_0.xml`).
<https://wetten.overheid.nl/BWBR0002656/2025-07-05>

Behoefte en draagkracht zijn bedragen die de rechter vaststelt en komen als invoer binnen (in eurocent). De rekenregels die rechters daarvoor in rapporten hebben afgesproken, staan niet in de wet en dus niet hier.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Wie moet betalen (art. 1:392–1:396) -/

/-- De band van de betaler met wie levensonderhoud vraagt. -/
@[artikel "1:392" 1, artikel "1:394", artikel "1:395", artikel "1:395a" 2, artikel "1:396" 1, artikel "1:396" 2]
inductive Onderhoudsband where
  | ouder
  /-- Art. 1:394: de verwekker van een kind met alleen een moeder, of de levensgezel die met de verwekking instemde. -/
  | verwekkerOfInstemmend
  /-- Art. 1:395 en 1:395a lid 2: tijdens het huwelijk of partnerschap, en als het kind tot het gezin hoort. -/
  | stiefouder (tijdensHuwelijk kindInGezin : Bool)
  | kind
  /-- De betaler is de schoonzoon of schoondochter. Art. 1:396: niet na ontbinding van zijn huwelijk, en niet tegenover een hertrouwde schoonouder. -/
  | behuwdkind (huwelijkOntbonden schoonouderHertrouwd : Bool)
  /-- De betaler is de schoonouder. Art. 1:396: niet na ontbinding, en niet tegenover een van tafel en bed gescheiden behuwdkind. -/
  | schoonouder (huwelijkOntbonden vanTafelEnBedGescheiden : Bool)
  /-- Grootouders, broers, zussen en verdere familie. -/
  | andereFamilie
  deriving DecidableEq, Repr

/-- Art. 1:392 lid 1 en 2 en 1:394–1:396: bestaat er een plicht jegens iemand van deze leeftijd? Tot 21 jaar hoeft een (stief)kind niet behoeftig te zijn; in alle andere gevallen wel. -/
@[artikel "1:392" 1, artikel "1:392" 2, artikel "1:394", artikel "1:395", artikel "1:395a" 1, artikel "1:395a" 2, artikel "1:396" 1, artikel "1:396" 2, artikel "1:404" 1, artikel "1:404" 2]
def Onderhoudsband.plichtig (o : Onderhoudsband) (leeftijd : Nat) (behoeftig : Bool) : Bool := match o with
  | .ouder | .verwekkerOfInstemmend => decide (leeftijd < 21) || behoeftig
  | .stiefouder tijdens gezin => tijdens && gezin && decide (leeftijd < 21)
  | .kind => behoeftig
  | .behuwdkind ontbonden hertrouwd => behoeftig && !ontbonden && !hertrouwd
  | .schoonouder ontbonden gescheiden => behoeftig && !ontbonden && !gescheiden
  | .andereFamilie => false

/-- **Op de 21ste verjaardag verandert de vraag van "hoeveel kost het" in "kan het kind zichzelf niet redden".** De plicht van een ouder stopt dan niet, zoals vaak wordt gedacht, maar geldt nog alleen bij behoeftigheid. Die van een stiefouder stopt wel: art. 1:395 beperkt haar tot minderjarigen en art. 1:395a
lid 2 tot 21 jaar. -/
theorem art1_395a_eenentwintig (b : Bool) :
    Onderhoudsband.ouder.plichtig 20 false = true ∧ Onderhoudsband.ouder.plichtig 21 b = b ∧ (Onderhoudsband.stiefouder true true).plichtig 21 true = false := by cases b <;> decide

/-- **Heeft het kind alleen een moeder, dan heeft de verwekker in precies dezelfde gevallen een onderhoudsplicht als een vader**: art. 1:394 behandelt hem "als ware hij ouder". Heeft een ander het kind erkend, dan geldt dat niet; zie `Onderhoudsband.verwekkerOfInstemmend`. -/
theorem art1_394_alsOuder (l : Nat) (b : Bool) : Onderhoudsband.verwekkerOfInstemmend.plichtig l b = Onderhoudsband.ouder.plichtig l b := rfl

/-- **Een rijke grootvader hoeft zijn kleinkind niets te geven, een schoonzoon zijn schoonmoeder wel** (als zij behoeftig is). -/
theorem art1_392_familie : Onderhoudsband.andereFamilie.plichtig 5 true = false ∧ (Onderhoudsband.behuwdkind false false).plichtig 70 true = true := by decide

/-- **Na de ontbinding van het huwelijk zijn schoonouder en behuwdkind elkaar niets meer verplicht; hertrouwt de schoonouder, dan vervalt alleen de plicht jegens hem, en scheidt het behuwdkind van tafel en bed, dan alleen die jegens dat kind** (art. 1:396). Zonder behoefte is er nooit een plicht. -/
theorem art1_396_vervalt (l : Nat) (b x : Bool) :
    (Onderhoudsband.behuwdkind true x).plichtig l b = false ∧ (Onderhoudsband.behuwdkind x true).plichtig l b = false ∧ (Onderhoudsband.schoonouder true x).plichtig l b = false ∧
      (Onderhoudsband.schoonouder x true).plichtig l b = false ∧ (Onderhoudsband.behuwdkind false x).plichtig l false = false ∧ (Onderhoudsband.schoonouder false x).plichtig l false = false ∧
      (Onderhoudsband.schoonouder false false).plichtig l true = true := by
  cases b <;> cases x <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Art. 1:392 lid 3: familie hoeft niet te betalen "voor zover" het levensonderhoud van een (gewezen) echtgenoot of partner kan worden verkregen. Wat er dan voor de familie overblijft, in eurocent. -/
@[artikel "1:392" 3]
def art1_392_lid3_restbehoefte (behoefte vanEchtgenoot : Nat) : Nat := behoefte - vanEchtgenoot

/-- **Kan een ex alles betalen, dan betaalt de familie niets**; kan hij een deel, dan deelt de familie de rest. -/
theorem art1_392_lid3_exEerst (b e : Nat) (h : b ≤ e) : art1_392_lid3_restbehoefte b e = 0 ∧ art1_392_lid3_restbehoefte 100000 60000 = 40000 := ⟨Nat.sub_eq_zero_of_le h, rfl⟩

/-- Art. 1:395b: is het bedrag voor een minderjarige door de rechter bepaald en was de plicht "tot aan het meerderjarig worden" van kracht, dan geldt de beslissing daarna als een bedrag voor levensonderhoud en studie "als in artikel 395a
van dit boek bedoeld": tot 21 jaar, en voor een stiefouder zolang hij plichtig is (`Onderhoudsband.plichtig`). Wie met toepassing van art. 1:253ha eerder meerderjarig is verklaard (`meerderjarigVerklaard`), is dat vanaf die dag. -/
@[artikel "1:395b"]
def Onderhoudsband.beslissingLooptDoor (o : Onderhoudsband) (doorRechterBepaald goldTotMeerderjarigheid : Bool) (leeftijd : Nat) (meerderjarigVerklaard : Bool := false) : Bool :=
  doorRechterBepaald && goldTotMeerderjarigheid && (meerderjarigVerklaard || decide (18 ≤ leeftijd)) && decide (leeftijd < 21) && o.plichtig leeftijd false

/-- **Een beschikking over kinderalimentatie geldt vanzelf door tot het kind 21 is**, een afspraak zonder rechter niet. Voor een stiefouder stopt het als zijn huwelijk eindigt. Voor een moeder van zeventien die meerderjarig is verklaard, begint het meteen. -/
theorem art1_395b_tot21 (g : Bool) : Onderhoudsband.ouder.beslissingLooptDoor true true 18 = true ∧ Onderhoudsband.verwekkerOfInstemmend.beslissingLooptDoor true true 20 = true ∧
    Onderhoudsband.ouder.beslissingLooptDoor true true 21 = false ∧ Onderhoudsband.ouder.beslissingLooptDoor false true 18 = false ∧ Onderhoudsband.ouder.beslissingLooptDoor true false 18 = false ∧
    (Onderhoudsband.stiefouder false g).beslissingLooptDoor true true 18 = false ∧ Onderhoudsband.ouder.beslissingLooptDoor true true 17 = false ∧ Onderhoudsband.ouder.beslissingLooptDoor true true 17 true = true := by cases g <;> decide

/-- **Alleen een beslissing over de bijdrage van een ouder, stiefouder of verwekker loopt door.** Wat een kind of een schoonkind aan een ander moet betalen, wordt geen bijdrage in levensonderhoud en studie, hoe jong die ander ook is. -/
theorem art1_395b_alleenOuders (d g m o h : Bool) (l : Nat) : Onderhoudsband.kind.beslissingLooptDoor d g l m = false ∧ (Onderhoudsband.behuwdkind o h).beslissingLooptDoor d g l m = false ∧
    (Onderhoudsband.schoonouder o h).beslissingLooptDoor d g l m = false := by
  simp [Onderhoudsband.beslissingLooptDoor, Onderhoudsband.plichtig]

/-! ## Hoeveel (art. 1:397–1:400) -/

/-- Art. 1:397 lid 2 (en 1:404 lid 1): verdeel de behoefte over meer plichtigen naar draagkracht; is er te weinig, dan geeft ieder zijn draagkracht. De verhouding tot de gerechtigde, die de wet ook noemt, is een oordeel en telt hier niet mee. Ieders deel is naar beneden afgerond op een eurocent, dus samen kunnen zij enkele centen onder de behoefte blijven; over
afronden zegt de wet niets. -/
@[artikel "1:397" 1, artikel "1:397" 2, artikel "1:404" 1]
def art1_397_delen (behoefte : Nat) (draagkracht : List Nat) : List Nat :=
  if draagkracht.sum ≤ behoefte then draagkracht else draagkracht.map fun d => behoefte * d / draagkracht.sum

theorem som_naarRato (b s : Nat) (l : List Nat) : (l.map fun d => b * d / s).sum * s ≤ b * l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.add_mul, Nat.mul_add]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) ih

/-- **Samen betalen zij nooit meer dan nodig is.** -/
theorem art1_397_nietTeveel (b : Nat) (l : List Nat) : (art1_397_delen b l).sum ≤ b := by
  unfold art1_397_delen
  split
  · assumption
  · rename_i h
    have hs : 0 < l.sum := by omega
    exact Nat.le_of_mul_le_mul_right (som_naarRato b l.sum l) hs

/-- Een behoefte van € 600 bij draagkracht van € 900 en € 300: € 450 en € 150. Bij een behoefte van € 1500 geeft ieder alles wat hij kan. -/
example : art1_397_delen 60000 [90000, 30000] = [45000, 15000] ∧ art1_397_delen 150000 [90000, 30000] = [90000, 30000] := by decide

/-- Art. 1:398 lid 1: is iemand die levensonderhoud verschuldigd is (`verschuldigd`) aan een "bloed- of aanverwant" (`bloedOfAanverwant`) buiten staat het geld op te brengen, dan kan de rechtbank bevelen dat hij die verwant in huis neemt. Een (gewezen) echtgenoot is geen bloed- of aanverwant. -/
@[artikel "1:398" 1]
def art1_398_lid1_bevelen (verschuldigd bloedOfAanverwant buitenStaat : Bool) : Bool := verschuldigd && bloedOfAanverwant && buitenStaat

/-- Art. 1:398 lid 2: ouders kunnen "steeds" vragen hun behoeftige meerderjarige kind in huis te mogen nemen in plaats van te betalen, ook als zij wel geld hebben. Het is hun keuze: het kind of een ander kan dit niet verzoeken. -/
@[artikel "1:398" 2]
def art1_398_lid2_toestaan (ouderVerzoekt behoeftigMeerderjarigKind : Bool) : Bool := ouderVerzoekt && behoeftigMeerderjarigKind

/-- Art. 1:398: kan de plichtige door de rechter in huis nemen in plaats van betalen, op bevel of met toestemming? -/
@[artikel "1:398" 1, artikel "1:398" 2]
def art1_398_inHuis (verschuldigd bloedOfAanverwant buitenStaat ouderVerzoekt behoeftigMeerderjarigKind : Bool) : Bool := art1_398_lid1_bevelen verschuldigd bloedOfAanverwant buitenStaat || art1_398_lid2_toestaan ouderVerzoekt behoeftigMeerderjarigKind

/-- **Een kind kan een ouder die kan betalen niet dwingen het in huis te nemen; de ouder kan er wel zelf om vragen.** -/
theorem art1_398_keuzeOuder (k : Bool) : art1_398_inHuis true true false false k = false ∧ art1_398_inHuis true true false true true = true ∧ art1_398_inHuis true true true false k = true := by cases k <;> decide

/-- **Wie de partneralimentatie niet kan betalen, hoeft zijn ex niet in huis te nemen**, en wie iemand niets verschuldigd is ook niet. -/
theorem art1_398_ex (v b s k : Bool) : art1_398_inHuis v false s false k = false ∧ art1_398_inHuis false b s false k = false := by
  cases v <;> cases b <;> cases s <;> cases k <;> decide

/-- Art. 1:399: de rechter kan de plicht van "bloed- en aanverwanten" matigen wegens gedragingen van de gerechtigde waardoor betalen "niet of niet ten volle kan worden gevergd". Niet voor de kosten van een minderjarig (stief)kind.
Voor (gewezen) echtgenoten geldt dit artikel niet. -/
@[artikel "1:399"]
def art1_399_matigen (bloedOfAanverwant gedragMaaktOnredelijk minderjarigKind : Bool) : Bool := bloedOfAanverwant && gedragMaaktOnredelijk && !minderjarigKind

/-- **Wangedrag kost een meerderjarig kind zijn bijdrage, een minderjarig kind nooit.** -/
theorem art1_399_minderjarig (b g : Bool) : art1_399_matigen b g true = false ∧ art1_399_matigen true true false = true ∧ art1_399_matigen false g false = false := by cases b <;> cases g <;> decide

/-- Wie levensonderhoud van dezelfde persoon krijgt. -/
@[artikel "1:400" 1]
inductive Gerechtigde where
  /-- Kind of stiefkind onder de 21. -/
  | kindTot21
  | echtgenootOfGewezen
  | ouder
  /-- Kind of stiefkind van 21 of ouder. -/
  | kindVanaf21
  | behuwdkindOfSchoonouder
  deriving DecidableEq, Repr

/-- Art. 1:400 lid 1: de drie rangen bij te weinig draagkracht. -/
@[artikel "1:400" 1]
def Gerechtigde.rang : Gerechtigde → Nat
  | .kindTot21 => 1
  | .echtgenootOfGewezen | .ouder | .kindVanaf21 => 2
  | .behuwdkindOfSchoonouder => 3

/-- **Er zijn drie rangen: kinderen onder de 21 gaan voor iedereen, en de ex, de ouders en de oudere kinderen voor de schoonfamilie.** De ex, een ouder en een kind van 21 staan gelijk. -/
theorem art1_400_rangorde (g : Gerechtigde) : 1 ≤ g.rang ∧ g.rang ≤ 3 ∧ (g ≠ .kindTot21 → Gerechtigde.kindTot21.rang < g.rang) ∧ (g ≠ .behuwdkindOfSchoonouder → g.rang < Gerechtigde.behuwdkindOfSchoonouder.rang) ∧
    Gerechtigde.ouder.rang = Gerechtigde.echtgenootOfGewezen.rang ∧ Gerechtigde.kindVanaf21.rang = Gerechtigde.echtgenootOfGewezen.rang := by cases g <;> decide

/-- Wat er per rang overblijft: de eerste rang gaat geheel voor, dan de tweede, dan de derde. Over verdeling binnen een rang zegt de wet niets. -/
@[artikel "1:400" 1]
def art1_400_perRang (draagkracht behoefte1 behoefte2 behoefte3 : Nat) : Nat × Nat × Nat :=
  let a := min draagkracht behoefte1
  let b := min (draagkracht - a) behoefte2
  (a, b, min (draagkracht - a - b) behoefte3)

/-- **Een ex krijgt pas iets als alle kinderen onder de 21 volledig zijn voorzien**, ook kinderen uit een nieuwe relatie en stiefkinderen. -/
theorem art1_400_kinderenEerst (d a b c : Nat) (h : 0 < (art1_400_perRang d a b c).2.1) : (art1_400_perRang d a b c).1 = a := by
  simp only [art1_400_perRang] at *; omega

/-- Er wordt nooit meer verdeeld dan de draagkracht. -/
theorem art1_400_grens (d a b c : Nat) : (art1_400_perRang d a b c).1 + (art1_400_perRang d a b c).2.1 + (art1_400_perRang d a b c).2.2 ≤ d := by
  simp only [art1_400_perRang]; omega

/-- Een overeenkomst waarin iemand van wettelijk levensonderhoud afziet. -/
@[artikel "1:400" 2]
inductive Onderhoudsafstand where
  /-- Tussen familieleden, ook namens een kind. -/
  | familie
  /-- Tussen echtgenoten of geregistreerde partners, of wie dat zijn geweest. `naScheiding`: het gaat over de tijd "na de echtscheiding" (art. 1:158). -/
  | echtgenoten (naScheiding : Bool)
  deriving DecidableEq, Repr

/-- Art. 1:400 lid 2: afzien van "het volgens de wet verschuldigde levensonderhoud" is nietig. Art. 1:158 maakt een uitzondering: echtgenoten kunnen "vóór of na de beschikking tot echtscheiding" afspreken of de een na de scheiding aan
de ander moet betalen, dus ook dat dat niet hoeft. -/
@[artikel "1:400" 2, artikel "1:158"]
def Onderhoudsafstand.geldig : Onderhoudsafstand → Bool
  | .familie => false
  | .echtgenoten naScheiding => naScheiding

/-- **Echtgenoten kunnen in hun convenant van partneralimentatie afzien, maar niet van levensonderhoud tijdens het huwelijk, en ouders niet van kinderalimentatie.** -/
theorem art1_400_afstand (a : Onderhoudsafstand) : a.geldig = true ↔ a = .echtgenoten true := by cases a <;> simp [Onderhoudsafstand.geldig]

/-! ## Wijziging, indexering en verjaring (art. 1:401–1:403) -/

/-- Wat iemand wil laten wijzigen. Een `termijn` is die voor partneralimentatie van art. 1:156 lid 3, 1:157 lid 7 of 1:158. -/
@[artikel "1:401" 1, artikel "1:401" 2, artikel "1:401" 3, artikel "1:401" 4, artikel "1:401" 5]
inductive Onderhoudsvaststelling where
  | uitspraak
  | overeenkomst
  /-- Een overeenkomst over partneralimentatie, misschien met een beding dat de rechter haar niet wijzigt (art. 1:159). `op`: de dag waarop de rechter dat beoordeelt. -/
  | partnerovereenkomst (o : Alimentatieovereenkomst) (op : Dag)
  | termijnUitspraak
  /-- `afgesprokenLid1`: schriftelijk is overeengekomen dat lid 1, eerste zin, geldt (lid 3). -/
  | termijnOvereenkomst (afgesprokenLid1 : Bool)
  deriving DecidableEq, Repr

/-- Hoe zwaar de omstandigheden zijn gewijzigd. -/
@[artikel "1:401" 1, artikel "1:401" 2]
inductive Omstandigheden where
  | ongewijzigd
  /-- Lid 1: door de wijziging voldoet het bedrag niet meer aan de wettelijke maatstaven. -/
  | gewijzigd
  /-- Lid 2: "zo ingrijpende wijziging [...] dat ongewijzigde handhaving [...] niet van de verzoeker kan worden gevergd". -/
  | zeerIngrijpend
  deriving DecidableEq, Repr

/-- Waarom, en wie het vraagt. -/
@[artikel "1:401" 1, artikel "1:401" 2, artikel "1:401" 4, artikel "1:401" 5]
structure Wijzigingsfeiten where
  omstandigheden : Omstandigheden := .ongewijzigd
  /-- Lid 4: de uitspraak voldeed van begin af aan niet, omdat zij van onjuiste of onvolledige gegevens uitging. -/
  onjuisteGegevens : Bool := false
  /-- Lid 5: de overeenkomst is aangegaan "met grove miskenning van de wettelijke maatstaven". -/
  groveMiskenning : Bool := false
  /-- Lid 2: een van de gewezen echtgenoten of geregistreerde partners verzoekt. -/
  doorGewezenPartner : Bool := true
  deriving DecidableEq, Repr

/-- Art. 1:401 lid 1–5 en 1:159 lid 3. Lid 1 geldt niet voor een termijn: die wijzigt alleen bij een zeer ingrijpende wijziging, op verzoek van een van de gewezen partners (lid 2). Lid 4 ("een rechterlijke uitspraak") en lid 5 ("een
overeenkomst") maken voor een termijn geen uitzondering. -/
@[artikel "1:401" 1, artikel "1:401" 2, artikel "1:401" 3, artikel "1:401" 4, artikel "1:401" 5, artikel "1:159" 3]
def Onderhoudsvaststelling.wijzigbaar (o : Onderhoudsvaststelling) (f : Wijzigingsfeiten) : Bool :=
  let gewijzigd := f.omstandigheden != .ongewijzigd
  let ingrijpend := f.omstandigheden == .zeerIngrijpend
  match o with
  | .uitspraak => gewijzigd || f.onjuisteGegevens
  | .overeenkomst => gewijzigd || f.groveMiskenning
  | .partnerovereenkomst p op => p.wijzigen { gewijzigdeOmstandigheden := gewijzigd, zoIngrijpend := ingrijpend, groveMiskenning := f.groveMiskenning } op
  | .termijnUitspraak => (ingrijpend && f.doorGewezenPartner) || f.onjuisteGegevens
  | .termijnOvereenkomst afgesproken => (ingrijpend && f.doorGewezenPartner) || (afgesproken && gewijzigd) || f.groveMiskenning

/-- **Een fout van de rechter is te herstellen, een eigen vergissing in een overeenkomst alleen als zij grof is.** Dat geldt ook voor de termijn van partneralimentatie: verzweeg de ander inkomen, dan kan de termijn van de rechter anders. -/
theorem art1_401_vergissing (b : Bool) :
    let fout : Wijzigingsfeiten := { onjuisteGegevens := true }; let grof : Wijzigingsfeiten := { groveMiskenning := true }
    Onderhoudsvaststelling.uitspraak.wijzigbaar fout = true ∧ Onderhoudsvaststelling.overeenkomst.wijzigbaar fout = false ∧ Onderhoudsvaststelling.overeenkomst.wijzigbaar grof = true ∧
      Onderhoudsvaststelling.termijnUitspraak.wijzigbaar fout = true ∧ (Onderhoudsvaststelling.termijnOvereenkomst b).wijzigbaar fout = false ∧ (Onderhoudsvaststelling.termijnOvereenkomst b).wijzigbaar grof = true := by
  cases b <;> decide

/-- **Een gewone wijziging raakt wel het bedrag, niet de termijn**, tenzij partijen dat schriftelijk afspraken (lid 3). Een zeer ingrijpende raakt alles. -/
theorem art1_401_termijn (b : Bool) :
    let gewoon : Wijzigingsfeiten := { omstandigheden := .gewijzigd }; let zwaar : Wijzigingsfeiten := { omstandigheden := .zeerIngrijpend }
    Onderhoudsvaststelling.uitspraak.wijzigbaar gewoon = true ∧ Onderhoudsvaststelling.termijnUitspraak.wijzigbaar gewoon = false ∧ (Onderhoudsvaststelling.termijnOvereenkomst b).wijzigbaar gewoon = b ∧
      Onderhoudsvaststelling.uitspraak.wijzigbaar zwaar = true ∧ Onderhoudsvaststelling.termijnUitspraak.wijzigbaar zwaar = true ∧ (Onderhoudsvaststelling.termijnOvereenkomst b).wijzigbaar zwaar = true ∧
      Onderhoudsvaststelling.termijnUitspraak.wijzigbaar { zwaar with doorGewezenPartner := false } = false := by cases b <;> decide

/-- **Een geldig niet-wijzigingsbeding houdt een gewone wijziging tegen, een zeer ingrijpende niet** (art. 1:159 lid 3), en grove miskenning van de maatstaven ook niet. -/
theorem art1_401_beding (o : Alimentatieovereenkomst) (op : Dag) (h : o.bedingGeldt op = true) :
    (Onderhoudsvaststelling.partnerovereenkomst o op).wijzigbaar { omstandigheden := .gewijzigd } = false ∧ (Onderhoudsvaststelling.partnerovereenkomst o op).wijzigbaar { omstandigheden := .zeerIngrijpend } = true ∧
      (Onderhoudsvaststelling.partnerovereenkomst o op).wijzigbaar { groveMiskenning := true } = true := by
  simp [Onderhoudsvaststelling.wijzigbaar, Alimentatieovereenkomst.wijzigen, h]

/-- Is het een termijn (lid 1, tweede zin)? -/
@[artikel "1:401" 1]
def Onderhoudsvaststelling.isTermijn : Onderhoudsvaststelling → Bool
  | .termijnUitspraak | .termijnOvereenkomst _ => true
  | .uitspraak | .overeenkomst | .partnerovereenkomst _ _ => false

/-- Art. 1:401 lid 2, tweede alinea: verlengen van de termijn is een wijziging, dus er moet een grond voor zijn. Het kan niet als de rechter dat "ingevolge artikel 157, zevende lid" uitsloot (`uitgesloten`), alleen "op verzoek van een van de gewezen echtgenoten of gewezen geregistreerde partners"
(ook als de gegevens onjuist waren), en alleen binnen de termijn van art. 1:157 lid 7, tweede zin (`Alimentatieverlenging`), die hier "van overeenkomstige toepassing" is. De eerste zin van dat lid, over de termijn van de wet, geldt hier niet; daarom staat `doorWettelijkeTermijn`
op `true`. -/
@[artikel "1:401" 2]
def Onderhoudsvaststelling.verlengbaar (o : Onderhoudsvaststelling) (f : Wijzigingsfeiten) (uitgesloten : Bool) (einde verzoek : Dag) : Bool :=
  o.isTermijn && f.doorGewezenPartner && ({ einde := einde, verzoek := verzoek, doorWettelijkeTermijn := true, nietTeVergen := o.wijzigbaar f, eerderUitgesloten := uitgesloten } : Alimentatieverlenging).toewijsbaar

/-- **Op tijd vragen is niet genoeg: zonder zeer ingrijpende wijziging komt er geen verlenging.** De laatste dag is dezelfde als bij art. 1:157 lid 7. Een ander dan de gewezen partners kan het nooit vragen. -/
theorem art1_401_verlengen (e v : Dag) (u : Bool) (o : Onderhoudsvaststelling) (f : Wijzigingsfeiten) : o.verlengbaar { f with doorGewezenPartner := false } u e v = false ∧
    let zwaar : Wijzigingsfeiten := { omstandigheden := .zeerIngrijpend }
    Onderhoudsvaststelling.termijnUitspraak.verlengbaar {} u e v = false ∧ Onderhoudsvaststelling.termijnUitspraak.verlengbaar zwaar true e v = false ∧
      Onderhoudsvaststelling.termijnUitspraak.verlengbaar zwaar false e v = ({ einde := e, verzoek := v } : Alimentatieverlenging).toewijsbaar ∧ Onderhoudsvaststelling.uitspraak.verlengbaar zwaar false e v = false := by
  refine ⟨by simp [Onderhoudsvaststelling.verlengbaar], ?_⟩
  cases u <;> simp [Onderhoudsvaststelling.verlengbaar, Onderhoudsvaststelling.isTermijn, Onderhoudsvaststelling.wijzigbaar, Alimentatieverlenging.toewijsbaar]

/-- Art. 1:402 lid 2: hoe vaak wordt betaald. -/
@[artikel "1:402" 2]
inductive Betaalritme where
  | wekelijks
  | maandelijks
  | driemaandelijks
  deriving DecidableEq, Repr

/-- Art. 1:402 lid 1 en 2: wat de rechter vaststelt als hij een bedrag bepaalt, wijzigt of intrekt. In eurocent per termijn. -/
@[artikel "1:402" 1, artikel "1:402" 2]
structure Onderhoudsbedrag where
  bedrag : Nat
  ritme : Betaalritme
  /-- De dag "van welke dit bedrag verschuldigd is". -/
  vanaf : Dag
  /-- De dag waarop het "ophoudt verschuldigd te zijn"; `none`: niet bepaald. -/
  houdtOpOp : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 1:402 lid 1: is het bedrag op deze dag verschuldigd? De rechter kiest de dag; dat hoeft niet de dag van zijn uitspraak te zijn. -/
@[artikel "1:402" 1]
def Onderhoudsbedrag.verschuldigdOp (o : Onderhoudsbedrag) (op : Dag) : Bool := decide (o.vanaf ≤ op) && o.houdtOpOp.all fun d => decide (op < d)

/-- Art. 1:402 lid 3: de rechter kan achterstand in termijnen laten betalen, als op de dag dat de uitspraak ten uitvoer kan worden gelegd "meer dan één termijn" is verschenen of moet worden terugbetaald. -/
@[artikel "1:402" 3]
def art1_402_lid3_inTermijnen (verschenen terugTeBetalen : Nat) : Bool := decide (1 < verschenen) || decide (1 < terugTeBetalen)

/-- **Bepaalt de rechter een eerdere ingangsdag, dan loopt de schuld vanaf die dag; is er al meer dan één termijn verschenen, dan mag hij spreiden**, en net zo als de ontvanger moet terugbetalen. -/
theorem art1_402_ingang (b : Nat) (r : Betaalritme) (d e : Nat) (h : d < e) :
    let o : Onderhoudsbedrag := { bedrag := b, ritme := r, vanaf := d, houdtOpOp := some e }
    o.verschuldigdOp d = true ∧ o.verschuldigdOp e = false ∧ (0 < d → o.verschuldigdOp (d - 1) = false) ∧
      art1_402_lid3_inTermijnen 2 0 = true ∧ art1_402_lid3_inTermijnen 0 2 = true ∧ art1_402_lid3_inTermijnen 1 1 = false := by
  refine ⟨by simp [Onderhoudsbedrag.verschuldigdOp, h], by simp [Onderhoudsbedrag.verschuldigdOp], fun p => ?_, rfl, rfl, rfl⟩
  have : ¬ d ≤ d - 1 := by omega
  simp [Onderhoudsbedrag.verschuldigdOp, this]

/-- **Bepaalde de rechter geen einddag, dan blijft het bedrag verschuldigd**, hoe lang het ook duurt. -/
theorem art1_402_zonderEinddag (b : Nat) (r : Betaalritme) (d op : Dag) : ({ bedrag := b, ritme := r, vanaf := d } : Onderhoudsbedrag).verschuldigdOp op = true ↔ d ≤ op := by
  simp [Onderhoudsbedrag.verschuldigdOp]

/-- Art. 1:402a lid 1: het procentuele verschil tussen het indexcijfer der lonen per 30 september en dat van een jaar eerder, in honderdsten van een procent; verdere cijfers achter de komma zijn afgekapt. Een daling is negatief.
Wat het indexcijfer is, bepaalt een algemene maatregel van bestuur (lid 3), die niet in Lean staat; de cijfers zijn invoer. -/
@[artikel "1:402a" 1, artikel "1:402a" 3]
def art1_402a_verschil (vorigJaar ditJaar : Nat) : Int := (((ditJaar : Int) - vorigJaar) * 10000).tdiv vorigJaar

/-- **Verdubbelt het indexcijfer, dan is het verschil precies honderd procent**, en blijft het gelijk, dan nul. Van 1200 naar 1227 is precies 2,25 procent. -/
theorem art1_402a_verdubbeld (n : Nat) (h : 0 < n) : art1_402a_verschil n (2 * n) = 10000 ∧ art1_402a_verschil n n = 0 ∧ art1_402a_verschil 1200 1227 = 225 := by
  refine ⟨?_, by simp [art1_402a_verschil], by decide⟩
  have e : ((2 * n : Nat) : Int) - n = n := by omega
  rw [art1_402a_verschil, e]
  exact Int.mul_tdiv_cancel_left _ (by omega)

/-- Art. 1:402a lid 4: het percentage afgerond op tienden. Het "kan" zo worden afgerond; de minister kiest. Is het tweede cijfer achter de komma een vijf, dan gaat het naar beneden, ook als er nog cijfers achter komen: 2,255 wordt
2,2. Bij een daling geldt hetzelfde voor de cijfers zonder het minteken. -/
@[artikel "1:402a" 4]
def art1_402a_tienden (honderdsten : Int) : Int := honderdsten.sign * ((honderdsten.natAbs + 4) / 10 : Nat)

/-- **2,25 procent wordt 2,2 en 2,26 wordt 2,3**: gewoon afronden zou van 2,25 ook 2,3 maken. -/
theorem art1_402a_afronding : art1_402a_tienden 225 = 22 ∧ art1_402a_tienden 226 = 23 ∧ art1_402a_tienden (-126) = -13 := by decide

/-- De factor van een wijziging in duizendsten (1062 is plus 6,2 procent), met het afgeronde percentage. -/
@[artikel "1:402a" 1, artikel "1:402a" 4]
def art1_402a_factor (vorigJaar ditJaar : Nat) : Nat := (1000 + art1_402a_tienden (art1_402a_verschil vorigJaar ditJaar)).toNat

/-- **Stijgt het indexcijfer van 1200 naar 1227, dan stijgt de alimentatie met 2,2 procent**; daalt het, dan daalt zij. -/
theorem art1_402a_index : art1_402a_factor 1200 1227 = 1022 ∧ art1_402a_factor 1000 990 = 990 ∧ art1_402a_factor 1000 1000 = 1000 := by decide

/-- Een wijziging van rechtswege: het indexcijfer per 30 september van `jaar`, met haar factor in duizendsten. -/
@[artikel "1:402a" 1, artikel "1:402a" 2]
structure Loonindexering where
  jaar : Nat
  factor : Nat
  deriving DecidableEq, Repr

/-- Art. 1:402a lid 2: zij gaat in "op 1 januari volgende op" 30 september. De minister maakt het percentage bekend in de Staatscourant. -/
@[artikel "1:402a" 2]
def Loonindexering.ingang (l : Loonindexering) : Dag := Datum.nr ⟨l.jaar + 1, 1, 1⟩

/-- Art. 1:402a lid 5: in hoeverre de wijziging van rechtswege is uitgesloten: "geheel of voor een bepaalde tijdsduur". -/
@[artikel "1:402a" 5]
inductive Indexeringsuitsluiting where
  | geen
  | geheel
  /-- Tot en met deze dag. -/
  | totEnMet (dag : Dag)
  deriving DecidableEq, Repr

@[artikel "1:402a" 5]
def Indexeringsuitsluiting.geldtOp : Indexeringsuitsluiting → Dag → Bool
  | .geen, _ => false
  | .geheel, _ => true
  | .totEnMet d, op => decide (op ≤ d)

/-- Wat de uitspraak of de overeenkomst over de jaarlijkse wijziging bepaalt. -/
@[artikel "1:402a" 5]
structure Indexeringsafspraak where
  uitsluiting : Indexeringsuitsluiting := .geen
  /-- De eigen regeling (lid 5, tweede zin): vanaf welke dag het bedrag met welke factor wijzigt. Alleen "daarbij", dus samen met een uitsluiting. -/
  eigenRegeling : List (Dag × Nat) := []
  deriving DecidableEq, Repr

/-- De factoren die tussen de vaststelling en deze dag zijn ingegaan: die van de eigen regeling zolang de uitsluiting duurt, en die van rechtswege daarbuiten. -/
@[artikel "1:402a" 2, artikel "1:402a" 5, artikel "1:402a" 8]
def Indexeringsafspraak.factoren (a : Indexeringsafspraak) (wettelijk : List Loonindexering) (vastgesteld op : Dag) : List Nat :=
  let ingegaan (d : Dag) : Bool := decide (vastgesteld < d) && decide (d ≤ op)
  ((a.eigenRegeling.filter fun (d, _) => ingegaan d && a.uitsluiting.geldtOp d).map (·.2)) ++ ((wettelijk.filter fun l => ingegaan l.ingang && !a.uitsluiting.geldtOp l.ingang).map (·.factor))

/-- Art. 1:402a lid 1, 2 en 5: het bedrag op een dag, met de wijzigingen die dan zijn ingegaan. Lid 8: een oude titel wordt op die dag voor dit bedrag ten uitvoer gelegd. Na elke wijziging naar beneden afgerond op een eurocent; daarover
zegt de wet niets. -/
@[artikel "1:402a" 1, artikel "1:402a" 2, artikel "1:402a" 5, artikel "1:402a" 8]
def Indexeringsafspraak.bedragOp (a : Indexeringsafspraak) (bedrag : Nat) (wettelijk : List Loonindexering) (vastgesteld op : Dag) : Nat :=
  (a.factoren wettelijk vastgesteld op).foldl (fun b f => b * f / 1000) bedrag

/-- **€ 500 uit juni 2022 is in 2024 vanzelf € 549,05**, ook voor de deurwaarder met de oude titel. Is alleen het eerste jaar uitgesloten, dan is het € 531; is alles uitgesloten, dan € 500; met een eigen regeling van 2 procent per jaar
€ 520,20. Met plus 3,4 en plus 6,2 procent. -/
theorem art1_402a_vijfhonderd :
    let w : List Loonindexering := [⟨2022, 1034⟩, ⟨2023, 1062⟩]; let dag (j m : Nat) := Datum.nr ⟨j, m, 1⟩
    let b (a : Indexeringsafspraak) (op : Dag) := a.bedragOp 50000 w (dag 2022 6) op
    b {} (dag 2024 1) = 54905 ∧ b {} (dag 2023 12) = 51700 ∧ b {} (dag 2022 12) = 50000 ∧ b { uitsluiting := .totEnMet (Datum.nr ⟨2023, 12, 31⟩) } (dag 2024 1) = 53100 ∧
      b { uitsluiting := .geheel } (dag 2024 1) = 50000 ∧ b { uitsluiting := .geheel, eigenRegeling := [(dag 2023 1, 1020), (dag 2024 1, 1020)] } (dag 2024 1) = 52020 ∧
      b { eigenRegeling := [(dag 2023 1, 1020)] } (dag 2023 2) = 51700 := by decide +kernel

/-- **Een bedrag dat op 1 januari zelf is vastgesteld, stijgt die dag niet mee; een dag eerder vastgesteld wel.** Is de wijziging uitgesloten tot en met 1 januari, dan gaat die van 1 januari niet door; is zij uitgesloten tot en met 31 december, dan gaat die wel door. -/
theorem art1_402a_opDeDag :
    let w : List Loonindexering := [⟨2022, 1034⟩]; let nieuwjaar := Datum.nr ⟨2023, 1, 1⟩
    let b (a : Indexeringsafspraak) (vastgesteld : Dag) := a.bedragOp 50000 w vastgesteld (nieuwjaar + 30)
    b {} nieuwjaar = 50000 ∧ b {} (nieuwjaar - 1) = 51700 ∧ b { uitsluiting := .totEnMet nieuwjaar } (nieuwjaar - 1) = 50000 ∧ b { uitsluiting := .totEnMet (nieuwjaar - 1) } (nieuwjaar - 1) = 51700 := by decide +kernel

/-- Art. 1:402a lid 6: "bij de uitspraak, waarbij de tweede zin van het vorige lid toepassing heeft gevonden, en ook nadien," kan de rechter bepalen hoe en wanneer de plichtige gegevens verschaft, op verzoek van de plichtige of de gerechtigde. `bijUitspraak`: de eigen regeling
staat in een uitspraak; spraken partijen haar zelf af, dan geeft het lid de rechter die bevoegdheid niet. -/
@[artikel "1:402a" 6]
def Indexeringsafspraak.gegevensregelingMogelijk (a : Indexeringsafspraak) (bijUitspraak verzoekVanPlichtigeOfGerechtigde : Bool) : Bool :=
  bijUitspraak && !a.eigenRegeling.isEmpty && a.uitsluiting != .geen && verzoekVanPlichtigeOfGerechtigde

/-- Art. 1:402a lid 7: de rechter kan een uitsluiting intrekken. Is er geen eigen regeling, dan alleen "in de gevallen bedoeld in artikel 401" (`Onderhoudsvaststelling.wijzigbaar`). -/
@[artikel "1:402a" 7]
def Indexeringsafspraak.intrekbaar (a : Indexeringsafspraak) (o : Onderhoudsvaststelling) (f : Wijzigingsfeiten) : Bool :=
  a.uitsluiting != .geen && (!a.eigenRegeling.isEmpty || o.wijzigbaar f)

/-- **Wie de indexering zonder eigen regeling uitsloot, komt daar zonder grond van art. 1:401 niet op terug; met een eigen regeling kan dat wel**, en alleen dan kan de rechter ook gegevens laten verstrekken, als de eigen regeling uit een uitspraak komt en niet uit een convenant. -/
theorem art1_402a_intrekken (r : Dag × Nat) :
    let zonder : Indexeringsafspraak := { uitsluiting := .geheel }; let met : Indexeringsafspraak := { uitsluiting := .geheel, eigenRegeling := [r] }
    zonder.intrekbaar .uitspraak {} = false ∧ zonder.intrekbaar .uitspraak { omstandigheden := .gewijzigd } = true ∧ met.intrekbaar .uitspraak {} = true ∧
      zonder.gegevensregelingMogelijk true true = false ∧ met.gegevensregelingMogelijk true true = true ∧ met.gegevensregelingMogelijk true false = false ∧ met.gegevensregelingMogelijk false true = false := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Art. 1:403: over tijd die bij het verzoek al meer dan vijf jaar voorbij was, is niets verschuldigd. -/
@[artikel "1:403"]
def art1_403_verschuldigd (tijdvak verzoek : Dag) : Bool := decide (verzoek ≤ Kalender.jarenLater tijdvak 5)

/-- **Wie zes jaar wacht, krijgt over het eerste jaar niets meer.** -/
theorem art1_403_vijfJaar : (let v := Datum.nr ⟨2024, 2, 9⟩
    art1_403_verschuldigd (Datum.nr ⟨2018, 2, 9⟩) v = false ∧ art1_403_verschuldigd (Datum.nr ⟨2019, 2, 8⟩) v = false ∧ art1_403_verschuldigd (Datum.nr ⟨2019, 2, 9⟩) v = true) := by decide +kernel

/-! ## Kinderalimentatie en inning (art. 1:208 en 1:404–1:408) -/

/-- Waarin een ouder voor zijn kind bijdraagt. -/
@[artikel "1:208", artikel "1:395a" 1, artikel "1:404" 1]
inductive Kinderbijdrage where
  /-- Art. 1:404: voor een minderjarig kind. -/
  | verzorgingEnOpvoeding
  /-- Art. 1:395a: voor een meerderjarig kind tot 21 jaar. -/
  | levensonderhoudEnStudie
  deriving DecidableEq, Repr

/-- Art. 1:208: "Bij de uitspraak waarbij het ouderschap wordt vastgesteld", kan de rechter "op een daartoe strekkend verzoek" (`verzocht`) meteen een bijdrage toekennen. Welke, hangt af van de leeftijd van het kind bij de uitspraak:
als ouder is hij tot 21 jaar plichtig, ook als het kind niet behoeftig is. Een overleden ouder is niet plichtig, al kan zijn ouderschap nog worden vastgesteld (art. 1:207 lid 1), en voor een overleden kind valt niets bij te dragen. Gekozen lezing: de toestand op de dag van de uitspraak telt. Andere lezing: de rechter kan ook
een bijdrage toekennen over de tijd voor het overlijden of de 21ste verjaardag, want de vaststelling werkt terug tot de geboorte (art. 1:207 lid 5) en hij kiest zelf de ingangsdag (art. 1:402 lid 1). -/
@[artikel "1:208"]
def Vaststellingsverzoek.bijdrage (v : Vaststellingsverzoek) (verzocht : Bool) : Option Kinderbijdrage :=
  if !(v.toewijsbaar && verzocht && v.kindOverleden.all (v.uitspraak.nr < ·.nr) && v.ouderOverleden.all (v.uitspraak.nr < ·.nr)) then none
  else if art1_233_minderjarig v.geboren v.uitspraak then some .verzorgingEnOpvoeding
  else if Onderhoudsband.ouder.plichtig (v.geboren.volleJaren v.uitspraak) false then some .levensonderhoudEnStudie else none

/-- **Wijst de rechter de vaststelling af, dan is er ook geen bijdrage.** Bij toewijzing krijgt een kind van zeventien verzorging en opvoeding, een van twintig levensonderhoud en studie, en een van 21 niets. Is de vader al overleden, dan wordt hij wel vader, maar betaalt hij niets. -/
theorem art1_208_welke :
    let v (geboren : Datum) : Vaststellingsverzoek := { door := .kind, grond := some .verwekker, ouderGeboren := ⟨1975, 1, 1⟩, geboren := geboren, verzoek := ⟨2024, 2, 9⟩ }
    (v ⟨2006, 2, 10⟩).bijdrage true = some .verzorgingEnOpvoeding ∧ (v ⟨2006, 2, 9⟩).bijdrage true = some .levensonderhoudEnStudie ∧ (v ⟨2003, 2, 10⟩).bijdrage true = some .levensonderhoudEnStudie ∧
      (v ⟨2003, 2, 9⟩).bijdrage true = none ∧ (v ⟨2006, 2, 10⟩).bijdrage false = none ∧ { v ⟨2006, 2, 10⟩ with aantalOuders := 2 }.bijdrage true = none ∧
      { v ⟨2015, 1, 1⟩ with ouderOverleden := some ⟨2020, 1, 1⟩ }.toewijsbaar = true ∧ { v ⟨2015, 1, 1⟩ with ouderOverleden := some ⟨2020, 1, 1⟩ }.bijdrage true = none ∧
      { v ⟨2003, 6, 1⟩ with uitspraak := ⟨2024, 6, 1⟩ }.bijdrage true = none := by decide +kernel

/-- **Of het kind of de ouder na de uitspraak overlijdt, verandert niets aan de bijdrage die daar is toegekend; overlijdt een van beiden ervoor, dan is er geen bijdrage**, al wordt het ouderschap wel vastgesteld. Uitspraak op 20 februari 2024. -/
theorem art1_208_overleden :
    let v (kind ouder : Option Datum) : Vaststellingsverzoek :=
      { door := .kind, grond := some .verwekker, ouderGeboren := ⟨1975, 1, 1⟩, geboren := ⟨2015, 1, 1⟩, verzoek := ⟨2024, 2, 1⟩, uitspraak := ⟨2024, 2, 20⟩, kindOverleden := kind, ouderOverleden := ouder }
    (v (some ⟨2024, 3, 1⟩) none).bijdrage true = some .verzorgingEnOpvoeding ∧ (v none (some ⟨2024, 3, 1⟩)).bijdrage true = some .verzorgingEnOpvoeding ∧ (v (some ⟨2024, 2, 10⟩) none).toewijsbaar = true ∧
      (v (some ⟨2024, 2, 10⟩) none).bijdrage true = none ∧ (v (some ⟨2024, 2, 20⟩) none).bijdrage true = none ∧ (v none (some ⟨2024, 2, 10⟩)).bijdrage true = none := by decide +kernel

/-- **Overlijdt de vader op de dag van de uitspraak, dan wordt hij wel vader maar betaalt hij niets**, net als bij een kind dat die dag overlijdt. -/
theorem art1_208_sterfdag :
    let v : Vaststellingsverzoek := { door := .kind, grond := some .verwekker, ouderGeboren := ⟨1975, 1, 1⟩, geboren := ⟨2015, 1, 1⟩, verzoek := ⟨2024, 2, 1⟩, uitspraak := ⟨2024, 2, 20⟩ }
    { v with ouderOverleden := some v.uitspraak }.toewijsbaar = true ∧ { v with ouderOverleden := some v.uitspraak }.bijdrage true = none ∧ { v with kindOverleden := some v.uitspraak }.bijdrage true = none := by decide +kernel

/-- Art. 1:406: de rechtbank bepaalt op verzoek van de andere ouder of de voogd wat een ouder of stiefouder betaalt: als hij zijn plicht "niet of niet behoorlijk" nakomt (lid 1), of "reeds" zonder dat, gelijktijdig met een beslissing
van de rechtbank over het gezag (lid 2). -/
@[artikel "1:406" 1, artikel "1:406" 2]
def art1_406_bepalen (komtTekort beslistOverGezag verzoekAndereOuderOfVoogd : Bool) : Bool := verzoekAndereOuderOfVoogd && (komtTekort || beslistOverGezag)

/-- **Beslist de rechtbank over het gezag, dan hoeft de andere ouder niet te wachten tot er niet wordt betaald.** -/
theorem art1_406_reeds : art1_406_bepalen false true true = true ∧ art1_406_bepalen false false true = false ∧ art1_406_bepalen true false true = true ∧ art1_406_bepalen true true false = false := by decide

/-- Wie bij art. 1:407 om wijziging vraagt. -/
@[artikel "1:407"]
inductive Wijzigingsvrager where
  /-- "Een ouder": ook de ouder die zelf betaalt. -/
  | ouder
  | voogd
  deriving DecidableEq, Repr

/-- Art. 1:407: bij een uitspraak over het gezag "na ontbinding van het huwelijk na scheiding van tafel en bed" kan de rechtbank een eerder bepaalde kinderbijdrage wijzigen, op verzoek van een ouder. Of iemand tekortkwam, telt niet. -/
@[artikel "1:407"]
def art1_407_wijzigen (gezagsuitspraakNaOntbinding eerderBepaaldeUitkering : Bool) (door : Wijzigingsvrager) : Bool := gezagsuitspraakNaOntbinding && eerderBepaaldeUitkering && door == .ouder

/-- **Een ouder die altijd heeft betaald, kan bij de nieuwe gezagsuitspraak om een ander bedrag vragen**; voor een voogd geldt art. 1:407 niet, en zonder eerder bedrag valt er niets te wijzigen. -/
theorem art1_407_ouder : art1_407_wijzigen true true .ouder = true ∧ art1_407_wijzigen true true .voogd = false ∧ art1_407_wijzigen true false .ouder = false ∧ art1_407_wijzigen false true .ouder = false ∧
    art1_406_bepalen false true false = false := by decide

/-- Art. 1:406a: een verzoek op grond van art. 1:394 kan voor een minderjarig kind worden gedaan door "hem die het gezag over het kind heeft", zonder de machtiging die art. 1:349 anders vraagt. -/
@[artikel "1:406a"]
def art1_406a_ontvankelijk (heeftGezag : Bool) : Bool := heeftGezag && art1_349_ontvankelijk false true

/-- **Voor kinderalimentatie van een verwekker heeft de voogd geen machtiging nodig, voor andere procedures wel** (art. 1:406a tegenover 1:349). Wie geen gezag heeft, kan het verzoek niet namens het kind doen. -/
@[artikel "1:406a"]
theorem art1_406a_vrij : art1_406a_ontvankelijk true = true ∧ art1_406a_ontvankelijk false = false ∧ art1_349_ontvankelijk false false = false := by decide

/-- Art. 1:408 lid 1: aan wie wordt betaald. -/
@[artikel "1:408" 1]
inductive Betaaladres where
  | verzorgendeOuderOfVoogd
  | kindZelf
  deriving DecidableEq, Repr

/-- Art. 1:408 lid 1: een uitkering voor een kind waarvan het bedrag "in een rechterlijke beslissing" is vastgelegd, ook in een voorlopige voorziening, gaat voor een minderjarige naar de ouder die hem verzorgt of de voogd, en anders naar het
kind zelf. `none`: niet door de rechter vastgelegd, dan zegt dit lid niets. -/
@[artikel "1:408" 1]
def art1_408_betalenAan (doorRechterVastgelegd kindMinderjarig : Bool) : Option Betaaladres :=
  if doorRechterVastgelegd then some (if kindMinderjarig then .verzorgendeOuderOfVoogd else .kindZelf) else none

/-- **Op zijn achttiende verjaardag krijgt het kind het geld zelf**, als de rechter het bedrag heeft vastgelegd. -/
theorem art1_408_achttien (m : Bool) : art1_408_betalenAan true false = some .kindZelf ∧ art1_408_betalenAan true true = some .verzorgendeOuderOfVoogd ∧ art1_408_betalenAan false m = none := ⟨rfl, rfl, rfl⟩

/-- Een verzoek aan het Landelijk Bureau Inning Onderhoudsbijdragen (LBIO). -/
@[artikel "1:408" 2, artikel "1:408" 4]
structure Inningsverzoek where
  verzoek : Dag
  doorGerechtigde : Bool := true
  /-- De dag van een aannemelijk gemaakte tekortkoming. -/
  achterstandOp : Option Dag := none
  /-- Lid 2, tweede zin: de gerechtigde heeft de executoriale titel aan het LBIO in handen gesteld. -/
  titelOverhandigd : Bool := true
  deriving DecidableEq, Repr

/-- Art. 1:408 lid 2 en 4: op verzoek van de gerechtigde alleen bij een tekortkoming in de zes maanden ervoor, teruggerekend vanaf het verzoek (gekozen lezing, zoals bij art. 1:28a); op verzoek van de plichtige of samen altijd. -/
@[artikel "1:408" 2, artikel "1:408" 4]
def Inningsverzoek.inbehandeling (i : Inningsverzoek) : Bool :=
  !i.doorGerechtigde || i.achterstandOp.any fun a => decide (a ≤ i.verzoek) && decide (Kalender.maandenEerder i.verzoek 6 ≤ a)

/-- Lid 2, derde zin: de overhandiging van de titel "machtigt het Bureau tot het doen van de invordering, zo nodig door middel van executie". Zonder titel int het niet. Vanaf welke dag, zegt lid 5 (`Kostenbrief.bevoegdOp`). -/
@[artikel "1:408" 2]
def Inningsverzoek.magInvorderen (i : Inningsverzoek) : Bool := i.inbehandeling && i.titelOverhandigd

/-- Lid 4, slot: int het LBIO deze post? Bij een verzoek van de gerechtigde alleen wat hoogstens zes maanden voor het verzoek verschuldigd werd. -/
@[artikel "1:408" 2, artikel "1:408" 4]
def Inningsverzoek.intPost (i : Inningsverzoek) (verschuldigdOp : Dag) : Bool := i.magInvorderen && (!i.doorGerechtigde || decide (Kalender.maandenEerder i.verzoek 6 ≤ verschuldigdOp))

/-- **Zonder titel, of zonder aannemelijke achterstand, int het LBIO niets**, ook niet wat gisteren verschuldigd werd. -/
theorem art1_408_zonderTitel (i : Inningsverzoek) (d : Dag) (h : i.titelOverhandigd = false ∨ i.doorGerechtigde = true ∧ i.achterstandOp = none) : i.intPost d = false := by
  rcases h with h | ⟨h, k⟩ <;> simp [Inningsverzoek.intPost, Inningsverzoek.magInvorderen, Inningsverzoek.inbehandeling, *]

/-- **Wie een jaar wacht met het LBIO, moet de eerste maanden zelf innen.** Een post van februari 2023 valt buiten een verzoek van februari 2024, een post van september niet. -/
theorem art1_408_wachten :
    let i : Inningsverzoek := { verzoek := Datum.nr ⟨2024, 2, 9⟩, achterstandOp := some (Datum.nr ⟨2024, 2, 1⟩) }
    i.inbehandeling = true ∧ i.intPost (Datum.nr ⟨2023, 2, 15⟩) = false ∧ i.intPost (Datum.nr ⟨2023, 9, 1⟩) = true := by decide +kernel

/-- **Het LBIO kijkt precies zes maanden terug vanaf het verzoek van de gerechtigde**, zowel voor de tekortkoming als voor wat het int (lid 4). Een tekortkoming van na het verzoek telt niet. Verzoek op 9 februari 2024; bij een verzoek op 31 augustus telt 29 februari nog mee. -/
theorem art1_408_zesMaanden :
    let i (a : Datum) : Inningsverzoek := { verzoek := Datum.nr ⟨2024, 2, 9⟩, achterstandOp := some a.nr }
    [(⟨2023, 8, 8⟩ : Datum), ⟨2023, 8, 9⟩, ⟨2024, 2, 9⟩, ⟨2024, 2, 10⟩].map (fun a => (i a).inbehandeling) = [false, true, true, false] ∧
      (i ⟨2024, 2, 1⟩).intPost (Datum.nr ⟨2023, 8, 8⟩) = false ∧ (i ⟨2024, 2, 1⟩).intPost (Datum.nr ⟨2023, 8, 9⟩) = true ∧
      (let aug (a : Datum) : Inningsverzoek := { i a with verzoek := Datum.nr ⟨2024, 8, 31⟩ }
       [(⟨2024, 2, 28⟩ : Datum), ⟨2024, 2, 29⟩].map (fun a => ((aug a).inbehandeling, (aug ⟨2024, 8, 1⟩).intPost a.nr)) = [(false, false), (true, true)]) := by decide +kernel

/-- De brief waarmee het LBIO inning met verhaal van kosten aankondigt. -/
@[artikel "1:408" 5]
structure Kostenbrief where
  verzonden : Dag
  metBerichtVanOntvangst : Bool := true
  noemtReden : Bool := true
  /-- "Het bedrag inclusief de kosten van invordering". -/
  noemtBedragMetKosten : Bool := true
  deriving DecidableEq, Repr

/-- Lid 5, tweede zin: het LBIO wordt "bevoegd tot invordering over te gaan op de veertiende dag na de verzending van de brief". -/
@[artikel "1:408" 5]
def Kostenbrief.bevoegdVanaf (b : Kostenbrief) : Dag := b.verzonden + 14

/-- Lid 5: mag het LBIO op deze dag innen? Alleen na een brief die aan alle eisen voldoet. -/
@[artikel "1:408" 5]
def Kostenbrief.bevoegdOp (b : Kostenbrief) (op : Dag) : Bool := b.metBerichtVanOntvangst && b.noemtReden && b.noemtBedragMetKosten && decide (b.bevoegdVanaf ≤ op)

/-- Lid 3 en 8: het bedrag dat het LBIO op deze dag kan innen en executeren. De kosten komen erbij "door wijziging van het bedrag", volgens een algemene maatregel van bestuur (niet in Lean; `kosten` is invoer), en de executie volgt dat gewijzigde
bedrag. Voor de veertiende dag na een volledige brief is het LBIO niet bevoegd en is het dus niets. Andere lezing: de brief is alleen nodig voor "invordering met verhaal van kosten" (eerste zin), zodat het bedrag zonder kosten meteen kan worden geïnd. -/
@[artikel "1:408" 3, artikel "1:408" 5, artikel "1:408" 8]
def art1_408_invorderbaar (bedrag kosten : Nat) (brief : Option Kostenbrief) (op : Dag) : Nat := if brief.any (·.bevoegdOp op) then bedrag + kosten else 0

/-- **Tot de veertiende dag na een volledige brief kan het LBIO niets innen, daarna het maandbedrag met de kosten.** -/
theorem art1_408_brief (b k d : Nat) :
    let brief : Kostenbrief := { verzonden := d }
    art1_408_invorderbaar b k (some brief) (d + 14) = b + k ∧ art1_408_invorderbaar b k (some brief) (d + 13) = 0 ∧ art1_408_invorderbaar b k (some { brief with noemtReden := false }) (d + 14) = 0 ∧
      art1_408_invorderbaar b k (some { brief with metBerichtVanOntvangst := false }) (d + 14) = 0 ∧ art1_408_invorderbaar b k (some { brief with noemtBedragMetKosten := false }) (d + 14) = 0 ∧
      art1_408_invorderbaar b k none (d + 14) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [art1_408_invorderbaar, Kostenbrief.bevoegdOp, Kostenbrief.bevoegdVanaf] <;> omega

/-- Lid 6: hoeveel maanden er regelmatig moet zijn betaald: een half jaar, telkens verdubbeld als een eerdere inning ook op verzoek van de gerechtigde was begonnen. -/
@[artikel "1:408" 6]
def art1_408_betaaltermijn (eerdereInningen : Nat) : Nat := 6 * 2 ^ eerdereInningen

/-- Na drie keer eerder inning zit de betaler vier jaar vast aan het LBIO. -/
example : art1_408_betaaltermijn 3 = 48 := by decide

/-- Lid 6: eindigt de inning die de gerechtigde vroeg? "Slechts" als lang genoeg regelmatig aan het LBIO is betaald én er niets meer openstaat van wat het volgens lid 4 int. `open`: per dag waarop iets verschuldigd werd, wat daarvan nog
openstaat. `none`: de plichtige of beiden vroegen om de inning, en dan zegt lid 6 niets. -/
@[artikel "1:408" 6]
def Inningsverzoek.eindigt (i : Inningsverzoek) (eerdereInningen maandenRegelmatigBetaald : Nat) (openPosten : List (Dag × Nat)) : Option Bool :=
  if i.doorGerechtigde then some (decide (art1_408_betaaltermijn eerdereInningen ≤ maandenRegelmatigBetaald) && openPosten.all fun (d, bedrag) => bedrag == 0 || !i.intPost d) else none

/-- **Een half jaar netjes betalen is niet genoeg zolang er nog achterstand openstaat**; een schuld die te oud is voor het LBIO, houdt de inning niet gaande. Bij een tweede inning is het een jaar. Vroeg de betaler zelf om de inning, dan geldt dat half jaar niet. -/
theorem art1_408_lid6_achterstand :
    let i : Inningsverzoek := { verzoek := Datum.nr ⟨2024, 2, 9⟩, achterstandOp := some (Datum.nr ⟨2024, 2, 1⟩) }
    let recent := Datum.nr ⟨2023, 12, 1⟩; let oud := Datum.nr ⟨2023, 2, 1⟩
    i.eindigt 0 6 [(recent, 90000)] = some false ∧ i.eindigt 0 6 [(recent, 0), (oud, 90000)] = some true ∧ i.eindigt 0 5 [] = some false ∧ i.eindigt 1 11 [] = some false ∧ i.eindigt 1 12 [] = some true ∧
      { i with doorGerechtigde := false }.eindigt 0 3 [] = none := by decide +kernel

/-- Lid 7: een inning die loopt als het kind meerderjarig wordt, gaat voor het kind door, "tenzij deze op zijn verzoek wordt beëindigd". -/
@[artikel "1:408" 7]
def art1_408_lid7_voortgezet (liepBijMeerderjarigheid kindVraagtBeeindiging : Bool) : Bool := liepBijMeerderjarigheid && !kindVraagtBeeindiging

/-- Het kind kan de inning laten stoppen; anders loopt zij vanzelf door. -/
theorem art1_408_lid7_kind (l k : Bool) : art1_408_lid7_voortgezet l k = true ↔ l = true ∧ k = false := by cases l <;> cases k <;> decide

/-- Waarvoor het LBIO int. -/
@[artikel "1:408" 9, artikel "1:408" 13]
inductive Inningssoort where
  /-- Lid 9: voor een kind, met de dag waarop het 21 wordt. -/
  | kind (eenentwintigOp : Dag)
  /-- Lid 13: voor een (gewezen) echtgenoot of partner, met de dag van het verzoek om invordering. -/
  | partner (verzoek : Dag)
  deriving DecidableEq, Repr

/-- Lid 9 en 13: het LBIO mag stoppen met wat het na tien jaar "nog niet" heeft geïnd: tien jaar nadat het kind 21 werd, of bij partneralimentatie tien jaar na het verzoek. -/
@[artikel "1:408" 9, artikel "1:408" 13]
def Inningssoort.magStoppen (s : Inningssoort) (verwezenlijkt : Bool) (op : Dag) : Bool :=
  !verwezenlijkt && decide (Kalender.jarenLater (match s with | .kind d => d | .partner d => d) 10 ≤ op)

/-- Lid 9, tweede zin: stopt het LBIO, dan stelt het de gerechtigde "hiervan schriftelijk op de hoogte". Handelde het goed? -/
@[artikel "1:408" 9, artikel "1:408" 13]
def Inningssoort.terechtGestopt (s : Inningssoort) (verwezenlijkt schriftelijkBericht : Bool) (op : Dag) : Bool := s.magStoppen verwezenlijkt op && schriftelijkBericht

/-- **Kinderalimentatie wordt geïnd tot het kind 31 is**, ook als het verzoek van veel eerder is; partneralimentatie tien jaar. Stopt het LBIO zonder schriftelijk bericht, dan doet het niet wat lid 9 vraagt; het bericht hoort bij het stoppen en is er geen voorwaarde voor. -/
theorem art1_408_lid9_tienJaar :
    let kind : Inningssoort := .kind (Datum.nr ⟨2014, 2, 9⟩); let partner : Inningssoort := .partner (Datum.nr ⟨2014, 2, 10⟩); let nu := Datum.nr ⟨2024, 2, 9⟩
    kind.magStoppen false nu = true ∧ kind.magStoppen false (nu - 1) = false ∧ kind.magStoppen true nu = false ∧ partner.magStoppen false nu = false ∧ partner.magStoppen false (nu + 1) = true ∧
      kind.terechtGestopt false false nu = false ∧ kind.terechtGestopt false true nu = true := by decide +kernel

/-- Lid 10: een betaling gaat eerst naar de kosten van lid 3, dan naar de verschenen rente, dan naar het onderhoud met de lopende rente (`onderhoudEnLopendeRente`). Wat er van elk wordt voldaan. -/
@[artikel "1:408" 10]
def art1_408_toerekenen (betaling kosten verschenenRente onderhoudEnLopendeRente : Nat) : Nat × Nat × Nat := art1_400_perRang betaling kosten verschenenRente onderhoudEnLopendeRente

/-- **Wie het maandbedrag betaalt maar niet de inningskosten, blijft achterstand houden**: de kosten gaan voor, dus van € 300 komt bij € 45 kosten € 255 bij het kind. -/
theorem art1_408_kostenEerst : art1_408_toerekenen 30000 4500 0 30000 = (4500, 0, 25500) := by decide

/-- Lid 11: het LBIO betaalt wat het voor een minderjarige int, uit aan de rechthebbende van lid 1: alles behalve de kosten. `none`: het kind is niet minderjarig, dan zegt lid 11 niets. -/
@[artikel "1:408" 11]
def art1_408_lid11_uitbetalen (kindMinderjarig : Bool) (betaling kosten verschenenRente onderhoudEnLopendeRente : Nat) : Option (Betaaladres × Nat) :=
  let t := art1_408_toerekenen betaling kosten verschenenRente onderhoudEnLopendeRente
  if kindMinderjarig then (art1_408_betalenAan true true).map (·, t.2.1 + t.2.2) else none

/-- **Van € 300 krijgt de verzorgende ouder € 255 als er € 45 aan kosten is.** -/
theorem art1_408_lid11_ouder : art1_408_lid11_uitbetalen true 30000 4500 0 30000 = some (.verzorgendeOuderOfVoogd, 25500) ∧ art1_408_lid11_uitbetalen true 30000 0 1000 40000 = some (.verzorgendeOuderOfVoogd, 30000) ∧
    art1_408_lid11_uitbetalen false 30000 0 0 30000 = none := by decide

/-- Lid 12: art. 1:243 lid 2 en 3 geldt overeenkomstig: is dit voor het LBIO kosteloos, zoals het dat voor de raad voor de kinderbescherming is? -/
@[artikel "1:408" 12, artikel "1:243" 2, artikel "1:243" 3]
def art1_408_lid12_kosteloos (k : Raadskosten) (terUitvoeringVanTaak : Bool) : Bool := k.kosteloos .raad terUitvoeringVanTaak

/-- **Het LBIO betaalt niets voor zijn verzoek aan de rechter en de stukken van de griffier, wel voor de deurwaarder en een advocaat.** Vraagt het iets buiten zijn taak, dan betaalt het ook de rechter. -/
theorem art1_408_lid12_kosten : [Raadskosten.behandelingVerzoek, .griffierstukken, .exploot, .advocaat].map (art1_408_lid12_kosteloos · true) = [true, true, false, false] ∧
    art1_408_lid12_kosteloos .behandelingVerzoek false = false := by decide

/-- Lid 12: art. 1:243 lid 4 geldt overeenkomstig: het LBIO procedeert in deze titel 17 zonder advocaat, behalve bij een vordering. -/
@[artikel "1:408" 12]
def art1_408_lid12_zonderAdvocaat (vordering : Bool) : Bool := art1_243_zonderAdvocaat 17 vordering

/-- Lid 13: welke leden van art. 1:408 ook gelden voor alimentatie die de rechter voor een echtgenoot of partner vaststelde: alle, "met uitzondering van de leden 1, 7 en 11". -/
@[artikel "1:408" 13]
def art1_408_voorPartner (lid : Nat) : Bool := decide (1 ≤ lid) && decide (lid ≤ 12) && !([1, 7, 11].contains lid)

/-- **Ook een ex kan het LBIO laten innen, en ook dan kan het bureau zonder advocaat verzoeken doen, maar niet dagvaarden.** De leden over het kind zelf gelden niet. -/
theorem art1_408_lid13_ex : [2, 3, 4, 5, 6, 8, 9, 10, 12].all art1_408_voorPartner = true ∧ [1, 7, 11, 13].any art1_408_voorPartner = false ∧
    art1_408_lid12_zonderAdvocaat false = true ∧ art1_408_lid12_zonderAdvocaat true = false := by decide

vereist WetboekVanBurgerlijkeRechtsvordering art "822" lid 1 voor art1_408_betalenAan omdat "art. 1:408 lid 1: de voorlopige voorziening"

end Wetgeving.BurgerlijkWetboek
