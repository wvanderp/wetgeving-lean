import Wetgeving.Rijk.BurgerlijkWetboek.Boek5.Oeverlijn
import Wetgeving.Rijk.BurgerlijkWetboek.Boek5.Vinderschap

/-!
# Burgerlijk Wetboek Boek 5, titel 4: naburige erven, hinder, water, bomen en grens (art. 5:37–5:49 en 5:59)

Bron: BWBR0005288, toestand 1 januari 2024. <https://wetten.overheid.nl/BWBR0005288/2024-01-01>

Vensters, overbouw, noodweg en het tijdelijk gebruik van andermans grond staan in `BouwenEnToegang.lean`; art. 5:48 (afsluiten) in `OnroerendeZaken.lean`. Afstanden en hoogten zijn hele centimeters, bedragen hele centen.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Hinder en water (art. 5:37–5:41) -/

/-- Waarmee een eigenaar zijn buren hindert (art. 5:37, 5:39 en 5:40). -/
@[artikel "5:37", artikel "5:39", artikel "5:40" 1]
inductive Hinderbron where
  /-- Art. 5:37: rumoer, trillingen, stank, rook, gassen, het onthouden van licht of lucht, het ontnemen van steun, en dergelijke. -/
  | uitstralingOfOntneming
  /-- Art. 5:39: de loop, hoeveelheid of hoedanigheid van stromend water of grondwater veranderen, of water in open gemeenschap gebruiken. -/
  | waterloopOfGrondwater
  /-- Art. 5:40 lid 1: water uit een aangrenzend openbaar of stromend water gebruiken, zoals voor bespoeling of vee. -/
  | aangrenzendWater
  deriving DecidableEq, Repr

/-- Art. 5:41: bij verordening kan van art. 5:39 en 5:40 lid 1 worden afgeweken, van art. 5:37 niet. -/
@[artikel "5:41"]
def Hinderbron.verordeningMagAfwijken : Hinderbron → Bool
  | .uitstralingOfOntneming => false
  | .waterloopOfGrondwater | .aangrenzendWater => true

/-- Art. 5:37, 5:39 en 5:40 lid 1: hinder is verboden "in een mate of op een wijze die volgens artikel 162 van Boek 6 onrechtmatig is". `verordening`: wat een afwijkende verordening over dit geval zegt (`true`: verboden). -/
@[artikel "5:37", artikel "5:39", artikel "5:40" 1, artikel "5:41"]
def Hinderbron.verboden (h : Hinderbron) (g : Gedraging) (verordening : Option Bool := none) : Bool :=
  if h.verordeningMagAfwijken then verordening.getD (art6_162_lid2_onrechtmatig g) else art6_162_lid2_onrechtmatig g

/-- **Een gemeente kan het onttrekken van grondwater toestaan, maar burengerucht niet.** Lawaai in strijd met wat hoort, blijft onrechtmatig, wat de verordening ook zegt. -/
theorem art5_41_lawaaiEnWater : let g : Gedraging := { strijdMetOngeschrevenRecht := true }
    Hinderbron.uitstralingOfOntneming.verboden g (some false) = true ∧ Hinderbron.waterloopOfGrondwater.verboden g (some false) = false ∧ Hinderbron.waterloopOfGrondwater.verboden g = true := by decide

/-- **Hinder zonder onrechtmatigheid moet de buurman verdragen**, uit welke bron ook, zolang geen verordening anders bepaalt. Bij water kan een verordening ook zulke hinder verbieden (art. 5:41), bij rumoer of stank wijkt zij niet van art. 5:37 af. -/
theorem art5_37_dulden (h : Hinderbron) (g : Gedraging) (v : Option Bool) (hg : art6_162_lid2_onrechtmatig g = false) : h.verboden g = false ∧ Hinderbron.uitstralingOfOntneming.verboden g v = false ∧ Hinderbron.waterloopOfGrondwater.verboden g (some true) = true := by
  cases h <;> simp [Hinderbron.verboden, Hinderbron.verordeningMagAfwijken, hg]

/-- Hoe water op een erf komt (art. 5:38, 5:52 en 5:53). -/
@[artikel "5:38", artikel "5:52" 1, artikel "5:52" 2, artikel "5:53"]
inductive Wateraanvoer where
  /-- Art. 5:38: van nature aflopend van een hoger erf. -/
  | vanNature
  /-- Art. 5:52 lid 1: van een dak of een andere afdekking op andermans erf. -/
  | dakOpBuurerf
  /-- Art. 5:52 lid 2: van een dak op de openbare weg. -/
  | dakOpOpenbareWeg
  /-- Art. 5:53: water of vuilnis in de goot van een ander erf. -/
  | inGootVanBuur
  deriving DecidableEq, Repr

/-- Art. 5:38, 5:41, 5:52 en 5:53: moet dit worden verdragen? `verordening`: een verordening (bij afwatering op de weg ook een wet) die er iets over zegt; `some false` verbiedt het. Voor art. 5:52 lid 1 en 5:53 is geen afwijking voorzien. -/
@[artikel "5:38", artikel "5:41", artikel "5:52" 1, artikel "5:52" 2, artikel "5:53"]
def Wateraanvoer.toegestaan (w : Wateraanvoer) (verordening : Option Bool := none) : Bool := match w with
  | .vanNature | .dakOpOpenbareWeg => verordening.getD true
  | .dakOpBuurerf | .inGootVanBuur => false

/-- **Regen die van de heuvel komt moet de onderbuurman ontvangen, regen van het dak niet.** -/
theorem art5_38_heuvelEnDak (v : Option Bool) : Wateraanvoer.vanNature.toegestaan = true ∧ Wateraanvoer.dakOpBuurerf.toegestaan v = false ∧ Wateraanvoer.inGootVanBuur.toegestaan v = false ∧
    Wateraanvoer.dakOpOpenbareWeg.toegestaan = true ∧ Wateraanvoer.dakOpOpenbareWeg.toegestaan (some false) = false := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Het water dat de eigenaar van een erf wil gebruiken (art. 5:40). -/
@[artikel "5:40" 1, artikel "5:40" 2]
structure Buurwater where
  grenstAanErf : Bool := true
  openbaar : Bool := false
  stromend : Bool := false
  /-- Lid 2: de functies die op grond van de Omgevingswet aan het water zijn toegekend, verzetten zich tegen dit gebruik. Telt alleen bij openbaar water. -/
  functiesVerzettenZich : Bool := false
  deriving DecidableEq, Repr

/-- Waarvoor hij het water gebruikt (art. 5:40 lid 1). -/
@[artikel "5:40" 1]
inductive Waterdoel where
  | bespoeling
  | drenkingVanVee
  /-- Iets anders; `dergelijk`: is het een "dergelijk doeleinde"? Dat is een oordeel. -/
  | ander (dergelijk : Bool)
  deriving DecidableEq, Repr

@[artikel "5:40" 1]
def Waterdoel.toegelaten : Waterdoel → Bool
  | .bespoeling | .drenkingVanVee => true
  | .ander dergelijk => dergelijk

/-- Art. 5:40 lid 1 en 2: geeft dit artikel de eigenaar van een erf het recht het water te gebruiken? `false` betekent dat hij aan art. 5:40 geen recht ontleent, niet dat het gebruik dus verboden is. Het erf moet aan openbaar of stromend water grenzen, het doel moet passen en het gebruik mag geen onrechtmatige hinder geven. Een verordening over dit gebruik (`verordening`; `true`: verboden) komt voor heel lid 1 in de plaats (art. 5:41), maar niet voor lid 2. -/
@[artikel "5:40" 1, artikel "5:40" 2, artikel "5:41"]
def art5_40_magGebruiken (w : Buurwater) (doel : Waterdoel) (g : Gedraging) (verordening : Option Bool := none) : Bool :=
  (verordening.isSome || (w.grenstAanErf && (w.openbaar || w.stromend) && doel.toegelaten)) && !Hinderbron.aangrenzendWater.verboden g verordening && !(w.openbaar && w.functiesVerzettenZich)

vereist Omgevingswet art "4.2" lid 1 voor art5_40_magGebruiken omdat "art. 5:40 lid 2: de functies die aan het water zijn toegekend"

/-- **Een verordening kan het drenken van vee toestaan, maar de functie van een openbaar water niet opzij zetten**: art. 5:41 noemt alleen lid 1. -/
theorem art5_40_functie (g : Gedraging) (d : Waterdoel) (v : Option Bool) : art5_40_magGebruiken { openbaar := true, functiesVerzettenZich := true } d g v = false ∧ art5_40_magGebruiken { openbaar := true } .drenkingVanVee g (some false) = true ∧
    art5_40_magGebruiken { stromend := true, functiesVerzettenZich := true } .drenkingVanVee {} = true ∧ art5_40_magGebruiken { stromend := true } .drenkingVanVee {} (some true) = false := by
  refine ⟨by simp [art5_40_magGebruiken], by simp [art5_40_magGebruiken, Hinderbron.verboden, Hinderbron.verordeningMagAfwijken], by decide, by decide⟩

/-- **De boer mag op grond van art. 5:40 zijn koeien uit de beek laten drinken; een fabriek die koelwater wil, kan zich daar niet op beroepen als dat geen dergelijk doel is**, ook niet als niemand er last van heeft. Of het op een andere grond mag, zegt het artikel niet. Voor een stilstaande plas van de buren, of een beek die niet aan zijn erf grenst, geeft het ook de boer geen recht, en evenmin voor gebruik met onrechtmatige hinder. -/
theorem art5_40_koelwater : let beek : Buurwater := { stromend := true }
    art5_40_magGebruiken beek .drenkingVanVee {} = true ∧ art5_40_magGebruiken beek .bespoeling {} = true ∧ art5_40_magGebruiken beek (.ander true) {} = true ∧ art5_40_magGebruiken beek (.ander false) {} = false ∧ art5_40_magGebruiken { openbaar := true } .bespoeling {} = true ∧
    art5_40_magGebruiken {} .drenkingVanVee {} = false ∧ art5_40_magGebruiken { beek with grenstAanErf := false } .drenkingVanVee {} = false ∧ art5_40_magGebruiken beek .drenkingVanVee { strijdMetOngeschrevenRecht := true } = false := by decide

/-! ## Bomen, heesters en heggen (art. 5:42–5:45) -/

/-- Een afsluiting tussen twee erven (art. 5:43). -/
@[artikel "5:43"]
structure Afsluiting where
  hoogte : Nat
  /-- Van steen, hout of een andere daartoe geschikte stof. -/
  geschikteStof : Bool := true
  ondoorzichtig : Bool := true
  deriving DecidableEq, Repr

/-- Art. 5:43: een muur is ondoorzichtig. Een houten schutting is er dus een, een gaashek niet. -/
@[artikel "5:43"]
def Afsluiting.muur (a : Afsluiting) : Bool := a.geschikteStof && a.ondoorzichtig

@[artikel "5:42" 1, artikel "5:42" 2]
inductive Beplantingssoort where
  | boom | heester | heg
  deriving DecidableEq, Repr

/-- Art. 5:42 lid 2: twee meter voor bomen, een halve meter voor heesters en heggen, of de kleinere afstand die een verordening of plaatselijke gewoonte toelaat. -/
@[artikel "5:42" 2]
def Beplantingssoort.afstand (s : Beplantingssoort) (kleinereToegelaten : Option Nat := none) : Nat :=
  let wet := match s with | .boom => 200 | .heester | .heg => 50
  kleinereToegelaten.elim wet (min wet)

/-- Een boom, heester of heg bij de grens (art. 5:42). -/
@[artikel "5:42" 1, artikel "5:42" 2, artikel "5:42" 3]
structure Grensbeplanting where
  soort : Beplantingssoort
  /-- Tot de grenslijn; bij een boom vanaf het midden van de voet. -/
  afstand : Nat
  hoogte : Nat
  toestemming : Bool := false
  /-- Het andere erf is een openbare weg of openbaar water. -/
  buurerfOpenbaar : Bool := false
  scheiding : Option Afsluiting := none
  kleinereToegelaten : Option Nat := none
  deriving DecidableEq, Repr

/-- Art. 5:42 lid 1 en 2: staat zij te dicht bij de grens? -/
@[artikel "5:42" 1, artikel "5:42" 2]
def Grensbeplanting.ongeoorloofd (b : Grensbeplanting) : Bool := decide (b.afstand < b.soort.afstand b.kleinereToegelaten) && !b.toestemming && !b.buurerfOpenbaar

/-- Art. 5:42 lid 3: de nabuur kan zich niet verzetten tegen wat niet boven de scheidsmuur uitkomt. -/
@[artikel "5:42" 3, artikel "5:43"]
def Grensbeplanting.nabuurKanVerzetten (b : Grensbeplanting) : Bool := b.ongeoorloofd && !b.scheiding.any fun a => a.muur && decide (b.hoogte ≤ a.hoogte)

/-- **Achter een schutting mag een struik tegen de grens staan, achter gaas niet.** Alleen iets ondoorzichtigs is een muur, en zodra de struik erbovenuit komt helpt ook de schutting niet meer. -/
theorem art5_42_schutting : let struik : Grensbeplanting := { soort := .heester, afstand := 10, hoogte := 150, scheiding := some { hoogte := 180 } }
    struik.nabuurKanVerzetten = false ∧ Grensbeplanting.nabuurKanVerzetten { struik with scheiding := some { hoogte := 180, ondoorzichtig := false } } = true ∧
    Grensbeplanting.nabuurKanVerzetten { struik with hoogte := 181 } = true ∧ Grensbeplanting.nabuurKanVerzetten { struik with afstand := 50, hoogte := 300 } = false := by decide

/-- **Precies twee meter is genoeg voor een boom, en een verordening kan de afstand alleen kleiner maken.** -/
theorem art5_42_tweeMeter (h n : Nat) : Grensbeplanting.ongeoorloofd { soort := .boom, afstand := 200, hoogte := h } = false ∧ Grensbeplanting.ongeoorloofd { soort := .boom, afstand := 199, hoogte := h } = true ∧
    Beplantingssoort.boom.afstand (some n) ≤ 200 ∧ Grensbeplanting.ongeoorloofd { soort := .boom, afstand := 100, hoogte := h, kleinereToegelaten := some 100 } = false := by
  refine ⟨rfl, rfl, Nat.min_le_left _ _, rfl⟩

/-- De vordering om een ongeoorloofde toestand op te heffen verjaart na twintig jaar (art. 3:306 en 3:314 lid 1). `sinds`: de dag vanaf wanneer opheffing kon worden gevorderd. -/
def opheffingVerjaard (sinds op : Dag) : Bool := isVerjaard (Vordering.algemeen sinds).laatsteDag op

/-- **Na twintig jaar mag de boom blijven staan.** Geplant op 8 februari 2004: tot en met 8 februari 2024 kan de buurman verwijdering vorderen. -/
theorem art5_42_verjaard : opheffingVerjaard (Datum.nr ⟨2004, 2, 8⟩) (Datum.nr ⟨2024, 2, 8⟩) = false ∧ opheffingVerjaard (Datum.nr ⟨2004, 2, 8⟩) (Datum.nr ⟨2024, 2, 9⟩) = true := by decide +kernel

/-- Art. 5:42 lid 4 en 5:50 lid 5: alleen schade van na het tijdstip waartegen tot opheffing is aangemaand wordt vergoed. `schade`: per dag een bedrag. Of de toestand ongeoorloofd is, beslissen `Grensbeplanting.vergoeding` en `Uitzicht.vergoeding`. -/
@[artikel "5:42" 4, artikel "5:50" 5]
def schadeNaAanmaning (schade : List (Dag × Nat)) (aangemaandTegen : Option Dag) : Nat := ((schade.filter fun s => aangemaandTegen.any (· < s.1)).map (·.2)).sum

/-- **Wie nooit klaagde, krijgt niets voor jaren schaduw.** Na een aanmaning tegen dag 10 telt alleen wat daarna kwam. -/
theorem art5_42_aanmaning (s : List (Dag × Nat)) : schadeNaAanmaning s none = 0 ∧ schadeNaAanmaning [(9, 100), (10, 200), (11, 400)] (some 10) = 400 := by
  refine ⟨by induction s <;> simp_all [schadeNaAanmaning], by decide⟩

/-- Art. 5:42 lid 4: de vergoeding "ter zake van een volgens dit artikel ongeoorloofde toestand". Leeskeuze: waartegen de nabuur zich volgens lid 3 niet kan verzetten, kan hij ook geen vergoeding vragen, want hij kan niet tot opheffing aanmanen. Andere lezing: ook achter de muur blijft de toestand van lid 1 ongeoorloofd. -/
@[artikel "5:42" 4]
def Grensbeplanting.vergoeding (b : Grensbeplanting) (schade : List (Dag × Nat)) (aangemaandTegen : Option Dag) : Nat := if b.nabuurKanVerzetten then schadeNaAanmaning schade aangemaandTegen else 0

/-- **Een boom op drie meter geeft geen recht op vergoeding volgens art. 5:42, hoe vaak de buurman ook aanmaant; op één meter wel**, voor de schade van na de aanmaning. -/
theorem art5_42_drieMeter (s : List (Dag × Nat)) (a : Option Dag) (h : Nat) : Grensbeplanting.vergoeding { soort := .boom, afstand := 300, hoogte := h } s a = 0 ∧ Grensbeplanting.vergoeding { soort := .boom, afstand := 100, hoogte := h } s a = schadeNaAanmaning s a ∧
    Grensbeplanting.vergoeding { soort := .heester, afstand := 10, hoogte := 150, scheiding := some { hoogte := 180 } } s a = 0 := ⟨rfl, rfl, rfl⟩

/-- Wat van het buurerf komt (art. 5:44). -/
@[artikel "5:44" 1, artikel "5:44" 2]
inductive Overgroei where
  /-- Lid 1; `aangemaandZonderGevolg`: de nabuur is aangemaand en liet het na. -/
  | overhangend (aangemaandZonderGevolg : Bool)
  /-- Lid 2. -/
  | doorgeschotenWortels
  deriving DecidableEq, Repr

/-- Art. 5:44: mag de eigenaar het zelf weghalen en houden? -/
@[artikel "5:44" 1, artikel "5:44" 2]
def Overgroei.magWeghalenEnHouden : Overgroei → Bool
  | .overhangend aangemaand => aangemaand
  | .doorgeschotenWortels => true

/-- Art. 5:45: van wie een vrucht is die van een boom van het ene erf op het andere valt: wie de vruchten van dat andere erf toekomen. -/
@[artikel "5:45"]
def art5_45_gevallenVrucht (eigenaarBuurerf : String) (genotsgerechtigdeBuurerf : Option String) : Option String := vruchtVan eigenaarBuurerf genotsgerechtigdeBuurerf true

/-- **De appel die over de schutting valt is van de buurman, de appel die nog aan de overhangende tak zit niet.** Plukken mag dus niet, en de tak afzagen pas na een aanmaning; een wortel mag meteen weg. Huurt iemand de tuin met de vruchten, dan
raapt hij. -/
theorem art5_45_appel (boom : String) : art5_45_gevallenVrucht "buurman" none = some "buurman" ∧ vruchtVan boom none false = none ∧ art5_45_gevallenVrucht "buurman" (some "pachter") = some "pachter" ∧
    (Overgroei.overhangend false).magWeghalenEnHouden = false ∧ Overgroei.doorgeschotenWortels.magWeghalenEnHouden = true := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-! ## De grens (art. 5:46, 5:47 en 5:49) -/

/-- Wat een eigenaar op de grens kan vorderen (art. 5:46 en 5:49). -/
@[artikel "5:46", artikel "5:49" 1]
inductive Grensvordering where
  /-- Art. 5:46: afpalingstekens stellen, of "de bestaande zo nodig" vernieuwen. `alAanwezig`: er staan al tekens op de grens; `vernieuwingNodig`: die zijn niet meer behoorlijk waarneembaar. -/
  | afpaling (alAanwezig vernieuwingNodig : Bool)
  /-- Art. 5:49: een scheidsmuur; `aaneengebouwd`: in een aaneengebouwd gedeelte van een gemeente. `eenErfOpenbaar`: een van de erven is een openbare weg of openbaar water. -/
  | scheidsmuur (aaneengebouwd eenErfOpenbaar : Bool)
  deriving DecidableEq, Repr

/-- Art. 5:46 en 5:49 lid 1 en 2: kan hij dit op elk moment vorderen? -/
@[artikel "5:46", artikel "5:49" 1, artikel "5:49" 2]
def Grensvordering.mogelijk : Grensvordering → Bool
  | .afpaling aanwezig nodig => !aanwezig || nodig
  | .scheidsmuur aaneen openbaar => aaneen && !openbaar

/-- Art. 5:46 en 5:49 lid 1: ieder draagt de helft van de kosten. -/
@[artikel "5:46", artikel "5:49" 1]
def Grensvordering.bijdragen (g : Grensvordering) (kosten : Nat) : List Nat := if g.mogelijk then gelijkeHelften kosten else []

/-- Art. 5:49 lid 1: de wijze van afscheiden is een scheidsmuur, tenzij een verordening of plaatselijke gewoonte een andere wijze geeft. -/
@[artikel "5:49" 1]
def art5_49_wijze (verordeningOfGewoonte : Option Afscheiding) : Afscheiding := verordeningOfGewoonte.getD (.muur false)

/-- Art. 5:49 lid 1: de hoogte. Een scheidsmuur is twee meter hoog, tenzij een verordening of plaatselijke gewoonte een andere hoogte geeft. Voor een andere wijze van afscheiden geeft de wet zelf geen hoogte (`none`). -/
@[artikel "5:49" 1]
def art5_49_hoogte (wijze : Afscheiding) (verordeningOfGewoonte : Option Nat) : Option Nat := match verordeningOfGewoonte, wijze with
  | some h, _ => some h
  | none, .muur _ => some 200
  | none, _ => none

/-- Art. 5:49: kan hij medewerking aan deze afscheiding vorderen? `hoogte`: de hoogte die hij verlangt; `none`: hij verlangt geen bepaalde hoogte. Leeskeuze: regelt een verordening of gewoonte de wijze of hoogte anders, dan kan hij de afscheiding vorderen zoals die haar geeft; de tweede zin spreekt ook van "de kosten van de afscheiding", niet van de muur. Andere lezing: dan vervalt de vordering in zoverre. In beide lezingen kan hij geen muur van twee meter eisen. -/
@[artikel "5:49" 1, artikel "5:49" 2]
def art5_49_kanEisen (g : Grensvordering) (gewenst : Afscheiding) (hoogte : Option Nat) (wijzeRegel : Option Afscheiding) (hoogteRegel : Option Nat) : Bool := match g with
  | .afpaling .. => false
  | .scheidsmuur .. => g.mogelijk && gewenst == art5_49_wijze wijzeRegel && hoogte.all (some · == art5_49_hoogte gewenst hoogteRegel)

/-- **Schrijft de gemeente heggen voor, dan kan de buurman geen muur eisen.** Een heg van twee meter kan hij ook niet eisen: die hoogte geeft de wet alleen voor de scheidsmuur, dus voor een heg moet de verordening haar noemen. Zonder regels kan hij juist alleen een muur van twee meter eisen, en geen hogere. Buiten een aaneengebouwd gedeelte, of naast een openbare weg, kan hij niets eisen. -/
theorem art5_49_heg : let stad := art5_49_kanEisen (.scheidsmuur true false)
    stad (.muur false) (some 200) (some .heg) none = false ∧ stad .heg none (some .heg) none = true ∧ stad .heg (some 200) (some .heg) none = false ∧ stad .greppel (some 200) (some .greppel) none = false ∧ stad .heg (some 120) (some .heg) (some 120) = true ∧
    stad (.muur false) (some 200) none none = true ∧ stad .heg none none none = false ∧ stad (.muur false) (some 250) none none = false ∧ stad (.muur false) (some 150) none (some 150) = true ∧ stad (.muur false) (some 200) none (some 150) = false ∧
    art5_49_kanEisen (.scheidsmuur false false) (.muur false) (some 200) none none = false ∧ art5_49_kanEisen (.scheidsmuur true true) (.muur false) (some 200) none none = false := by decide

/-- **Wie alleen mag laten afpalen, kan geen muur of heg eisen**, wat de gemeente ook voorschrijft: art. 5:46 geeft recht op afpalingstekens, en alleen art. 5:49 op een afscheiding. -/
theorem art5_46_geenMuur (a n : Bool) (w : Afscheiding) (h hr : Option Nat) (wr : Option Afscheiding) : art5_49_kanEisen (.afpaling a n) w h wr hr = false ∧ (Grensvordering.afpaling false n).mogelijk = true := ⟨rfl, rfl⟩

/-- **Staan er al goede grenspalen, dan hoeft de buurman niet mee te betalen aan nieuwe.** Zijn zij vergaan of staan er geen, dan betaalt ieder de helft. -/
theorem art5_46_zoNodig (k : Nat) (b : Bool) : (Grensvordering.afpaling true false).mogelijk = false ∧ (Grensvordering.afpaling true false).bijdragen k = [] ∧ (Grensvordering.afpaling true true).bijdragen k = gelijkeHelften k ∧
    (Grensvordering.afpaling false b).bijdragen k = gelijkeHelften k := ⟨rfl, rfl, rfl, rfl⟩

/-- **In de stad betaalt de buurman mee aan de schutting, op het platteland niet.** Afpalen kan overal. De muur van twee meter houdt een struik van twee meter uit het zicht van art. 5:42. -/
theorem art5_49_stadEnLand (k : Nat) : (Grensvordering.scheidsmuur true false).bijdragen 100000 = [50000, 50000] ∧ (Grensvordering.scheidsmuur false false).bijdragen k = [] ∧
    (Grensvordering.scheidsmuur true true).bijdragen k = [] ∧ (Grensvordering.afpaling false true).bijdragen 100000 = [50000, 50000] ∧
    Grensbeplanting.nabuurKanVerzetten { soort := .heester, afstand := 0, hoogte := 200, scheiding := (art5_49_hoogte (art5_49_wijze none) none).map ({ hoogte := · }) } = false := by
  refine ⟨by decide, rfl, rfl, by decide, by decide⟩

/-- Art. 5:47 lid 2: bij onzekerheid waar de grens ligt, geldt het vermoeden dat de bezitter eigenaar is (art. 3:119) niet. -/
@[artikel "5:47" 2]
def art5_47_vermoedRechthebbende (grensOnzeker : Bool) (grond : Goed) (wederpartijRechthebbendeOp verkrijgingBezitterOp : Option Dag) : Bool :=
  !grensOnzeker && art3_119_vermoedRechthebbende grond wederpartijRechthebbendeOp verkrijgingBezitterOp

/-- Art. 5:47 lid 1: kan hij vorderen dat de rechter de grens bepaalt? Dat kan "ieder der eigenaars" van de twee erven, "te allen tijde": hoelang de grens al onzeker is, doet er niet toe. Daarom doen de twee dagen in de uitkomst niet mee; dat is de lezing van die woorden, geen gevolg van de verjaringsregels van Boek 3. -/
@[artikel "5:47" 1]
def art5_47_kanVorderen (grensOnzeker eigenaarVanEenVanDeErven : Bool) (_onzekerSinds _op : Dag) : Bool := grensOnzeker && eigenaarVanEenVanDeErven

/-- **Ook na twintig jaar onzekerheid kan een eigenaar vorderen dat de rechter de grens bepaalt; een boom laten weghalen kan dan niet meer** (art. 3:306). Het eerste volgt rechtstreeks uit "te allen tijde" en is zo in de regel opgenomen. Een huurder kan haar niet instellen, en bij een zekere grens valt er niets te bepalen. -/
theorem art5_47_altijd (s op : Dag) (b : Bool) : art5_47_kanVorderen true true s op = true ∧ art5_47_kanVorderen true false s op = false ∧ art5_47_kanVorderen false b s op = false ∧
    opheffingVerjaard (Datum.nr ⟨2004, 2, 8⟩) (Datum.nr ⟨2024, 2, 9⟩) = true := ⟨rfl, rfl, rfl, art5_42_verjaard.2⟩

@[artikel "5:47" 3]
inductive Grenspartij where
  | eerste | tweede
  deriving DecidableEq, Repr

/-- Wat de rechter bepaalt over het onzekere gebied (art. 5:47 lid 3). -/
@[artikel "5:47" 3]
structure Grensbepaling where
  aanEerste : Nat
  aanTweede : Nat
  /-- "al dan niet met toekenning van een schadevergoeding aan een der partijen": aan wie, en hoeveel. -/
  schadevergoeding : Option (Grenspartij × Nat) := none
  deriving DecidableEq, Repr

/-- Art. 5:47 lid 1 en 3: is de grens onzeker, dan verdeelt de rechter het gebied: in gelijke of ongelijke delen, of helemaal aan één partij. `aanEerste`: wat hij aan de eerste toewijst; `vergoeding`: de schadevergoeding die hij erbij kan toekennen. `none`: de grens is niet onzeker of er wordt meer
toegewezen dan er is. -/
@[artikel "5:47" 1, artikel "5:47" 3]
def art5_47_verdeling (grensOnzeker : Bool) (gebied aanEerste : Nat) (vergoeding : Option (Grenspartij × Nat) := none) : Option Grensbepaling :=
  if grensOnzeker && decide (aanEerste ≤ gebied) then some ⟨aanEerste, gebied - aanEerste, vergoeding⟩ else none

/-- **Wie de betwiste strook gebruikt, staat er bij de rechter niet beter voor.** Gewoon wordt een bezitter vermoed eigenaar te zijn, hier niet; en de rechter mag hem niets geven, mits de hele strook wordt verdeeld. -/
theorem art5_47_strook (w i : Option Dag) (gebied a : Nat) (v : Option (Grenspartij × Nat)) (x : Grensbepaling) (h : art5_47_verdeling true gebied a v = some x) :
    art5_47_vermoedRechthebbende true voorbeeldGrond w i = false ∧ art3_119_vermoedRechthebbende voorbeeldGrond none none = true ∧ x.aanEerste + x.aanTweede = gebied ∧ art5_47_verdeling true gebied 0 = some ⟨0, gebied, none⟩ := by
  refine ⟨rfl, rfl, ?_, by simp [art5_47_verdeling]⟩
  simp only [art5_47_verdeling, Bool.true_and, decide_eq_true_eq] at h
  split at h <;> simp_all
  subst h; simp; omega

/-- **Wie de hele strook verliest, kan daarvoor geld krijgen**, maar de rechter mag dat ook laten. Is de grens niet onzeker, dan verdeelt hij niets en kent hij hier ook niets toe. -/
theorem art5_47_vergoeding (gebied n : Nat) (v : Option (Grenspartij × Nat)) : art5_47_verdeling true gebied gebied (some (.tweede, n)) = some ⟨gebied, 0, some (.tweede, n)⟩ ∧ art5_47_verdeling true gebied gebied = some ⟨gebied, 0, none⟩ ∧
    art5_47_verdeling false gebied n v = none ∧ art5_47_verdeling true gebied (gebied + 1) v = none := by simp [art5_47_verdeling]

/-! ## Een sloot op de grens (art. 5:59) -/

/-- Een regeling van de eigenaars over de sloot (art. 5:59 lid 3), bezien vanuit één van hen. Zij wijkt alleen af in wat is afgesproken; `none`: daarover is niets afgesproken. -/
@[artikel "5:59" 3]
structure Slootregeling where
  /-- Moet deze eigenaar zijn kant onderhouden? -/
  onderhoud : Option Bool := none
  /-- Ontvangt hij zijn deel van wat eruit komt? -/
  ontvangst : Option Bool := none
  /-- Mag hij de watergang gebruiken? -/
  gebruik : Option Bool := none
  deriving DecidableEq, Repr

/-- Een watergang tussen twee erven (art. 5:59). -/
@[artikel "5:59" 1, artikel "5:59" 3]
structure Grenssloot where
  soort : Afscheiding := .watergang false
  /-- De grens loopt in de lengterichting onder het water door. -/
  grensEronderdoor : Bool := true
  /-- Lid 3: een overeengekomen afwijkende regeling. -/
  afwijkendeRegeling : Slootregeling := {}
  deriving DecidableEq, Repr

/-- Lid 1: hetzelfde water als in art. 5:36: niet bevaarbaar stromend water, een sloot, gracht of dergelijke. -/
@[artikel "5:59" 1]
def Grenssloot.gemeenschappelijkGebruik (s : Grenssloot) : Bool := s.grensEronderdoor && match s.soort with
  | .watergang bevaarbaar => !bevaarbaar
  | _ => false

/-- Lid 1, eerste zin: "dezelfde bevoegdheden en verplichtingen als een mede-eigenaar", voor de hele breedte. De twee eigenaars worden voor de watergang dus behandeld als deelgenoten van een gemeenschap (titel 7 van Boek 3), met gelijke aandelen (art. 3:166 lid 2). De grond zelf blijft ieder voor zijn deel. `none`: art. 5:59 geldt niet. -/
@[artikel "5:59" 1]
def Grenssloot.alsGemeenschap (s : Grenssloot) (eigenaarA eigenaarB : String) : Option Deelgenootschap :=
  if s.gemeenschappelijkGebruik then some { deelgenoten := [{ naam := eigenaarA }, { naam := eigenaarB }], goederen := [voorbeeldGrond] } else none

/-- Art. 5:59 lid 1, eerste zin, en lid 3: mag deze eigenaar de watergang over de hele breedte gebruiken? Als een mede-eigenaar: voor zover dat samengaat met het recht van de ander, tenzij een regeling anders bepaalt (art. 3:169). -/
@[artikel "5:59" 1, artikel "5:59" 3]
def Grenssloot.magGebruiken (s : Grenssloot) (verenigbaarMetAnder : Bool) : Bool := s.gemeenschappelijkGebruik && art3_169_magGebruiken s.afwijkendeRegeling.gebruik verenigbaarMetAnder

/-- Art. 5:59 lid 1, tweede zin, en lid 3: moet deze eigenaar zijn kant onderhouden? Een regeling gaat voor en bindt ook wie het erf later koopt. -/
@[artikel "5:59" 1, artikel "5:59" 3]
def Grenssloot.moetOnderhouden (s : Grenssloot) (_rechtverkrijgende : Bool) : Bool := s.gemeenschappelijkGebruik && s.afwijkendeRegeling.onderhoud.getD true

/-- Art. 5:59 lid 2 en 3: is deze eigenaar "gerechtigd en verplicht" zijn deel van wat bij het onderhoud uit het water komt op zijn erf te ontvangen? Ook hier gaat een regeling voor, maar alleen een die over de ontvangst gaat. -/
@[artikel "5:59" 2, artikel "5:59" 3]
def Grenssloot.ontvangtBagger (s : Grenssloot) (_rechtverkrijgende : Bool) : Bool := s.gemeenschappelijkGebruik && s.afwijkendeRegeling.ontvangst.getD true

/-- **Beide buren mogen de hele sloot gebruiken, maar ieder baggert zijn eigen kant**, en wie een huis met een baggerafspraak koopt zit eraan vast. Dat lijkt op art. 3:168 lid 4; alleen een verbod om over een aandeel te beschikken bindt na uitwinning niet meer (art. 3:175 lid 3). Voor bevaarbaar water, of als de grens ernaast loopt, geldt het artikel niet. -/
theorem art5_59_sloot (r : Bool) : Grenssloot.gemeenschappelijkGebruik {} = true ∧ Grenssloot.moetOnderhouden {} r = true ∧ Grenssloot.ontvangtBagger {} r = true ∧ Grenssloot.moetOnderhouden { afwijkendeRegeling := { onderhoud := some false } } true = false ∧
    (let anders : List Grenssloot := [{ soort := .watergang true }, { soort := .heg }, { grensEronderdoor := false }]; anders.all (fun s => !s.gemeenschappelijkGebruik && !s.moetOnderhouden r && !s.ontvangtBagger r && !s.magGebruiken true) = true) ∧
    Deelgenotenbeding.beschikkingsverbod.bindtVerkrijger true = false := by cases r <;> decide

/-- **Neemt de buurman het onderhoud van de hele sloot op zich, dan krijgt de ander nog steeds zijn deel van de bagger op zijn erf.** Alleen wat is afgesproken wijkt af; over de ontvangst moet dus apart iets zijn geregeld. -/
theorem art5_59_onderhoudsafspraak (r : Bool) : let s : Grenssloot := { afwijkendeRegeling := { onderhoud := some false } }
    s.moetOnderhouden r = false ∧ s.ontvangtBagger r = true ∧ Grenssloot.ontvangtBagger { afwijkendeRegeling := { ontvangst := some false } } r = false ∧ Grenssloot.moetOnderhouden { afwijkendeRegeling := { ontvangst := some false } } r = true := ⟨rfl, rfl, rfl, rfl⟩

/-- **De ene buur mag de sloot niet alleen dempen; dat kan alleen samen**, net als bij mede-eigenaars (art. 3:170 lid 3). Een instortende kant mag hij wel alleen stutten als dat niet kan wachten. Hij mag de hele breedte gebruiken zolang de ander dat ook kan (art. 3:169). -/
theorem art5_59_alsMedeEigenaar : ((Grenssloot.alsGemeenschap {} "A" "B").any fun g => g.isGemeenschap && !g.magHandelen .geen ["A"] .anders && g.magHandelen .geen ["A", "B"] .anders && g.magHandelen .geen ["A"] (.onderhoudBehoudOfSpoed true)) = true ∧
    Grenssloot.magGebruiken {} true = true ∧ Grenssloot.magGebruiken {} false = false ∧ Grenssloot.magGebruiken { afwijkendeRegeling := { gebruik := some false } } true = false ∧ Grenssloot.alsGemeenschap { soort := .watergang true } "A" "B" = none := by decide

end Wetgeving.BurgerlijkWetboek
