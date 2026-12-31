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

/-- **Hinder zonder onrechtmatigheid moet de buurman verdragen**, uit welke bron ook. -/
theorem art5_37_dulden (h : Hinderbron) (g : Gedraging) (hg : art6_162_lid2_onrechtmatig g = false) : h.verboden g = false := by cases h <;> simp [Hinderbron.verboden, Hinderbron.verordeningMagAfwijken, hg]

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

/-- Art. 5:40 lid 1 en 2: mag de eigenaar van een aangrenzend erf het water gebruiken? Bij openbaar water alleen voor zover de functies die er op grond van de Omgevingswet aan zijn toegekend zich niet verzetten. -/
@[artikel "5:40" 1, artikel "5:40" 2]
def art5_40_magGebruiken (g : Gedraging) (openbaarWater functiesVerzettenZich : Bool) (verordening : Option Bool := none) : Bool :=
  !Hinderbron.aangrenzendWater.verboden g verordening && !(openbaarWater && functiesVerzettenZich)

vereist Omgevingswet art "4.2" lid 1 voor art5_40_magGebruiken omdat "art. 5:40 lid 2: de functies die aan het water zijn toegekend"

/-- **Een verordening kan het drenken van vee toestaan, maar de functie van een openbaar water niet opzij zetten**: art. 5:41 noemt alleen lid 1. -/
theorem art5_40_functie (g : Gedraging) (v : Option Bool) : art5_40_magGebruiken g true true v = false ∧ art5_40_magGebruiken g true false (some false) = true := by
  simp [art5_40_magGebruiken, Hinderbron.verboden, Hinderbron.verordeningMagAfwijken]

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

/-- Art. 5:42 lid 4 en 5:50 lid 5: alleen schade van na het tijdstip waartegen tot opheffing is aangemaand wordt vergoed. `schade`: per dag een bedrag. -/
@[artikel "5:42" 4, artikel "5:50" 5]
def schadeNaAanmaning (schade : List (Dag × Nat)) (aangemaandTegen : Option Dag) : Nat := ((schade.filter fun s => aangemaandTegen.any (· < s.1)).map (·.2)).sum

/-- **Wie nooit klaagde, krijgt niets voor jaren schaduw.** Na een aanmaning tegen dag 10 telt alleen wat daarna kwam. -/
theorem art5_42_aanmaning (s : List (Dag × Nat)) : schadeNaAanmaning s none = 0 ∧ schadeNaAanmaning [(9, 100), (10, 200), (11, 400)] (some 10) = 400 := by
  refine ⟨by induction s <;> simp_all [schadeNaAanmaning], by decide⟩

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
  /-- Art. 5:46: afpalingstekens stellen of vernieuwen. -/
  | afpaling
  /-- Art. 5:49: een scheidsmuur; `aaneengebouwd`: in een aaneengebouwd gedeelte van een gemeente. `eenErfOpenbaar`: een van de erven is een openbare weg of openbaar water. -/
  | scheidsmuur (aaneengebouwd eenErfOpenbaar : Bool)
  deriving DecidableEq, Repr

/-- Art. 5:46 en 5:49 lid 1 en 2: kan hij dit op elk moment vorderen? -/
@[artikel "5:46", artikel "5:49" 1, artikel "5:49" 2]
def Grensvordering.mogelijk : Grensvordering → Bool
  | .afpaling => true
  | .scheidsmuur aaneen openbaar => aaneen && !openbaar

/-- Art. 5:46 en 5:49 lid 1: ieder draagt de helft van de kosten. -/
@[artikel "5:46", artikel "5:49" 1]
def Grensvordering.bijdragen (g : Grensvordering) (kosten : Nat) : List Nat := if g.mogelijk then gelijkeHelften kosten else []

/-- Art. 5:49 lid 1: de muur is twee meter hoog, tenzij een verordening of plaatselijke gewoonte een andere hoogte geeft. -/
@[artikel "5:49" 1]
def art5_49_hoogte (verordeningOfGewoonte : Option Nat) : Nat := verordeningOfGewoonte.getD 200

/-- **In de stad betaalt de buurman mee aan de schutting, op het platteland niet.** Afpalen kan overal. De muur van twee meter houdt een struik van twee meter uit het zicht van art. 5:42. -/
theorem art5_49_stadEnLand (k : Nat) : (Grensvordering.scheidsmuur true false).bijdragen 100000 = [50000, 50000] ∧ (Grensvordering.scheidsmuur false false).bijdragen k = [] ∧
    (Grensvordering.scheidsmuur true true).bijdragen k = [] ∧ Grensvordering.afpaling.bijdragen 100000 = [50000, 50000] ∧
    Grensbeplanting.nabuurKanVerzetten { soort := .heester, afstand := 0, hoogte := 200, scheiding := some { hoogte := art5_49_hoogte none } } = false := by
  refine ⟨by decide, rfl, rfl, by decide, by decide⟩

/-- Art. 5:47 lid 2: bij onzekerheid waar de grens ligt, geldt het vermoeden dat de bezitter eigenaar is (art. 3:119) niet. -/
@[artikel "5:47" 2]
def art5_47_vermoedRechthebbende (grensOnzeker : Bool) (grond : Goed) (wederpartijRechthebbendeOp verkrijgingBezitterOp : Option Dag) : Bool :=
  !grensOnzeker && art3_119_vermoedRechthebbende grond wederpartijRechthebbendeOp verkrijgingBezitterOp

/-- Art. 5:47 lid 1 en 3: is de grens onzeker, dan verdeelt de rechter het gebied: in gelijke of ongelijke delen, of helemaal aan één partij. `aanEerste`: wat hij aan de eerste toewijst. `none`: de grens is niet onzeker of er wordt meer
toegewezen dan er is. -/
@[artikel "5:47" 1, artikel "5:47" 3]
def art5_47_verdeling (grensOnzeker : Bool) (gebied aanEerste : Nat) : Option (Nat × Nat) := if grensOnzeker && decide (aanEerste ≤ gebied) then some (aanEerste, gebied - aanEerste) else none

/-- **Wie de betwiste strook gebruikt, staat er bij de rechter niet beter voor.** Gewoon wordt een bezitter vermoed eigenaar te zijn, hier niet; en de rechter mag hem niets geven, mits de hele strook wordt verdeeld. -/
theorem art5_47_strook (w i : Option Dag) (gebied a : Nat) (x : Nat × Nat) (h : art5_47_verdeling true gebied a = some x) :
    art5_47_vermoedRechthebbende true voorbeeldGrond w i = false ∧ art3_119_vermoedRechthebbende voorbeeldGrond none none = true ∧ x.1 + x.2 = gebied ∧ art5_47_verdeling true gebied 0 = some (0, gebied) := by
  refine ⟨rfl, rfl, ?_, by simp [art5_47_verdeling]⟩
  simp only [art5_47_verdeling, Bool.true_and, decide_eq_true_eq] at h
  split at h <;> simp_all
  subst h; simp; omega

/-! ## Een sloot op de grens (art. 5:59) -/

/-- Een watergang tussen twee erven (art. 5:59). -/
@[artikel "5:59" 1, artikel "5:59" 3]
structure Grenssloot where
  soort : Afscheiding := .watergang false
  /-- De grens loopt in de lengterichting onder het water door. -/
  grensEronderdoor : Bool := true
  /-- Lid 3: een afwijkende regeling van de eigenaars: moet deze eigenaar zijn kant onderhouden? -/
  afwijkendeRegeling : Option Bool := none
  deriving DecidableEq, Repr

/-- Lid 1: hetzelfde water als in art. 5:36: niet bevaarbaar stromend water, een sloot, gracht of dergelijke. -/
@[artikel "5:59" 1]
def Grenssloot.gemeenschappelijkGebruik (s : Grenssloot) : Bool := s.grensEronderdoor && match s.soort with
  | .watergang bevaarbaar => !bevaarbaar
  | _ => false

/-- Art. 5:59 lid 1, tweede zin, lid 2 en lid 3: moet deze eigenaar zijn kant onderhouden en zijn deel van de bagger ontvangen? Een regeling gaat voor en bindt ook wie het erf later koopt. -/
@[artikel "5:59" 1, artikel "5:59" 2, artikel "5:59" 3]
def Grenssloot.onderhoudEnOntvangst (s : Grenssloot) (_rechtverkrijgende : Bool) : Bool := s.gemeenschappelijkGebruik && s.afwijkendeRegeling.getD true

/-- **Beide buren mogen de hele sloot gebruiken, maar ieder baggert zijn eigen kant**, en wie een huis met een baggerafspraak koopt zit eraan vast. Dat lijkt op art. 3:168 lid 4; alleen een verbod om over een aandeel te beschikken bindt na uitwinning niet meer (art. 3:175 lid 3). -/
theorem art5_59_sloot (r : Bool) : Grenssloot.gemeenschappelijkGebruik {} = true ∧ Grenssloot.onderhoudEnOntvangst {} r = true ∧ Grenssloot.onderhoudEnOntvangst { afwijkendeRegeling := some false } true = false ∧
    Grenssloot.gemeenschappelijkGebruik { soort := .watergang true } = false ∧ Deelgenotenbeding.beschikkingsverbod.bindtVerkrijger true = false := ⟨rfl, rfl, rfl, rfl, rfl⟩

end Wetgeving.BurgerlijkWetboek
