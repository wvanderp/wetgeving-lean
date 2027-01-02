import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.NvVergadering
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Verenigingsbestuur
import Wetgeving.Rijk.BurgerlijkWetboek.Boek5.Appartementsrechten

/-!
# Burgerlijk Wetboek Boek 5, titel 9, afdeling 2 en 3: de vereniging van eigenaars en de verzekering (art. 5:124–5:138)

Bron: BWBR0005288, toestand 1 januari 2027. <https://wetten.overheid.nl/BWBR0005288/2027-01-01>

Een vereniging van eigenaars is een eigen soort rechtspersoon: titel 1 van Boek 2 geldt met uitzonderingen, titel 2 (de vereniging) alleen waar deze afdeling ernaar verwijst. Art. 5:137 komt in de geldende tekst niet voor.

Art. 5:127 lid 4 tot en met 11 gelden sinds 1 januari 2027 (Stb. 2026, 161). Art. IV van die wet laat een vereniging van eigenaars in 2027 nog volgens het oude recht vergaderen (`art5_127_lid4_beschikbaar`).
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater maandenLater)

/-! ## Welke regels van Boek 2 gelden (art. 5:124, 5:125 lid 3, 5:129, 5:135) -/

/-- Een bepaling van titel 1 of 2 van Boek 2, tot op de zin nauwkeurig waar art. 5:124 dat is. -/
@[artikel "5:124" 2, artikel "5:124" 3]
structure Boek2bepaling where
  artikel : Nat
  /-- Een letter, zoals bij art. 2:19a. -/
  letter : String := ""
  lid : Nat := 1
  zin : Nat := 1
  deriving DecidableEq, Repr

/-- Art. 5:124 lid 2: de uitgezonderde bepalingen van titel 1. -/
@[artikel "5:124" 2]
def Boek2bepaling.uitgezonderd (b : Boek2bepaling) : Bool := b.letter == "" &&
  ([4, 6, 17, 18, 20, 21, 22].contains b.artikel || (b.artikel == 13 && b.lid == 2) ||
    (b.artikel == 19 && (b.lid ≤ 3 || b.lid == 7 || ((b.lid == 4 || b.lid == 6) && b.zin == 2))))

/-- Art. 5:125 lid 3, 5:135 en 5:139 lid 2: de bepalingen van titel 2 waar titel 9 naar verwijst: art. 2:40 lid 2, 2:45 lid 4 en 2:48, en voor wijziging van de akte delen van art. 2:42. -/
@[artikel "5:124" 3, artikel "5:125" 3, artikel "5:135"]
def Boek2bepaling.titel2Toegepast (b : Boek2bepaling) : Bool := b.letter == "" &&
  ((b.artikel == 40 && b.lid == 2) || (b.artikel == 45 && b.lid == 4) || b.artikel == 48 || (b.artikel == 42 && ((b.lid ≤ 2 && b.zin == 1) || b.lid == 3)))

/-- Art. 5:124 lid 2 en 3: geldt de bepaling voor de vereniging van eigenaars? Titel 1 loopt tot en met art. 2:25, titel 2 tot en met art. 2:52. -/
@[artikel "5:124" 2, artikel "5:124" 3]
def Boek2bepaling.geldtVoorVve (b : Boek2bepaling) : Bool := if b.artikel ≤ 25 then !b.uitgezonderd else b.artikel ≤ 52 && b.titel2Toegepast

/-- Art. 5:124 lid 1 en 2: de vereniging van eigenaars is een rechtspersoon, dus zij staat volgens art. 2:5 in het vermogensrecht gelijk met een mens, tenzij de wet anders bepaalt. Zij kan dus zelf geld en schulden hebben. -/
@[artikel "5:124" 1, artikel "5:124" 2]
def art5_124_gelijkInVermogensrecht (wettelijkeUitzondering : Bool) : Bool := Boek2bepaling.geldtVoorVve { artikel := 5 } && !wettelijkeUitzondering

/-- **Het reservefonds is van de vereniging zelf, net als de kas van een voetbalclub** (art. 5:124 lid 1): zij kan net zo goed als een gewone vereniging goederen hebben (art. 2:5). -/
theorem art5_124_lid1_rechtspersoon (u : Bool) : art5_124_gelijkInVermogensrecht false = true ∧ art5_124_gelijkInVermogensrecht u = (SoortRechtspersoon.privaatrechtelijk .vereniging).gelijkgesteldInVermogensrecht u := by cases u <;> decide

/-- **De redelijkheid en billijkheid van art. 2:8 geldt tussen buren in een flat, de rechten van een gewone vereniging niet.** Een tiende van de leden kan bijvoorbeeld geen vergadering afdwingen (art. 2:41 lid 2), en doeloverschrijding is wel een
grond voor vernietiging (art. 2:7). -/
theorem art5_124_buren : Boek2bepaling.geldtVoorVve { artikel := 8 } = true ∧ Boek2bepaling.geldtVoorVve { artikel := 41, lid := 2 } = false ∧ Boek2bepaling.geldtVoorVve { artikel := 7 } = true ∧ Boek2bepaling.geldtVoorVve { artikel := 48 } = true := by decide

/-- **Van titel 2 gelden alleen losse leden**: besluiten buiten vergadering (2:40 lid 2), vertegenwoordiging door anderen (2:45 lid 4), de jaarstukken (2:48) en delen van 2:42. De buren van die leden gelden niet. -/
theorem art5_124_losseLeden : (Boek2bepaling.geldtVoorVve { artikel := 40, lid := 2 } = true ∧ Boek2bepaling.geldtVoorVve { artikel := 40, lid := 1 } = false) ∧ (Boek2bepaling.geldtVoorVve { artikel := 45, lid := 4 } = true ∧ Boek2bepaling.geldtVoorVve { artikel := 45, lid := 3 } = false) ∧
    (Boek2bepaling.geldtVoorVve { artikel := 42, lid := 2 } = true ∧ Boek2bepaling.geldtVoorVve { artikel := 42, lid := 2, zin := 2 } = false ∧ Boek2bepaling.geldtVoorVve { artikel := 42, lid := 3 } = true ∧ Boek2bepaling.geldtVoorVve { artikel := 42, lid := 4 } = false) ∧
    (Boek2bepaling.geldtVoorVve { artikel := 19, lid := 4 } = true ∧ Boek2bepaling.geldtVoorVve { artikel := 19, lid := 4, zin := 2 } = false ∧ Boek2bepaling.geldtVoorVve { artikel := 19, lid := 6 } = true ∧ Boek2bepaling.geldtVoorVve { artikel := 19, lid := 6, zin := 2 } = false ∧
      Boek2bepaling.geldtVoorVve { artikel := 19, lid := 7 } = false) := by decide

/-- Acht van de negen artikelen die art. 5:124 lid 2 noemt, met hun eerste lid, naast de artikelen eromheen die wel gelden. Het negende is art. 2:13, waarvan alleen lid 2 niet geldt (`art5_124_onbekwaam`); welke zinnen van art. 2:19 niet gelden, staat in `art5_124_losseLeden`. -/
theorem art5_124_uitgezonderd : ([4, 6, 17, 18, 19, 20, 21, 22].all fun a => !Boek2bepaling.geldtVoorVve { artikel := a }) = true ∧ ([1, 2, 3, 5, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 23, 24, 25].all fun a => Boek2bepaling.geldtVoorVve { artikel := a }) = true := by decide

/-- **Van art. 2:19 vallen lid 1, 2, 3 en 7 geheel weg** (art. 5:124 lid 2), en titel 2 begint bij art. 2:26: dat artikel geldt al niet meer (lid 3). -/
theorem art5_124_grenzen : ([1, 2, 3, 7].all fun l => !Boek2bepaling.geldtVoorVve { artikel := 19, lid := l }) = true ∧ ([4, 5, 6].all fun l => Boek2bepaling.geldtVoorVve { artikel := 19, lid := l }) = true ∧ Boek2bepaling.geldtVoorVve { artikel := 25 } = true ∧ Boek2bepaling.geldtVoorVve { artikel := 26 } = false := by decide

/-- **De vereniging kan niet worden verboden of omgezet, en zij wordt niet ontbonden door een besluit**: art. 2:18, 2:19 lid 1 en 2:20 gelden niet. Zij verdwijnt met de splitsing (art. 5:147). Art. 2:19a, ontbinding door de Kamer van Koophandel, wordt niet uitgezonderd, hoewel
de grond waarop het rust (art. 2:19 lid 1 onder e) dat wel is. -/
theorem art5_124_nietOntbinden : Boek2bepaling.geldtVoorVve { artikel := 20 } = false ∧ Boek2bepaling.geldtVoorVve { artikel := 18 } = false ∧ Boek2bepaling.geldtVoorVve { artikel := 19 } = false ∧ Boek2bepaling.geldtVoorVve { artikel := 19, lid := 5 } = true ∧
    Boek2bepaling.geldtVoorVve { artikel := 19, letter := "a" } = true := by decide

/-- **Een onbekwame eigenaar kan in de vergadering niet zelf stemmen**, ook niet als de statuten zwijgen: art. 2:13 lid 2, dat dit bij een vereniging toelaat, geldt niet. -/
theorem art5_124_onbekwaam : Boek2bepaling.geldtVoorVve { artikel := 13, lid := 2 } = false ∧ Boek2bepaling.geldtVoorVve { artikel := 13, lid := 1 } = true ∧ art2_13_stemtZelf true true false = true := by decide

/-- Waarmee een besluit in strijd kan zijn (art. 5:129). `overTotstandkoming`: de bepaling regelt hoe besluiten tot stand komen, zoals de oproeping of het quorum (art. 2:15 lid 1 onder a). -/
@[artikel "5:129" 1, artikel "5:129" 2]
inductive Besluitnorm where
  | wet (overTotstandkoming : Bool)
  /-- De statuten van de vereniging, die in het reglement staan (art. 5:112 lid 1 onder e). -/
  | statuten (overTotstandkoming : Bool)
  /-- De rest van de akte van splitsing, met het reglement van art. 5:111 onder d. -/
  | splitsingsakte
  /-- Een ander reglement, zoals gebruiksregels van de vergadering (art. 5:128). -/
  | anderReglement
  deriving DecidableEq, Repr

/-- Art. 5:129: voor art. 2:14 telt de splitsingsakte als statuten, en het reglement in die akte telt voor art. 2:15 lid 1 onder c niet als reglement. Leeskeuze: lid 1 stelt de akte alleen voor art. 2:14 gelijk, dus strijd met de akte buiten de statuten maakt een besluit altijd nietig; de
vernietigbaarheid van art. 2:15 lid 1 onder a geldt alleen voor regels over de totstandkoming in de wet en de statuten zelf. Andere lezing: ook zo'n regel elders in de akte maakt het besluit maar vernietigbaar. -/
@[artikel "5:129" 1, artikel "5:129" 2]
def Besluitnorm.gebrek : Besluitnorm → Besluitgebreken
  | .wet true | .statuten true => { totstandkomingsgebrek := true }
  | .wet false | .statuten false | .splitsingsakte => { materieleStrijdMetWetOfStatuten := true }
  | .anderReglement => { strijdMetReglement := true }

/-- **Een besluit in strijd met het splitsingsreglement is nietig, een besluit in strijd met de huisregels maar vernietigbaar.** Wie een maand wacht, kan tegen het tweede niets meer doen, tegen het eerste wel. -/
theorem art5_129_huisregels : Besluitnorm.splitsingsakte.gebrek.geldigheid = .nietig ∧ Besluitnorm.anderReglement.gebrek.geldigheid = .vernietigbaar := by decide

/-- **Is de vergadering te laat bijeengeroepen, dan is het besluit niet nietig maar vernietigbaar** (art. 2:15 lid 1 onder a), of de regel nu in de wet of in de statuten staat. Gaat het besluit zelf tegen de wet of de statuten in, dan is het nietig. -/
theorem art5_129_oproeping : (Besluitnorm.wet true).gebrek.geldigheid = .vernietigbaar ∧ (Besluitnorm.statuten true).gebrek.geldigheid = .vernietigbaar ∧ (Besluitnorm.wet false).gebrek.geldigheid = .nietig ∧ (Besluitnorm.statuten false).gebrek.geldigheid = .nietig := by decide

/-! ## Leden, vergadering en stemmen (art. 5:125, 5:127, 5:127a en 5:128) -/

/-- Art. 5:125 lid 2: lidmaatschap van rechtswege: lid is precies wie appartementseigenaar is. -/
@[artikel "5:125" 2]
def art5_125_lid (appartementen : List Appartementsrecht) (persoon : String) : Bool := appartementen.any (·.eigenaar == persoon)

/-- Art. 5:125 lid 1: de vergadering heeft alle bevoegdheden die niet door wet of statuten aan een ander orgaan zijn gegeven, net als art. 2:40 lid 1. Lid 3: met art. 2:40 lid 2 kan ook buiten vergadering worden besloten, als allen instemmen en het bestuur het vooraf weet. Eerst de bevoegdheid, dan het besluit buiten vergadering. -/
@[artikel "5:125" 1, artikel "5:125" 3]
def art5_125_vergadering (opgedragenAanAnder allenStemmenIn voorkennisBestuur : Bool) : Bool × Bool := art2_40_bevoegdheidEnBesluit opgedragenAanAnder allenStemmenIn voorkennisBestuur

/-- **Wie zijn flat verkoopt is meteen geen lid meer, en opzeggen kan niet.** Per app besluiten kan alleen als iedereen het eens is en het bestuur ervan wist. -/
theorem art5_125_verkocht (a : Appartementsrecht) (koper : String) (h : koper ≠ a.eigenaar) : art5_125_lid [a] a.eigenaar = true ∧ art5_125_lid [{ a with eigenaar := koper }] a.eigenaar = false ∧ art5_125_vergadering false true false = (true, false) ∧ art5_125_vergadering false true true = (true, true) := by
  refine ⟨by simp [art5_125_lid], by simp [art5_125_lid, h], rfl, rfl⟩

/-- **Een van de eigenaars zijn is genoeg om lid te zijn** (art. 5:125 lid 2): de buren hoeven niet dezelfde te zijn, en wie geen appartement heeft, is geen lid. -/
theorem art5_125_lid2_buren (a b : Appartementsrecht) : art5_125_lid [a, b] a.eigenaar = true ∧ art5_125_lid [a, b] b.eigenaar = true ∧ art5_125_lid [] a.eigenaar = false := by simp [art5_125_lid]

/-- Een stemming in de vergadering (art. 5:127 lid 1). -/
@[artikel "5:127" 1]
structure VveStemming where
  voor : Nat
  tegen : Nat
  /-- De stemmen die aan alle appartementseigenaars samen toekomen. -/
  totaal : Nat
  /-- De uitkomst volgens een afwijkende meerderheid in de statuten. -/
  volgensStatuten : Option Bool := none
  deriving DecidableEq, Repr

/-- Art. 5:127 lid 1: een volstrekte meerderheid van de uitgebrachte stemmen, tenzij de statuten anders bepalen. -/
@[artikel "5:127" 1]
def VveStemming.aangenomen (s : VveStemming) : Bool := s.volgensStatuten.getD (decide (s.voor + s.tegen < 2 * s.voor))

/-- Vier vijfde van alle stemmen, niet van de uitgebrachte (art. 5:126 lid 3 en 5:139 lid 2). `statutair`: een grotere meerderheid uit de akte, als breuk. -/
@[artikel "5:126" 3, artikel "5:139" 2]
def VveStemming.vierVijfde (s : VveStemming) (groter : Option (Nat × Nat) := none) : Bool := decide (4 * s.totaal ≤ 5 * s.voor) && groter.all fun (t, n) => decide (t * s.totaal ≤ n * s.voor)

/-- **Staken de stemmen, dan is het voorstel verworpen, en wie thuisblijft telt alleen bij vier vijfde mee als tegenstem.** Met 7 van de 10 stemmen en niemand tegen is een gewoon besluit aangenomen, een aktewijziging niet. -/
theorem art5_127_thuisblijven : VveStemming.aangenomen ⟨5, 5, 10, none⟩ = false ∧ VveStemming.aangenomen ⟨7, 0, 10, none⟩ = true ∧ VveStemming.vierVijfde ⟨7, 0, 10, none⟩ = false ∧ VveStemming.vierVijfde ⟨8, 2, 10, none⟩ = true ∧
    VveStemming.vierVijfde ⟨8, 2, 10, none⟩ (some (9, 10)) = false := by decide

/-- **Vraagt de akte negen tiende, dan is precies negen tiende genoeg** (art. 5:139 lid 2: "met een zodanige grotere meerderheid"). Een lagere drempel in de akte helpt niet: vier vijfde blijft het minste. -/
theorem art5_139_lid2_grotereMeerderheid : VveStemming.vierVijfde ⟨9, 1, 10, none⟩ (some (9, 10)) = true ∧ VveStemming.vierVijfde ⟨7, 0, 10, none⟩ (some (6, 10)) = false := by decide

/-- Wie in de vergadering komt (art. 5:127 en 5:127a). -/
@[artikel "5:127" 1, artikel "5:127" 2, artikel "5:127" 3, artikel "5:127a" 1]
inductive Vergaderdeelnemer where
  | appartementseigenaar
  | voorzitter
  | bestuur
  /-- Lid 3: de eigenaar van een door ondersplitsing ontstaan appartement. -/
  | ondereigenaar
  /-- Lid 3: het bestuur van de ondervereniging. -/
  | bestuurOndervereniging
  /-- Art. 5:127a: de gemeente, met deze machtiging van de kantonrechter. -/
  | gemeente (gemachtigd : Bool)
  | buitenstaander
  deriving DecidableEq, Repr

@[artikel "5:127" 1, artikel "5:127" 2, artikel "5:127" 3, artikel "5:127a" 1]
inductive Vergaderrecht where
  | bijeenroepen | bijwonen | woordVoeren | stemmen
  deriving DecidableEq, Repr

/-- Art. 5:127 lid 1–3 en 5:127a lid 1: welk recht geven deze artikelen aan wie? `false` betekent: deze artikelen geven het niet. Lid 2 geeft de voorzitter en het bestuur alleen het bijeenroepen. Een voorzitter van buiten mag dus niet volgens dit lid in de vergadering zijn, maar
omdat hij haar leidt; is hij eigenaar, dan heeft hij ook de rechten van een eigenaar. Dat een eigenaar het woord mag voeren, staat er niet met zoveel woorden; het is hier afgeleid uit zijn "toegang" en zijn stemrecht. Ondereigenaars mogen erbij zijn, maar hun stemmen brengt het bestuur van de ondervereniging uit. Een gemachtigde gemeente kan bijeenroepen, bijwonen en spreken, niet stemmen. -/
@[artikel "5:127" 1, artikel "5:127" 2, artikel "5:127" 3, artikel "5:127a" 1]
def Vergaderdeelnemer.mag (d : Vergaderdeelnemer) (r : Vergaderrecht) : Bool := match d with
  | .appartementseigenaar => r != .bijeenroepen
  | .voorzitter | .bestuur => r == .bijeenroepen
  | .ondereigenaar => r == .bijwonen
  | .bestuurOndervereniging => r != .bijeenroepen
  | .gemeente m => m && r != .stemmen
  | .buitenstaander => false

/-- **Een buitenstaander heeft in de vergadering geen enkel recht**, en de gemeente zonder machtiging ook niet (art. 5:127 en 5:127a). -/
theorem art5_127_buitenstaander (r : Vergaderrecht) : Vergaderdeelnemer.buitenstaander.mag r = false ∧ (Vergaderdeelnemer.gemeente false).mag r = false := by simp [Vergaderdeelnemer.mag]

/-- Hoe het bestuur van de ondervereniging de stemmen van een ondergesplitst appartement uitbrengt (art. 5:127 lid 3). -/
@[artikel "5:127" 3]
structure Ondersplitsingsstem where
  /-- Het aantal stemmen van het appartement dat is gesplitst. -/
  stemmen : Nat
  voor : Nat
  tegen : Nat
  /-- Blanco of niet uitgebracht. -/
  onthouden : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 5:127 lid 3: de stemmen voor en tegen. Zij "behoeven niet eensluidend" te zijn, maar samen zijn het er precies zoveel als het oude appartement had: de ondersplitsing maakt het er niet meer en niet minder. `none`: de aantallen kloppen niet. Hoe de ondereigenaars
onderling bepalen wat het bestuur stemt, zegt de wet hier niet. -/
@[artikel "5:127" 3]
def Ondersplitsingsstem.uitgebracht (o : Ondersplitsingsstem) : Option (Nat × Nat) := if o.voor + o.tegen + o.onthouden = o.stemmen then some (o.voor, o.tegen) else none

/-- Art. 5:127 lid 3: de stemming met de stemmen van het ondergesplitste appartement erbij. Het totaal verandert niet: die stemmen zaten daar al in. -/
@[artikel "5:127" 1, artikel "5:127" 3]
def VveStemming.metOndersplitsing (s : VveStemming) (o : Ondersplitsingsstem) : Option VveStemming := o.uitgebracht.map fun (v, t) => { s with voor := s.voor + v, tegen := s.tegen + t }

/-- **Een onderbuurman uit een ondersplitsing zit erbij en zwijgt**: het bestuur van zijn ondervereniging spreekt en stemt. De gemeente mag na machtiging alles behalve stemmen. De voorzitter en het bestuur mogen bijeenroepen. -/
theorem art5_127_ondersplitsing : Vergaderdeelnemer.ondereigenaar.mag .bijwonen = true ∧ Vergaderdeelnemer.ondereigenaar.mag .stemmen = false ∧ Vergaderdeelnemer.ondereigenaar.mag .woordVoeren = false ∧ Vergaderdeelnemer.bestuurOndervereniging.mag .stemmen = true ∧ Vergaderdeelnemer.bestuurOndervereniging.mag .woordVoeren = true ∧
    (Vergaderdeelnemer.gemeente true).mag .woordVoeren = true ∧ (Vergaderdeelnemer.gemeente true).mag .stemmen = false ∧ (Vergaderdeelnemer.gemeente false).mag .bijwonen = false ∧ Vergaderdeelnemer.voorzitter.mag .bijeenroepen = true ∧ Vergaderdeelnemer.bestuur.mag .bijeenroepen = true ∧
    Vergaderdeelnemer.appartementseigenaar.mag .bijeenroepen = false := by decide

/-- **Ook na ondersplitsing telt elke stem mee.** De ene stem van een appartement dat in tweeën is gesplitst, kan de doorslag geven, en drie stemmen kunnen als twee tegen een worden uitgebracht. Een stem laten verdwijnen of erbij maken kan niet. -/
theorem art5_127_lid3_stemmenBlijven (o : Ondersplitsingsstem) (v t : Nat) (h : o.uitgebracht = some (v, t)) : v + t + o.onthouden = o.stemmen ∧
    ((VveStemming.metOndersplitsing ⟨5, 5, 11, none⟩ ⟨1, 1, 0, 0⟩).map (·.aangenomen)) = some true ∧ ((VveStemming.metOndersplitsing ⟨5, 5, 11, none⟩ ⟨1, 0, 1, 0⟩).map (·.aangenomen)) = some false ∧ Ondersplitsingsstem.uitgebracht ⟨3, 2, 1, 0⟩ = some (2, 1) ∧
    Ondersplitsingsstem.uitgebracht ⟨1, 0, 0, 0⟩ = none ∧ Ondersplitsingsstem.uitgebracht ⟨3, 2, 2, 0⟩ = none ∧ Ondersplitsingsstem.uitgebracht ⟨3, 1, 1, 1⟩ = some (1, 1) := by
  refine ⟨?_, by decide⟩
  simp only [Ondersplitsingsstem.uitgebracht] at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; omega
  · contradiction

/-- Art. 5:127 lid 2: de vergadering kiest de voorzitter uit de leden, tenzij de statuten anders bepalen. -/
@[artikel "5:127" 2]
def art5_127_voorzitterKan (isLid : Bool) (statuten : Option Bool) : Bool := statuten.getD isLid

/-! ### Vergaderen op afstand (art. 5:127 lid 4–11) -/

/-- Een verzoek van leden om ook in een zaal te kunnen vergaderen (art. 5:127 lid 5–7). -/
@[artikel "5:127" 5, artikel "5:127" 6, artikel "5:127" 7]
structure Zaalverzoek where
  /-- De stemmen van de leden die het verzoek doen. -/
  stemmen : Nat
  /-- De stemmen die aan alle appartementseigenaars samen toekomen. -/
  totaal : Nat
  /-- Op papier; anders `elektronisch`, of alleen mondeling. -/
  schriftelijk : Bool := true
  elektronisch : Bool := false
  /-- Lid 6: de statuten bepalen dat een elektronisch verzoek niet genoeg is. -/
  statutenWeigerenElektronisch : Bool := false
  /-- De dag waarop het is "ingediend bij degene die de vergadering van eigenaars bijeen heeft geroepen". -/
  ingediend : Dag
  deriving DecidableEq, Repr

/-- Art. 5:127 lid 4 met art. IV lid 4 van Stb. 2026, 161: kan wie deze vergadering bijeenroept, zelf voor een digitale of hybride vergadering kiezen? Niet vóór 2027, en niet als de vereniging in 2027 voor het oude recht kiest: art. 5:127 zei toen niets over vergaderen op afstand. -/
@[artikel "5:127" 4]
def art5_127_lid4_beschikbaar (vergadering : Dag) (kiestOud : Bool) : Bool := toegangsversie vergadering kiestOud == .vanaf2027

/-- **De VvE kan vanaf 1 januari 2027 online, tenzij zij dat jaar nog de oude regels volgt.** -/
theorem art5_127_lid4_vanaf : let n := Datum.nr ⟨2027, 1, 1⟩
    art5_127_lid4_beschikbaar (n - 1) false = false ∧ art5_127_lid4_beschikbaar n false = true ∧ art5_127_lid4_beschikbaar n true = false ∧ art5_127_lid4_beschikbaar (Datum.nr ⟨2028, 1, 1⟩) true = true := by decide +kernel

/-- Art. 5:127 lid 5–7: het verzoek telt: van leden met ten minste een vierde van de stemmen, schriftelijk (of elektronisch, tenzij de statuten anders bepalen), en "tot uiterlijk zeven dagen na de dag van de oproeping". Lezing: eindigt die termijn op een
zaterdag, zondag of feestdag, dan verlengt de Algemene termijnenwet haar. Een
verzoek kan door meer leden samen worden gedaan; losse verzoeken die elk te klein zijn, worden niet opgeteld (lezing). -/
@[artikel "5:127" 5, artikel "5:127" 6, artikel "5:127" 7]
def Zaalverzoek.geldig (z : Zaalverzoek) (opgeroepen : Dag) : Bool :=
  decide (0 < z.stemmen ∧ z.totaal ≤ 4 * z.stemmen) && (z.schriftelijk || (z.elektronisch && !z.statutenWeigerenElektronisch)) &&
    (AlgemeneTermijnenwet.einddag opgeroepen (.dagen 7)).any (z.ingediend ≤ ·)

/-- Art. 5:127 lid 4 en 5: hoe de vergadering toegankelijk moet zijn. Wie haar bijeenroept (`door`), kiest de vorm zelf; een regel in de statuten of een besluit van de eigenaars is niet nodig. Was zij alleen digitaal en telt een verzoek, dan moet er ook
een zaal komen. `none`: hij was niet bevoegd haar bijeen te roepen. -/
@[artikel "5:127" 2, artikel "5:127" 4, artikel "5:127" 5]
def art5_127_vorm (door : Vergaderdeelnemer) (gekozen : Toegangsvorm) (opgeroepen : Dag) (verzoeken : List Zaalverzoek) : Option Toegangsvorm :=
  if door.mag .bijeenroepen then some (if gekozen == .digitaal && verzoeken.any (·.geldig opgeroepen) then .hybride else gekozen) else none

/-- Art. 5:127 lid 5, tweede zin: wie de vergadering bijeenriep, moet de leden "hiervan onverwijld in kennis" stellen: er komt een zaal bij. -/
@[artikel "5:127" 5]
def art5_127_lid5_mededelen (gekozen : Toegangsvorm) (opgeroepen : Dag) (verzoeken : List Zaalverzoek) : Bool := gekozen == .digitaal && verzoeken.any (·.geldig opgeroepen)

/-- Art. 5:127 lid 4, 8 en 10: iemand kan op afstand meedoen aan een vergadering in deze vorm: het middel voldoet en geen voorwaarde staat in de weg. -/
@[artikel "5:127" 4, artikel "5:127" 8, artikel "5:127" 10]
def art5_127_opAfstand (v : Toegangsvorm) (m : Vergadermiddel) (metStemrecht : Bool) (voorwaarden : List Communicatievoorwaarde) : Bool := v.elektronisch && m.voldoet metStemrecht && voorwaarden.all (·.houdtNietTegen)

/-- **Een vierde van de stemmen kan binnen een week een zaal afdwingen als de VvE alleen online wil vergaderen.** Na de week, met minder stemmen of alleen mondeling kan dat niet; een e-mail is goed, tenzij de statuten anders zeggen. Een week die op
zondag eindigt, loopt door tot maandag. -/
theorem art5_127_zaalAfdwingen : let o := Datum.nr ⟨2027, 3, 1⟩; let z : Zaalverzoek := { stemmen := 25, totaal := 100, ingediend := o + 7 }; let v (x : Zaalverzoek) := art5_127_vorm .bestuur .digitaal o [x]
    v z = some .hybride ∧ v { z with stemmen := 24 } = some .digitaal ∧ v { z with ingediend := o + 8 } = some .digitaal ∧ v { z with schriftelijk := false } = some .digitaal ∧
    v { z with schriftelijk := false, elektronisch := true } = some .hybride ∧ v { z with schriftelijk := false, elektronisch := true, statutenWeigerenElektronisch := true } = some .digitaal ∧
    v { z with stemmen := 0, totaal := 0 } = some .digitaal ∧ art5_127_vorm .bestuur .digitaal (o - 1) [{ z with ingediend := o + 7 }] = some .hybride ∧ art5_127_vorm .bestuur .digitaal (o - 1) [{ z with ingediend := o + 8 }] = some .digitaal ∧
    art5_127_vorm .bestuur .fysiek o [z] = some .fysiek ∧ art5_127_lid5_mededelen .digitaal o [z] = true ∧ art5_127_lid5_mededelen .hybride o [z] = false := by decide +kernel

/-- **Na een geldig verzoek is een vergadering van eigenaars nooit alleen digitaal**, wie haar ook bijeenriep. -/
theorem art5_127_nooitAlleenDigitaal (door : Vergaderdeelnemer) (g : Toegangsvorm) (o : Dag) (l : List Zaalverzoek) (z : Zaalverzoek) (hz : z ∈ l) (h : z.geldig o = true) : art5_127_vorm door g o l ≠ some .digitaal := by
  have : l.any (·.geldig o) = true := List.any_eq_true.mpr ⟨z, hz, h⟩
  unfold art5_127_vorm; simp only [this, Bool.and_true]
  split <;> cases g <;> simp

/-- **Het bestuur van een VvE kan zelf voor online kiezen, dat van een vereniging heeft de leden nodig en dat van een nv of bv de statuten of een noodgeval** (art. 2:38 lid 6, 2:117a lid 1 en 2:227a lid 1). Een buitenstaander kan de VvE niet bijeenroepen. -/
theorem art5_127_wieBeslist (o : Dag) (n : Notering) (j : Bool) : art5_127_vorm .bestuur .digitaal o [] = some .digitaal ∧ art5_127_vorm .voorzitter .hybride o [] = some .hybride ∧ art5_127_vorm .buitenstaander .fysiek o [] = none ∧
    art2_38_toegestaan none false .digitaal = false ∧ ({} : Toegangsregeling).toegestaan n j .digitaal = false := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  cases n <;> cases j <;> rfl

/-- **Wie online naar de VvE komt, moet kunnen stemmen en meepraten.** Een eis die niet in de statuten of de oproeping staat, telt niet. Vooraf stemmen kan als de statuten het toelaten, vanaf de dertigste dag en niet eerder. -/
theorem art5_127_online : let eis : Communicatievoorwaarde := {}
    art5_127_opAfstand .digitaal {} true [eis] = true ∧ art5_127_opAfstand .digitaal {} true [{ eis with bijOproepingBekend := true }] = false ∧ art5_127_opAfstand .fysiek {} true [] = false ∧
    art5_127_opAfstand .hybride { beraadslaagt := false } true [] = false ∧ art5_127_opAfstand .hybride { stemt := false } false [] = true ∧ art5_127_opAfstand .hybride { stemt := false } true [] = false ∧ art2_38_voorafStem true [] 30 = true ∧ art2_38_voorafStem true [] 31 = false ∧ art2_38_voorafStem false [] 30 = false ∧ oproepingNoemtProcedure .hybride true false = false := by decide

/-- Waarover de gemeente voorstellen mag doen (art. 5:127a lid 1 onder b). -/
@[artikel "5:127a" 1]
inductive Gemeentevoorstel where
  | beheerEnOnderhoud | bijdragenReservefonds | anderLidmaatschap | samenstellingBestuur | uitbestedenBeheer
  /-- Iets anders, zoals een huisdierenverbod. -/
  | anders
  deriving DecidableEq, Repr

/-- Art. 5:127a lid 1: kan de kantonrechter de gemeente machtigen? Alleen als een gemeenschappelijk gedeelte ernstig dreigt niet aan de regels voor bestaande bouw (art. 4.3 Omgevingswet) te voldoen, en alleen voor deze voorstellen. -/
@[artikel "5:127a" 1]
def Gemeentevoorstel.kan (v : Gemeentevoorstel) (ernstigeDreiging gemeenschappelijkGedeelte gemachtigd : Bool) : Bool := ernstigeDreiging && gemeenschappelijkGedeelte && gemachtigd && v != .anders

vereist Omgevingswet art "4.3" lid 1 voor Gemeentevoorstel.kan omdat "art. 5:127a lid 1: de regels voor het in stand houden van bouwwerken"

/-- Art. 5:127a lid 1 onder c: kan de gemachtigde gemeente deze persoon de vergadering laten leiden? Wel een ander dan een bestuurslid; een bestuurslid niet. -/
@[artikel "5:127a" 1]
def art5_127a_kanLeiden (gemachtigd isBestuurslid : Bool) : Bool := gemachtigd && !isBestuurslid

/-- Art. 5:127a lid 3: welk rechtsmiddel staat tegen de beschikking open? "Generlei voorziening", behalve cassatie in het belang der wet, net als bij de machtiging in een nv (art. 2:111 lid 3). -/
@[artikel "5:127a" 3]
def art5_127a_lid3_open (r : Rechtsmiddel) : Bool := art2_111_lid3_open r

/-- **Het bestuur kan de machtiging van de gemeente niet in hoger beroep aanvechten en de vergadering niet zelf blijven leiden** (art. 5:127a lid 1 onder c en lid 3). -/
theorem art5_127a_lid3_geenBeroep : art5_127a_lid3_open .hogerBeroep = false ∧ art5_127a_lid3_open .cassatie = false ∧ art5_127a_lid3_open .cassatieInHetBelangDerWet = true ∧ art5_127a_kanLeiden true false = true ∧ art5_127a_kanLeiden true true = false ∧ art5_127a_kanLeiden false false = false := by decide

/-- Art. 5:127a lid 2: is de oproeping door de gemeente geldig? Zij vermeldt de machtiging en dat de gemeente betaalt, en volgt de wijze uit reglement of statuten. Dat de machtiging ten onrechte was gegeven, maakt niet uit. -/
@[artikel "5:127a" 2]
def art5_127a_oproepingGeldig (gemachtigd vermeldtMachtigingEnKosten opDeVoorgeschrevenWijze _tenOnrechteVerleend : Bool) : Bool := gemachtigd && vermeldtMachtigingEnKosten && opDeVoorgeschrevenWijze

/-- **Een slapende vereniging kan door de gemeente worden wakker gemaakt, maar pas als het gebouw gevaar loopt**, en alleen met voorstellen die het onderhoud dienen: over beheer en onderhoud, het reservefonds, een andere vereniging, het bestuur of een professionele beheerder. Over
huisdieren kan zij niets voorstellen. Zit het gevaar in één woning, dan helpt dit artikel niet. -/
theorem art5_127a_slapend (o : Bool) : ([.beheerEnOnderhoud, .bijdragenReservefonds, .anderLidmaatschap, .samenstellingBestuur, .uitbestedenBeheer].all fun v => Gemeentevoorstel.kan v true true true) = true ∧ Gemeentevoorstel.beheerEnOnderhoud.kan true false true = false ∧
    Gemeentevoorstel.beheerEnOnderhoud.kan false true true = false ∧ Gemeentevoorstel.beheerEnOnderhoud.kan true true false = false ∧ Gemeentevoorstel.anders.kan true true true = false ∧ art5_127a_oproepingGeldig true true true o = true ∧ art5_127a_oproepingGeldig true false true o = false ∧
    art5_127a_oproepingGeldig true true false o = false ∧ art5_127_voorzitterKan false none = false ∧ art5_127_voorzitterKan false (some true) = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Art. 5:128: de vergadering kan regels geven over het gebruik van de gemeenschappelijke gedeelten, voor zover het reglement er niets over zegt. Tegenover een gebruiker gelden zij na zijn instemming of een beslissing van de kantonrechter. -/
@[artikel "5:128" 1, artikel "5:128" 2]
def art5_128_regelGeldt (gemeenschappelijkGedeelte reglementRegeltHet : Bool) (gebruiker : Option Gebruikersregel) : Bool := gemeenschappelijkGedeelte && !reglementRegeltHet && gebruiker.all fun g => { g with vanVergadering := true }.geldt

/-- **"Geen fietsen in de hal" bindt de eigenaar meteen en zijn huurder pas als die ja zegt**, ook als de huurder na de regel kwam wonen. Bij een reglementsbepaling is dat anders (art. 5:120 lid 3). -/
theorem art5_128_fietsen : let huurder : Gebruikersregel := { overGebruikBeheerOnderhoud := true }
    art5_128_regelGeldt true false none = true ∧ art5_128_regelGeldt true false (some huurder) = false ∧ huurder.geldt = true ∧ art5_128_regelGeldt true false (some { huurder with ingestemd := .gegeven }) = true ∧
    art5_128_regelGeldt true true none = false ∧ art5_128_regelGeldt false false none = false := by decide

/-! ## Beheer en reservefonds (art. 5:126) -/

/-- Hoe de jaarlijkse reservering is bepaald (art. 5:126 lid 2). -/
@[artikel "5:126" 2]
inductive Reservering where
  /-- Onder a: volgens een onderhoudsplan voor de gemeenschappelijke gedeelten, met werk, kosten en een gelijkmatige toerekening. `bedrag`: door de vergadering ter uitvoering ervan vastgesteld. -/
  | onderhoudsplan (vastgesteld : Dag) (looptijdJaren : Nat) (volledigMetKosten : Bool) (bedrag : Nat)
  /-- Onder b: een deel van de herbouwwaarde. -/
  | herbouwwaarde (waarde : Nat)
  deriving DecidableEq, Repr

/-- Art. 5:126 lid 2: is een storting op dag `op` genoeg? Het plan is hoogstens vijf jaar oud en beslaat ten minste tien jaar. Onder b: een half procent van de herbouwwaarde. De plicht geldt alleen voor een gebouw dat (deels) voor bewoning is bestemd. -/
@[artikel "5:126" 2]
def Reservering.genoeg (r : Reservering) (storting : Nat) (op : Dag) (voorBewoning : Bool := true) : Bool := !voorBewoning || match r with
  | .onderhoudsplan vastgesteld looptijd volledig bedrag => decide (op ≤ jarenLater vastgesteld 5) && decide (10 ≤ looptijd) && volledig && decide (bedrag ≤ storting)
  | .herbouwwaarde waarde => decide (waarde ≤ 200 * storting)

/-- **Een flat met een herbouwwaarde van twee miljoen moet € 10.000 per jaar opzijzetten, tenzij een vers onderhoudsplan minder zegt.** Een plan van zes jaar oud telt niet meer. Voor een bedrijfsgebouw geldt geen minimum. -/
theorem art5_126_tweeMiljoen (op : Dag) : (Reservering.herbouwwaarde 200000000).genoeg 1000000 op = true ∧ (Reservering.herbouwwaarde 200000000).genoeg 999999 op = false ∧ (Reservering.herbouwwaarde 200000000).genoeg 0 op false = true ∧
    (Reservering.onderhoudsplan (Datum.nr ⟨2021, 3, 1⟩) 10 true 400000).genoeg 400000 (Datum.nr ⟨2026, 3, 1⟩) = true ∧ (Reservering.onderhoudsplan (Datum.nr ⟨2021, 3, 1⟩) 10 true 400000).genoeg 400000 (Datum.nr ⟨2026, 3, 2⟩) = false := by
  refine ⟨by simp [Reservering.genoeg], by simp [Reservering.genoeg], rfl, by decide +kernel, by decide +kernel⟩

/-- Waar het reservefonds staat (art. 5:126 lid 3). -/
@[artikel "5:126" 3]
structure Reserverekening where
  /-- Een afzonderlijke betaal- of spaarrekening op naam van de vereniging. -/
  afzonderlijkOpNaam : Bool
  /-- Afwijking bij reglement. -/
  reglementWijktAf : Bool := false
  /-- Afwijking bij besluit van de vergadering. -/
  besluit : Option VveStemming := none
  /-- Een bankgarantie op naam van de vereniging. -/
  bankgarantie : Bool := false
  deriving DecidableEq, Repr

/-- Art. 5:126 lid 3: staat het geld goed? De eis geldt voor "een gebouw als bedoeld in het vorige lid, aanhef", dus een dat geheel of deels voor bewoning is bestemd. -/
@[artikel "5:126" 3]
def Reserverekening.voldoet (r : Reserverekening) (voorBewoning : Bool := true) : Bool := !voorBewoning || r.afzonderlijkOpNaam || r.reglementWijktAf || r.besluit.any (·.vierVijfde) || r.bankgarantie

vereist WetOpHetFinancieelToezicht art "1:1" voor Reserverekening omdat "art. 5:126 lid 3: betaalrekening en spaarrekening"

/-- **Een gewone meerderheid kan het spaargeld niet op de rekening van de penningmeester zetten**: daarvoor moet vier vijfde van alle stemmen zijn, of er moet een bankgarantie of een bepaling in het reglement zijn (`art5_126_uitwegen`). -/
theorem art5_126_penningmeester : Reserverekening.voldoet { afzonderlijkOpNaam := false } = false ∧ Reserverekening.voldoet { afzonderlijkOpNaam := false, besluit := some ⟨7, 0, 10, none⟩ } = false ∧ Reserverekening.voldoet { afzonderlijkOpNaam := false, besluit := some ⟨8, 0, 10, none⟩ } = true ∧
    Reserverekening.voldoet { afzonderlijkOpNaam := false, bankgarantie := true } = true := by decide

/-- **Elke uitweg van art. 5:126 lid 3 is op zichzelf genoeg**: een eigen rekening, het reglement of een bankgarantie. -/
theorem art5_126_uitwegen (r g : Bool) (b : Option VveStemming) : Reserverekening.voldoet ⟨true, r, b, g⟩ = true ∧ Reserverekening.voldoet ⟨false, true, b, g⟩ = true ∧ Reserverekening.voldoet ⟨false, r, b, true⟩ = true := by
  simp [Reserverekening.voldoet]

/-- **Een bedrijfsverzamelgebouw mag zijn reserve op de gewone rekening zetten**, zonder besluit of garantie; zodra er ook iemand woont niet meer (art. 5:126 lid 3). -/
theorem art5_126_lid3_bedrijfsgebouw (r : Reserverekening) : r.voldoet false = true ∧ Reserverekening.voldoet { afzonderlijkOpNaam := false } true = false := ⟨rfl, rfl⟩

/-- Het reservefonds van een vereniging: hoe de reservering is bepaald, wat er dit jaar in ging en waar het staat (art. 5:126 lid 1–3). -/
@[artikel "5:126" 1, artikel "5:126" 2, artikel "5:126" 3]
structure Reservefonds where
  reservering : Reservering
  storting : Nat
  rekening : Reserverekening
  deriving DecidableEq, Repr

/-- Art. 5:126 lid 1–3: doet de vereniging wat zij moet doen? Een fonds moet er altijd zijn (lid 1); hoeveel erin gaat en waar het staat, regelt de wet alleen voor een gebouw met woningen (lid 2 en 3). -/
@[artikel "5:126" 1, artikel "5:126" 2, artikel "5:126" 3]
def art5_126_reserveInOrde (fonds : Option Reservefonds) (op : Dag) (voorBewoning : Bool) : Bool := fonds.any fun f => f.reservering.genoeg f.storting op voorBewoning && f.rekening.voldoet voorBewoning

/-- Art. 5:126 lid 1: waar het fonds voor is: "andere dan de gewone jaarlijkse kosten". -/
@[artikel "5:126" 1]
def art5_126_uitReservefonds (gewoneJaarlijkseKosten : Bool) : Bool := !gewoneJaarlijkseKosten

/-- **Ook een kantoorgebouw moet een reservefonds hebben, al mag er weinig in zitten.** Voor woningen moet het bedrag kloppen en het geld apart staan. De schoonmaak van elke week betaalt men er niet uit, een nieuw dak wel. -/
theorem art5_126_lid1_kantoor (op : Dag) (b : Bool) : let f (storting : Nat) (apart : Bool) : Option Reservefonds := some ⟨.herbouwwaarde 200000000, storting, { afzonderlijkOpNaam := apart }⟩
    art5_126_reserveInOrde none op b = false ∧ art5_126_reserveInOrde (f 0 false) op false = true ∧ art5_126_reserveInOrde (f 1000000 true) op true = true ∧ art5_126_reserveInOrde (f 0 true) op true = false ∧ art5_126_reserveInOrde (f 1000000 false) op true = false ∧
    art5_126_uitReservefonds true = false ∧ art5_126_uitReservefonds false = true := by
  simp [art5_126_reserveInOrde, Reservering.genoeg, Reserverekening.voldoet, art5_126_uitReservefonds]

/-- Hoeveel van de vereniging de eerste eigenaar heeft overgedragen (art. 5:126 lid 7). -/
@[artikel "5:126" 7]
structure VveOverdrachtsstand where
  overgedragenRechten : Nat
  rechten : Nat
  /-- De stemmen die aan de overgedragen rechten zijn verbonden. -/
  overgedragenStemmen : Nat
  stemmen : Nat
  deriving DecidableEq, Repr

/-- Art. 5:126 lid 7: is twee derde overgedragen? Leeskeuze: "daaronder mede begrepen het aan die appartementsrechten verbonden aantal stemmen" vraagt twee derde van de rechten en ook van de stemmen. Andere lezing: de stemmen gaan alleen met de rechten mee, en alleen de rechten worden
geteld. -/
@[artikel "5:126" 7]
def VveOverdrachtsstand.tweeDerde (o : VveOverdrachtsstand) : Bool := decide (2 * o.rechten ≤ 3 * o.overgedragenRechten) && decide (2 * o.stemmen ≤ 3 * o.overgedragenStemmen)

/-- Wat de vereniging doet (art. 5:126 lid 1 en 4–7). -/
@[artikel "5:126" 1, artikel "5:126" 4, artikel "5:126" 5, artikel "5:126" 6, artikel "5:126" 7]
inductive VveHandeling where
  /-- Lid 1: beheer; `privegedeelte`: van een gedeelte dat als afzonderlijk geheel wordt gebruikt. -/
  | beheer (privegedeelte : Bool)
  /-- Lid 4: een geldlening; `reglementVerbiedt`: uitdrukkelijk. -/
  | geldlening (reglementVerbiedt : Bool)
  /-- Lid 5: de eigenaars in en buiten rechte vertegenwoordigen. -/
  | vertegenwoordigen (binnenBevoegdheid : Bool)
  /-- Lid 6: optreden tegen een eigenaar of iemand die van hem een gebruiksrecht heeft, wegens plichten tegenover elkaar uit wet of reglement. -/
  | nalevingAfdwingen (plichtUitWetOfReglement : Bool)
  /-- Lid 7: een onderhoudscontract dat op `ingang` begint; `afloop` is de eerste dag waarop het niet meer geldt. -/
  | onderhoudscontract (ingang afloop : Dag) (stand : VveOverdrachtsstand)
  deriving DecidableEq, Repr

/-- Art. 5:126 lid 1 en 4–7: is de vereniging bevoegd? Een contract van meer dan een jaar mag pas als twee derde is overgedragen. Het jaar begint op de dag van ingang, dus op de dag volgende op de dag ervoor (`termijnEinde`); zo telt ook een jaar dat op 29 februari begint tot en met 28 februari. -/
@[artikel "5:126" 1, artikel "5:126" 4, artikel "5:126" 5, artikel "5:126" 6, artikel "5:126" 7]
def VveHandeling.bevoegd : VveHandeling → Bool
  | .beheer prive => !prive
  | .geldlening verbiedt => !verbiedt
  | .vertegenwoordigen b | .nalevingAfdwingen b => b
  | .onderhoudscontract ingang afloop stand => decide (afloop ≤ termijnEinde (ingang - 1) 1 + 1) || stand.tweeDerde

/-- **Een projectontwikkelaar kan de eerste bewoners niet opzadelen met zijn eigen onderhoudsbedrijf voor tien jaar.** Zolang er minder dan twee van de drie appartementen zijn overgedragen, mag een contract hoogstens een jaar duren; anderhalf jaar is al te lang. -/
theorem art5_126_ontwikkelaar : let i := Datum.nr ⟨2026, 3, 1⟩; let c (afloop : Datum) (overgedragen : Nat) := (VveHandeling.onderhoudscontract i afloop.nr ⟨overgedragen, 30, overgedragen, 30⟩).bevoegd
    c ⟨2036, 3, 1⟩ 19 = false ∧ c ⟨2036, 3, 1⟩ 20 = true ∧ c ⟨2027, 3, 1⟩ 0 = true ∧ c ⟨2027, 3, 2⟩ 0 = false ∧ c ⟨2027, 9, 1⟩ 0 = false := by decide +kernel

/-- **Ook op een schrikkeldag begint een heel jaar** (art. 5:126 lid 7). Ingegaan op 29 februari 2028: tot en met 28 februari 2029 is een jaar, een dag langer niet. En van 1 maart 2027 tot en met 29 februari 2028 is ook een jaar. -/
theorem art5_126_lid7_schrikkeldag : let c (ingang afloop : Datum) := (VveHandeling.onderhoudscontract ingang.nr afloop.nr ⟨0, 30, 0, 30⟩).bevoegd
    c ⟨2028, 2, 29⟩ ⟨2029, 3, 1⟩ = true ∧ c ⟨2028, 2, 29⟩ ⟨2029, 3, 2⟩ = false ∧ c ⟨2027, 3, 1⟩ ⟨2028, 3, 1⟩ = true ∧ c ⟨2027, 3, 1⟩ ⟨2028, 3, 2⟩ = false := by decide +kernel

/-- **Houdt de ontwikkelaar de grote appartementen met de meeste stemmen, dan telt het nog niet als twee derde** (art. 5:126 lid 7): 20 van de 30 appartementen overgedragen, maar met 40 van de 100 stemmen. -/
theorem art5_126_lid7_stemmen : VveOverdrachtsstand.tweeDerde ⟨20, 30, 40, 100⟩ = false ∧ VveOverdrachtsstand.tweeDerde ⟨20, 30, 67, 100⟩ = true ∧ VveOverdrachtsstand.tweeDerde ⟨20, 30, 66, 100⟩ = false ∧ VveOverdrachtsstand.tweeDerde ⟨19, 30, 90, 100⟩ = false := by decide

/-- **De vereniging beheert het trappenhuis, niet uw keuken.** Lenen mag zij, tenzij het reglement dat uitdrukkelijk verbiedt; zij vertegenwoordigt de eigenaars binnen haar bevoegdheid en treedt op tegen wie wet of reglement schendt (art. 5:126 lid 1 en 4–6). -/
theorem art5_126_bevoegd (b : Bool) : (VveHandeling.beheer b).bevoegd = !b ∧ (VveHandeling.geldlening b).bevoegd = !b ∧ (VveHandeling.vertegenwoordigen b).bevoegd = b ∧ (VveHandeling.nalevingAfdwingen b).bevoegd = b := ⟨rfl, rfl, rfl, rfl⟩

/-! ## Vernietiging van een besluit (art. 5:130) -/

/-- Een verzoek om een besluit te vernietigen (art. 5:130). -/
@[artikel "5:130" 1, artikel "5:130" 2]
structure VveVernietigingsverzoek where
  gebreken : Besluitgebreken
  /-- Iemand die volgens art. 2:15 lid 3 vernietiging kan vorderen. -/
  bevoegdeVerzoeker : Bool := true
  /-- De eerste dag waarop hij van het besluit kennisnam of kon kennisnemen. -/
  kennisVanaf : Dag
  verzoekOp : Dag

/-- Art. 5:130 lid 1 en 2: kan de kantonrechter vernietigen? Het verzoek moet binnen een maand na de dag van (mogelijke) kennisneming. -/
@[artikel "5:130" 1, artikel "5:130" 2]
def VveVernietigingsverzoek.toewijsbaar (v : VveVernietigingsverzoek) : Bool :=
  v.gebreken.geldigheid == .vernietigbaar && v.bevoegdeVerzoeker && (AlgemeneTermijnenwet.einddag v.kennisVanaf (.maanden 1)).any (v.verzoekOp ≤ ·)

/-- **In een flat heeft men een maand om een besluit aan te vechten, in een gewone vereniging een jaar** (art. 2:15 lid 5). Wie de notulen op 2 maart kreeg, is op 3 april te laat. Ook wie ze niet las: "heeft kunnen kennis nemen" is genoeg. -/
theorem art5_130_maand : let d := Datum.nr ⟨2026, 3, 2⟩; let g : Besluitgebreken := { totstandkomingsgebrek := true }
    VveVernietigingsverzoek.toewijsbaar { gebreken := g, kennisVanaf := d, verzoekOp := Datum.nr ⟨2026, 4, 2⟩ } = true ∧ VveVernietigingsverzoek.toewijsbaar { gebreken := g, kennisVanaf := d, verzoekOp := Datum.nr ⟨2026, 4, 3⟩ } = false ∧
    ((VernietigingsvorderingBesluit.belanghebbende true true).uitslag g true (some d) none none (Datum.nr ⟨2027, 3, 2⟩)).1 = true := by decide +kernel

/-- Art. 5:130 lid 3 en 5:138: de laatste dag voor hoger beroep: een maand na de dagtekening van de eindbeschikking. -/
@[artikel "5:130" 3, artikel "5:138"]
def vveHogerBeroepTot (eindbeschikking : Dag) : Option Dag := AlgemeneTermijnenwet.einddag eindbeschikking (.maanden 1)

/-- Art. 5:130 lid 3 en 4: alle stemgerechtigden en de vereniging worden bij name opgeroepen, en de rechter kan het besluit schorsen zolang niet onherroepelijk is beslist. Eerst of de oproeping volledig is, dan of schorsing kan. -/
@[artikel "5:130" 3, artikel "5:130" 4]
def art5_130_procedure (stemgerechtigden opgeroepen : List String) (verenigingOpgeroepen onherroepelijkBeslist : Bool) : Bool × Bool := (verenigingOpgeroepen && stemgerechtigden.all opgeroepen.contains, !onherroepelijkBeslist)

/-- Alleen de vereniging oproepen is niet genoeg: elke stemgerechtigde moet bij name. Hoger beroep tegen een beschikking van 2 maart 2026 kan tot en met 2 april. -/
theorem art5_130_oproepen : art5_130_procedure ["A", "B"] ["A"] true false = (false, true) ∧ art5_130_procedure ["A", "B"] ["A", "B"] true true = (true, false) ∧ vveHogerBeroepTot (Datum.nr ⟨2026, 3, 2⟩) = some (Datum.nr ⟨2026, 4, 2⟩) := by decide +kernel

/-! ## Het bestuur (art. 5:131–5:134) -/

/-- Art. 5:131 lid 1 en 5:135 met 2:45 lid 4: wie de vereniging tegenover derden vertegenwoordigt. -/
@[artikel "5:131" 1, artikel "5:135"]
inductive Vertegenwoordiger where
  /-- Een bestuurder; `statutenAnders`: bij meer bestuurders wijken de statuten af van de regel dat ieder alleen bevoegd is. -/
  | bestuurder (meerBestuurders statutenAnders : Bool)
  /-- Iemand anders, aangewezen in de statuten (art. 2:45 lid 4). -/
  | statutairAangewezen
  | anderLid
  deriving DecidableEq, Repr

/-- Art. 5:131 lid 1 en 5:135: kan deze persoon de vereniging alleen binden? -/
@[artikel "5:131" 1, artikel "5:135"]
def Vertegenwoordiger.alleenBevoegd : Vertegenwoordiger → Bool
  | .bestuurder meer anders => !(meer && anders)
  | .statutairAangewezen => true
  | .anderLid => false

/-- Art. 5:131 lid 1: het aantal bestuurders: één, tenzij de statuten er meer noemen. -/
@[artikel "5:131" 1]
def art5_131_aantal (statuten : Option Nat) : Nat := max 1 (statuten.getD 1)

/-- **Een vereniging van eigenaars heeft standaard één bestuurder, en die mag alles alleen tekenen.** -/
theorem art5_131_eenBestuurder (a : Bool) : art5_131_aantal none = 1 ∧ (Vertegenwoordiger.bestuurder false a).alleenBevoegd = true ∧ (Vertegenwoordiger.bestuurder true true).alleenBevoegd = false ∧ Vertegenwoordiger.anderLid.alleenBevoegd = false := by cases a <;> decide

/-- Noemen de statuten drie bestuurders, dan zijn het er drie; minder dan een kan niet (art. 5:131 lid 1). -/
theorem art5_131_drieBestuurders : art5_131_aantal (some 3) = 3 ∧ art5_131_aantal (some 0) = 1 := by decide

/-- Wat de vergadering met een bestuurder kan doen (art. 5:131 lid 2). -/
@[artikel "5:131" 2]
inductive Bestuurdersbesluit where
  /-- "Al dan niet uit de leden". -/
  | benoemen (isLid : Bool)
  /-- "Te allen tijde". -/
  | schorsen
  /-- "Te allen tijde". -/
  | ontslaan
  /-- De rechter veroordeelt tot herstel van de dienstbetrekking. -/
  | herstelDoorRechter
  deriving DecidableEq, Repr

/-- Art. 5:131 lid 2: komt het tot stand? Benoemen, schorsen en ontslaan doet de vergadering, met een gewoon besluit en zonder dat het tijdstip of het lidmaatschap uitmaakt. Herstel van de dienstbetrekking kan de rechter niet uitspreken; een vergoeding verbiedt dit lid niet. -/
@[artikel "5:131" 2]
def Bestuurdersbesluit.totStand (b : Bestuurdersbesluit) (doorVergadering : Bool) (s : VveStemming) : Bool := match b with
  | .benoemen _ | .schorsen | .ontslaan => doorVergadering && s.aangenomen
  | .herstelDoorRechter => false

/-- **De vergadering kan een beheerder van buiten benoemen en hem op elk moment met een gewone meerderheid wegsturen**; terug in dienst brengt de rechter hem niet. Het bestuur kan zichzelf niet aanvullen. -/
theorem art5_131_lid2_beheerder (l v : Bool) (s : VveStemming) : let ja : VveStemming := ⟨6, 4, 10, none⟩
    (Bestuurdersbesluit.benoemen l).totStand true ja = true ∧ Bestuurdersbesluit.schorsen.totStand true ja = true ∧ Bestuurdersbesluit.ontslaan.totStand true ja = true ∧ Bestuurdersbesluit.ontslaan.totStand true ⟨5, 5, 10, none⟩ = false ∧ (Bestuurdersbesluit.benoemen l).totStand false s = false ∧
    Bestuurdersbesluit.herstelDoorRechter.totStand v s = false := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Art. 5:131 lid 3 en 4: beheert het bestuur het geld en voert het de besluiten van de vergadering uit? Ja, tenzij de statuten of een besluit van de vergadering anders bepalen. `none`: zij zwijgen. Leeskeuze: regelen de statuten het zelf, dan gaan zij voor; een besluit dat daartegen ingaat, is in
strijd met de statuten (art. 2:14). Andere lezing: lid 4 laat de vergadering ook dan afwijken. -/
@[artikel "5:131" 3, artikel "5:131" 4]
def art5_131_bestuurDoetHet (statuten vergadering : Option Bool) : Bool := (statuten <|> vergadering).getD true

/-- **Zonder andere afspraak beheert het bestuur de kas; de vergadering kan dat bij besluit een ander laten doen.** Wat de statuten bepalen, gaat voor. -/
theorem art5_131_lid3_kas (b : Bool) (v : Option Bool) : art5_131_bestuurDoetHet none none = true ∧ art5_131_bestuurDoetHet none (some b) = b ∧ art5_131_bestuurDoetHet (some b) v = b := ⟨rfl, rfl, rfl⟩

/-- Art. 5:131 lid 4: een besluit van de vergadering dat van lid 3 afwijkt of het bestuur een aanwijzing geeft, werkt alleen tegen een wederpartij die het kende of behoorde te kennen. Wie goede reden tot twijfel had, geldt als iemand die het behoorde te kennen (art. 3:11). -/
@[artikel "5:131" 4]
def art5_131_tegenWederpartij (beperktBijBesluit : Bool) (w : Wetenschap) : Bool := beperktBijBesluit && !w.teGoederTrouw

/-- **Een schilder die goede reden had om aan de toestemming te twijfelen en niets navroeg, kan zich niet op zijn onwetendheid beroepen**, ook niet als navraag onmogelijk was. Mocht hij na navraag gerust zijn, dan houdt hij zijn contract. -/
theorem art5_131_lid4_twijfel (w : Wetenschap) (h : w.redenTotTwijfel = true) (hn : w.twijfelWeggenomen = false ∨ w.onderzoekOnmogelijk = true) : art5_131_tegenWederpartij true w = true ∧
    art5_131_tegenWederpartij true { redenTotTwijfel := true, twijfelWeggenomen := true } = false := by
  refine ⟨?_, rfl⟩
  rcases hn with hn | hn <;> simp [art5_131_tegenWederpartij, Wetenschap.teGoederTrouw, h, hn]

/-- **De vergadering kan het bestuur verbieden een dure schilder te nemen, maar de schilder die daar niets van weet, houdt zijn contract.** -/
theorem art5_131_schilder : art5_131_tegenWederpartij true {} = false ∧ art5_131_tegenWederpartij true { behoordeTeKennen := true } = true ∧ art5_131_tegenWederpartij true { kende := true } = true ∧ art5_131_tegenWederpartij false { kende := true } = false := ⟨rfl, rfl, rfl, rfl⟩

/-- Art. 5:132: moet een eigenaar of gebruiker een bestuurder, of iemand die deze aanwijst, binnenlaten? Alleen als de taak van het bestuur dat nodig maakt. -/
@[artikel "5:132"]
def art5_132_toegang (bestuurderOfAangewezene noodzakelijkVoorTaak : Bool) : Bool := bestuurderOfAangewezene && noodzakelijkVoorTaak

/-- **De bestuurder mag binnen om een lek te zoeken, niet om te kijken of er een hond is**, en een buur mag dat nooit uit zichzelf. -/
theorem art5_132_lek : art5_132_toegang true true = true ∧ art5_132_toegang true false = false ∧ art5_132_toegang false true = false := by decide

/-- Wie het bestuur waarneemt (art. 5:133). -/
@[artikel "5:133" 1, artikel "5:133" 2]
inductive Bestuurswaarnemer where
  | overigeBestuurders | voorzitter | andereVoorziening
  deriving DecidableEq, Repr

/-- Art. 5:133: bij belet of ontstentenis van het bestuur treedt de voorzitter op, tenzij statuten of vergadering iets anders regelen (lid 1). Bij een tegenstrijdig belang van een bestuurder nemen de andere bestuurders het over, en bij hun belet of ontstentenis de voorzitter (lid 2). Leeskeuze: lid 2 kent geen
andere voorziening. -/
@[artikel "5:133" 1, artikel "5:133" 2]
def art5_133_waarnemer (tegenstrijdigBelang andereBestuurdersBeschikbaar andereVoorziening : Bool) : Bestuurswaarnemer :=
  if tegenstrijdigBelang then (if andereBestuurdersBeschikbaar then .overigeBestuurders else .voorzitter) else if andereVoorziening then .andereVoorziening else .voorzitter

/-- **Wil de enige bestuurder zijn eigen schildersbedrijf inhuren, dan tekent de voorzitter.** -/
theorem art5_133_eigenBedrijf (v : Bool) : art5_133_waarnemer true false v = .voorzitter ∧ art5_133_waarnemer true true v = .overigeBestuurders ∧ art5_133_waarnemer false false true = .andereVoorziening := ⟨rfl, rfl, rfl⟩

/-- Art. 5:134: een exploot of kennisgeving aan de gezamenlijke eigenaars kan bij een bestuurder worden gedaan, ook zonder hun namen. Hij geeft de inhoud onverwijld door. Eerst of zij geldig is, dan of de bestuurder zijn plicht deed. -/
@[artikel "5:134" 1, artikel "5:134" 2]
def art5_134_kennisgeving (aanBestuurder metAlleNamen onverwijldDoorgegeven : Bool) : Bool × Bool := (aanBestuurder || metAlleNamen, !aanBestuurder || onverwijldDoorgegeven)

/-- **Een dagvaarding bij de bestuurder geldt tegen alle eigenaars, ook als hij haar laat liggen.** -/
theorem art5_134_blijftLiggen : art5_134_kennisgeving true false false = (true, false) ∧ (art5_134_kennisgeving false false true).1 = false := by decide

/-- Zonder de namen van alle eigenaars moet het exploot naar een bestuurder; met alle namen hoeft dat niet. Een bestuurder die het doorgeeft, doet zijn plicht. -/
theorem art5_134_namen (d : Bool) : art5_134_kennisgeving false true d = (true, true) ∧ art5_134_kennisgeving true false true = (true, true) := by cases d <;> decide

/-- **De jaarstukken volgen de regels van een gewone vereniging** (art. 5:135 met 2:48): een vergadering binnen zes maanden na het boekjaar, en zonder accountant een kascommissie van twee leden die niet in het bestuur zitten. -/
theorem art5_135_kascommissie : Boek2bepaling.geldtVoorVve { artikel := 48, lid := 2 } = true ∧ art2_48_kascommissie false none 1 true true true = false ∧ art2_48_kascommissie false none 2 true true true = true ∧
    art2_48_gewoneStukken {} (Datum.nr ⟨2025, 12, 31⟩) (some (Datum.nr ⟨2026, 7, 1⟩)) none true true true = false ∧
    art2_48_gewoneStukken {} (Datum.nr ⟨2025, 12, 31⟩) (some (Datum.nr ⟨2026, 6, 30⟩)) none true true true = true ∧ Vertegenwoordiger.statutairAangewezen.alleenBevoegd = art2_45_vertegenwoordigt (.anderVolgensStatuten true) false .geen {} false false none 0 := by decide +kernel

/-! ## Verzekering en herstel (art. 5:136 en 5:138) -/

/-- Art. 5:136 lid 1: wie volgens het reglement moet verzekeren, vertegenwoordigt de eigenaars bij de verzekeraar en beheert het geld. Lid 5: het reglement kan anders bepalen. -/
@[artikel "5:136" 1, artikel "5:136" 5]
def art5_136_beheerder (moetVerzekeren : String) (reglementAnders : Option String) : String := reglementAnders.getD moetVerzekeren

/-- Een grond om verzekeringsgeld uit te keren aan de eigenaars (art. 5:136 lid 4). -/
@[artikel "5:136" 4]
inductive Uitkeringsgrond where
  /-- a: na het herstel is er over; het bedrag. -/
  | overschotNaHerstel (over : Nat)
  /-- b: de vergadering besloot op deze dag van (verder) herstel af te zien. -/
  | afgezienVanHerstel (besloten : Dag)
  /-- c -/
  | splitsingOpgeheven
  /-- Geen van deze: het geld is voor herstel (lid 2). -/
  | geen
  deriving DecidableEq, Repr

/-- Art. 5:136 lid 2 en 4: wat op dag `op` mag worden uitgekeerd, naar het "hem toekomende aandeel in de assurantiepenningen": `v` bevat dus de aandelen van art. 5:113 lid 1, niet de verhouding waarin de kosten worden gedragen (lid 2). Leeskeuze: na een besluit om niet te herstellen moeten drie hele maanden voorbij zijn, geteld vanaf de dag na het besluit ("verlopen nadat"; `termijnEindeMaanden`), zoals art. 5:140b lid 2 met zoveel woorden zegt. Andere lezing: de dag van het besluit telt mee en uitkeren kan een dag eerder. Lid 5: `volgensReglement` is het bedrag dat een afwijkend reglement nu laat uitkeren. -/
@[artikel "5:136" 2, artikel "5:136" 4, artikel "5:136" 5]
def Uitkeringsgrond.uitkering (g : Uitkeringsgrond) (v : Appartementsverdeling) (penningen : Nat) (op : Dag) (volgensReglement : Option Nat := none) : List Nat := v.bijdragen <| (volgensReglement.map (min · penningen)).getD <| match g with
  | .overschotNaHerstel over => min over penningen
  | .afgezienVanHerstel besloten => if termijnEindeMaanden besloten 3 < op then penningen else 0
  | .splitsingOpgeheven => penningen
  | .geen => 0

/-- **Na een brand gaat het verzekeringsgeld naar het gebouw, niet naar de bewoners.** Besluiten zij niet te herstellen, dan is er drie maanden om daar nog op terug te komen: na een besluit op 15 januari 2026 kan de uitkering vanaf 16 april. -/
theorem art5_136_brand (op : Dag) : let v : Appartementsverdeling := ⟨["A", "B"], none⟩; let g := Uitkeringsgrond.afgezienVanHerstel (Datum.nr ⟨2026, 1, 15⟩)
    Uitkeringsgrond.geen.uitkering v 1000 op = [0, 0] ∧ g.uitkering v 1000 (Datum.nr ⟨2026, 4, 15⟩) = [0, 0] ∧ g.uitkering v 1000 (Datum.nr ⟨2026, 4, 16⟩) = [500, 500] ∧ (Uitkeringsgrond.overschotNaHerstel 200).uitkering v 1000 op = [100, 100] ∧
    art5_136_beheerder "vereniging" none = "vereniging" := by
  refine ⟨by simp [Uitkeringsgrond.uitkering, Appartementsverdeling.bijdragen, Appartementsverdeling.delen, evenredig], by decide +kernel, by decide +kernel, by simp [Uitkeringsgrond.uitkering, Appartementsverdeling.bijdragen, Appartementsverdeling.delen, evenredig], rfl⟩

/-- **Voordat er een grond is, wordt er geen cent uitgekeerd** (art. 5:136 lid 4: "geschiedt slechts"), ook niet aan de enige eigenaar. -/
theorem art5_136_lid4_geenCent (p : Nat) (d : Dag) : let v : Appartementsverdeling := ⟨["A"], none⟩
    Uitkeringsgrond.geen.uitkering v p d = [0] ∧ (Uitkeringsgrond.afgezienVanHerstel (Datum.nr ⟨2026, 1, 15⟩)).uitkering v p (Datum.nr ⟨2026, 4, 15⟩) = [0] := by
  refine ⟨by simp [Uitkeringsgrond.uitkering, Appartementsverdeling.bijdragen, Appartementsverdeling.delen, evenredig], ?_⟩
  have h : ¬ termijnEindeMaanden (Datum.nr ⟨2026, 1, 15⟩) 3 < Datum.nr ⟨2026, 4, 15⟩ := by decide +kernel
  simp [Uitkeringsgrond.uitkering, Appartementsverdeling.bijdragen, Appartementsverdeling.delen, evenredig, h]

/-- Art. 5:136 lid 2, tweede zin, met 5:119 lid 2: een eigen verbouwing telt bij het herstel alleen mee als de eigenaar haar tijdig aan de vereniging had gemeld. Lid 5: `volgensReglement` zegt of zij volgens een afwijkend reglement meetelt. -/
@[artikel "5:136" 2, artikel "5:136" 5]
def art5_136_waardeVoorVerhouding (waardeZonderVerbouwing verbouwing : Nat) (tijdigGemeld : Bool) (volgensReglement : Option Bool := none) : Nat := waardeZonderVerbouwing + if volgensReglement.getD tijdigGemeld then verbouwing else 0

/-- **Wie zijn dure badkamer niet meldde, krijgt na de brand een gewone terug**, tenzij het reglement anders bepaalt. -/
theorem art5_136_badkamer (w b : Nat) (g : Bool) : art5_136_waardeVoorVerhouding w b false = w ∧ art5_136_waardeVoorVerhouding w b true = w + b ∧ art5_136_waardeVoorVerhouding w b g (some true) = w + b ∧ art5_136_waardeVoorVerhouding w b g (some false) = w := ⟨rfl, rfl, rfl, rfl⟩

/-- **Het reglement kan ook de uitkering anders regelen** (art. 5:136 lid 5), zoals meteen na het besluit om niet te herstellen of juist helemaal niet. Meer dan er is, kan niemand uitkeren. -/
theorem art5_136_lid5_uitkering (d : Dag) : let v : Appartementsverdeling := ⟨["A", "B"], none⟩; let g := Uitkeringsgrond.afgezienVanHerstel d
    g.uitkering v 1000 d (some 1000) = [500, 500] ∧ Uitkeringsgrond.splitsingOpgeheven.uitkering v 1000 d = [500, 500] ∧ Uitkeringsgrond.splitsingOpgeheven.uitkering v 1000 d (some 0) = [0, 0] ∧ Uitkeringsgrond.geen.uitkering v 1000 d (some 5000) = [500, 500] := by
  simp [Uitkeringsgrond.uitkering, Appartementsverdeling.bijdragen, Appartementsverdeling.delen, evenredig]

/-- Art. 5:136 lid 3: hoe schade aan een privégedeelte wordt hersteld: "zoveel mogelijk volgens de aanwijzingen" van de eigenaar van dat gedeelte. Zijn die niet uitvoerbaar of gaf hij er geen, dan volgens het plan van wie herstelt. -/
@[artikel "5:136" 3]
def art5_136_wijzeVanHerstel (aanwijzing : Option String) (mogelijk : Bool) (plan : String) : String := if mogelijk then aanwijzing.getD plan else plan

/-- **Na de brand kiest de bewoner zelf de keuken, niet de vereniging**, zolang het kan. -/
theorem art5_136_lid3_keuken (k p : String) (m : Bool) : art5_136_wijzeVanHerstel (some k) true p = k ∧ art5_136_wijzeVanHerstel (some k) false p = p ∧ art5_136_wijzeVanHerstel none m p = p := by cases m <;> exact ⟨rfl, rfl, rfl⟩

/-- Art. 5:138, eerste zin: kan deze kantonrechter het geschil beslissen? Het gaat over herstel of de wijze ervan, "de meest gerede partij" verzoekt het, en het gebouw ligt (grotendeels) in zijn arrondissement. -/
@[artikel "5:138"]
def art5_138_kanBeslissen (overHerstel doorMeestGeredePartij : Bool) (ligging : List (String × Nat)) (arrondissement : String) : Bool := overHerstel && doorMeestGeredePartij && gebouwKantonrechter ligging arrondissement

/-- **Ruzie over het herstel na brand gaat naar de kantonrechter van het gebouw**, waar de verzekeraar of de beheerder ook zit. Hoger beroep moet binnen een maand (`vveHogerBeroepTot`). -/
theorem art5_138_geschil : art5_138_kanBeslissen true true [("Rotterdam", 1)] "Rotterdam" = true ∧ art5_138_kanBeslissen true true [("Rotterdam", 1)] "Amsterdam" = false ∧ art5_138_kanBeslissen false true [("Rotterdam", 1)] "Rotterdam" = false ∧ art5_138_kanBeslissen true false [("Rotterdam", 1)] "Rotterdam" = false := by decide

end Wetgeving.BurgerlijkWetboek
