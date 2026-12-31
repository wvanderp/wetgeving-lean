import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Echtscheiding
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.GeregistreerdPartnerschap
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Vermissing
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Verwantschap
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Gemeenschap
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Goederen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Rechtshandelingen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verhaal
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.WettelijkeRente

/-!
# Burgerlijk Wetboek Boek 4, titel 1: algemene bepalingen (art. 4:1–4:8)

Bron: BWBR0002761, toestand 1 juli 2025.
<https://wetten.overheid.nl/BWBR0002761/2025-07-01>

Hier staan ook de begrippen waar heel Boek 4 mee rekent: de schulden van de nalatenschap met hun rang (`Boedel`), het begin van de
termijnen en de enkelvoudige rente boven zes procent.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater maandenLater)

/-! ## Hoe men erft (art. 4:1 en 4:2) -/

/-- Art. 4:1 lid 1: de twee wegen van erfopvolging. -/
@[artikel "4:1" 1]
inductive Erfrechtsgrond where
  | versterf
  | uitersteWil
  deriving DecidableEq, Repr

/-- Wat een uiterste wil over iemand zegt die volgens de wet zou erven (art. 4:1 lid 2). -/
@[artikel "4:1" 2]
inductive Wilsafwijking where
  | erfstelling
  | onterving
  /-- Al het andere, zoals een legaat of een last. -/
  | andereBeschikking
  deriving DecidableEq, Repr

/-- Art. 4:1: op welke grond iemand erft. Alleen een erfstelling of een onterving wijkt af van het versterferfrecht. -/
@[artikel "4:1" 1, artikel "4:1" 2]
def art4_1_grond (erftVolgensWet : Bool) : Option Wilsafwijking → Option Erfrechtsgrond
  | some .erfstelling => some .uitersteWil
  | some .onterving => none
  | some .andereBeschikking | none => if erftVolgensWet then some .versterf else none

/-- **Een legaat aan een zoon maakt hem niet minder erfgenaam, een onterving wel**, en een vriend erft alleen door een erfstelling. -/
theorem art4_1_afwijken : art4_1_grond true (some .andereBeschikking) = some .versterf ∧ art4_1_grond true (some .onterving) = none ∧
    art4_1_grond false (some .andereBeschikking) = none ∧ art4_1_grond false (some .erfstelling) = some .uitersteWil := by decide

/-- Wat over de volgorde van twee sterfgevallen vaststaat (art. 4:2 lid 1). -/
@[artikel "4:2" 1]
inductive Overlijdensvolgorde where
  | eersteEerder
  | tweedeEerder
  | nietTeBepalen
  deriving DecidableEq, Repr

/-- Art. 4:2 lid 1: heeft de eerste voordeel uit de nalatenschap van de tweede? Is de volgorde onbekend, dan gelden zij als gelijktijdig overleden en krijgt geen van beiden iets van de ander. -/
@[artikel "4:2" 1]
def Overlijdensvolgorde.eersteErftVanTweede (v : Overlijdensvolgorde) : Bool := v == .tweedeEerder

/-- Dezelfde vraag vanaf de ander gezien. -/
def Overlijdensvolgorde.andersom : Overlijdensvolgorde → Overlijdensvolgorde
  | .eersteEerder => .tweedeEerder
  | .tweedeEerder => .eersteEerder
  | .nietTeBepalen => .nietTeBepalen

/-- **Komt een echtpaar samen bij een ongeluk om, dan erven zij niet van elkaar.** Ook anders erft er nooit meer dan één van de ander. -/
theorem art4_2_ongeluk (v : Overlijdensvolgorde) : (v.eersteErftVanTweede && v.andersom.eersteErftVanTweede) = false ∧
    ((v.eersteErftVanTweede || v.andersom.eersteErftVanTweede) = false ↔ v = .nietTeBepalen) := by cases v <;> decide

/-- Art. 4:2 lid 2: kan de rechter uitstel geven voor het bewijs van de volgorde? Dat mag vaker, zolang het bewijs redelijkerwijs binnen het uitstel te leveren is. -/
@[artikel "4:2" 2]
def art4_2_uitstel (bewijsnoodToerekenbaar binnenUitstelTeLeveren : Bool) : Bool := !bewijsnoodToerekenbaar && binnenUitstelTeLeveren

/-- **Wie zijn bewijs zelf kwijtmaakte, krijgt geen uitstel**, en uitstel zonder uitzicht op bewijs ook niet. -/
theorem art4_2_uitstel_grens (b : Bool) : art4_2_uitstel true b = false ∧ art4_2_uitstel b false = false ∧ art4_2_uitstel false true = true := by cases b <;> decide

/-! ## Onwaardigheid (art. 4:3) -/

/-- Een feit dat onwaardig kan maken (art. 4:3 lid 1 onder a–e). -/
@[artikel "4:3" 1]
inductive Onwaardigheidsfeit where
  /-- a: de overledene ombrengen; poging, voorbereiding en deelneming tellen mee. -/
  | ombrengen (onherroepelijkVeroordeeld : Bool)
  /-- b: een ander opzettelijk misdrijf tegen de erflater; `maximum`: de hoogste vrijheidsstraf in jaren die de Nederlandse wet erop stelt. -/
  | misdrijf (opzettelijk : Bool) (maximum : Nat) (onherroepelijkVeroordeeld : Bool)
  /-- c: de erflater lasterlijk van een misdrijf beschuldigen; `maximum`: de straf op dat misdrijf. -/
  | laster (maximum : Nat) (onherroepelijkVastgesteld : Bool)
  /-- d: met een feitelijkheid of bedreiging een uiterste wil afdwingen of beletten. -/
  | dwangRondUitersteWil
  /-- e: de uiterste wil verduisteren, vernietigen of vervalsen. -/
  | knoeienMetUitersteWil
  deriving DecidableEq, Repr

/-- Art. 4:3 lid 1: maakt dit feit van rechtswege onwaardig? -/
@[artikel "4:3" 1]
def Onwaardigheidsfeit.maaktOnwaardig : Onwaardigheidsfeit → Bool
  | .ombrengen o => o
  | .misdrijf opzet maximum o => opzet && decide (4 ≤ maximum) && o
  | .laster maximum o => decide (4 ≤ maximum) && o
  | .dwangRondUitersteWil | .knoeienMetUitersteWil => true

/-- Art. 4:3 lid 1 en 3: is iemand onwaardig? Ondubbelzinnige vergeving van een gedraging neemt de onwaardigheid daardoor weg. -/
@[artikel "4:3" 1, artikel "4:3" 3]
def art4_3_onwaardig (feiten : List (Onwaardigheidsfeit × Bool)) : Bool := feiten.any fun (f, vergeven) => f.maaktOnwaardig && !vergeven

/-- **Zolang de veroordeling niet onherroepelijk is, is de verdachte niet onwaardig**; voor het verscheuren van het testament is geen veroordeling nodig. -/
theorem art4_3_verdachte : art4_3_onwaardig [(.ombrengen false, false)] = false ∧ art4_3_onwaardig [(.ombrengen true, false)] = true ∧
    art4_3_onwaardig [(.knoeienMetUitersteWil, false)] = true := by decide

/-- **De grens ligt bij vier jaar gevangenisstraf**, en een misdrijf door schuld, zoals een dodelijke aanrijding, telt nooit. -/
theorem art4_3_grens (n : Nat) : (Onwaardigheidsfeit.misdrijf true 3 true).maaktOnwaardig = false ∧ (Onwaardigheidsfeit.misdrijf true 4 true).maaktOnwaardig = true ∧
    (Onwaardigheidsfeit.misdrijf false n true).maaktOnwaardig = false ∧ (Onwaardigheidsfeit.laster 3 true).maaktOnwaardig = false := by
  simp [Onwaardigheidsfeit.maaktOnwaardig]

/-- **Vergeving werkt per gedraging**: wie de mishandeling vergaf, vergaf daarmee niet het vervalste testament. -/
theorem art4_3_vergeven : art4_3_onwaardig [(.misdrijf true 4 true, true)] = false ∧
    art4_3_onwaardig [(.misdrijf true 4 true, true), (.knoeienMetUitersteWil, false)] = true := by decide

/-- Een derde die iets van de onwaardige kreeg (art. 4:3 lid 2). -/
@[artikel "4:3" 2]
structure VerkrijgingVanOnwaardige where
  wetenschap : Wetenschap := {}
  /-- Verkregen voordat de onwaardigheid was vastgesteld. -/
  voorVaststelling : Bool := true
  omNiet : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:3 lid 2: houdt de derde zijn recht? Daarvoor is goede trouw nodig (art. 3:11). -/
@[artikel "4:3" 2]
def VerkrijgingVanOnwaardige.geeerbiedigd (v : VerkrijgingVanOnwaardige) : Bool := v.wetenschap.teGoederTrouw && v.voorVaststelling

/-- Art. 4:3 lid 2, tweede zin: kan de rechter een vergoeding naar billijkheid toekennen ten laste van wie voordeel had? -/
@[artikel "4:3" 2]
def VerkrijgingVanOnwaardige.vergoedingMogelijk (v : VerkrijgingVanOnwaardige) : Bool := v.geeerbiedigd && v.omNiet

/-- **Wie te goeder trouw een schilderij van de onwaardige kreeg, houdt het, maar kan een vergoeding moeten betalen; wie het kocht, niet.** Wie reden tot twijfel had, moet het teruggeven. -/
theorem art4_3_derde : ({ omNiet := true } : VerkrijgingVanOnwaardige).geeerbiedigd = true ∧ ({ omNiet := true } : VerkrijgingVanOnwaardige).vergoedingMogelijk = true ∧
    ({} : VerkrijgingVanOnwaardige).vergoedingMogelijk = false ∧ ({ wetenschap := { redenTotTwijfel := true } } : VerkrijgingVanOnwaardige).geeerbiedigd = false := by decide

/-! ## Afspraken vooraf en uitstel van betaling (art. 4:4 en 4:5) -/

/-- Een handeling over een nalatenschap (art. 4:4). -/
@[artikel "4:4" 1, artikel "4:4" 2]
structure HandelingOverNalatenschap where
  voorOpenvallen : Bool
  /-- Lid 1: strekt ertoe iemand te belemmeren in bevoegdheden die Boek 4 hem geeft. -/
  belemmertBevoegdheid : Bool := false
  isOvereenkomst : Bool := false
  /-- Lid 2: beschikken over de hele nalatenschap of een evenredig deel. -/
  overGeheelOfEvenredigDeel : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:4: nietig zijn vooraf gemaakte handelingen die iemands vrijheid belemmeren (lid 1) en overeenkomsten over een nog niet opengevallen nalatenschap (lid 2). -/
@[artikel "4:4" 1, artikel "4:4" 2]
def HandelingOverNalatenschap.geldigheid (h : HandelingOverNalatenschap) : Geldigheid :=
  if h.voorOpenvallen && (h.belemmertBevoegdheid || (h.isOvereenkomst && h.overGeheelOfEvenredigDeel)) then .nietig else .geldig

/-- **Een zoon kan zijn erfdeel niet verkopen zolang zijn vader leeft; na de dood wel.** Een afspraak over één goed valt niet onder lid 2. -/
theorem art4_4_verkoopVooraf : ({ voorOpenvallen := true, isOvereenkomst := true, overGeheelOfEvenredigDeel := true } : HandelingOverNalatenschap).geldigheid = .nietig ∧
    ({ voorOpenvallen := false, isOvereenkomst := true, overGeheelOfEvenredigDeel := true } : HandelingOverNalatenschap).geldigheid = .geldig ∧
    ({ voorOpenvallen := true, isOvereenkomst := true } : HandelingOverNalatenschap).geldigheid = .geldig := by decide

/-- Art. 4:5 lid 1: mag de schuldenaar van een geldsom uit het erfrecht later of in termijnen betalen? De rechtbank kan zekerheid als voorwaarde stellen; dan geldt hetzelfde als bij de verdeling (art. 3:185 lid 3). -/
@[artikel "4:5" 1]
def art4_5_uitstel (verzoekSchuldenaar gewichtigeRedenen rechterWijstToe zekerheidGevraagd zekerheidGesteld : Bool) : Bool :=
  verzoekSchuldenaar && gewichtigeRedenen && art3_185_termijnen rechterWijstToe zekerheidGevraagd zekerheidGesteld

/-- Art. 4:5 lid 2: wijzigen kan op verzoek van een partij om omstandigheden die toen niet waren voorzien. -/
@[artikel "4:5" 2]
def art4_5_wijzigen (verzoekPartij toenVoorzien : Bool) : Bool := verzoekPartij && !toenVoorzien

/-- **Uitstel vraagt gewichtige redenen, en wie de gevraagde zekerheid niet stelt, moet meteen betalen.** Wat bij de beschikking al was voorzien, geeft geen wijziging. -/
theorem art4_5_zekerheid : art4_5_uitstel true true true true false = false ∧ art4_5_uitstel true true true true true = true ∧
    art4_5_uitstel true false true false false = false ∧ art4_5_wijzigen true true = false ∧ art4_5_wijzigen true false = true := by decide

/-! ## Waarde en schulden (art. 4:6 en 4:7) -/

/-- Wat de goederen van de nalatenschap waard zijn, op verschillende manieren bekeken. -/
@[artikel "4:6"]
structure Goederenwaarde where
  /-- Onmiddellijk na het overlijden. -/
  naOverlijden : Nat
  /-- Op een later moment, bijvoorbeeld bij de verdeling. -/
  later : Nat
  /-- Hoeveel een vruchtgebruik van afdeling 1 of 2 van titel 3 de goederen minder waard maakt. -/
  drukVanVruchtgebruik : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 4:6: de waarde in Boek 4 is die onmiddellijk na het overlijden, zonder het wettelijke vruchtgebruik af te trekken. -/
@[artikel "4:6"]
def Goederenwaarde.erfrechtelijk (w : Goederenwaarde) : Nat := w.naOverlijden

/-- **Een huis dat na het overlijden in waarde stijgt, maakt de geldvordering van de kinderen niet groter**, en vruchtgebruik maakt haar niet kleiner. -/
theorem art4_6_stijging (n l l' v v' : Nat) : (Goederenwaarde.mk n l v).erfrechtelijk = (Goederenwaarde.mk n l' v').erfrechtelijk ∧ (Goederenwaarde.mk n l v).erfrechtelijk = n := ⟨rfl, rfl⟩

/-- De schulden van de nalatenschap (art. 4:7 lid 1 onder a–i). -/
@[artikel "4:7" 1]
inductive Nalatenschapsschuld where
  /-- a: schulden van de erflater die niet met zijn dood tenietgaan. -/
  | vanErflater
  /-- b: lijkbezorging, voor zover passend bij de omstandigheden van de overledene. -/
  | lijkbezorging
  /-- c: vereffening, met het loon van de vereffenaar. -/
  | vereffening
  /-- d: executele, met het loon van de executeur. -/
  | executele
  /-- e: belastingen over de erfenis die op de erfgenamen rusten. -/
  | belasting
  /-- f: de andere wettelijke rechten (art. 4:28–4:41). -/
  | wettelijkeRechten
  /-- g: legitieme porties waarop aanspraak is gemaakt (art. 4:80). -/
  | legitieme
  /-- h -/
  | legaat
  /-- i: giften die als legaat gelden (art. 4:126). -/
  | giftAlsLegaat
  deriving DecidableEq, Repr

/-- Art. 4:7 lid 2: de rang bij de voldoening, 0 eerst. `metF`: er zijn schulden als bedoeld onder f. Ontbreken die, dan zakken d en e naar de rang van g. Wat lid 2 niet noemt (h en i), komt achteraan. -/
@[artikel "4:7" 2]
def Nalatenschapsschuld.rang (metF : Bool) : Nalatenschapsschuld → Nat
  | .vanErflater | .lijkbezorging | .vereffening => 0
  | .executele | .belasting => if metF then 0 else 1
  | .wettelijkeRechten => 1
  | .legitieme => if metF then 2 else 1
  | .legaat | .giftAlsLegaat => 3

/-- Een nalatenschap in cijfers: de waarde van de goederen (art. 4:6) en de schulden. -/
@[artikel "4:6", artikel "4:7" 1]
structure Boedel where
  goederen : Nat
  schulden : List (Nalatenschapsschuld × Nat) := []
  deriving DecidableEq, Repr

/-- De som van de schulden van bepaalde soorten. -/
def Boedel.schuldenVan (b : Boedel) (soorten : List Nalatenschapsschuld) : Nat := ((b.schulden.filter fun s => soorten.contains s.1).map (·.2)).sum

/-- De goederen na aftrek van bepaalde schulden; nooit minder dan nul. -/
def Boedel.na (b : Boedel) (soorten : List Nalatenschapsschuld) : Nat := b.goederen - b.schuldenVan soorten

/-- Zijn er schulden als bedoeld onder f? -/
def Boedel.metF (b : Boedel) : Bool := b.schulden.any (·.1 == .wettelijkeRechten)

/-- Art. 4:7 lid 2: de schulden in hun rangen. Binnen een rang delen de schuldeisers naar evenredigheid (art. 3:277); voorrechten en zekerheden uit Boek 3 staan hier niet in. -/
@[artikel "4:7" 2]
def Boedel.rangen (b : Boedel) : List (List Nat) :=
  [0, 1, 2, 3].map fun r => (b.schulden.filter fun s => s.1.rang b.metF == r).map (·.2)

/-- Art. 4:7 lid 2: wat ieder krijgt, met de verdeling van art. 3:277. -/
@[artikel "4:7" 2]
def Boedel.voldoening (b : Boedel) : List (List Nat) := verdeelOpbrengst b.goederen b.rangen

/-- De nalatenschap betaalt nooit meer dan er aan goederen is. -/
theorem art4_7_nietMeer (b : Boedel) : (b.voldoening.map List.sum).sum ≤ b.goederen := art3_277_nietMeer _ _

/-- **Of de weduwe haar vruchtgebruik gebruikt, bepaalt of de executeur vóór de onterfde zoon gaat.** Met een schuld onder f krijgt de executeur zijn loon helemaal, zonder zo'n schuld deelt hij het tekort met de legitimaris. -/
theorem art4_7_executeur : let zonder : Boedel := { goederen := 3000, schulden := [(.executele, 2000), (.legitieme, 4000)] }
    zonder.voldoening = [[], [1000, 2000], [], []] ∧
    { zonder with schulden := (.wettelijkeRechten, 0) :: zonder.schulden }.voldoening = [[2000], [0], [1000], []] := by decide +kernel

/-- **Schuldeisers en de uitvaart gaan altijd voor legaten**, wat er verder ook speelt. -/
theorem art4_7_legatenLaatst (f : Bool) (s : Nalatenschapsschuld) : s.rang f ≤ Nalatenschapsschuld.legaat.rang f ∧ Nalatenschapsschuld.vanErflater.rang f < Nalatenschapsschuld.legaat.rang f ∧
    Nalatenschapsschuld.lijkbezorging.rang f < Nalatenschapsschuld.legitieme.rang f := by cases f <;> cases s <;> decide

/-- Art. 4:7 lid 3: als wat telt een plicht om goederen aan een kind over te dragen (art. 4:20 en 4:22) in de nalatenschap van de langstlevende ouder of de stiefouder? Als een schuld van de erflater zelf (onder a). -/
@[artikel "4:7" 3]
def art4_7_lid3_overdrachtsplicht : Nalatenschapsschuld := .vanErflater

/-- **Het kind dat de spullen van zijn vader uit de boedel van zijn stiefmoeder terugvraagt, gaat voor haar eigen legitimarissen en legatarissen.** -/
theorem art4_7_lid3_gaatVoor (f : Bool) : art4_7_lid3_overdrachtsplicht.rang f < Nalatenschapsschuld.legitieme.rang f ∧ art4_7_lid3_overdrachtsplicht.rang f < Nalatenschapsschuld.legaat.rang f := by cases f <;> decide

/-! ## Echtgenoot, partner en stiefkind (art. 4:8) -/

/-- Art. 4:8 lid 1 en 2 onder a en b: wie geldt in Boek 4 als echtgenoot? Ook een geregistreerde partner. Iemand die van tafel en bed gescheiden is, is nog echtgenoot; titel 2 en 3 zonderen hem apart uit (art. 4:10 en 4:13 lid 6). -/
@[artikel "4:8" 1, artikel "4:8" 2]
def Relatie.echtgenootInBoek4 : Relatie → Bool
  | .gehuwd | .geregistreerd | .tafelEnBedGescheiden => true
  | .geeindigd => false

/-- Art. 4:13 lid 6: in titel 3 telt een van tafel en bed gescheiden echtgenoot niet mee. -/
@[artikel "4:13" 6]
def Relatie.echtgenootInTitel3 (r : Relatie) : Bool := r.echtgenootInBoek4 && r != .tafelEnBedGescheiden

/-- **De echtgenoot van titel 3 is precies de echtgenoot die nog de rechten en plichten van het huwelijk heeft** (Boek 1, titel 6). -/
theorem art4_13_lid6_alsTitel6 (r : Relatie) : r.echtgenootInTitel3 = r.titel6 := by cases r <;> rfl

/-- Hoe een relatie eindigt anders dan door de dood (art. 4:8 lid 2 onder e). -/
@[artikel "4:8" 2]
inductive Relatieeinde where
  | echtscheiding
  /-- Een geregistreerd partnerschap eindigt met de verklaring van art. 1:80c lid 1 onder c of door ontbinding onder d. -/
  | beeindigingPartnerschap (onderdeel : String)
  /-- De omzetting in een huwelijk (art. 1:80c lid 1 onder e en 1:80g). -/
  | omzettingInHuwelijk
  deriving DecidableEq, Repr

/-- Art. 4:8 lid 2 onder e: wat Boek 4 als echtscheiding ziet. -/
@[artikel "4:8" 2]
def Relatieeinde.alsEchtscheiding : Relatieeinde → Bool
  | .echtscheiding => true
  | .beeindigingPartnerschap o => o == "c" || o == "d"
  | .omzettingInHuwelijk => false

/-- **Wie zijn partnerschap in een huwelijk omzet, is niet gescheiden**; een beschikking voor de partner blijft dus staan (art. 4:52). -/
theorem art4_8_omzetting : Relatieeinde.omzettingInHuwelijk.alsEchtscheiding = false ∧ (Relatieeinde.beeindigingPartnerschap "c").alsEchtscheiding = true ∧
    (Relatieeinde.beeindigingPartnerschap "d").alsEchtscheiding = true := by decide

/-- Is `ouder` in familierechtelijke betrekking ouder van `kind`? -/
def Stamboom.isOuder (s : Stamboom) (ouder kind : Nat) : Bool := s.familierechtelijk.any fun b => b.ouder == ouder && b.kind == kind

/-- Art. 4:8 lid 3: een stiefkind is een kind van de (gewezen) echtgenoot of partner van wie de erflater zelf geen ouder is. Het blijft stiefkind als de relatie eindigt. -/
@[artikel "4:8" 3]
def art4_8_stiefkind (s : Stamboom) (h : List Partnerband) (erflater kind : Nat) : Bool :=
  (partnersVan h erflater).any (s.isOuder · kind) && !s.isOuder erflater kind

/-- **Na een scheiding blijft een stiefkind stiefkind.** -/
theorem art4_8_scheiding (s : Stamboom) (h : List Partnerband) (e k : Nat) : art4_8_stiefkind s (h.map fun b => { b with geeindigd := true }) e k = art4_8_stiefkind s h e k := by
  have : partnersVan (h.map fun x => { x with geeindigd := true }) e = partnersVan h e := by simp only [partnersVan, List.filterMap_map]; rfl
  simp [art4_8_stiefkind, this]

/-- **Wie het kind van zijn partner adopteert, maakt van een stiefkind een eigen kind.** In de voorbeeldfamilie is 5 een kind van 3 en trouwde 8 met 3. -/
theorem art4_8_adoptie : art4_8_stiefkind voorbeeldfamilie [⟨3, 8, false⟩] 8 5 = true ∧ art4_8_stiefkind (⟨8, 5, .adoptie⟩ :: voorbeeldfamilie) [⟨3, 8, false⟩] 8 5 = false ∧
    art4_8_stiefkind voorbeeldfamilie [⟨3, 8, false⟩] 3 5 = false := by decide +kernel

/-! ## Termijnen en rente voor heel Boek 4 -/

/-- Vanaf welke dag een termijn na het overlijden loopt. Bij een vermiste of iemand van wie het lichaam niet is gevonden (Boek 1, titel 18, afdeling 2 en 3) is dat de dag waarop de beschikking in kracht van gewijsde ging, niet de dag van overlijden. -/
@[artikel "4:18" 4, artikel "4:40", artikel "4:86"]
def erfrechtBegin (overleden : Dag) (beschikkingGewijsde : Option Dag) : Dag := beschikkingGewijsde.getD overleden

/-- **Bij een vermiste zou elke erfrechtelijke termijn anders al voorbij zijn.** Wie vijf jaar vermist is, geldt als overleden op de dag na het laatste bericht (art. 1:414); de termijnen beginnen pas bij de beschikking. -/
theorem erfrechtBegin_vermiste (laatste gewijsde : Dag) (h : art1_413_vanaf laatste false ≤ gewijsde) (hj : maandenLater (art1_414_dag laatste none) 3 < jarenLater laatste 5) :
    maandenLater (art1_414_dag laatste none) 3 < erfrechtBegin (art1_414_dag laatste none) (some gewijsde) := Nat.lt_of_lt_of_le hj h

/-- Het deel van een rentevoet boven zes procent, in honderdsten van een procent (art. 4:13 lid 4 en 4:84). -/
@[artikel "4:13" 4, artikel "4:84"]
def bovenZesProcent (voet : Dag → Nat) (d : Dag) : Nat := voet d - 600

/-- Enkelvoudige rente over een aantal hele jaren: elk jaar "uitsluitend de hoofdsom" (art. 4:13 lid 4 en 4:84). -/
@[artikel "4:13" 4, artikel "4:84"]
def enkelvoudigeRente (voet : Dag → Nat) (hoofdsom : Nat) (van : Dag) : Nat → Nat
  | 0 => 0
  | n + 1 => enkelvoudigeRente voet hoofdsom van n + renteInJaar voet hoofdsom (jarenLater van n) (jarenLater van (n + 1) - jarenLater van n) (jarenLater van (n + 1))

/-- **Elk rentejaar begint waar het vorige eindigde**: begint de rente op 29 februari 2024, dan telt ook 28 februari 2028 mee. De voet is hier alleen op die dag niet nul. -/
theorem enkelvoudigeRente_schrikkeldag : let dag := Datum.nr ⟨2028, 2, 28⟩
    enkelvoudigeRente (fun d => if d = dag then 36600 else 0) 10000 (Datum.nr ⟨2024, 2, 29⟩) 4 = 100 := by decide +kernel

/-- Zonder rentevoet geen rente. -/
theorem enkelvoudigeRente_nul (h : Nat) (van : Dag) (n : Nat) (voet : Dag → Nat) (hv : ∀ d, voet d = 0) : enkelvoudigeRente voet h van n = 0 := by
  have som (a m : Nat) : voetsom voet a m = 0 := by
    have : (List.range m).map (fun i => voet (a + i)) = List.replicate m 0 := by simp [hv, List.map_const']
    simp [voetsom, this]
  induction n with
  | zero => rfl
  | succ n ih => simp [enkelvoudigeRente, renteInJaar, ih, som]

end Wetgeving.BurgerlijkWetboek
