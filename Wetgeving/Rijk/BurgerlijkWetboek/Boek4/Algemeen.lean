import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Echtscheiding
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.GeregistreerdPartnerschap
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Vermissing
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Verwantschap
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Gemeenschap
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Goederen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Rechtshandelingen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Verhaal
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.Erfopvolging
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

/-- Art. 4:1: op welke gronden iemand erft. Alleen een erfstelling of een onterving wijkt af van het versterferfrecht. `restOverig`: de erfstellingen verdelen niet de hele nalatenschap; alleen over de rest erft men volgens de wet. -/
@[artikel "4:1" 1, artikel "4:1" 2]
def art4_1_gronden (erftVolgensWet restOverig : Bool) (w : Option Wilsafwijking) : List Erfrechtsgrond :=
  (if w == some .erfstelling then [.uitersteWil] else []) ++ (if erftVolgensWet && restOverig && w != some .onterving then [.versterf] else [])

/-- **Een legaat aan een zoon maakt hem niet minder erfgenaam, een onterving wel**, en een vriend erft alleen door een erfstelling. Krijgt een ander alles, dan blijft er ook voor een zoon die het testament niet noemt niets over;
kreeg de zoon zelf een kwart, dan erft hij in de rest volgens de wet. -/
theorem art4_1_afwijken : art4_1_gronden true true (some .andereBeschikking) = [.versterf] ∧ art4_1_gronden true true (some .onterving) = [] ∧
    art4_1_gronden false true (some .andereBeschikking) = [] ∧ art4_1_gronden false true (some .erfstelling) = [.uitersteWil] ∧
    art4_1_gronden true false none = [] ∧ art4_1_gronden true true (some .erfstelling) = [.uitersteWil, .versterf] := by decide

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

/-- Art. 4:2 lid 2: kan de rechter een belanghebbende uitstel geven voor het bewijs van de volgorde? Hij moet moeite hebben met dat bewijs. Uitstel mag vaker, zolang het bewijs redelijkerwijs binnen het uitstel te leveren is. -/
@[artikel "4:2" 2]
def art4_2_uitstel (moeilijkTeBewijzen toerekenbaar binnenUitstelTeLeveren : Bool) : Bool := moeilijkTeBewijzen && !toerekenbaar && binnenUitstelTeLeveren

/-- **Wie zijn bewijs zelf kwijtmaakte, krijgt geen uitstel**, uitstel zonder uitzicht op bewijs is er ook niet, en wie het bewijs gewoon kan leveren, heeft het niet nodig. -/
theorem art4_2_uitstel_grens (a b : Bool) : art4_2_uitstel a true b = false ∧ art4_2_uitstel a b false = false ∧ art4_2_uitstel false a b = false ∧ art4_2_uitstel true false true = true := by cases a <;> cases b <;> decide

/-! ## Onwaardigheid (art. 4:3) -/

/-- Hoe iemand bij het misdrijf betrokken was (art. 4:3 lid 1 onder a en b). -/
@[artikel "4:3" 1]
inductive Betrokkenheid where
  | gepleegd | poging | voorbereiding | deelneming
  deriving DecidableEq, Repr

/-- Een feit dat onwaardig kan maken (art. 4:3 lid 1 onder a–e). -/
@[artikel "4:3" 1]
inductive Onwaardigheidsfeit where
  /-- a: de overledene ombrengen. -/
  | ombrengen (onherroepelijkVeroordeeld : Bool) (rol : Betrokkenheid := .gepleegd)
  /-- b: een ander opzettelijk misdrijf tegen de erflater; `maximum`: de hoogste vrijheidsstraf in jaren die de Nederlandse wet op het voltooide misdrijf zelf stelt, ook bij poging of voorbereiding. -/
  | misdrijf (opzettelijk : Bool) (maximum : Nat) (onherroepelijkVeroordeeld : Bool) (rol : Betrokkenheid := .gepleegd)
  /-- c: de erflater lasterlijk van een misdrijf beschuldigen; `maximum`: de straf op dat misdrijf. -/
  | laster (maximum : Nat) (onherroepelijkVastgesteld : Bool)
  /-- d: met een feitelijkheid of bedreiging een uiterste wil afdwingen of beletten. -/
  | dwangRondUitersteWil
  /-- e: de uiterste wil verduisteren, vernietigen of vervalsen. -/
  | knoeienMetUitersteWil
  deriving DecidableEq, Repr

/-- Art. 4:3 lid 1: maakt dit feit van rechtswege onwaardig? Poging, voorbereiding en deelneming tellen bij a en b net zo. -/
@[artikel "4:3" 1]
def Onwaardigheidsfeit.maaktOnwaardig : Onwaardigheidsfeit → Bool
  | .ombrengen o _ => o
  | .misdrijf opzet maximum o _ => opzet && decide (4 ≤ maximum) && o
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
    (Onwaardigheidsfeit.misdrijf false n true).maaktOnwaardig = false ∧ (Onwaardigheidsfeit.laster 3 true).maaktOnwaardig = false ∧ (Onwaardigheidsfeit.laster 4 true).maaktOnwaardig = true := by
  simp [Onwaardigheidsfeit.maaktOnwaardig]

/-- **Een mislukte poging maakt net zo onwaardig als de daad zelf**, en voorbereiden of meedoen ook. -/
theorem art4_3_poging (r : Betrokkenheid) (o v : Bool) (n : Nat) : (Onwaardigheidsfeit.ombrengen v r).maaktOnwaardig = (Onwaardigheidsfeit.ombrengen v).maaktOnwaardig ∧
    (Onwaardigheidsfeit.misdrijf o n v r).maaktOnwaardig = (Onwaardigheidsfeit.misdrijf o n v).maaktOnwaardig := ⟨rfl, rfl⟩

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

/-- Een handeling over een nalatenschap, of één beding daarvan (art. 4:4). Lid 1 zegt "voor zover": het gaat per beding. -/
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

/-- **Eén verboden beding haalt de andere bedingen niet onderuit**: in een overeenkomst waarin een dochter ook belooft nooit haar legitieme te vragen, is alleen die belofte nietig (lid 1: "voor zover"). -/
theorem art4_4_voorZover : [({ voorOpenvallen := true, isOvereenkomst := true } : HandelingOverNalatenschap), { voorOpenvallen := true, isOvereenkomst := true, belemmertBevoegdheid := true }].map (·.geldigheid) =
    [.geldig, .nietig] := by decide

/-- Waar de geldsom vandaan komt waarvoor uitstel wordt gevraagd (art. 4:5 lid 1). -/
@[artikel "4:5" 1]
inductive Geldsomgrond where
  /-- Verschuldigd "krachtens dit Boek". -/
  | boek4
  /-- Verschuldigd krachtens titel 7 van Boek 3 "in verband met de verdeling van de nalatenschap". -/
  | verdelingNalatenschap
  /-- Iets anders, zoals een koopprijs die de erflater nog schuldig was. -/
  | anders
  deriving DecidableEq, Repr

/-- De voorwaarde dat binnen een bepaalde tijd zekerheid wordt gesteld (art. 4:5 lid 1, tweede zin). -/
@[artikel "4:5" 1]
structure Zekerheidsvoorwaarde where
  uiterlijk : Dag
  /-- Wanneer de zekerheid is gesteld, en of de rechtbank haar goedkeurde. -/
  gesteldOp : Option Dag := none
  goedgekeurd : Bool := true
  deriving DecidableEq, Repr

/-- Een verzoek om een geldsom later te mogen betalen, met de beslissing (art. 4:5 lid 1). -/
@[artikel "4:5" 1]
structure Uitstelverzoek where
  grond : Geldsomgrond := .boek4
  doorSchuldenaar : Bool := true
  gewichtigeRedenen : Bool
  /-- De rechtbank wijst toe; zij let daarbij op de belangen van beide partijen. -/
  rechterWijstToe : Bool
  /-- Tot en met welke dag met (dit deel van) de som mag worden gewacht; bij betaling in termijnen heeft elke termijn een eigen dag. -/
  uitgesteldTot : Dag
  zekerheid : Option Zekerheidsvoorwaarde := none
  /-- De rente die de beschikking erbij legt, als bedrag; `none`: geen rente. -/
  rente : Option Nat := none
  deriving DecidableEq, Repr

/-- Art. 4:5 lid 1: mag de schuldenaar op deze dag nog wachten? Alleen "zekere tijd". Is zekerheid gevraagd, dan alleen zolang de tijd daarvoor loopt of als zij op tijd is gesteld; verder zoals bij de verdeling (art. 3:185 lid 3). -/
@[artikel "4:5" 1]
def Uitstelverzoek.uitstel (u : Uitstelverzoek) (op : Dag) : Bool :=
  u.grond != .anders && u.doorSchuldenaar && u.gewichtigeRedenen && decide (op ≤ u.uitgesteldTot) &&
    art3_185_termijnen u.rechterWijstToe u.zekerheid.isSome (u.zekerheid.any fun z => decide (op ≤ z.uiterlijk) || (z.goedgekeurd && z.gesteldOp.any (· ≤ z.uiterlijk)))

/-- Art. 4:5 lid 1: wat hij in totaal betaalt: de som, "al dan niet vermeerderd met een in de beschikking te bepalen rente". -/
@[artikel "4:5" 1]
def Uitstelverzoek.teBetalen (u : Uitstelverzoek) (hoofdsom : Nat) : Nat := hoofdsom + u.rente.getD 0

/-- Art. 4:5 lid 2: wijzigen kan op verzoek van een partij om omstandigheden die toen niet waren voorzien. -/
@[artikel "4:5" 2]
def art4_5_wijzigen (verzoekPartij toenVoorzien : Bool) : Bool := verzoekPartij && !toenVoorzien

/-- **Uitstel vraagt gewichtige redenen, en wie de gevraagde zekerheid niet op tijd stelt, moet na die tijd meteen betalen.** Wat bij de beschikking al was voorzien, geeft geen wijziging. -/
theorem art4_5_zekerheid : let u : Uitstelverzoek := { gewichtigeRedenen := true, rechterWijstToe := true, uitgesteldTot := 100, zekerheid := some { uiterlijk := 30 } }
    let gesteld (d : Dag) (goed : Bool) : Uitstelverzoek := { u with zekerheid := some { uiterlijk := 30, gesteldOp := some d, goedgekeurd := goed } }
    u.uitstel 30 = true ∧ u.uitstel 31 = false ∧ (gesteld 30 true).uitstel 99 = true ∧ (gesteld 30 true).uitstel 101 = false ∧ (gesteld 31 true).uitstel 99 = false ∧ (gesteld 30 false).uitstel 99 = false ∧
    { u with gewichtigeRedenen := false }.uitstel 1 = false ∧ { u with rechterWijstToe := false }.uitstel 1 = false ∧ { u with doorSchuldenaar := false }.uitstel 1 = false ∧
    art4_5_wijzigen true true = false ∧ art4_5_wijzigen true false = true ∧ art4_5_wijzigen false false = false := by decide

/-- **Voor een gewone rekening van de erflater geeft art. 4:5 geen uitstel, voor een bedrag wegens overbedeling wel.** Rente is er alleen als de rechtbank haar bepaalt. -/
theorem art4_5_welkeSom (n r : Nat) (op t : Dag) (h : op ≤ t) : let u (g : Geldsomgrond) : Uitstelverzoek := { grond := g, gewichtigeRedenen := true, rechterWijstToe := true, uitgesteldTot := t }
    (u .anders).uitstel op = false ∧ (u .verdelingNalatenschap).uitstel op = true ∧ (u .boek4).uitstel op = true ∧
    (u .boek4).teBetalen n = n ∧ { u .boek4 with rente := some r }.teBetalen n = n + r := by simp [Uitstelverzoek.uitstel, Uitstelverzoek.teBetalen, art3_185_termijnen, h]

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
  /-- a: schulden van de erflater die niet met zijn dood tenietgaan, "voor zover niet begrepen in onderdeel i". -/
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
  /-- h: legaten "welke op een of meer erfgenamen rusten"; een sublegaat van een legataris is geen schuld van de nalatenschap. -/
  | legaat
  /-- h: een legaat ter voldoening aan een natuurlijke verbintenis van de erflater (art. 4:120 lid 3). -/
  | legaatNatuurlijk
  /-- i: giften die als legaat gelden en als laatste worden verminderd (art. 4:126 lid 1, tweede zin). -/
  | giftAlsLegaat
  /-- i: zulke giften die tot het overlijden te herroepen waren of waarbij anders is bepaald; zij delen met de gewone legaten (art. 4:126 lid 1). -/
  | giftHerroepbaar
  deriving DecidableEq, Repr

/-- Art. 4:7 lid 1 onder h en i: gaat het om een legaat of iets dat zo geldt? -/
@[artikel "4:7" 1]
def Nalatenschapsschuld.alsLegaat : Nalatenschapsschuld → Bool
  | .legaat | .legaatNatuurlijk | .giftAlsLegaat | .giftHerroepbaar => true
  | _ => false

/-- Een uitgave of verplichting rond een overlijden, voordat vaststaat hoeveel daarvan een schuld van de nalatenschap is (art. 4:7 lid 1). -/
@[artikel "4:7" 1]
inductive Overlijdenslast where
  /-- Een schuld van de erflater; `onderI`: het deel dat een gift is die als legaat geldt; `herroepbaar`: die gift was tot het overlijden te herroepen, of er is bij bepaald dat zij gewoon meedeelt (art. 4:126 lid 1). -/
  | vanErflater (bedrag onderI : Nat) (gaatTenietDoorDood : Bool) (herroepbaar : Bool := false)
  /-- De uitvaart; `passend`: wat past bij de omstandigheden van de overledene. -/
  | uitvaart (kosten passend : Nat)
  /-- Belasting over het openvallen; `opErfgenamen`: het deel dat op de erfgenamen komt te rusten. -/
  | belasting (totaal opErfgenamen : Nat)
  /-- Een legaat, met wie het moet betalen; `natuurlijk`: ter voldoening aan een natuurlijke verbintenis (art. 4:120 lid 3). -/
  | legaat (waarde : Nat) (belaste : Belaste) (natuurlijk : Bool := false)
  deriving DecidableEq, Repr

/-- Art. 4:7 lid 1 onder a, b, e, h en i: welke schulden van de nalatenschap het oplevert, telkens "voor zover". -/
@[artikel "4:7" 1]
def Overlijdenslast.schulden : Overlijdenslast → List (Nalatenschapsschuld × Nat)
  | .vanErflater b i teniet herroepbaar => if teniet then [] else [(.vanErflater, b - i), (if herroepbaar then .giftHerroepbaar else .giftAlsLegaat, min b i)]
  | .uitvaart k p => [(.lijkbezorging, min k p)]
  | .belasting t e => [(.belasting, min t e)]
  | .legaat w b natuurlijk => if b == .erfgenaam then [(if natuurlijk then .legaatNatuurlijk else .legaat, w)] else []

/-- **Een uitvaart die veel te duur is, komt maar voor het passende deel uit de nalatenschap.** Een schenking die pas na de dood wordt uitgevoerd, is geen gewone schuld maar staat bij de legaten; een sublegaat en een persoonlijke dienst die met de dood
ophoudt, zijn helemaal geen schuld van de nalatenschap. -/
theorem art4_7_voorZover (n : Nat) : (Overlijdenslast.uitvaart 40000 9000).schulden = [(.lijkbezorging, 9000)] ∧ (Overlijdenslast.vanErflater 5000 5000 false).schulden = [(.vanErflater, 0), (.giftAlsLegaat, 5000)] ∧
    (Overlijdenslast.vanErflater n 0 true).schulden = [] ∧ (Overlijdenslast.legaat n .legataris).schulden = [] ∧ (Overlijdenslast.legaat n .erfgenaam).schulden = [(.legaat, n)] ∧
    (Overlijdenslast.vanErflater 5000 3000 false true).schulden = [(.vanErflater, 2000), (.giftHerroepbaar, 3000)] ∧ (Overlijdenslast.legaat n .erfgenaam true).schulden = [(.legaatNatuurlijk, n)] ∧
    (Overlijdenslast.belasting 1000 800).schulden = [(.belasting, 800)] := ⟨by decide, by decide, rfl, rfl, rfl, by decide, rfl, by decide⟩

/-- Art. 4:7 lid 2: de rang bij de voldoening, 0 eerst. `metF`: er zijn schulden als bedoeld onder f. Ontbreken die, dan zakken d en e naar de rang van g. Wat lid 2 niet noemt (h en i), komt achteraan (art. 4:120 lid 1),
in de omgekeerde volgorde van de vermindering (art. 4:120 lid 3 en 4:126 lid 1). -/
@[artikel "4:7" 2, artikel "4:120" 3, artikel "4:126" 1]
def Nalatenschapsschuld.rang (metF : Bool) : Nalatenschapsschuld → Nat
  | .vanErflater | .lijkbezorging | .vereffening => 0
  | .executele | .belasting => if metF then 0 else 1
  | .wettelijkeRechten => 1
  | .legitieme => if metF then 2 else 1
  | .giftAlsLegaat => 3
  | .legaatNatuurlijk => 4
  | .legaat | .giftHerroepbaar => 5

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

/-- Zijn er schulden als bedoeld onder f? Een schuld van nul euro is geen schuld. -/
def Boedel.metF (b : Boedel) : Bool := b.schulden.any fun s => s.1 == .wettelijkeRechten && decide (0 < s.2)

/-- Art. 4:7 lid 2: de schulden in hun rangen. Binnen een rang delen de schuldeisers naar evenredigheid (art. 3:277). Heeft een van hen een voorrecht, pand of hypotheek, of een achterstelling, gebruik dan `Voorrangsschuld.verdeling`. -/
@[artikel "4:7" 2]
def Boedel.rangen (b : Boedel) : List (List Nat) :=
  [0, 1, 2, 3, 4, 5].map fun r => (b.schulden.filter fun s => s.1.rang b.metF == r).map (·.2)

/-- Art. 4:7 lid 2: wat ieder krijgt, met de verdeling van art. 3:277. -/
@[artikel "4:7" 2]
def Boedel.voldoening (b : Boedel) : List (List Nat) := verdeelOpbrengst b.goederen b.rangen

/-- De nalatenschap betaalt nooit meer dan er aan goederen is. -/
theorem art4_7_nietMeer (b : Boedel) : (b.voldoening.map List.sum).sum ≤ b.goederen := art3_277_nietMeer _ _

/-- **Of een kind een som ineens vraagt, bepaalt of de executeur vóór de onterfde zoon gaat.** Met een schuld onder f krijgt de executeur zijn loon helemaal, zonder zo'n schuld, of met een van nul euro, deelt hij het tekort met de legitimaris. -/
theorem art4_7_executeur : let met (f : Nat) : Boedel := { goederen := 3000, schulden := [(.wettelijkeRechten, f), (.executele, 2000), (.legitieme, 4000)] }
    { met 0 with schulden := (met 0).schulden.tail }.voldoening = [[], [1000, 2000], [], [], [], []] ∧ (met 0).voldoening = [[], [0, 1000, 2000], [], [], [], []] ∧
    (met 100).voldoening = [[2000], [100], [900], [], [], []] := by decide +kernel

/-- Al is er maar één euro onder f, dan gaat de executeur voor; daarboven maakt het bedrag niet uit. -/
theorem art4_7_eenEuro (g : Nat) : ({ goederen := g, schulden := [(.wettelijkeRechten, 1)] } : Boedel).metF = true ∧ ({ goederen := g, schulden := [(.wettelijkeRechten, 0)] } : Boedel).metF = false := ⟨rfl, rfl⟩

/-- **Een schenking op papier die niet meer te herroepen was, gaat voor een legaat**, een herroepbare deelt mee, en een legaat uit een morele schuld zit ertussenin. -/
theorem art4_7_giften : ({ goederen := 100, schulden := [(.legaat, 100), (.giftAlsLegaat, 100)] } : Boedel).voldoening = [[], [], [], [100], [], [0]] ∧
    ({ goederen := 100, schulden := [(.legaat, 100), (.giftHerroepbaar, 100)] } : Boedel).voldoening = [[], [], [], [], [], [50, 50]] ∧
    ({ goederen := 100, schulden := [(.legaat, 100), (.legaatNatuurlijk, 60)] } : Boedel).voldoening = [[], [], [], [], [60], [40]] := by decide +kernel

/-- Een schuld van de nalatenschap met de voorrang die Boek 3 haar geeft (art. 3:278). -/
@[artikel "4:7" 2]
structure Voorrangsschuld where
  soort : Nalatenschapsschuld
  bedrag : Nat
  voorrang : Voorranggrond := .geen
  /-- Bij wie deze schuldeiser zich heeft achtergesteld (art. 3:277 lid 2); `nummer` maakt hem voor de anderen herkenbaar. -/
  achterstelling : Achterstelling := .geen
  nummer : Nat := 0
  deriving DecidableEq, Repr

/-- De voorrang van deze schuld: de kosten van lijkbezorging zijn altijd bevoorrecht op alle goederen (art. 3:288 onder b). Art. 4:7 lid 1 onder b noemt alleen wat past bij de omstandigheden van de overledene, net als dat voorrecht; het meerdere (`art3_288_lijkbezorging`) is een gewone schuld. -/
@[artikel "4:7" 2]
def Voorrangsschuld.grond (s : Voorrangsschuld) : Voorranggrond :=
  if s.soort == .lijkbezorging && s.voorrang == .geen then (AlgemeenVoorrecht.lijkbezorging.plaats).elim .geen .algemeenVoorrecht else s.voorrang

/-- Deze schuld als vordering met de rang van Boek 3. -/
def Voorrangsschuld.alsRangvordering (s : Voorrangsschuld) : Rangvordering := { nummer := s.nummer, bedrag := s.bedrag, grond := s.grond, achterstelling := s.achterstelling }

/-- Gaat schuld `a` voor op `b`? De rang van art. 4:7 lid 2, en binnen die rang de voorrang van Boek 3 met de uitzonderingen per paar. Wie zich bij allen achterstelde, komt na de anderen, ook na wie volgens art. 4:7 lager staat, want hij kreeg "een lagere rang (…) dan de wet hem toekent" (art. 3:277 lid 2, `Rangvordering.metAchterstelling`). Een achterstelling bij bepaalde schuldeisers werkt pas daarna (`Voorrangsschuld.achterBij`).
Leeskeuze: wie zich bij allen achterstelt, komt ook na de legatarissen, want ook een legaat is een schuld van de nalatenschap (art. 4:7 lid 1 onder h). Andere lezing: een legaat wordt pas voldaan als "alle andere schulden" zijn betaald (art. 4:120 lid 1), ook deze. -/
@[artikel "4:7" 2]
def Voorrangsschuld.gaatVoor (metF : Bool) (a b : Voorrangsschuld) : Bool :=
  a.alsRangvordering.metAchterstelling b.alsRangvordering (decide (a.soort.rang metF < b.soort.rang metF) || (a.soort.rang metF == b.soort.rang metF && a.grond.gaatVoor b.grond))

/-- Voorrang werkt ook tussen schulden van de nalatenschap nooit twee kanten op. -/
theorem Voorrangsschuld.gaatVoor_asymmetrisch (f : Bool) (a b : Voorrangsschuld) (h : a.gaatVoor f b = true) : b.gaatVoor f a = false := by
  refine Rangvordering.metAchterstelling_asymmetrisch _ _ _ _ (fun hw => ?_) h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hw
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
  rcases hw with hw | ⟨hw, hg⟩
  · exact ⟨by omega, .inl (by omega)⟩
  · exact ⟨by omega, .inr (Voorranggrond.gaatVoor_asymmetrisch _ _ hg)⟩

/-- Heeft schuldeiser `a` zich bij `b` achtergesteld, en niet bij allen (art. 3:277 lid 2)? -/
def Voorrangsschuld.achterBij (a b : Voorrangsschuld) : Bool := a.alsRangvordering.achterBij b.alsRangvordering

/-- Dezelfde schuld als er geen achterstelling bij bepaalde schuldeisers was afgesproken. -/
def Voorrangsschuld.zonderAfspraak (s : Voorrangsschuld) : Voorrangsschuld := { s with achterstelling := s.alsRangvordering.zonderAfspraak.achterstelling }

/-- Zijn er onder deze schulden als bedoeld in lid 1 onder f? Een schuld van nul euro is geen schuld (als `Boedel.metF`). -/
def Voorrangsschuld.metF (alle : List Voorrangsschuld) : Bool := alle.any fun x => x.soort == .wettelijkeRechten && decide (0 < x.bedrag)

/-- Art. 4:7 lid 2 met de voorrang van Boek 3: wat ieder krijgt, in de volgorde van `alle`: eerst wie voorgaat, daarna deelt hij met wie gelijk staat. Dan gaan bij een achterstelling bij bepaalde schuldeisers de genoemden voor, zonder dat een derde iets merkt (`verdeelMetAfspraken`, met de leeskeuze). Leeskeuze: voorrang uit Boek 3 werkt binnen de rang van art. 4:7 en tilt een schuld niet naar een hogere. De opbrengst van een verpand
of verhypothekeerd goed is hier niet van de rest gescheiden; staat er een hypotheek tegenover een legaat of een gift, dan is dit model dus te grof. `none`: zijn deel staat niet vast, omdat er te weinig is voor een kring in de wettelijke rang (`art3_281_kring`), of omdat dit model de achterstellingen samen niet aankan (`naAchterstelling`). -/
@[artikel "4:7" 2]
def Voorrangsschuld.verdeling (goederen : Nat) (alle : List Voorrangsschuld) : List (Option Nat) := verdeelMetAfspraken (Voorrangsschuld.gaatVoor (metF alle)) Voorrangsschuld.achterBij (·.achterstelling == .bijAllen) (·.bedrag) goederen alle

private theorem Voorrangsschuld.verdeling_zonderAfspraak (goederen : Nat) (alle : List Voorrangsschuld) : verdeling goederen (alle.map zonderAfspraak) = alle.map (krijgtNaRang (gaatVoor (metF alle)) (·.bedrag) goederen alle) := by
  have hf : metF (alle.map zonderAfspraak) = metF alle := by simp only [metF, List.any_map]; rfl
  rw [verdeling, hf]
  refine verdeelMetAfspraken_weggedacht _ _ _ _ zonderAfspraak (fun x y => ?_) (fun _ => rfl) (fun x y => ?_) goederen alle
  · have ne : ∀ a : Achterstelling, a ≠ .bijAllen → (a == .bijAllen) = false := fun _ h => beq_eq_false_iff_ne.2 h
    by_cases hx : x.achterstelling = .bijAllen <;> by_cases hy : y.achterstelling = .bijAllen <;> simp [ne, gaatVoor, Rangvordering.metAchterstelling, zonderAfspraak, Rangvordering.zonderAfspraak, alsRangvordering, grond, hx, hy]
  · by_cases hx : x.achterstelling = .bijAllen <;> simp [achterBij, Rangvordering.achterBij, zonderAfspraak, Rangvordering.zonderAfspraak, alsRangvordering, Achterstelling.geldtVoor, hx]

/-- **De uitvaart gaat voor de gewone schuldeisers, en de bank met hypotheek voor de uitvaart** (art. 3:279 en 3:288 onder b), al staan zij alle drie in de eerste rang van art. 4:7. De onterfde zoon komt daarna pas. -/
theorem art4_7_voorrang : let bank : Voorrangsschuld := { soort := .vanErflater, bedrag := 600, voorrang := .pandOfHypotheek { rang := 0, gevestigdOp := 1 } }
    let uitvaart : Voorrangsschuld := { soort := .lijkbezorging, bedrag := 300 }
    let winkels : Voorrangsschuld := { soort := .vanErflater, bedrag := 200 }
    let zoon : Voorrangsschuld := { soort := .legitieme, bedrag := 100 }
    Voorrangsschuld.verdeling 1000 [bank, uitvaart, winkels, zoon] = [some 600, some 300, some 100, some 0] ∧
    Voorrangsschuld.verdeling 700 [bank, uitvaart, winkels, zoon] = [some 600, some 100, some 0, some 0] := by decide +kernel

/-- **Wie het huis na de hypotheek van de sloop redde, gaat voor de bank en de uitvaart; de familielening die bij iedereen is achtergesteld, komt na de winkels en ook na de onterfde zoon** (art. 3:284 lid 2, 3:277 lid 2 en 4:7 lid 2). Ging de redding aan de hypotheek vooraf, dan gaat de bank voor. -/
theorem art4_7_reddingEnAchterstelling : let bank (d : Dag) : Voorrangsschuld := { soort := .vanErflater, bedrag := 600, voorrang := .pandOfHypotheek { rang := 0, gevestigdOp := d } }; let redder : Voorrangsschuld := { soort := .vanErflater, bedrag := 100, voorrang := (Behoudskosten.mk 10 true true).grond }
    let uitvaart : Voorrangsschuld := { soort := .lijkbezorging, bedrag := 100 }; let winkels : Voorrangsschuld := { soort := .vanErflater, bedrag := 100, nummer := 1 }; let familie : Voorrangsschuld := { soort := .vanErflater, bedrag := 100, achterstelling := .bijAllen, nummer := 2 }; let zoon : Voorrangsschuld := { soort := .legitieme, bedrag := 100 }
    Voorrangsschuld.verdeling 950 [bank 5, redder, uitvaart, winkels, familie, zoon] = [some 600, some 100, some 100, some 100, some 0, some 50] ∧
    Voorrangsschuld.verdeling 650 [bank 5, redder] = [some 550, some 100] ∧ Voorrangsschuld.verdeling 650 [bank 11, redder] = [some 600, some 50] := by decide +kernel

/-- **Wie zich bij allen achterstelde, komt na ieder ander, hoe laag die volgens art. 4:7 ook staat.** Voor de anderen, ook wie zich alleen bij een bepaalde schuldeiser achterstelde, beslist de rang van de wet. -/
theorem art4_7_achterstellingEerst (f : Bool) (a b : Voorrangsschuld) (hb : b.achterstelling ≠ .bijAllen) :
    (a.achterstelling = .bijAllen → b.gaatVoor f a = true ∧ a.gaatVoor f b = false) ∧
    (a.achterstelling ≠ .bijAllen → a.soort.rang f < b.soort.rang f → a.gaatVoor f b = true ∧ b.gaatVoor f a = false) := by
  have h1 : a.achterstelling = .bijAllen → b.gaatVoor f a = true := fun h => by simp [Voorrangsschuld.gaatVoor, Rangvordering.metAchterstelling, Voorrangsschuld.alsRangvordering, h, hb]
  have h2 : a.achterstelling ≠ .bijAllen → a.soort.rang f < b.soort.rang f → a.gaatVoor f b = true := fun h hr => by simp [Voorrangsschuld.gaatVoor, Rangvordering.metAchterstelling, Voorrangsschuld.alsRangvordering, beq_eq_false_iff_ne.2 h, beq_eq_false_iff_ne.2 hb, hr]
  exact ⟨fun h => ⟨h1 h, b.gaatVoor_asymmetrisch f a (h1 h)⟩, fun h hr => ⟨h2 h hr, a.gaatVoor_asymmetrisch f b (h2 h hr)⟩⟩

/-- **Leende de erflater 100 onder de afspraak dat de lener na de onterfde zoon komt, dan krijgt bij 100 aan goederen de zoon alles en de lener niets**, of hij nu bij de zoon of bij allen achterstaat; zonder afspraak is het andersom. Stelde de zoon zich bij de lener achter, dan verandert er niets.
Een winkel die gelijk staat met de lening, merkt niets van de afspraak met de zoon: bij 200 krijgt hij zijn 100, de zoon ook, en de lener niets. Bij allen achtergesteld is ook na een legataris (leeskeuze). -/
theorem art4_7_leningNaZoon : let lening (a : Achterstelling) : Voorrangsschuld := { soort := .vanErflater, bedrag := 100, achterstelling := a, nummer := 1 }; let zoon : Voorrangsschuld := { soort := .legitieme, bedrag := 100, nummer := 5 }; let legaat : Voorrangsschuld := { soort := .legaat, bedrag := 100, nummer := 6 }
    let gewoon (n : Nat) : Voorrangsschuld := { soort := .vanErflater, bedrag := 100, nummer := n }; let uit := Voorrangsschuld.verdeling
    [Achterstelling.bij [5], .bijAllen, .geen, .bij [4]].map (fun a => uit 100 [lening a, zoon]) = [[some 0, some 100], [some 0, some 100], [some 100, some 0], [some 100, some 0]] ∧ uit 150 [lening (.bij [5]), zoon] = [some 50, some 100] ∧
    uit 100 [lening .geen, { zoon with achterstelling := .bij [1] }] = [some 100, some 0] ∧ [Achterstelling.bijAllen, .bij [5]].map (fun a => uit 100 [lening a, legaat]) = [[some 0, some 100], [some 100, some 0]] ∧
    uit 200 [lening (.bij [5]), gewoon 2, zoon] = [some 0, some 100, some 100] ∧ uit 299 [lening (.bij [5]), gewoon 2, zoon] = [some 99, some 100, some 100] ∧
    uit 350 [lening (.bij [2]), gewoon 2, gewoon 3, zoon] = [some 100, some 100, some 100, some 50] ∧ uit 150 [lening (.bij [2]), gewoon 2, gewoon 3, zoon] = [some 0, some 100, some 50, some 0] := by decide +kernel

/-- **Twee leners van 100 die zich allebei bij de onterfde zoon achterstelden, delen gelijk in wat hij overlaat** (art. 3:277 en 4:7 lid 2). De zoon heeft 100 te vorderen: tot 100 is alles voor hem (op een cent afronding na, zoals bij 99), bij 200 krijgen de leners elk 50, bij 299 elk 99, en de volgorde maakt niet uit. Een winkel die gelijk staat met de leners, houdt zijn 100.
Staat de zoon zelf bij allen achter, dan geeft dit model bij een tekort geen bedrag. -/
theorem art4_7_tweeLeners : let lener (n : Nat) : Voorrangsschuld := { soort := .vanErflater, bedrag := 100, achterstelling := .bij [5], nummer := n }; let zoon : Voorrangsschuld := { soort := .legitieme, bedrag := 100, nummer := 5 }; let winkel : Voorrangsschuld := { soort := .vanErflater, bedrag := 100, nummer := 3 }; let uit := Voorrangsschuld.verdeling
    [98, 99, 100, 102, 200, 299, 300].map (uit · [lener 1, lener 2, zoon]) = [[some 0, some 0, some 98], [some 0, some 0, some 98], [some 0, some 0, some 100], [some 1, some 1, some 100], [some 50, some 50, some 100], [some 99, some 99, some 100], [some 100, some 100, some 100]] ∧
    uit 200 [zoon, lener 2, lener 1] = [some 100, some 50, some 50] ∧ uit 300 [lener 1, winkel, lener 2, zoon] = [some 50, some 100, some 50, some 100] ∧
    uit 200 [lener 1, lener 2, { zoon with achterstelling := .bijAllen }] = [none, none, none] := by decide +kernel

/-- **De nalatenschap betaalt ook met voorrang en achterstelling nooit meer dan er aan goederen is, en is er genoeg, dan krijgt ieder alles** (art. 3:277 en 4:7). -/
theorem art4_7_naarRang (goederen : Nat) (alle : List Voorrangsschuld) : ((Voorrangsschuld.verdeling goederen alle).map (·.getD 0)).sum ≤ goederen ∧ ((alle.map (·.bedrag)).sum ≤ goederen → Voorrangsschuld.verdeling goederen alle = alle.map fun s => some s.bedrag) :=
  ⟨verdeelMetAfspraken_nietMeer _ _ _ _ goederen alle, verdeelMetAfspraken_genoeg _ _ _ _ goederen alle⟩

/-- **Ook in een nalatenschap merkt een derde niets van een achterstelling bij een ander, en blijft het totaal gelijk** (art. 3:277 lid 2 en 4:7): wie zich niet achterstelde en niet is genoemd, krijgt wat hij zonder die afspraken had gekregen. Samen krijgen zij nooit meer dan zonder die afspraken, en staat ieders deel vast, dan evenveel, op hooguit een cent per betrokkene na (afronding). -/
theorem art4_7_derde (goederen : Nat) (alle : List Voorrangsschuld) :
    (∀ (i : Nat) (v : Voorrangsschuld), alle[i]? = some v → (∀ y ∈ alle, v.achterBij y = false ∧ y.achterBij v = false) → (Voorrangsschuld.verdeling goederen alle)[i]? = (Voorrangsschuld.verdeling goederen (alle.map Voorrangsschuld.zonderAfspraak))[i]?) ∧
    ((Voorrangsschuld.verdeling goederen alle).map (·.getD 0)).sum ≤ ((Voorrangsschuld.verdeling goederen (alle.map Voorrangsschuld.zonderAfspraak)).map (·.getD 0)).sum ∧
    ((∀ d ∈ Voorrangsschuld.verdeling goederen alle, d.isSome) → ((Voorrangsschuld.verdeling goederen (alle.map Voorrangsschuld.zonderAfspraak)).map (·.getD 0)).sum ≤
      ((Voorrangsschuld.verdeling goederen alle).map (·.getD 0)).sum + (alle.filter (bijAchterstelling Voorrangsschuld.achterBij (·.bedrag) alle)).length) := by
  rw [Voorrangsschuld.verdeling_zonderAfspraak, List.map_map]
  refine ⟨fun i v hi h => ?_, (verdeelMetAfspraken_totaal _ _ _ _ goederen alle).1, (verdeelMetAfspraken_totaal _ _ _ _ goederen alle).2.2⟩
  rw [Voorrangsschuld.verdeling, verdeelMetAfspraken_derde _ _ _ _ goederen alle i v hi h]; simp [hi]

/-- **Vraagt de weduwe één euro op grond van haar wettelijke rechten, dan gaat het loon van de executeur ineens voor de legitieme**; vraagt zij niets, dan delen die twee gelijk (art. 4:7 lid 2). Per schuldeiser geldt dus hetzelfde als voor de hele boedel (`Boedel.metF`). -/
theorem art4_7_voorrang_metF : let executele : Voorrangsschuld := { soort := .executele, bedrag := 100 }; let zoon : Voorrangsschuld := { soort := .legitieme, bedrag := 100 }; let weduwe (n : Nat) : Voorrangsschuld := { soort := .wettelijkeRechten, bedrag := n }
    [weduwe 1, weduwe 0].map (fun w => (Voorrangsschuld.verdeling 100 [executele, zoon, w]).take 2) = [[some 100, some 0], [some 50, some 50]] ∧ Voorrangsschuld.verdeling 100 [executele, zoon] = [some 50, some 50] := by decide +kernel

/-- Een voorrecht tilt een legaat niet boven een gewone schuldeiser uit, als die zich niet bij allen heeft achtergesteld. -/
theorem art4_7_voorrang_binnenRang (f : Bool) (g : Voorranggrond) (n m : Nat) : ({ soort := .vanErflater, bedrag := n } : Voorrangsschuld).gaatVoor f { soort := .legaat, bedrag := m, voorrang := g } = true := by
  cases f <;> simp [Voorrangsschuld.gaatVoor, Rangvordering.metAchterstelling, Voorrangsschuld.alsRangvordering, Nalatenschapsschuld.rang]

/-- **Schuldeisers en de uitvaart staan volgens de wet altijd boven legaten**, of er nu schulden onder f zijn of niet. Een achterstelling bij allen kan dat anders maken (`Voorrangsschuld.gaatVoor`). -/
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

/-- Woorden uit het huwelijksrecht waar Boek 4 mee werkt (art. 4:8 lid 2). -/
@[artikel "4:8" 2]
inductive Huwelijksbegrip where
  | huwelijk | gehuwd | huwelijksgemeenschap | trouwbeloften | echtscheiding
  deriving DecidableEq, Repr

/-- Wat er bij geregistreerde partners mee overeenkomt (art. 4:8 lid 2). `onderdeel`: de letter van art. 1:80c lid 1 waardoor het partnerschap eindigt. -/
@[artikel "4:8" 2]
inductive Partnerbegrip where
  | partnerschap | geregistreerd | gemeenschapVanPartnerschap | belofteVanPartnerschap
  | beeindiging (onderdeel : String)
  deriving DecidableEq, Repr

/-- Art. 4:8 lid 2: onder welk huwelijksbegrip het valt. `none`: Boek 4 stelt het nergens mee gelijk, zoals de omzetting in een huwelijk. -/
@[artikel "4:8" 2]
def Partnerbegrip.gelijkgesteld : Partnerbegrip → Option Huwelijksbegrip
  | .partnerschap => some .huwelijk
  | .geregistreerd => some .gehuwd
  | .gemeenschapVanPartnerschap => some .huwelijksgemeenschap
  | .belofteVanPartnerschap => some .trouwbeloften
  | .beeindiging o => if o == "c" || o == "d" then some .echtscheiding else none

/-- **Wie elkaar een partnerschap beloofden, staan er in het erfrecht net zo voor als verloofden**, en elk begrip uit het huwelijk heeft zijn tegenhanger. -/
theorem art4_8_lid2_tegenhanger : Partnerbegrip.belofteVanPartnerschap.gelijkgesteld = some .trouwbeloften ∧ Partnerbegrip.gemeenschapVanPartnerschap.gelijkgesteld = some .huwelijksgemeenschap ∧
    ∀ h : Huwelijksbegrip, ∃ p : Partnerbegrip, p.gelijkgesteld = some h :=
  ⟨rfl, rfl, fun
    | .huwelijk => ⟨.partnerschap, rfl⟩
    | .gehuwd => ⟨.geregistreerd, rfl⟩
    | .huwelijksgemeenschap => ⟨.gemeenschapVanPartnerschap, rfl⟩
    | .trouwbeloften => ⟨.belofteVanPartnerschap, rfl⟩
    | .echtscheiding => ⟨.beeindiging "c", rfl⟩⟩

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
  | .beeindigingPartnerschap o => (Partnerbegrip.beeindiging o).gelijkgesteld == some .echtscheiding
  | .omzettingInHuwelijk => false

/-- **Wie zijn partnerschap in een huwelijk omzet, is niet gescheiden**; een beschikking voor de partner blijft dus staan (art. 4:52). -/
theorem art4_8_omzetting : Relatieeinde.omzettingInHuwelijk.alsEchtscheiding = false ∧ (Relatieeinde.beeindigingPartnerschap "c").alsEchtscheiding = true ∧
    (Relatieeinde.beeindigingPartnerschap "d").alsEchtscheiding = true := by decide

/-- Is `ouder` in familierechtelijke betrekking ouder van `kind`? -/
def Stamboom.isOuder (s : Stamboom) (ouder kind : Nat) : Bool := s.familierechtelijk.any fun b => b.ouder == ouder && b.kind == kind

/-- Art. 4:8 lid 3: een stiefkind is een kind van de echtgenoot of partner van wie de erflater zelf geen ouder is. Het "blijft" stiefkind als de relatie eindigt; het moet het dus al zijn geweest. `alKindTijdensBand`: het was al kind van die partner voordat de relatie eindigde. -/
@[artikel "4:8" 3]
def art4_8_stiefkind (s : Stamboom) (h : List Partnerband) (alKindTijdensBand : Bool) (erflater kind : Nat) : Bool :=
  (partnersVan (h.filter fun b => !b.geeindigd || alKindTijdensBand) erflater).any (s.isOuder · kind) && !s.isOuder erflater kind

/-- **Na een scheiding blijft een stiefkind stiefkind.** -/
theorem art4_8_scheiding (s : Stamboom) (h : List Partnerband) (e k : Nat) : art4_8_stiefkind s (h.map fun b => { b with geeindigd := true }) true e k = art4_8_stiefkind s h true e k := by
  have alle (l : List Partnerband) : l.filter (fun b => !b.geeindigd || true) = l := List.filter_eq_self.2 fun b _ => Bool.or_true _
  have : partnersVan (h.map fun x => { x with geeindigd := true }) e = partnersVan h e := by simp only [partnersVan, List.filterMap_map]; rfl
  simp only [art4_8_stiefkind, alle, this]

/-- **Een kind dat de ex pas na de scheiding kreeg, is nooit een stiefkind geweest.** -/
theorem art4_8_naScheiding (s : Stamboom) (h : List Partnerband) (e k : Nat) : art4_8_stiefkind s (h.map fun b => { b with geeindigd := true }) false e k = false := by
  simp [art4_8_stiefkind, partnersVan]

/-- **Wie het kind van zijn partner adopteert, maakt van een stiefkind een eigen kind.** In de voorbeeldfamilie is 5 een kind van 3 en trouwde 8 met 3. -/
theorem art4_8_adoptie : art4_8_stiefkind voorbeeldfamilie [{ een := 3, ander := 8 }] true 8 5 = true ∧ art4_8_stiefkind (⟨8, 5, .adoptie⟩ :: voorbeeldfamilie) [{ een := 3, ander := 8 }] true 8 5 = false ∧
    art4_8_stiefkind voorbeeldfamilie [{ een := 3, ander := 8 }] true 3 5 = false := by decide +kernel

/-! ## Termijnen en rente voor heel Boek 4 -/

/-- Vanaf welke dag een termijn na het overlijden loopt. Bij een vermiste of iemand van wie het lichaam niet is gevonden (Boek 1, titel 18, afdeling 2 en 3) is dat de dag waarop de beschikking in kracht van gewijsde ging, niet de dag van overlijden. -/
@[artikel "4:18" 4, artikel "4:40", artikel "4:86"]
def erfrechtBegin (overleden : Dag) (beschikkingGewijsde : Option Dag) : Dag := beschikkingGewijsde.getD overleden

/-- **Bij een vermiste zou een termijn van drie maanden anders al voorbij zijn voordat hij kan beginnen.** Wordt na vijf jaar vastgesteld dat iemand vermoedelijk is overleden, dan geldt de dag na het laatste bericht als sterfdag (art. 1:414); de termijn begint pas
bij de beschikking. -/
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

/-- Enkelvoudige rente over hele jaren en de losse dagen daarna; die dagen tellen naar het rentejaar waarin zij vallen. -/
@[artikel "4:13" 4, artikel "4:84"]
def enkelvoudigeRenteMetDagen (voet : Dag → Nat) (hoofdsom : Nat) (van : Dag) (jaren dagen : Nat) : Nat :=
  enkelvoudigeRente voet hoofdsom van jaren + renteInJaar voet hoofdsom (jarenLater van jaren) dagen (jarenLater van (jaren + 1))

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

/-- Ook over losse dagen niet. -/
theorem enkelvoudigeRenteMetDagen_nul (h : Nat) (van : Dag) (n dagen : Nat) (voet : Dag → Nat) (hv : ∀ d, voet d = 0) : enkelvoudigeRenteMetDagen voet h van n dagen = 0 := by
  have : (List.range dagen).map (fun i => voet (jarenLater van n + i)) = List.replicate dagen 0 := by simp [hv, List.map_const']
  simp [enkelvoudigeRenteMetDagen, enkelvoudigeRente_nul h van n voet hv, renteInJaar, voetsom, this]

end Wetgeving.BurgerlijkWetboek
