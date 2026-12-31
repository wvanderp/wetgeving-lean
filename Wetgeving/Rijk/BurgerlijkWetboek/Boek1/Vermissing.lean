import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Beschermingsmaatregelen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.GeboorteEnOverlijden
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Woonplaats
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.OuderlijkGezag

/-!
# Burgerlijk Wetboek Boek 1, titel 18: afwezigheid, vermissing en vaststelling van overlijden (art. 1:409–1:430)

Bron: BWBR0002656, toestand 5 juli 2025 (`BWBR0002656_2025-07-05_0.xml`).
<https://wetten.overheid.nl/BWBR0002656/2025-07-05>

`Vermissingsverzoek` en `art1_414_vaststellen` zeggen wanneer iemand vermist wordt verklaard, `ErfgenaamPlicht` wat zijn erfgenamen daarna moeten, `art1_423_teruggave` wat zij teruggeven als hij terugkeert.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Wie de rechter om een maatregel van deze titel vraagt. -/
@[artikel "1:409" 1, artikel "1:413" 1, artikel "1:413" 3, artikel "1:426" 1, artikel "1:426" 2]
inductive Vermistenverzoeker where
  | belanghebbende
  | openbaarMinisterie
  | ander
  deriving DecidableEq, Repr

/-- Art. 1:409 lid 1, 1:413 lid 1 en 3 en 1:426 lid 1 en 2: belanghebbenden en het openbaar ministerie, niemand anders. -/
@[artikel "1:409" 1, artikel "1:413" 1, artikel "1:413" 3, artikel "1:426" 1, artikel "1:426" 2]
def Vermistenverzoeker.kan (v : Vermistenverzoeker) : Bool := v != .ander

/-! ## Bewind bij afwezigheid (art. 1:409–1:411) -/

/-- Waarom iemand als afwezig geldt. -/
@[artikel "1:409" 1, artikel "1:409" 2]
inductive Afwezigheid where
  | woonplaatsVerlaten
  /-- Lid 2: gelijkgesteld. -/
  | bestaanOnzeker
  /-- Lid 2: gelijkgesteld, ook als hij gewoon zijn woonplaats nog heeft. -/
  | onbereikbaar
  deriving DecidableEq, Repr

/-- Waarover het bewind gaat: "over het geheel of een gedeelte van de goederen". -/
@[artikel "1:409" 1]
inductive Bewindsomvang where
  | geheel
  | gedeelte
  deriving DecidableEq, Repr

/-- Art. 1:409 lid 1: de kantonrechter benoemt een bewindvoerder als de afwezige onvoldoende heeft geregeld en ingrijpen nodig is, op verzoek van een belanghebbende of het openbaar ministerie. Hij kiest of het bewind over alles of een
deel gaat (`omvang`); `none`: geen bewind. Andere regelingen, zoals art. 11 van de Wet op de economische delicten, sluiten bij dit bewind aan. -/
@[artikel "1:409" 1, artikel "1:409" 2]
def art1_409_bewind (afwezig : Option Afwezigheid) (onvoldoendeGeregeld noodzakelijk : Bool) (verzoeker : Vermistenverzoeker) (omvang : Bewindsomvang) : Option Bewindsomvang :=
  if afwezig.isSome && onvoldoendeGeregeld && noodzakelijk && verzoeker.kan then some omvang else none

/-- **Ook wie thuis woont maar onbereikbaar is, kan een bewindvoerder krijgen**, niet ambtshalve en niet op verzoek van zomaar iemand. -/
theorem art1_409_onbereikbaar (a : Afwezigheid) (o : Bewindsomvang) (x y : Bool) (v : Vermistenverzoeker) : art1_409_bewind (some a) true true .belanghebbende o = some o ∧
    art1_409_bewind (some a) true true .openbaarMinisterie o = some o ∧ art1_409_bewind (some a) x y .ander o = none ∧ art1_409_bewind none x y v o = none ∧ art1_409_bewind (some a) false y v o = none ∧
      art1_409_bewind (some a) x false v o = none := by simp [art1_409_bewind, Vermistenverzoeker.kan]

/-- Art. 1:410 lid 1 en 1:420 lid 2: welke regels voor de voogd ook hier gelden, "voor zover de kantonrechter niet anders bepaalt" (`andersBepaald`). -/
@[artikel "1:410" 1, artikel "1:420" 2]
def art1_410_vanToepassing (artikelnummer : Nat) (lid : Nat := 1) (andersBepaald : Bool := false) : Bool :=
  !andersBepaald && ((decide (338 ≤ artikelnummer) && decide (artikelnummer ≤ 340)) || (decide (342 ≤ artikelnummer) && decide (artikelnummer ≤ 357)) || (artikelnummer == 358 && lid == 1) ||
    (decide (359 ≤ artikelnummer) && decide (artikelnummer ≤ 363)))

/-- Art. 1:410 lid 1 en 1:420 lid 2, slot: de bewindvoerder dient "jaarlijks" een rekening in bij de griffie. De dag waarop de volgende er uiterlijk moet zijn. -/
@[artikel "1:410" 1, artikel "1:420" 2]
def art1_410_volgendeRekening (beginOfVorigeRekening : Dag) : Dag := Kalender.jarenLater beginOfVorigeRekening 1

/-- Art. 1:410 lid 2 en 1:420 lid 3: "aanspraak op beloning overeenkomstig de regels" van een ministeriële regeling, zoals een curator of beschermingsbewindvoerder. -/
@[artikel "1:410" 2, artikel "1:420" 3]
def art1_410_beloning (gevraagd volgensRegeling : Nat) : Nat := beschermersbeloning gevraagd volgensRegeling

/-- **De bewindvoerder van een afwezige heeft dezelfde machtigingen nodig als een voogd**, maar art. 1:341 (verzwegen vorderingen van de voogd) en het loon van art. 1:358 lid 3 gelden niet: zijn beloning volgt uit een ministeriële regeling, en
meer krijgt hij niet. Hij doet elk jaar rekening. De kantonrechter kan van de voogdijregels afwijken. -/
theorem art1_410_verschil (n l b : Nat) : [345, 346, 349, 350, 351].all (art1_410_vanToepassing ·) = true ∧ art1_410_vanToepassing 341 = false ∧ art1_410_vanToepassing 358 3 = false ∧
    art1_410_vanToepassing n l true = false ∧ art1_410_beloning (b + 1) b = b ∧ art1_410_volgendeRekening (Datum.nr ⟨2023, 2, 9⟩) = Datum.nr ⟨2024, 2, 9⟩ := by
  refine ⟨by decide, by decide, by decide, rfl, Nat.min_eq_right (Nat.le_succ b), by decide +kernel⟩

/-- Art. 1:410 lid 3: ook over een goedgekeurde rekening kan de rechthebbende "na het einde van het bewind over dezelfde tijdruimte" opnieuw rekening vragen, "voor zover dit niet onredelijk is". `einde`: de dag waarop het bewind eindigde. -/
@[artikel "1:410" 3]
def art1_410_opnieuwRekening (einde : Option Dag) (op : Dag) (onredelijk : Bool) : Bool := einde.any (fun d => decide (d ≤ op)) && !onredelijk

/-- **Zolang het bewind loopt, kan de rechthebbende niet op een goedgekeurde rekening terugkomen.** -/
theorem art1_410_lid3_naEinde (d op : Dag) (h : d ≤ op) : art1_410_opnieuwRekening none op false = false ∧ art1_410_opnieuwRekening (some d) op false = true ∧ art1_410_opnieuwRekening (some d) op true = false ∧
    art1_410_opnieuwRekening (some (op + 1)) op false = false := by simp [art1_410_opnieuwRekening, h]

/-- Art. 1:410 lid 4: de bewindvoerder kan "ook voor andere dan vermogensbelangen" opkomen, "behoudens voor zover de kantonrechter zulks heeft uitgesloten". -/
@[artikel "1:410" 4]
def art1_410_magOpkomen (vermogensbelang kantonrechterSlootUit : Bool) : Bool := vermogensbelang || !kantonrechterSlootUit

/-- De kantonrechter kan de bewindvoerder tot het vermogen beperken, maar hem de vermogensbelangen met een uitsluiting niet afnemen. -/
theorem art1_410_lid4_beperken (v u : Bool) : art1_410_magOpkomen v u = false ↔ v = false ∧ u = true := by cases v <;> cases u <;> decide

/-- Art. 1:410 lid 5 en 1:420 lid 4: wie op een dag bewindvoerder is. De kantonrechter kan hem "te allen tijde" ontslaan en door een ander vervangen; een grond noemt de wet niet. `vervanging`: de dag en de opvolger. -/
@[artikel "1:410" 5, artikel "1:420" 4]
def art1_410_bewindvoerderOp (benoemd : Nat) (vervanging : Option (Dag × Nat)) (op : Dag) : Nat := match vervanging with
  | some (d, opvolger) => if d ≤ op then opvolger else benoemd
  | none => benoemd

/-- De opvolger neemt het over op de dag die de kantonrechter bepaalt, niet eerder. -/
theorem art1_410_lid5_vervangen (a b d : Nat) : art1_410_bewindvoerderOp a (some (d + 1, b)) d = a ∧ art1_410_bewindvoerderOp a (some (d, b)) d = b ∧ art1_410_bewindvoerderOp a none d = a := by
  simp only [art1_410_bewindvoerderOp, Nat.le_refl, ite_true, Nat.not_succ_le_self, ite_false, and_self]

/-- Hoe het bewind eindigt. -/
@[artikel "1:411"]
inductive EindeAfwezigheidsbewind where
  | samenBesloten (op : Dag)
  /-- Opzegging door de rechthebbende, misschien tegen een latere dag. -/
  | opgezegd (op : Dag) (tegen : Option Dag)
  | doodStaatVast (op : Dag)
  deriving DecidableEq, Repr

/-- Art. 1:411: de dag van het einde; bij opzegging "met inachtneming van een termijn van een maand", dus niet eerder dan een maand later. -/
@[artikel "1:411"]
def EindeAfwezigheidsbewind.dag : EindeAfwezigheidsbewind → Dag
  | .samenBesloten op | .doodStaatVast op => op
  | .opgezegd op tegen => max (Kalender.maandenLater op 1) (tegen.getD 0)

/-- **Samen stoppen kan meteen, alleen opzeggen kost een maand**; opzeggen tegen een eerdere dag helpt niet, tegen een latere wel. -/
theorem art1_411_maand :
    let op := Datum.nr ⟨2024, 1, 31⟩
    (EindeAfwezigheidsbewind.samenBesloten op).dag = op ∧ (EindeAfwezigheidsbewind.opgezegd op none).dag = Datum.nr ⟨2024, 2, 29⟩ ∧ (EindeAfwezigheidsbewind.opgezegd op (some (op + 3))).dag = Datum.nr ⟨2024, 2, 29⟩ ∧
      (EindeAfwezigheidsbewind.opgezegd op (some (Datum.nr ⟨2024, 6, 1⟩))).dag = Datum.nr ⟨2024, 6, 1⟩ := by decide +kernel

/-! ## Vermissing: het verzoek en de oproeping (art. 1:413, 1:414 en 1:416) -/

/-- Art. 1:413 lid 2: hoeveel jaar iemand vermist moet zijn: vijf, of een als de omstandigheden zijn dood waarschijnlijk maken. -/
@[artikel "1:413" 2]
def art1_413_jaren (doodWaarschijnlijk : Bool) : Nat := if doodWaarschijnlijk then 1 else 5

/-- Art. 1:413 lid 1 tot en met 3: vanaf welke dag de vaststelling van vermissing kan worden gevraagd. De tijd wordt gerekend "van het vertrek van de vermiste of de laatste tijding van zijn leven", dus die dag telt mee, en op dezelfde datum
een of vijf jaar later is de tijdruimte "verlopen". -/
@[artikel "1:413" 1, artikel "1:413" 2, artikel "1:413" 3]
def art1_413_vanaf (vertrekOfLaatsteTijding : Dag) (doodWaarschijnlijk : Bool) : Dag := Kalender.jarenLater vertrekOfLaatsteTijding (art1_413_jaren doodWaarschijnlijk)

/-- Een verzoek om iemand te mogen oproepen en zijn vermissing vast te stellen. -/
@[artikel "1:413" 1, artikel "1:413" 2, artikel "1:413" 3]
structure Vermissingsverzoek where
  verzoeker : Vermistenverzoeker
  bestaanOnzeker : Bool
  vertrekOfLaatsteTijding : Dag
  doodWaarschijnlijk : Bool
  verzoek : Dag
  deriving DecidableEq, Repr

/-- Art. 1:413: is aan de vereisten voldaan? Het bestaan is onzeker, de tijdruimte is verlopen, en een belanghebbende of het openbaar ministerie verzoekt. -/
@[artikel "1:413" 1, artikel "1:413" 2, artikel "1:413" 3]
def Vermissingsverzoek.voldoet (v : Vermissingsverzoek) : Bool := v.verzoeker.kan && v.bestaanOnzeker && decide (art1_413_vanaf v.vertrekOfLaatsteTijding v.doodWaarschijnlijk ≤ v.verzoek)

/-- De oproeping van de vermiste. -/
@[artikel "1:414" 1]
structure Vermistenoproep where
  oproep : Dag
  zitting : Dag
  /-- De termijn die de rechtbank beval, in maanden; `none`: zij bepaalde niets. -/
  bevolenMaanden : Option Nat := none
  /-- Gedaan volgens de regels voor oproeping in de verzoekschriftprocedure (derde afdeling van de derde titel van Boek 1 Rv). -/
  volgensRv : Bool := true
  deriving DecidableEq, Repr

/-- Art. 1:414 lid 1: "een termijn van een maand of zoveel langer als de rechtbank mocht bevelen"; korter kan niet. -/
@[artikel "1:414" 1]
def Vermistenoproep.geldig (o : Vermistenoproep) : Bool := o.volgensRv && decide (Kalender.maandenLater o.oproep (max 1 (o.bevolenMaanden.getD 1)) ≤ o.zitting)

vereist WetboekVanBurgerlijkeRechtsvordering art "271" voor Vermistenoproep.geldig omdat "art. 1:414 lid 1: hoe de vermiste wordt opgeroepen"

/-- **Beveelt de rechtbank drie maanden, dan is een oproep van vijf weken te kort**, ook al is dat meer dan een maand. -/
theorem art1_414_oproepLanger :
    let o (m : Option Nat) (z : Datum) : Vermistenoproep := { oproep := Datum.nr ⟨2024, 1, 1⟩, zitting := z.nr, bevolenMaanden := m }
    (o none ⟨2024, 2, 5⟩).geldig = true ∧ (o (some 3) ⟨2024, 2, 5⟩).geldig = false ∧ (o (some 3) ⟨2024, 4, 1⟩).geldig = true ∧ (o (some 0) ⟨2024, 1, 31⟩).geldig = false ∧ (o none ⟨2024, 1, 31⟩).geldig = false ∧
      { o none ⟨2024, 2, 5⟩ with volgensRv := false }.geldig = false := by decide +kernel

/-- Art. 1:414 lid 2: de rechtbank stelt de vermissing vast als aan art. 1:413 is voldaan, de vermiste geldig is opgeroepen, hij "niet verschijnt" en ook niemand voor hem opkomt die behoorlijk laat blijken dat hij leeft. Zij mag eerst nog een
keer laten oproepen en getuigen en stukken vragen. -/
@[artikel "1:414" 2]
def art1_414_vaststellen (v : Vermissingsverzoek) (o : Vermistenoproep) (verschenen anderBewijstLeven : Bool) : Bool := v.voldoet && o.geldig && !verschenen && !anderBewijstLeven

/-- **Wie twee maanden weg is en niet verschijnt, wordt niet vermist verklaard**; na een jaar kan het, als zijn dood waarschijnlijk is, en anders na vijf jaar. -/
theorem art1_414_pasNaTermijn :
    let v (nu : Datum) (w : Bool) : Vermissingsverzoek := { verzoeker := .belanghebbende, bestaanOnzeker := true, vertrekOfLaatsteTijding := Datum.nr ⟨2023, 2, 9⟩, doodWaarschijnlijk := w, verzoek := nu.nr }
    let o (nu : Datum) : Vermistenoproep := { oproep := nu.nr, zitting := (nu.plusMaanden 2).nr }
    let s (nu : Datum) (w : Bool) := art1_414_vaststellen (v nu w) (o nu) false false
    s ⟨2023, 4, 9⟩ true = false ∧ s ⟨2024, 2, 8⟩ true = false ∧ s ⟨2024, 2, 9⟩ true = true ∧ s ⟨2024, 2, 9⟩ false = false ∧ s ⟨2028, 2, 9⟩ false = true := by decide +kernel

/-- **Verschijnt hij, of blijkt anders dat hij leeft, dan komt er geen vaststelling**, en ook niet als zijn bestaan niet onzeker is of een buitenstaander het vraagt. -/
theorem art1_414_geenVaststelling (v : Vermissingsverzoek) (o : Vermistenoproep) (a b : Bool) : art1_414_vaststellen v o true b = false ∧ art1_414_vaststellen v o a true = false ∧
    art1_414_vaststellen { v with bestaanOnzeker := false } o a b = false ∧ art1_414_vaststellen { v with verzoeker := .ander } o a b = false := by
  simp [art1_414_vaststellen, Vermissingsverzoek.voldoet, Vermistenverzoeker.kan]

/-- Art. 1:414 lid 3: de dag van de vermissing: de dag na het laatste bericht waaruit blijkt dat hij leefde, tenzij er voldoende aanwijzingen zijn dat hij "daarna nog enige tijd in leven was" (`leefdeNogTot`). Aanwijzingen voor een eerdere dag
tellen dus niet. Lid 5: de vermissing heeft de gevolgen van overlijden, en wel vanaf die dag. -/
@[artikel "1:414" 3, artikel "1:414" 5]
def art1_414_dag (laatsteBericht : Dag) (leefdeNogTot : Option Dag) : Dag := (match leefdeNogTot with | none => laatsteBericht | some d => max laatsteBericht d) + 1

/-- **De dag van de vermissing ligt altijd na het laatste levensteken.** -/
theorem art1_414_naBericht (l : Nat) (t : Option Nat) : l < art1_414_dag l t ∧ art1_414_dag l (some (l + 30)) = l + 31 := by
  have h : max l (l + 30) = l + 30 := Nat.max_eq_right (Nat.le_add_right ..)
  refine ⟨?_, congrArg (· + 1) h⟩
  cases t with
  | none => exact Nat.lt_succ_self l
  | some d => exact Nat.lt_succ_of_le (Nat.le_max_left l d)

/-- **De dag van de vermissing ligt minstens een jaar voor de dag waarop iemand het kon vragen.** Een voorbeeld: laatste bericht op 9 februari 2023, vermist vanaf de dag erna, verzoek op zijn vroegst op 9 februari 2024, of in 2028 als zijn dood niet
waarschijnlijk is. -/
theorem art1_414_terugwerkend :
    let laatste := Datum.nr ⟨2023, 2, 9⟩
    art1_414_dag laatste none = Datum.nr ⟨2023, 2, 10⟩ ∧ art1_413_vanaf laatste true = Datum.nr ⟨2024, 2, 9⟩ ∧ art1_413_vanaf laatste false = Datum.nr ⟨2028, 2, 9⟩ := by decide +kernel

/-- Art. 1:414 lid 4: de rechtbank kan de kosten van "een verzoeker als bedoeld in artikel 413 lid 1", een belanghebbende dus, ten laste van het vermogen van de vermiste brengen. Het openbaar ministerie staat in lid 3 van dat artikel. -/
@[artikel "1:414" 4]
def art1_414_kostenVoorVermiste (verzoeker : Vermistenverzoeker) (rechtbankBepaalt : Bool) : Bool := verzoeker == .belanghebbende && rechtbankBepaalt

/-- **De kosten van het openbaar ministerie blijven voor de Staat.** -/
theorem art1_414_lid4_om (v : Vermistenverzoeker) : art1_414_kostenVoorVermiste v true = true ↔ v = .belanghebbende := by cases v <;> decide

/-- Een beschikking in de zaak over vermissing. -/
@[artikel "1:414" 1, artikel "1:416"]
inductive Vermissingsbeschikking where
  | bevelTotOproeping
  | vaststelling
  deriving DecidableEq, Repr

/-- Art. 1:416: tegen het "bevel tot oproeping van de vermiste" is geen hogere voorziening toegelaten. De vaststelling zelf noemt het artikel niet; art. 1:417 lid 1 wacht tot die in kracht van gewijsde is. -/
@[artikel "1:416"]
def Vermissingsbeschikking.hogereVoorziening : Vermissingsbeschikking → Bool
  | .bevelTotOproeping => false
  | .vaststelling => true

/-! ## De akte (art. 1:417, 1:427, 1:429 en 1:430) -/

/-- Waar de vermiste woonde voordat hij wegging. -/
@[artikel "1:417" 1]
inductive VerlatenWoonplaats where
  | inNederland (gemeente : Plaats)
  | buitenNederland
  | onbekend
  deriving DecidableEq, Repr

/-- De beschikkingen die tot een akte van inschrijving leiden. -/
@[artikel "1:417" 1, artikel "1:429"]
inductive Overlijdensbeschikking where
  /-- Vaststelling van vermissing (art. 1:414). -/
  | vermissing (woonplaats : VerlatenWoonplaats)
  /-- Verklaring van overlijden (art. 1:426). -/
  | verklaringOverlijden
  deriving DecidableEq, Repr

/-- Art. 1:417 lid 1 en 1:429: de gemeente waarvan de ambtenaar een akte van inschrijving opmaakt, nadat de griffier hem het afschrift heeft gestuurd. Dat gebeurt pas als de beschikking "in kracht van gewijsde is gegaan"; anders `none`. Bij
vermissing de verlaten woonplaats "of, bij gebreke van verlaten woonplaats in Nederland," Den Haag; bij een verklaring van overlijden altijd Den Haag. -/
@[artikel "1:417" 1, artikel "1:429"]
def Overlijdensbeschikking.inschrijvenIn (b : Overlijdensbeschikking) (inKrachtVanGewijsde : Bool) : Option Plaats :=
  if !inKrachtVanGewijsde then none else some (match b with
    | .vermissing (.inNederland gemeente) => gemeente
    | .vermissing _ | .verklaringOverlijden => "'s-Gravenhage")

/-- **Wie in Parijs woonde en verdween, wordt in Den Haag ingeschreven; wie in Zwolle woonde in Zwolle.** Zolang er nog beroep openstaat, is er geen akte, en tegen de vaststelling staat dat open. -/
theorem art1_417_waar : (Overlijdensbeschikking.vermissing .buitenNederland).inschrijvenIn true = some "'s-Gravenhage" ∧ (Overlijdensbeschikking.vermissing .onbekend).inschrijvenIn true = some "'s-Gravenhage" ∧
    (Overlijdensbeschikking.vermissing (.inNederland "Zwolle")).inschrijvenIn true = some "Zwolle" ∧ Overlijdensbeschikking.verklaringOverlijden.inschrijvenIn true = some "'s-Gravenhage" ∧
      (∀ b : Overlijdensbeschikking, b.inschrijvenIn false = none) ∧ Vermissingsbeschikking.vaststelling.hogereVoorziening = true ∧ Vermissingsbeschikking.bevelTotOproeping.hogereVoorziening = false :=
  ⟨rfl, rfl, rfl, rfl, fun _ => rfl, rfl, rfl⟩

/-- Art. 1:417 lid 2 en 1:430 lid 1: wat de akte over de dag van overlijden bewijst, en tegenover wie. Na vermissing "ten aanzien van een ieder dwingend" (art. 1:417 lid 2). De akte van art. 1:429 geldt als een akte van overlijden in de zin van
art. 1:19f lid 1, dus als een gewone, met de kracht van art. 1:22 (`Aktefeit.kracht`). -/
@[artikel "1:417" 2, artikel "1:430" 1]
def Overlijdensbeschikking.bewijskracht (b : Overlijdensbeschikking) (deel : WetboekVanBurgerlijkeRechtsvordering.Aktedeel) (t : WetboekVanBurgerlijkeRechtsvordering.Tegenover) :
    WetboekVanBurgerlijkeRechtsvordering.Bewijskracht := match b with
  | .vermissing _ => .dwingend
  | .verklaringOverlijden => (Aktefeit.overlijden .gewoon).kracht deel t

/-- Beide akten bewijzen het overlijden dwingend, tegenover iedereen. -/
theorem art1_417_iedereen (b : Overlijdensbeschikking) (d : WetboekVanBurgerlijkeRechtsvordering.Aktedeel) (t : WetboekVanBurgerlijkeRechtsvordering.Tegenover) : b.bewijskracht d t = .dwingend := by
  cases b <;> rfl

/-- Art. 1:417 lid 2: de dag waarop de vermiste is overleden: "de in de akte vermelde dag". Tegenbewijs kan (art. 1:422 lid 1): keert hij terug, of blijkt de dag onjuist, dan geldt wat bewezen is; `bewezen = some none`: hij leeft. -/
@[artikel "1:417" 2, artikel "1:422" 1]
def art1_417_overlijdensdag (dagInAkte : Dag) (bewezen : Option (Option Dag)) : Option Dag := bewezen.getD (some dagInAkte)

/-- Zonder tegenbewijs is de dag in de akte de sterfdag, met de dag van art. 1:414 lid 3; na terugkeer is er geen. -/
theorem art1_417_tegenbewijs (l d : Dag) : art1_417_overlijdensdag (art1_414_dag l none) none = some (l + 1) ∧ art1_417_overlijdensdag l (some none) = none ∧ art1_417_overlijdensdag l (some (some d)) = some d := ⟨rfl, rfl, rfl⟩

/-! ## Wat erfgenamen moeten (art. 1:418–1:421) -/

/-- Wie goederen van de vermiste krijgt. -/
@[artikel "1:418" 1, artikel "1:421"]
inductive Vermistenverkrijger where
  | erfgenaam
  | legataris
  /-- Art. 1:421: de echtgenoot of geregistreerde partner, door het einde van een gemeenschap van goederen of een verrekenbeding. -/
  | echtgenoot
  deriving DecidableEq, Repr

/-- Wat zij moeten doen of laten. -/
@[artikel "1:418" 1, artikel "1:418" 2, artikel "1:418" 3, artikel "1:418" 4, artikel "1:418" 5, artikel "1:418" 6, artikel "1:419", artikel "1:421"]
inductive ErfgenaamPlicht where
  /-- Lid 1: zekerheid voordat zij de goederen in bezit nemen. -/
  | zekerheid
  /-- Lid 2: "de erfgenamen" maken na de inbezitneming een behoorlijke boedelbeschrijving op. -/
  | boedelbeschrijving
  /-- Lid 3: registergoederen alleen vervreemden of bezwaren om gewichtige redenen en met verlof. -/
  | registergoederenBehouden
  /-- Lid 4: verdeling bij authentieke akte, waaruit ook blijkt wat aan legatarissen of anderen is uitgekeerd. -/
  | authentiekeVerdeling
  /-- Lid 5: niet verkwisten en geen "bovenmatige giften". -/
  | nietVerkwisten
  /-- Lid 6: desgevraagd de kantonrechter inlichten. -/
  | inlichtingen
  /-- Art. 1:419: de zekerheidsakte, de boedelbeschrijving en de akte van verdeling neerleggen ter griffie. -/
  | neerleggen
  deriving DecidableEq, Repr

/-- Alle plichten. -/
def ErfgenaamPlicht.alle : List ErfgenaamPlicht := [.zekerheid, .boedelbeschrijving, .registergoederenBehouden, .authentiekeVerdeling, .nietVerkwisten, .inlichtingen, .neerleggen]

/-- Art. 1:418 en 1:421: voor wie geldt de plicht? Lid 2 noemt alleen "de erfgenamen", geen legatarissen. De echtgenoot heeft de plichten van een erfgenaam, behalve de zekerheid. -/
@[artikel "1:418" 1, artikel "1:418" 2, artikel "1:421"]
def ErfgenaamPlicht.rustOp (p : ErfgenaamPlicht) : Vermistenverkrijger → Bool
  | .erfgenaam => true
  | .legataris => p != .boedelbeschrijving
  | .echtgenoot => p != .zekerheid

/-- Wat de rechters over de plichten hebben bepaald. -/
@[artikel "1:418" 7]
structure Plichtenbeslissing where
  /-- De rechtbank bepaalde bij de vaststelling van de vermissing dat deze plichten "niet zullen bestaan". -/
  nietOpgelegd : List ErfgenaamPlicht := []
  /-- Het "door de kantonrechter bepaalde tijdstip" waarop de plichten vervallen. -/
  vervallenOp : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 1:418 lid 7: geldt de plicht op deze dag nog? Tot het tijdstip dat de kantonrechter bepaalt, "en uiterlijk na verloop van vijf jaren" na de dag van de akte. Het lid gaat over de plichten "in dit artikel", dus niet over het neerleggen van
art. 1:419. -/
@[artikel "1:418" 7, artikel "1:419", artikel "1:421"]
def ErfgenaamPlicht.geldt (p : ErfgenaamPlicht) (v : Vermistenverkrijger) (akte op : Dag) (b : Plichtenbeslissing := {}) : Bool :=
  p.rustOp v && (p == .neerleggen || (decide (op ≤ Kalender.jarenLater akte 5) && !b.nietOpgelegd.contains p && b.vervallenOp.all fun d => decide (op < d)))

/-- **Een legataris stelt wel zekerheid, maar maakt geen boedelbeschrijving; bij de echtgenoot is het andersom.** -/
theorem art1_418_wie (akte : Dag) (h : akte ≤ Kalender.jarenLater akte 5) :
    ErfgenaamPlicht.boedelbeschrijving.geldt .legataris akte akte = false ∧ ErfgenaamPlicht.zekerheid.geldt .legataris akte akte = true ∧ ErfgenaamPlicht.boedelbeschrijving.geldt .echtgenoot akte akte = true ∧
      ErfgenaamPlicht.zekerheid.geldt .echtgenoot akte akte = false ∧ ErfgenaamPlicht.alle.all (·.geldt .erfgenaam akte akte) = true := by
  simp [ErfgenaamPlicht.geldt, ErfgenaamPlicht.rustOp, ErfgenaamPlicht.alle, h]

/-- **Na vijf jaar is iedereen van de plichten van art. 1:418 af, en eerder als de kantonrechter dat bepaalt.** Een plicht die de rechtbank niet oplegde, heeft nooit gegolden. -/
theorem art1_418_lid7_tot (v : Vermistenverkrijger) :
    let akte := Datum.nr ⟨2019, 2, 9⟩; let p := ErfgenaamPlicht.nietVerkwisten; let tijdstip : Plichtenbeslissing := { vervallenOp := some (Datum.nr ⟨2022, 1, 1⟩) }
    p.geldt v akte (Datum.nr ⟨2024, 2, 9⟩) = true ∧ p.geldt v akte (Datum.nr ⟨2024, 2, 10⟩) = false ∧ p.geldt v akte (Datum.nr ⟨2021, 12, 31⟩) tijdstip = true ∧ p.geldt v akte (Datum.nr ⟨2022, 1, 1⟩) tijdstip = false ∧
      p.geldt v akte akte { nietOpgelegd := [p] } = false := by cases v <;> decide +kernel

/-- Wat een verkrijger met de goederen heeft gedaan. -/
@[artikel "1:418" 1, artikel "1:418" 2, artikel "1:418" 3, artikel "1:418" 4, artikel "1:418" 5, artikel "1:418" 6, artikel "1:419"]
structure Verkrijgersgedrag where
  inBezitGenomen : Bool := true
  /-- "Ten genoegen van de kantonrechter". -/
  zekerheidVooraf : Bool := true
  boedelbeschreven : Bool := true
  /-- Een registergoed vervreemd of bezwaard: om gewichtige redenen, en met verlof van de kantonrechter? -/
  registergoedVervreemd : Option (Bool × Bool) := none
  /-- Verdeeld: bij authentieke akte, en blijkt daaruit wat aan legatarissen of anderen is uitgekeerd? -/
  verdeeld : Option (Bool × Bool) := none
  verkwist : Bool := false
  bovenmatigeGift : Bool := false
  inlichtingenGeweigerd : Bool := false
  /-- Alle stukken die er zijn, liggen in origineel of authentiek afschrift ter griffie van de rechtbank. -/
  stukkenNeergelegd : Bool := true
  deriving DecidableEq, Repr

/-- Art. 1:418 en 1:419: is deze plicht nagekomen? -/
@[artikel "1:418" 1, artikel "1:418" 2, artikel "1:418" 3, artikel "1:418" 4, artikel "1:418" 5, artikel "1:418" 6, artikel "1:419"]
def ErfgenaamPlicht.nagekomen (p : ErfgenaamPlicht) (g : Verkrijgersgedrag) : Bool := match p with
  | .zekerheid => !g.inBezitGenomen || g.zekerheidVooraf
  | .boedelbeschrijving => !g.inBezitGenomen || g.boedelbeschreven
  | .registergoederenBehouden => g.registergoedVervreemd.all fun (gewichtig, verlof) => gewichtig && verlof
  | .authentiekeVerdeling => g.verdeeld.all fun (authentiek, noemtUitkeringen) => authentiek && noemtUitkeringen
  | .nietVerkwisten => !g.verkwist && !g.bovenmatigeGift
  | .inlichtingen => !g.inlichtingenGeweigerd
  | .neerleggen => g.stukkenNeergelegd

/-- Art. 1:418 lid 3, tweede zin: kan een registergoed bij de verdeling niet zonder verkoop worden verdeeld, dan komt het onder bewind van "een derde", niet van een van de erfgenamen. -/
@[artikel "1:418" 3]
def art1_418_lid3_bewind (zonderVerkoopTeVerdelen bewindvoerderIsVerkrijger : Bool) : Option Bool := if zonderVerkoopTeVerdelen then none else some (!bewindvoerderIsVerkrijger)

/-- Is het huis gewoon toe te delen, dan is er geen bewind; anders is alleen een buitenstaander als bewindvoerder goed. -/
theorem art1_418_lid3_derde (b : Bool) : art1_418_lid3_bewind true b = none ∧ art1_418_lid3_bewind false true = some false ∧ art1_418_lid3_bewind false false = some true := ⟨rfl, rfl, rfl⟩

/-- Art. 1:420 lid 1: kan de kantonrechter voor het deel van deze verkrijger een bewindvoerder benoemen? Als die een plicht van art. 1:418 of 1:419 niet is nagekomen die op deze dag nog geldt. Voor de echtgenoot volgt dit uit art. 1:421. -/
@[artikel "1:420" 1, artikel "1:421"]
def art1_420_bewindMogelijk (v : Vermistenverkrijger) (akte op : Dag) (g : Verkrijgersgedrag) (b : Plichtenbeslissing := {}) : Bool := ErfgenaamPlicht.alle.any fun p => p.geldt v akte op b && !p.nagekomen g

/-- **Een huis verkopen zonder verlof, een buitensporige gift doen of de zekerheidsakte niet neerleggen kan een erfgenaam onder bewind brengen**; na vijf jaar kan dat voor die gift niet meer. -/
theorem art1_420_waarom :
    let akte := Datum.nr ⟨2019, 2, 9⟩; let op := Datum.nr ⟨2020, 1, 1⟩; let m := art1_420_bewindMogelijk .erfgenaam akte
    m op {} = false ∧ m op { registergoedVervreemd := some (true, false) } = true ∧ m op { registergoedVervreemd := some (false, true) } = true ∧ m op { registergoedVervreemd := some (true, true) } = false ∧
      m op { bovenmatigeGift := true } = true ∧ m op { verkwist := true } = true ∧ m (Datum.nr ⟨2024, 2, 10⟩) { bovenmatigeGift := true } = false ∧ m op { stukkenNeergelegd := false } = true ∧
      m op { verdeeld := some (true, false) } = true ∧ m op { verdeeld := some (false, true) } = true ∧ m op { inlichtingenGeweigerd := true } = true ∧ m op { zekerheidVooraf := false } = true ∧
      m op { boedelbeschreven := false } = true ∧ m op { inBezitGenomen := false, zekerheidVooraf := false, boedelbeschreven := false } = false ∧
      art1_420_bewindMogelijk .legataris akte op { boedelbeschreven := false } = false := by decide +kernel

/-- Art. 1:420 lid 1, slot: loopt het bewind op deze dag? Het eindigt "wanneer de kantonrechter beslist dat de betrokkene alsnog zijn wettelijke verplichtingen heeft nageleefd", dus door de beslissing en niet door het nakomen. -/
@[artikel "1:420" 1]
def art1_420_bewindLoopt (benoemd : Dag) (beslistDatNageleefd : Option Dag) (op : Dag) : Bool := decide (benoemd ≤ op) && beslistDatNageleefd.all fun d => decide (op < d)

/-- **Alsnog zekerheid stellen maakt nog geen einde aan het bewind**: het loopt door tot de dag waarop de kantonrechter beslist. -/
theorem art1_420_totBeslissing (b d : Nat) (h : b ≤ d) : art1_420_bewindLoopt b none d = true ∧ art1_420_bewindLoopt b (some (d + 1)) d = true ∧ art1_420_bewindLoopt b (some d) d = false := by
  simp [art1_420_bewindLoopt, h]

/-! ## Terugkeer (art. 1:412, 1:422, 1:423 en 1:430 lid 2) -/

/-- Wat iemand moet teruggeven als de vermiste terugkeert. -/
@[artikel "1:422" 1, artikel "1:423" 1, artikel "1:423" 2, artikel "1:423" 3]
structure Teruggave where
  /-- De goederen zelf, of wat er nog van is, met de prijs van wat is verkocht. -/
  goederen : Bool
  /-- Het deel van de vruchten in procenten. -/
  vruchten : Nat
  /-- Vergoeding voor wat er niet meer is, en rekening en verantwoording. -/
  vergoedingEnRekening : Bool
  deriving DecidableEq, Repr

/-- Art. 1:422 lid 1 en 1:423: wat op de dag `gevraagd` moet worden teruggegeven. `akte`: de dag waarop de akte is opgemaakt; `bewezen`: de dag waarop haar onjuistheid is bewezen. Lid 1: wie "te goeder trouw de vruchten" genoot (`vruchtenTeGoeder`),
geeft bij bewijs binnen vijf jaar de helft terug en later niets. Lid 2: wie "de goederen te goeder trouw in bezit" nam (`bezitTeGoeder`), geeft bij bewijs na meer dan tien jaar alleen wat er nog is. Lid 3: is het twintig jaar na de akte, dan is "iedere
verbintenis tot teruggave" vervallen, ook als het bewijs er eerder was. -/
@[artikel "1:422" 1, artikel "1:423" 1, artikel "1:423" 2, artikel "1:423" 3]
def art1_423_teruggave (akte bewezen gevraagd : Dag) (vruchtenTeGoeder bezitTeGoeder : Bool) : Teruggave :=
  if Kalender.jarenLater akte 20 < gevraagd then ⟨false, 0, false⟩
  else if bezitTeGoeder && decide (Kalender.jarenLater akte 10 < bewezen) then ⟨true, 0, false⟩
  else ⟨true, if !vruchtenTeGoeder then 100 else if bewezen ≤ Kalender.jarenLater akte 5 then 50 else 0, true⟩

/-- **Wie na drie jaar terugkeert krijgt zijn goederen en de helft van de opbrengst, na zeven jaar geen opbrengst meer, na twaalf alleen wat er nog is, na eenentwintig niets.** -/
theorem art1_423_trap :
    let a := Datum.nr ⟨2000, 1, 1⟩
    [3, 7, 12, 21].map (fun n => art1_423_teruggave a (Datum.nr ⟨2000 + n, 1, 1⟩) (Datum.nr ⟨2000 + n, 1, 1⟩) true true) = [⟨true, 50, true⟩, ⟨true, 0, true⟩, ⟨true, 0, false⟩, ⟨false, 0, false⟩] := by decide +kernel

/-- **Ook wie wist dat de vermiste leefde, mag na twintig jaar alles houden**: art. 1:423 lid 3 eist geen goede trouw. Bewijs op tijd helpt niet: wie de fout na negentien jaar bewijst en na eenentwintig jaar om zijn goederen vraagt, is te laat. -/
theorem art1_423_kwadeTrouw :
    let a := Datum.nr ⟨2000, 1, 1⟩
    (∀ v b, art1_423_teruggave a (Datum.nr ⟨2019, 1, 1⟩) (Datum.nr ⟨2020, 1, 2⟩) v b = ⟨false, 0, false⟩) ∧ art1_423_teruggave a (Datum.nr ⟨2019, 1, 1⟩) (Datum.nr ⟨2020, 1, 1⟩) false false = ⟨true, 100, true⟩ := by decide +kernel

/-- **De goede trouw bij het in bezit nemen en die bij het genieten van de vruchten tellen apart.** Wie later hoorde dat de vermiste leefde, geeft na zeven jaar alle vruchten terug, maar na twaalf jaar geen. -/
theorem art1_423_tweeKeerTrouw :
    let a := Datum.nr ⟨2000, 1, 1⟩; let na (n : Nat) := Datum.nr ⟨2000 + n, 1, 1⟩
    art1_423_teruggave a (na 7) (na 7) false true = ⟨true, 100, true⟩ ∧ art1_423_teruggave a (na 12) (na 12) false true = ⟨true, 0, false⟩ ∧ art1_423_teruggave a (na 12) (na 12) true false = ⟨true, 0, true⟩ := by decide +kernel

/-- Iemand die een goed van de vermiste kreeg van een erfgenaam. -/
@[artikel "1:422" 2]
structure Vermistenderde where
  teGoederTrouw : Bool
  /-- Hij kreeg het "om niet", zoals bij een schenking. -/
  omNiet : Bool
  /-- "Hem die daardoor voordeel heeft genoten". -/
  hadVoordeel : Bool := true
  deriving DecidableEq, Repr

/-- Art. 1:422 lid 2, eerste zin: "Rechten door derden te goeder trouw verkregen worden geëerbiedigd." -/
@[artikel "1:422" 2]
def Vermistenderde.houdtRecht (d : Vermistenderde) : Bool := d.teGoederTrouw

/-- Art. 1:422 lid 2, tweede zin: is het goed om niet vervreemd, dan kan de rechter wie daarvan voordeel had, een vergoeding "naar billijkheid" laten betalen. -/
@[artikel "1:422" 2]
def Vermistenderde.vergoedingMogelijk (d : Vermistenderde) : Bool := d.omNiet && d.hadVoordeel

/-- **Wie de auto van de vermiste te goeder trouw kocht, houdt hem zonder bij te betalen; wie hem cadeau kreeg, houdt hem ook, maar kan een vergoeding moeten betalen.** -/
theorem art1_422_cadeau : (⟨true, false, true⟩ : Vermistenderde).houdtRecht = true ∧ (⟨true, false, true⟩ : Vermistenderde).vergoedingMogelijk = false ∧ (⟨true, true, true⟩ : Vermistenderde).houdtRecht = true ∧
    (⟨true, true, true⟩ : Vermistenderde).vergoedingMogelijk = true ∧ (⟨true, true, false⟩ : Vermistenderde).vergoedingMogelijk = false ∧ (⟨false, false, true⟩ : Vermistenderde).houdtRecht = false := by decide

/-- Een levensverzekering op het leven van de vermiste, op het tijdstip van zijn terugkeer. -/
@[artikel "1:422" 3]
inductive Uitkeringsstand where
  | uitbetaald
  | opeisbaarVerschuldigd
  | nietOpeisbaar
  deriving DecidableEq, Repr

/-- Art. 1:422 lid 3: de begunstigde houdt wat bij de terugkeer "is uitbetaald of als reeds opeisbaar was verschuldigd". -/
@[artikel "1:422" 3]
def Uitkeringsstand.begunstigdeHoudt (u : Uitkeringsstand) : Bool := u != .nietOpeisbaar

/-- Art. 1:422 lid 3, slot: "in dat geval kunnen aan de verzekering geen andere rechten op de uitkering worden ontleend": er wordt niet nog eens uitgekeerd als hij later echt overlijdt. -/
@[artikel "1:422" 3]
def Uitkeringsstand.andereRechten (u : Uitkeringsstand) : Bool := !u.begunstigdeHoudt

/-- **De levensverzekering keert één keer uit**: de begunstigde houdt zijn geld, of de verzekering loopt nog. -/
theorem art1_422_lid3_eenKeer (u : Uitkeringsstand) : u.begunstigdeHoudt = true ↔ u.andereRechten = false := by cases u <;> decide

/-- Art. 1:430 lid 2: keert iemand terug die met toepassing van art. 1:426 overleden is verklaard, of blijkt de dag in de akte van art. 1:429 onjuist, dan gelden art. 1:422, 1:423 en 1:425. De plichten van erfgenamen (art. 1:418–1:421) worden niet
genoemd: zij hoeven geen zekerheid te stellen. -/
@[artikel "1:430" 2]
def art1_430_vanToepassing (artikelnummer : Nat) : Bool := [422, 423, 425].contains artikelnummer

/-- **Bij een verklaring van overlijden moeten de erfgenamen bij terugkeer wel teruggeven, maar vooraf geen zekerheid stellen.** -/
theorem art1_430_geenZekerheid : [422, 423, 425].all art1_430_vanToepassing = true ∧ [418, 419, 420, 421].any art1_430_vanToepassing = false := by decide

/-- Wat toekomt aan iemand wiens bestaan onzeker is. -/
@[artikel "1:412" 1, artikel "1:412" 4]
inductive Onzekerecht where
  | erfdeel
  | legaat
  /-- Lid 4: een levensverzekering; is hij "de eerstgeroepen begunstigde"? -/
  | levensverzekering (eerstgeroepen : Bool)
  deriving DecidableEq, Repr

/-- Art. 1:412 lid 1 en 4: valt aan iemand wiens bestaan onzeker is een erfdeel, legaat of levensverzekering toe, dan machtigt de rechtbank wie recht zou hebben als hij niet leefde, op diens verzoek. -/
@[artikel "1:412" 1, artikel "1:412" 4]
def Onzekerecht.machtiging (r : Onzekerecht) (bestaanOnzeker andersGerechtigdeVerzoekt : Bool) : Bool :=
  bestaanOnzeker && andersGerechtigdeVerzoekt && match r with
    | .levensverzekering eerstgeroepen => eerstgeroepen
    | .erfdeel | .legaat => true

/-- Wat de rechtbank bij de machtiging erbij kan bevelen. -/
@[artikel "1:412" 2]
inductive Machtigingsvoorziening where
  | openbareOproeping
  | behoedmiddelen
  deriving DecidableEq, Repr

/-- Art. 1:412 lid 2: de rechtbank "kan zo nodig" openbare oproepingen bevelen en behoedmiddelen voor de belanghebbenden voorschrijven. Mag zij dit alles opleggen? Alleen wat nodig is. -/
@[artikel "1:412" 2]
def art1_412_lid2_mag (opgelegd nodig : List Machtigingsvoorziening) : Bool := opgelegd.all nodig.contains

/-- Art. 1:412 lid 3: leefde hij op de dag waarop de nalatenschap openviel, dan kunnen de goederen en de vruchten worden teruggevorderd "op de voet en onder de beperkingen" van art. 1:423. `none`: hij leefde toen niet meer, dus er is niets terug te
geven. Een akte van overlijden is er hier niet; gelezen is dat de termijnen lopen vanaf de dag van de machtiging. -/
@[artikel "1:412" 3, artikel "1:412" 4]
def art1_412_teruggave (leefdeBijOpenvallen : Bool) (machtiging bewezen gevraagd : Dag) (vruchtenTeGoeder bezitTeGoeder : Bool) : Option Teruggave :=
  if leefdeBijOpenvallen then some (art1_423_teruggave machtiging bewezen gevraagd vruchtenTeGoeder bezitTeGoeder) else none

/-- **Wie de erfenis van een onvindbare broer mocht aanvaarden, geeft haar terug als die broer nog leefde toen de erflater stierf**, met dezelfde trap van vijf, tien en twintig jaar. Een reservebegunstigde van een levensverzekering die nog niet aan de beurt
is, telt niet. -/
theorem art1_412_broer :
    let m := Datum.nr ⟨2010, 1, 1⟩; let na (n : Nat) := Datum.nr ⟨2010 + n, 1, 1⟩
    art1_412_teruggave true m (na 3) (na 3) true true = some ⟨true, 50, true⟩ ∧ art1_412_teruggave true m (na 3) (na 21) true true = some ⟨false, 0, false⟩ ∧ art1_412_teruggave false m (na 3) (na 3) true true = none ∧
      Onzekerecht.erfdeel.machtiging true true = true ∧ Onzekerecht.legaat.machtiging true true = true ∧ (Onzekerecht.levensverzekering false).machtiging true true = false ∧
      (Onzekerecht.levensverzekering true).machtiging true true = true ∧ Onzekerecht.erfdeel.machtiging false true = false ∧ Onzekerecht.erfdeel.machtiging true false = false ∧
      art1_412_lid2_mag [.behoedmiddelen] [] = false ∧ art1_412_lid2_mag [.openbareOproeping] [.openbareOproeping, .behoedmiddelen] = true := by decide +kernel

/-! ## Huwelijk en gezag na terugkeer (art. 1:425) -/

/-- Een kind van de achtergebleven echtgenote of partner van een vermiste. -/
@[artikel "1:425" 1]
structure Vermistenkind where
  geboren : Dag
  /-- Of de vermiste een man of een vrouw is. -/
  vermiste : Moederspartner := .man
  /-- De dag van het nieuwe huwelijk of partnerschap van de moeder. -/
  nieuwHuwelijk : Option Dag
  /-- De dag van overlijden in de akte "zoals deze bij de voltrekking van het nieuwe huwelijk luidde". -/
  dagInAkteToen : Dag
  /-- De vermiste leefde nog na die dag. -/
  leefdeNogDaarna : Bool
  donorbevruchting : Option Donorbevruchting := none
  deriving DecidableEq, Repr

/-- Art. 1:425 lid 1: geldt het huwelijk met de vermiste voor de afstamming van dit kind toch als ontbonden op de dag in de akte? Alleen als de moeder hertrouwde, de vermiste nog leefde, en het kind "voor het nieuwe huwelijk" is geboren. Hetzelfde bij
een geregistreerd partnerschap. -/
@[artikel "1:425" 1]
def Vermistenkind.ontbindingGeldt (k : Vermistenkind) : Bool := k.leefdeNogDaarna && k.nieuwHuwelijk.any fun d => decide (k.geboren < d)

/-- Art. 1:425 lid 1: wie naast de moeder ouder is als het lid geldt: alsof de vermiste op de dag in de akte is overleden, dus met de 306 dagen van art. 1:199 of de donorbevruchting van art. 1:198. `none`: het lid geldt niet voor dit kind, en de gewone
regels beslissen. -/
@[artikel "1:425" 1]
def Vermistenkind.tweedeOuder (k : Vermistenkind) : Option (Option TweedeOuder) :=
  if k.ontbindingGeldt then
    some ({ geboren := k.geboren, overledenPartner := some { wie := k.vermiste, overleden := k.dagInAkteToen }, donorbevruchting := k.donorbevruchting } : Geboortesituatie).tweedeOuder
  else none

/-- **Hertrouwt de vrouw en keert de vermiste terug, dan is hij niet de vader van een kind dat zij een jaar na zijn verdwijning en voor haar nieuwe huwelijk kreeg.** Kwam het kind binnen 306 dagen, dan is hij dat wel. Is zij niet hertrouwd, of kwam het kind
pas na het nieuwe huwelijk, dan zegt dit lid niets. -/
theorem art1_425_naVerdwijning (d h : Nat) (t : d + 365 < h) :
    let k (geboren : Dag) (nieuw : Option Dag) : Vermistenkind := { geboren := geboren, nieuwHuwelijk := nieuw, dagInAkteToen := d, leefdeNogDaarna := true }
    (k (d + 365) (some h)).tweedeOuder = some none ∧ (k (d + 200) (some h)).tweedeOuder = some (some (.overledene .man)) ∧ (k (d + 365) none).tweedeOuder = none ∧ (k h (some h)).tweedeOuder = none ∧
      { k (d + 365) (some h) with leefdeNogDaarna := false }.tweedeOuder = none := by
  have : d + 200 < h := by omega
  simp [Vermistenkind.tweedeOuder, Vermistenkind.ontbindingGeldt, t, this, Geboortesituatie.tweedeOuder, Geboortesituatie.overledeneIsOuder, OverledenPartner.uitgesloten, OverledenPartner.gescheiden]

/-- Art. 1:425 lid 2: de maatstaf als de teruggekeerde ouder om het gezag vraagt. Dat kan als het bij zijn terugkeer "niet is herleefd"; anders heeft hij het al (`none`). Samen met de andere ouder, of als er geen gezag of een voogd is, geldt de soepele
toets. -/
@[artikel "1:425" 2]
def art1_425_toets (herleefd samenMetAndereOuder : Bool) (h : HuidigGezag) : Option Gezagstoets :=
  if herleefd then none else some (if samenMetAndereOuder || h != .andereOuder then .tenzijVerwaarlozing else .alleenIndienWenselijk)

/-- Dat is precies de maatstaf van art. 1:253c lid 3 en 4. -/
theorem art1_425_als253c (h : HuidigGezag) (s : Bool) : art1_425_toets false false h = some (Gezagsverzoek.inPlaatsVan h).toets ∧ art1_425_toets false true h = some .tenzijVerwaarlozing ∧
    art1_425_toets true s h = none := by cases h <;> exact ⟨rfl, rfl, rfl⟩

/-! ## Verklaring van overlijden (art. 1:426 en 1:427) -/

/-- De band met Nederland. -/
@[artikel "1:426" 1, artikel "1:426" 2]
structure BandMetNederland where
  /-- Alleen bij vermissing (lid 1 onder A). -/
  inNederland : Bool := false
  /-- Tijdens een reis met een in Nederland thuisbehorend schip of luchtvaartuig. -/
  nederlandsVaartuig : Bool := false
  nederlander : Bool := false
  woonOfVerblijfplaats : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:426 lid 1: geen lichaam gevonden, maar het overlijden is zeker, en er is een band met Nederland; op verzoek van het openbaar ministerie of "iedere belanghebbende". Een wachttijd is er niet. -/
@[artikel "1:426" 1]
def art1_426_lid1 (verzoeker : Vermistenverzoeker) (lichaamGevonden overlijdenZeker : Bool) (b : BandMetNederland) : Bool :=
  verzoeker.kan && !lichaamGevonden && overlijdenZeker && (b.inNederland || b.nederlandsVaartuig || b.nederlander || b.woonOfVerblijfplaats)

/-- Art. 1:426 lid 2: buiten Nederland overleden, en geen overlijdensakte die "is opgemaakt of kan worden overgelegd"; op verzoek van dezelfden. -/
@[artikel "1:426" 2]
def art1_426_lid2 (verzoeker : Vermistenverzoeker) (overledenBuitenNederland akteBeschikbaar : Bool) (b : BandMetNederland) : Bool :=
  verzoeker.kan && overledenBuitenNederland && !akteBeschikbaar && (b.nederlandsVaartuig || b.nederlander || b.woonOfVerblijfplaats)

/-- **Voor een Nederlander die in het buitenland sterft zonder akte kan de rechtbank het overlijden vaststellen, voor een vreemdeling zonder band niet**, en ook niet als er een akte is of een buitenstaander het vraagt. -/
theorem art1_426_buitenland (b : BandMetNederland) : art1_426_lid2 .belanghebbende true false { nederlander := true } = true ∧ art1_426_lid2 .openbaarMinisterie true false { inNederland := true } = false ∧
    art1_426_lid2 .belanghebbende true true b = false ∧ art1_426_lid2 .ander true false b = false ∧ art1_426_lid1 .ander false true b = false ∧ art1_426_lid1 .openbaarMinisterie false true { inNederland := true } = true := by
  simp [art1_426_lid1, art1_426_lid2, Vermistenverzoeker.kan]

/-- **Van een vliegramp kan het overlijden meteen worden vastgesteld, van een verdwijning pas na een jaar.** Het verschil is of de dood zeker is (art. 1:426) of alleen waarschijnlijk (art. 1:413). -/
theorem art1_426_zekerOfWaarschijnlijk (d : Dag) : art1_426_lid1 .belanghebbende false true { nederlander := true } = true ∧ art1_426_lid1 .belanghebbende false false { nederlander := true } = false ∧
    art1_413_vanaf d true = Kalender.jarenLater d 1 := ⟨rfl, rfl, rfl⟩

/-- Art. 1:427 lid 1: de dag van overlijden in de beschikking. Is die niet bekend, dan stelt de rechtbank hem vast, "rekening [houdend] met alle bewijzen en aanwijzingen" (`doorRechtbankVastgesteld`: haar oordeel). -/
@[artikel "1:427" 1]
def art1_427_dag (bekend : Option Dag) (doorRechtbankVastgesteld : Dag) : Dag := bekend.getD doorRechtbankVastgesteld

/-- Een bekende dag kan de rechtbank niet door een eigen vaststelling vervangen. -/
theorem art1_427_bekendeDag (d r : Dag) : art1_427_dag (some d) r = d ∧ art1_427_dag none r = r := ⟨rfl, rfl⟩

/-- Wat in de beschikking staat. -/
@[artikel "1:427" 1, artikel "1:427" 2]
inductive Vermistengegeven where
  | dag
  | uur
  | geslachtsnaam
  | voornamen
  /-- "De kunne": het geslacht. -/
  | kunne
  | plaatsOverlijden
  | woonplaats
  | geboorteplaatsEnDag
  /-- De namen van ieder met wie de overledene gehuwd is geweest of een geregistreerd partnerschap had. -/
  | partners
  deriving DecidableEq, Repr

/-- Art. 1:427: wat er altijd in moet. De rest, zoals het uur en de woonplaats, alleen "zo mogelijk". -/
@[artikel "1:427" 1, artikel "1:427" 2]
def Vermistengegeven.altijd : Vermistengegeven → Bool
  | .dag | .geslachtsnaam | .voornamen | .kunne => true
  | .uur | .plaatsOverlijden | .woonplaats | .geboorteplaatsEnDag | .partners => false

/-- Alle gegevens. -/
def Vermistengegeven.alle : List Vermistengegeven := [.dag, .uur, .geslachtsnaam, .voornamen, .kunne, .plaatsOverlijden, .woonplaats, .geboorteplaatsEnDag, .partners]

/-- Art. 1:427: is de beschikking volledig? `bekend`: wat de rechtbank kon vermelden. -/
@[artikel "1:427" 1, artikel "1:427" 2]
def art1_427_volledig (vermeld bekend : List Vermistengegeven) : Bool := Vermistengegeven.alle.all fun g => vermeld.contains g || (!g.altijd && !bekend.contains g)

/-- Art. 1:426 lid 3: het verzoek, of de stukken erbij, bevat dezelfde gegevens, maar alle alleen "voor zover mogelijk", ook de dag en de naam. -/
@[artikel "1:426" 3]
def art1_426_lid3_volledig (vermeld bekend : List Vermistengegeven) : Bool := Vermistengegeven.alle.all fun g => vermeld.contains g || !bekend.contains g

/-- **Wie de dag van overlijden niet weet, kan toch verzoeken; de rechtbank moet in haar beschikking wel een dag noemen.** Het uur mag ontbreken als het niet bekend is. -/
theorem art1_427_zonderDag :
    let namen : List Vermistengegeven := [.geslachtsnaam, .voornamen, .kunne]
    art1_426_lid3_volledig namen namen = true ∧ art1_427_volledig namen namen = false ∧ art1_427_volledig (.dag :: namen) namen = true ∧ art1_427_volledig (.dag :: namen) (.uur :: namen) = false ∧
      art1_426_lid3_volledig namen (.woonplaats :: namen) = false := by decide

end Wetgeving.BurgerlijkWetboek
