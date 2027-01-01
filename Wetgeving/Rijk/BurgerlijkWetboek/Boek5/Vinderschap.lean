import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.BurgerlijkWetboek.Boek5.Eigendom

/-!
# Burgerlijk Wetboek Boek 5, titel 2: vinder en schat (art. 5:5–5:13)

Bron: BWBR0005288, toestand 1 januari 2024. <https://wetten.overheid.nl/BWBR0005288/2024-01-01>

`Vondst` volgt één gevonden zaak van de vondst tot de verkrijging of de verkoop door de burgemeester. "Terstond", "onverwijld" en "met bekwame spoed" zijn oordelen en dus invoer. Een termijn waarna iets mag, loopt tot dezelfde datum
later; een termijn waarbinnen iemand iets moet doen, volgt de Algemene termijnenwet.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater maandenLater)

/-! ## De plichten van de vinder (art. 5:5 en 5:12) -/

/-- Bij wie de vinder zich meldt (art. 5:5 lid 2). -/
@[artikel "5:5" 2]
inductive Meldadres where
  /-- De daartoe aangewezen ambtenaar, in welke gemeente dan ook. -/
  | aangewezenAmbtenaar
  /-- Wie de woning bewoont of het gebouw of vervoermiddel gebruikt of exploiteert. -/
  | bewonerGebruikerOfExploitant
  /-- Wie daar voor hem toezicht houdt, zoals een conducteur. -/
  | toezichthouder
  | anders
  deriving DecidableEq, Repr

/-- Wie als bewoner, gebruiker of exploitant geldt: hijzelf of zijn toezichthouder (art. 5:5 lid 2, tweede zin, en 5:7). -/
@[artikel "5:5" 2]
def Meldadres.vanDeRuimte (m : Meldadres) : Bool := m == .bewonerGebruikerOfExploitant || m == .toezichthouder

/-- Een melding met bekwame spoed. -/
structure Vondstmelding where
  op : Dag
  bij : Meldadres
  bekwameSpoed : Bool := true
  deriving DecidableEq, Repr

/-- De bewaargeving aan een gemeente (art. 5:5 lid 1 onder c en lid 3). -/
@[artikel "5:5" 1, artikel "5:5" 3]
structure Inbewaringgeving where
  op : Dag
  /-- Op vordering van de gemeente, of de daarmee gelijkgestelde instelling, die de zaak kreeg; anders uit eigen beweging van de vinder. -/
  opVordering : Bool := false
  deriving DecidableEq, Repr

/-- Een gevonden onbeheerde zaak die de vinder onder zich nam (art. 5:5–5:12), zoals het er op de dag van de vraag voor staat: wat later gebeurt, zoals een late aangifte, hoort er nog niet in. -/
@[artikel "5:5" 1, artikel "5:12"]
structure Vondst where
  /-- Lid 1 onder a, slot: terstond meegedeeld aan wie hij als eigenaar of tot ontvangst bevoegd mocht beschouwen. -/
  terstondGemeldAanEigenaar : Option Dag := none
  /-- Lid 1 onder a: de aangifte. -/
  aangifte : Option Vondstmelding := none
  /-- Lid 1 onder b: gevonden in een woning, gebouw of vervoermiddel. -/
  inGebouwOfVervoermiddel : Bool := false
  /-- Lid 1 onder b: de mededeling daar. -/
  mededelingTerPlaatse : Option Vondstmelding := none
  /-- Lid 1 onder c: een gemeente vorderde de zaak op terwijl de vinder haar nog had. Een vordering van na de inlevering telt niet: hij heeft dan niets meer af te geven. -/
  gevorderd : Bool := false
  inBewaring : Option Inbewaringgeving := none
  /-- Art. 5:12 onder b: aangewezen als niet-kostbare zaak. -/
  nietKostbaar : Bool := false
  /-- Art. 5:12 onder c: bij algemene maatregel van bestuur vrijgesteld van de aangifteplicht. -/
  vrijgesteldVanAangifte : Bool := false
  /-- Art. 5:6 lid 1: na het jaar nog in de macht van de vinder of de gemeente. -/
  nogInMacht : Bool := true
  /-- Art. 5:6 lid 4: de dag waarop de eigenaar zich meldde bij wie de zaak bewaart. -/
  eigenaarGemeldOp : Option Dag := none
  deriving DecidableEq, Repr

/-- De aangifte bij de aangewezen ambtenaar, op tijd of niet (art. 5:5 lid 2). -/
@[artikel "5:5" 2]
def Vondst.gedaneAangifte (v : Vondst) : Option Dag := (v.aangifte.filter (·.bij == .aangewezenAmbtenaar)).map (·.op)

/-- De aangifte zoals art. 5:5 lid 1 onder a haar eist: bij de aangewezen ambtenaar en met bekwame spoed. -/
@[artikel "5:5" 1, artikel "5:5" 2]
def Vondst.geldigeAangifte (v : Vondst) : Option Dag := if v.aangifte.any (·.bekwameSpoed) then v.gedaneAangifte else none

/-- Art. 5:5 lid 1: heeft de vinder aan zijn plichten voldaan? Vorderde een gemeente de zaak op, dan moet hij haar geven "aan de gemeente die dit vordert" (onder c), niet aan een andere. Wie de eigenaar terstond inlichtte, hoeft geen aangifte te doen en ook niets ter plaatse te melden (onder b, slot). -/
@[artikel "5:5" 1, artikel "5:12"]
def Vondst.voldaan (v : Vondst) : Bool :=
  let ingelicht := v.terstondGemeldAanEigenaar.isSome
  (ingelicht || v.vrijgesteldVanAangifte || v.geldigeAangifte.isSome) &&
    (ingelicht || !v.inGebouwOfVervoermiddel || v.mededelingTerPlaatse.any fun m => m.bij.vanDeRuimte && m.bekwameSpoed) &&
    (!v.gevorderd || v.inBewaring.any (·.opVordering))

/-- Art. 5:5 lid 3: tot de zaak bij een gemeente ligt, zorgt de vinder zelf voor bewaring en onderhoud. Lid 4: van de ambtenaar kan hij een bewijs van aangifte of inbewaringgeving verlangen, ook als de aangifte laat was. Eerst de zorgplicht, dan het bewijs. -/
@[artikel "5:5" 3, artikel "5:5" 4]
def Vondst.zorgplichtEnBewijs (v : Vondst) : Bool × Bool := (v.inBewaring.isNone, v.gedaneAangifte.isSome || v.inBewaring.isSome)

/-- **Wie in de trein een telefoon vindt en alleen de gemeente belt, doet te weinig**: de conducteur of vervoerder moet het ook horen. Belde hij meteen de eigenaar, dan is niets anders nodig, maar een bewijs krijgt hij dan ook niet. -/
theorem art5_5_trein (d : Dag) : let v : Vondst := { inGebouwOfVervoermiddel := true, aangifte := some ⟨d, .aangewezenAmbtenaar, true⟩ }
    v.voldaan = false ∧ Vondst.voldaan { v with mededelingTerPlaatse := some ⟨d, .toezichthouder, true⟩ } = true ∧
    Vondst.voldaan { inGebouwOfVervoermiddel := true, terstondGemeldAanEigenaar := some d } = true ∧
    Vondst.zorgplichtEnBewijs { terstondGemeldAanEigenaar := some d } = (true, false) := by
  simp [Vondst.voldaan, Vondst.geldigeAangifte, Vondst.gedaneAangifte, Vondst.zorgplichtEnBewijs, Meldadres.vanDeRuimte]

/-- **Wie te laat aangifte doet, heeft zijn plicht geschonden maar krijgt wel een bewijs.** Art. 5:5 lid 4 vraagt geen spoed. Wie het de verkeerde vertelt, krijgt niets. -/
theorem art5_5_teLaat (d : Dag) : let laat : Vondst := { aangifte := some ⟨d, .aangewezenAmbtenaar, false⟩ }
    laat.voldaan = false ∧ laat.zorgplichtEnBewijs = (true, true) ∧ Vondst.zorgplichtEnBewijs { aangifte := some ⟨d, .anders, true⟩ } = (true, false) := by
  simp [Vondst.voldaan, Vondst.geldigeAangifte, Vondst.gedaneAangifte, Vondst.zorgplichtEnBewijs]

/-- Bij wie een vondst in bewaring kan worden gegeven (art. 5:5 lid 3 en 5:12 onder c). -/
@[artikel "5:5" 3, artikel "5:12"]
inductive Vondstbewaarder where
  /-- "enige gemeente": niet alleen die van de vindplaats. `vordertDeze`: deze gemeente heeft de zaak opgevorderd. -/
  | gemeente (vordertDeze : Bool)
  /-- Art. 5:12 onder c: een persoon of instelling. `gelijkgesteld`: bij of krachtens algemene maatregel van bestuur voor dit deel van de afwikkeling gelijkgesteld met een gemeente ("geheel of gedeeltelijk"); `vordertDeze`: zij heeft de zaak opgevorderd. Leeskeuze: de gelijkstelling kan ook het opvorderen omvatten. Andere lezing: alleen een gemeente kan vorderen. -/
  | instelling (gelijkgesteld vordertDeze : Bool)
  deriving DecidableEq, Repr

@[artikel "5:5" 3, artikel "5:12"]
def Vondstbewaarder.geldtAlsGemeente : Vondstbewaarder → Bool
  | .gemeente _ => true
  | .instelling gelijk _ => gelijk

/-- Heeft deze bewaarder de zaak opgevorderd (art. 5:5 lid 1 onder c)? -/
@[artikel "5:5" 1, artikel "5:12"]
def Vondstbewaarder.vorderde : Vondstbewaarder → Bool
  | .gemeente vordert | .instelling _ vordert => vordert

/-- Art. 5:5 lid 3, eerste zin: de vondst nadat de vinder haar op dag `op` in bewaring gaf. Hij is daartoe "te allen tijde bevoegd"; er is dus geen voorwaarde behalve bij wie. Lag zij al in bewaring, dan verandert er niets. -/
@[artikel "5:5" 3, artikel "5:12"]
def Vondst.inBewaringGegeven (v : Vondst) (bij : Vondstbewaarder) (op : Dag) : Vondst :=
  if bij.geldtAlsGemeente && v.inBewaring.isNone then { v with inBewaring := some { op := op, opVordering := v.gevorderd && bij.vorderde } } else v

/-- **De vinder kan de zorg voor de zaak altijd aan een gemeente overdoen**, ook als hij zijn andere plichten niet nakwam, en krijgt daar een bewijs van. Bij het loket van de vervoerder kan dat alleen als die met een gemeente is gelijkgesteld. Verplichtingen die hij al nakwam, blijven nagekomen. -/
theorem art5_5_altijdInleveren (v : Vondst) (d : Dag) (b : Bool) (h : v.inBewaring = none) : (v.inBewaringGegeven (.gemeente b) d).zorgplichtEnBewijs = (false, true) ∧ (v.inBewaringGegeven (.instelling true b) d).zorgplichtEnBewijs = (false, true) ∧
    v.inBewaringGegeven (.instelling false b) d = v ∧ (v.voldaan = true → (v.inBewaringGegeven (.gemeente b) d).voldaan = true) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp_all [Vondst.inBewaringGegeven, Vondstbewaarder.geldtAlsGemeente, Vondst.zorgplichtEnBewijs, Vondst.voldaan, Vondst.geldigeAangifte, Vondst.gedaneAangifte]

/-- Hoe een zaak bij een persoon of instelling terechtkwam (art. 5:12 onder d). -/
@[artikel "5:12"]
inductive Achtergeblevenheid where
  | gevonden
  /-- Niet afgehaald, zoals een jas in de garderobe. `groepAangewezen`: zij hoort tot een groep die met gevonden zaken is gelijkgesteld; `instellingOnderC`: zij ligt bij een persoon of instelling die onder c is aangewezen. -/
  | nietAfgehaald (groepAangewezen instellingOnderC : Bool)
  deriving DecidableEq, Repr

/-- Art. 5:12 onder d: gelden de regels voor gevonden zaken? -/
@[artikel "5:12"]
def Achtergeblevenheid.alsVondst : Achtergeblevenheid → Bool
  | .gevonden => true
  | .nietAfgehaald groep instelling => groep && instelling

/-- **Een jas die niemand bij de garderobe ophaalt, is geen vondst**, tenzij de groep én de instelling zijn aangewezen. -/
theorem art5_12_garderobe (b : Bool) : (Achtergeblevenheid.nietAfgehaald true true).alsVondst = true ∧ (Achtergeblevenheid.nietAfgehaald false b).alsVondst = false ∧ (Achtergeblevenheid.nietAfgehaald b false).alsVondst = false ∧
    Achtergeblevenheid.gevonden.alsVondst = true := by cases b <;> decide

/-! ## Eigenaar worden, of de burgemeester aan zet (art. 5:6 en 5:11) -/

/-- Art. 5:6 lid 2, aanhef: een niet-kostbare zaak die de vinder uit eigen beweging inleverde. Lid 1 geldt dan niet. -/
@[artikel "5:6" 2]
def Vondst.nietKostbaarIngeleverd (v : Vondst) : Bool := v.nietKostbaar && v.inBewaring.any (!·.opVordering)

/-- De dag van de "aangifte of mededeling" waarmee het jaar van art. 5:6 lid 1 begint. Zijn beide gedaan, dan telt de eerste. Leeskeuze: wie van aangifte is vrijgesteld en haar toch doet, hoeft dat niet met bekwame spoed te doen; ook dan begint het jaar. Andere lezing: de "in artikel 5 lid 1 onder a bedoelde aangifte" is altijd een spoedige. -/
@[artikel "5:6" 1, artikel "5:12"]
def Vondst.meldingsdag (v : Vondst) : Option Dag := eerste v.terstondGemeldAanEigenaar (if v.vrijgesteldVanAangifte then v.gedaneAangifte else v.geldigeAangifte)

/-- Is art. 5:6 lid 1 "van toepassing"? De vinder heeft aan zijn eisen voldaan, er is een aangifte of mededeling die het jaar doet beginnen, en lid 2 geldt niet. -/
@[artikel "5:6" 1, artikel "5:6" 2, artikel "5:6" 3]
def Vondst.lid1Geldt (v : Vondst) : Bool := v.voldaan && !v.nietKostbaarIngeleverd && v.meldingsdag.isSome

/-- Art. 5:6 lid 1 en 4: de dag waarop de vinder eigenaar wordt. -/
@[artikel "5:6" 1, artikel "5:6" 4]
def Vondst.verkrijgtOp (v : Vondst) : Option Dag :=
  if v.lid1Geldt && v.nogInMacht then
    (v.meldingsdag.map (jarenLater · 1)).filter fun e => !v.eigenaarGemeldOp.any (· < e)
  else none

/-- Art. 5:6 lid 2 en 3: vanaf welke dag de burgemeester de zaak mag verkopen, weggeven of vernietigen: drie maanden na inlevering van iets niet-kostbaars, een jaar als noch lid 1 noch lid 2 geldt. -/
@[artikel "5:6" 2, artikel "5:6" 3]
def Vondst.burgemeesterVanaf (v : Vondst) : Option Dag := v.inBewaring.bind fun b =>
  if v.nietKostbaarIngeleverd then some (maandenLater b.op 3) else if v.lid1Geldt then none else some (jarenLater b.op 1)

/-- **Of de vinder zelf inlevert of op vordering van de gemeente, maakt bij iets niet-kostbaars verschil**: alleen in het eerste geval geldt art. 5:6 lid 2. Een zaak die al in bewaring is, wordt niet opnieuw ingeleverd. -/
theorem art5_5_opVordering (g : Bool) (d e : Dag) (b : Vondstbewaarder) : let v := Vondst.inBewaringGegeven { nietKostbaar := true, gevorderd := g } (.gemeente g) d
    v.nietKostbaarIngeleverd = !g ∧ v.burgemeesterVanaf = some (if g then jarenLater d 1 else maandenLater d 3) ∧ (Vondst.inBewaringGegeven { inBewaring := some ⟨e, g⟩ } b d).inBewaring = some ⟨e, g⟩ := by
  cases b <;> cases g <;> simp [Vondst.inBewaringGegeven, Vondstbewaarder.vorderde, Vondstbewaarder.geldtAlsGemeente, Vondst.nietKostbaarIngeleverd, Vondst.burgemeesterVanaf, Vondst.lid1Geldt, Vondst.voldaan, Vondst.geldigeAangifte]

/-- **Vordert Rotterdam de fiets op en brengt de vinder hem naar Delft, dan heeft hij niet aan zijn plicht voldaan**, en wordt hij geen eigenaar. In Rotterdam ingeleverd wel, en ook bij een vervoerder die zelf vorderde en met een gemeente is gelijkgesteld. Vorderde niemand iets, dan mag hij overal terecht. -/
theorem art5_5_verkeerdeGemeente (d : Dag) (b : Bool) : let v : Vondst := { aangifte := some ⟨d, .aangewezenAmbtenaar, true⟩, gevorderd := true }
    (v.inBewaringGegeven (.gemeente false) d).voldaan = false ∧ (v.inBewaringGegeven (.gemeente false) d).verkrijgtOp = none ∧ (v.inBewaringGegeven (.gemeente true) d).voldaan = true ∧
    (Vondst.inBewaringGegeven { v with gevorderd := false } (.gemeente b) d).voldaan = true ∧ (v.inBewaringGegeven (.instelling true true) d).voldaan = true ∧ (v.inBewaringGegeven (.instelling true false) d).voldaan = false ∧ (v.inBewaringGegeven (.instelling false b) d).voldaan = false := by
  simp [Vondstbewaarder.vorderde, Vondst.inBewaringGegeven, Vondstbewaarder.geldtAlsGemeente, Vondst.voldaan, Vondst.verkrijgtOp, Vondst.lid1Geldt, Vondst.geldigeAangifte, Vondst.gedaneAangifte, Option.filter]

/-- Art. 5:6 lid 2–4: mag de burgemeester op dag `op`? Niet als de eigenaar zich voor het einde van de termijn meldde, en ook niet als hij later kwam maar de gemeente de zaak redelijkerwijs nog kan teruggeven. -/
@[artikel "5:6" 2, artikel "5:6" 3, artikel "5:6" 4]
def Vondst.burgemeesterMag (v : Vondst) (op : Dag) (nogTerugTeGeven : Bool) : Bool :=
  v.burgemeesterVanaf.any fun e => decide (e ≤ op) && !v.eigenaarGemeldOp.any fun m => decide (m < e) || (decide (m ≤ op) && nogTerugTeGeven)

/-- **Meldt de eigenaar zich voor het einde van de termijn, dan is de burgemeester zijn bevoegdheid kwijt; meldt hij zich later, dan alleen als de zaak er nog is**, ook als dat op de dag zelf is waarop de burgemeester wil verkopen. Iets niet-kostbaars, ingeleverd op 12 januari 2026: de termijn eindigt op 12 april. -/
theorem art5_6_eigenaarGemeld : let v : Vondst := { nietKostbaar := true, inBewaring := some { op := Datum.nr ⟨2026, 1, 12⟩ } }; let op := Datum.nr ⟨2026, 5, 1⟩
    v.burgemeesterMag (Datum.nr ⟨2026, 4, 11⟩) false = false ∧ v.burgemeesterMag (Datum.nr ⟨2026, 4, 12⟩) false = true ∧ Vondst.burgemeesterMag { v with eigenaarGemeldOp := some (Datum.nr ⟨2026, 4, 11⟩) } op false = false ∧
    Vondst.burgemeesterMag { v with eigenaarGemeldOp := some (Datum.nr ⟨2026, 4, 12⟩) } op false = true ∧ Vondst.burgemeesterMag { v with eigenaarGemeldOp := some (Datum.nr ⟨2026, 4, 12⟩) } op true = false ∧
    Vondst.burgemeesterMag { v with eigenaarGemeldOp := some op } op true = false ∧ Vondst.burgemeesterMag { v with eigenaarGemeldOp := some (op + 1) } op true = true := by decide +kernel

/-- **Deed de vinder alles goed, dan mag de burgemeester de fiets nooit volgens art. 5:6 verkopen**, hoe lang hij er ook staat: dan geldt lid 1 en wordt de vinder eigenaar. Zonder aangifte mag het na een jaar wel (lid 3). Is er niets in bewaring gegeven, dan valt er voor hem niets te verkopen. -/
theorem art5_6_nietVanDeBurgemeester : let v : Vondst := { aangifte := some ⟨Datum.nr ⟨2025, 1, 10⟩, .aangewezenAmbtenaar, true⟩, gevorderd := true, inBewaring := some ⟨Datum.nr ⟨2025, 1, 12⟩, true⟩ }; let op := Datum.nr ⟨2030, 1, 1⟩
    v.burgemeesterMag op false = false ∧ Vondst.burgemeesterMag { v with aangifte := none } op false = true ∧ Vondst.burgemeesterMag { v with aangifte := none, inBewaring := none } op false = false := by decide +kernel

/-- **Na precies een jaar is de fiets van de vinder.** Aangifte op 10 januari 2025: meldt de eigenaar zich op 9 januari 2026, dan houdt hij zijn fiets; op 10 januari is hij te laat. -/
theorem art5_6_fiets : let v : Vondst := { aangifte := some ⟨Datum.nr ⟨2025, 1, 10⟩, .aangewezenAmbtenaar, true⟩ }
    v.verkrijgtOp = some (Datum.nr ⟨2026, 1, 10⟩) ∧ Vondst.verkrijgtOp { v with eigenaarGemeldOp := some (Datum.nr ⟨2026, 1, 9⟩) } = none ∧
    Vondst.verkrijgtOp { v with eigenaarGemeldOp := some (Datum.nr ⟨2026, 1, 10⟩) } = some (Datum.nr ⟨2026, 1, 10⟩) := by decide +kernel

/-- **Wie een paraplu netjes inlevert, wordt nooit eigenaar; wie hem thuis bewaart en aangeeft na een jaar wel.** Voor aangewezen niet-kostbare zaken geldt lid 1 niet meer zodra de vinder ze uit zichzelf inlevert. Vorderde de gemeente de paraplu op, dan blijft lid 1 gelden. -/
theorem art5_6_paraplu (v : Vondst) (h : v.nietKostbaarIngeleverd = true) (d e : Dag) : v.verkrijgtOp = none ∧ (v.burgemeesterVanaf = v.inBewaring.map fun b => maandenLater b.op 3) ∧
    (let thuis : Vondst := { nietKostbaar := true, aangifte := some ⟨d, .aangewezenAmbtenaar, true⟩ }; thuis.verkrijgtOp = some (jarenLater d 1) ∧ Vondst.verkrijgtOp { thuis with gevorderd := true, inBewaring := some ⟨e, true⟩ } = some (jarenLater d 1)) := by
  refine ⟨by simp [Vondst.verkrijgtOp, Vondst.lid1Geldt, h], ?_, by simp [Vondst.verkrijgtOp, Vondst.lid1Geldt, Vondst.voldaan, Vondst.meldingsdag, Vondst.geldigeAangifte, Vondst.gedaneAangifte, Vondst.nietKostbaarIngeleverd, Option.filter, eerste]⟩
  cases hb : v.inBewaring <;> simp [Vondst.burgemeesterVanaf, h, hb]

/-- **Wie zwijgt, wint er niets mee**: zonder melding geen eigendom na een jaar. Alleen de verjaring van twintig jaar (art. 3:105) helpt wie de zaak voor zichzelf houdt. -/
theorem art5_6_zwijgen (v : Vondst) (h1 : v.terstondGemeldAanEigenaar = none) (h2 : v.aangifte = none) : v.verkrijgtOp = none := by
  simp [Vondst.verkrijgtOp, Vondst.lid1Geldt, Vondst.meldingsdag, Vondst.geldigeAangifte, Vondst.gedaneAangifte, h1, h2, eerste]

/-- **De vrijstelling van aangifte kan de vinder de eigendom kosten.** Het jaar van art. 5:6 lid 1 begint met de aangifte of mededeling; wie is vrijgesteld en niets meldt, heeft aan zijn plichten voldaan maar geen begin van de termijn. Doet hij later toch aangifte, dan begint het jaar dan; van wie niet is vrijgesteld, telt zo'n late aangifte niet. -/
theorem art5_12_vrijgesteld (d : Dag) : let v : Vondst := { vrijgesteldVanAangifte := true }; let laat : Vondst := { aangifte := some ⟨d, .aangewezenAmbtenaar, false⟩ }
    v.voldaan = true ∧ v.verkrijgtOp = none ∧ Vondst.verkrijgtOp { laat with vrijgesteldVanAangifte := true } = some (jarenLater d 1) ∧ laat.verkrijgtOp = none := by
  simp [Vondst.voldaan, Vondst.verkrijgtOp, Vondst.lid1Geldt, Vondst.meldingsdag, Vondst.geldigeAangifte, Vondst.gedaneAangifte, Vondst.nietKostbaarIngeleverd, Option.filter, eerste]

/-- **Een vondst die een vrijgestelde vinder zonder aangifte inlevert, blijft niet eeuwig bij de gemeente liggen**: lid 1 geldt niet, want er is geen aangifte of mededeling, en lid 2 ook niet, dus na een jaar mag de burgemeester (art. 5:6 lid 3). Is er wel aangifte gedaan, dan geldt lid 1 en is de burgemeester niet aan zet. -/
theorem art5_6_vrijgesteldIngeleverd (d : Dag) (g : Bool) : let v : Vondst := { vrijgesteldVanAangifte := true, gevorderd := g, inBewaring := some ⟨d, g⟩ }
    v.voldaan = true ∧ v.verkrijgtOp = none ∧ v.burgemeesterVanaf = some (jarenLater d 1) ∧ Vondst.burgemeesterVanaf { v with aangifte := some ⟨d, .aangewezenAmbtenaar, true⟩ } = none := by
  simp [Vondst.voldaan, Vondst.verkrijgtOp, Vondst.lid1Geldt, Vondst.meldingsdag, Vondst.geldigeAangifte, Vondst.gedaneAangifte, Vondst.nietKostbaarIngeleverd, Option.filter, eerste, Vondst.burgemeesterVanaf]

/-- **Wie een in de trein gevonden telefoon wel aangeeft maar niets tegen de vervoerder zegt, wordt geen eigenaar**; na een jaar bij de gemeente is de burgemeester aan zet. Ook wie alles goed deed maar de telefoon binnen het jaar kwijtraakt, wordt geen eigenaar. -/
theorem art5_6_nietTerPlaatseGemeld (d : Dag) : let v : Vondst := { inGebouwOfVervoermiddel := true, aangifte := some ⟨d, .aangewezenAmbtenaar, true⟩, gevorderd := true, inBewaring := some ⟨d, true⟩ }; let goed := { v with mededelingTerPlaatse := some ⟨d, .toezichthouder, true⟩ }
    v.verkrijgtOp = none ∧ v.burgemeesterVanaf = some (jarenLater d 1) ∧ goed.verkrijgtOp = some (jarenLater d 1) ∧ goed.burgemeesterVanaf = none ∧ Vondst.verkrijgtOp { goed with nogInMacht := false } = none := by
  simp [Vondst.voldaan, Vondst.verkrijgtOp, Vondst.lid1Geldt, Vondst.meldingsdag, Vondst.geldigeAangifte, Vondst.gedaneAangifte, Vondst.nietKostbaarIngeleverd, Option.filter, eerste, Vondst.burgemeesterVanaf, Meldadres.vanDeRuimte]

/-- Art. 5:11: de vinder werd eigenaar van een zaak bij de gemeente, maar meldde zich niet binnen een maand. Dan mag de burgemeester haar verkopen, weggeven of vernietigen. -/
@[artikel "5:11"]
def Vondst.nietAfgehaald (v : Vondst) (vinderGemeldOp : Option Dag) (op : Dag) : Bool :=
  v.inBewaring.isSome && v.verkrijgtOp.any fun d => (AlgemeneTermijnenwet.einddag d (.maanden 1)).any fun e => decide (e < op) && !vinderGemeldOp.any (· ≤ e)

/-- **De vinder is eigenaar en kan het in een maand weer kwijtraken.** Verkregen op zaterdag 10 januari 2026: de maand loopt tot en met 10 februari, en op 11 februari mag de burgemeester verkopen. -/
theorem art5_11_maand : let v : Vondst := { aangifte := some ⟨Datum.nr ⟨2025, 1, 10⟩, .aangewezenAmbtenaar, true⟩, gevorderd := true, inBewaring := some ⟨Datum.nr ⟨2025, 1, 12⟩, true⟩ }
    v.nietAfgehaald none (Datum.nr ⟨2026, 2, 10⟩) = false ∧ v.nietAfgehaald none (Datum.nr ⟨2026, 2, 11⟩) = true ∧
    v.nietAfgehaald (some (Datum.nr ⟨2026, 2, 10⟩)) (Datum.nr ⟨2026, 2, 11⟩) = false := by decide +kernel

/-! ## Afgeven ter plaatse, bederf, dieren en geld (art. 5:7–5:9) -/

/-- Art. 5:7: door de zaak onverwijld af te geven aan de bewoner, gebruiker of exploitant van de ruimte of zijn toezichthouder gaat de hele positie van de vinder over. -/
@[artikel "5:7"]
def art5_7_positieOvergegaan (afgegevenAan : Option Meldadres) (onverwijld : Bool) : Bool := onverwijld && afgegevenAan.any (·.vanDeRuimte)

/-- Art. 5:7: wie de rechtspositie van de vinder heeft, "met alle daaraan verbonden verplichtingen". `ontvanger`: de bewoner, gebruiker of exploitant, ook als zijn toezichthouder de zaak aannam. -/
@[artikel "5:7"]
def art5_7_positiehouder (vinder ontvanger : String) (afgegevenAan : Option Meldadres) (onverwijld : Bool) : String :=
  if art5_7_positieOvergegaan afgegevenAan onverwijld then ontvanger else vinder

/-- Art. 5:6 lid 1 met 5:7: wie eigenaar wordt, en wanneer. -/
@[artikel "5:6" 1, artikel "5:7"]
def Vondst.verkrijger (v : Vondst) (positiehouder : String) : Option (String × Dag) := v.verkrijgtOp.map (positiehouder, ·)

/-- Art. 5:5 lid 3 met 5:7: wie voor bewaring en onderhoud moet zorgen; `none`: de zaak ligt bij een gemeente. -/
@[artikel "5:5" 3, artikel "5:7"]
def Vondst.zorgplichtige (v : Vondst) (positiehouder : String) : Option String := if v.zorgplichtEnBewijs.1 then some positiehouder else none

/-- Art. 5:7 met 5:5 lid 1 onder b: de vondst nadat zij op dag `op` ter plaatse is afgegeven. `bekwameSpoed`: dat gebeurde met bekwame spoed; onverwijld is dat altijd. Leeskeuze: wie de zaak afgeeft aan de bewoner, gebruiker, exploitant of toezichthouder, doet daarmee ook de mededeling ter plaatse, want die is voor dezelfde mensen bestemd. Andere lezing: de mededeling moet apart worden gedaan. Zij kan dus op tijd zijn terwijl de afgifte voor art. 5:7 te laat is. Een eerdere mededeling ter plaatse blijft staan. De aangifte volgt niet uit de afgifte.
`inMacht`: heeft wie dan de positie van de vinder heeft, of de gemeente, de zaak een jaar na de aangifte in zijn macht (art. 5:6 lid 1)? Ging de positie niet over omdat de afgifte te laat was, dan moet de vinder de zaak dus terug hebben, of moet de ander haar voor hem houden. Dat laatste is een leeskeuze. -/
@[artikel "5:7", artikel "5:5" 1]
def Vondst.terPlaatseAfgegeven (v : Vondst) (aan : Meldadres) (bekwameSpoed : Bool) (op : Dag) (inMacht : Bool) : Vondst :=
  let w := { v with nogInMacht := v.nogInMacht && inMacht }
  if aan.vanDeRuimte && !v.mededelingTerPlaatse.any (·.bij.vanDeRuimte) then { w with mededelingTerPlaatse := some ⟨op, aan, bekwameSpoed⟩ } else w

/-- **Geeft de klant een ring die hij in de winkel vond meteen aan de winkelier, dan moet de winkelier erop passen en wordt die een jaar na de aangifte eigenaar**, ook als een verkoper hem aannam. Zonder aangifte wordt niemand eigenaar. Geeft de klant de ring niet onverwijld maar nog wel met bekwame spoed af, dan blijft hij zelf de vinder en kan hij eigenaar worden, want de winkelier weet ervan; hij moet de ring dan na een jaar wel terug hebben. Houdt de winkelier hem voor zichzelf, dan wordt niemand eigenaar. Wacht hij nog langer, of geeft hij de ring aan een vreemde, dan wordt hij dat niet. -/
theorem art5_7_winkelier (d : Dag) : let gevonden : Vondst := { inGebouwOfVervoermiddel := true, aangifte := some ⟨d, .aangewezenAmbtenaar, true⟩ }; let v := gevonden.terPlaatseAfgegeven .toezichthouder true d true; let houder := art5_7_positiehouder "klant" "winkelier"
    [Meldadres.bewonerGebruikerOfExploitant, .toezichthouder].all (fun m => houder (some m) true == "winkelier") = true ∧ houder (some .toezichthouder) false = "klant" ∧ houder (some .anders) true = "klant" ∧ houder none true = "klant" ∧
    v.verkrijger (houder (some .toezichthouder) true) = some ("winkelier", jarenLater d 1) ∧ v.zorgplichtige (houder (some .toezichthouder) true) = some "winkelier" ∧ Vondst.zorgplichtige { v with inBewaring := some ⟨d, false⟩ } "winkelier" = none ∧
    Vondst.verkrijger { v with aangifte := none } "winkelier" = none ∧ (gevonden.terPlaatseAfgegeven .toezichthouder true d true).verkrijger (houder (some .toezichthouder) false) = some ("klant", jarenLater d 1) ∧
    (gevonden.terPlaatseAfgegeven .toezichthouder false d true).verkrijger "klant" = none ∧ v.terPlaatseAfgegeven .bewonerGebruikerOfExploitant false (d + 1) true = v ∧ (gevonden.terPlaatseAfgegeven .anders true d true).verkrijger "klant" = none ∧
    (∀ m s, (gevonden.terPlaatseAfgegeven m s d false).verkrijger "klant" = none) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun m s => by cases m <;> cases s <;> simp [Vondst.terPlaatseAfgegeven, Meldadres.vanDeRuimte, Vondst.verkrijger, Vondst.verkrijgtOp, Vondst.lid1Geldt, Vondst.voldaan, Vondst.meldingsdag, Vondst.geldigeAangifte, Vondst.gedaneAangifte, Vondst.nietKostbaarIngeleverd, Option.filter, eerste]⟩ <;>
    simp [Vondst.terPlaatseAfgegeven, art5_7_positiehouder, art5_7_positieOvergegaan, Meldadres.vanDeRuimte, Vondst.verkrijger, Vondst.zorgplichtige, Vondst.zorgplichtEnBewijs, Vondst.verkrijgtOp, Vondst.lid1Geldt, Vondst.voldaan, Vondst.meldingsdag, Vondst.geldigeAangifte, Vondst.gedaneAangifte, Vondst.nietKostbaarIngeleverd, Option.filter, eerste]

/-- Art. 5:10 lid 2 en 5:7, slot: recht op een redelijke beloning, naar omstandigheden (`omstandigheden`). "De op hem rustende verplichtingen" zijn meer dan de eisen van art. 5:5 lid 1: ook de zorg voor bewaring en onderhoud zolang hij de zaak zelf heeft (lid 3; `goedVerzorgd`). Wie zijn positie overdroeg krijgt niets, en wie haar kreeg evenmin. -/
@[artikel "5:10" 2, artikel "5:7", artikel "5:5" 3]
def art5_10_beloning (v : Vondst) (goedVerzorgd omstandigheden : Bool) (afgegevenAan : Option Meldadres) (onverwijld : Bool) : Bool :=
  v.voldaan && goedVerzorgd && omstandigheden && !art5_7_positieOvergegaan afgegevenAan onverwijld

/-- **Wie de portemonnee bij de kassa afgeeft, krijgt geen vindersloon; wie hem bij de gemeente aangeeft kan het wel krijgen.** -/
theorem art5_7_kassa (v : Vondst) (h : v.voldaan = true) : art5_10_beloning v true true (some .bewonerGebruikerOfExploitant) true = false ∧ art5_10_beloning v true true none false = true := by
  simp [art5_10_beloning, art5_7_positieOvergegaan, Meldadres.vanDeRuimte, h]

/-- **Wie de gevonden hond netjes aangeeft maar laat verhongeren, krijgt geen beloning**; de kosten van bewaring kan hij wel vragen, want lid 1 kijkt alleen naar art. 5:5 lid 1. Zonder aangifte is er ook geen beloning, en ook niet als de omstandigheden er geen rechtvaardigen. -/
theorem art5_10_verwaarloosd (d : Dag) (z o : Bool) : let v : Vondst := { aangifte := some ⟨d, .aangewezenAmbtenaar, true⟩ }
    art5_10_beloning v false true none false = false ∧ v.voldaan = true ∧ art5_10_beloning {} z o none false = false ∧ art5_10_beloning v true false none false = false := by
  simp [art5_10_beloning, Vondst.voldaan, Vondst.geldigeAangifte, Vondst.gedaneAangifte]

/-- Wat de burgemeester met een bewaarde zaak mag doen (art. 5:8). -/
@[artikel "5:8" 1, artikel "5:8" 2, artikel "5:8" 3]
inductive Vondstmaatregel where
  | bewaren
  | verkopen
  | omNietOverdragenOfVernietigen
  | omNietOverdragen
  | afmaken
  deriving DecidableEq, Repr

/-- Art. 5:8 lid 1 en 2: bij snel bederf of onevenredige kosten of nadeel verkopen, of weggeven of vernietigen als verkoop niet gaat. -/
@[artikel "5:8" 1, artikel "5:8" 2]
def art5_8_zaak (bederfOfAchteruitgang onevenredigeKostenOfNadeel geschiktVoorVerkoop : Bool) : Vondstmaatregel :=
  if !(bederfOfAchteruitgang || onevenredigeKostenOfNadeel) then .bewaren else if geschiktVoorVerkoop then .verkopen else .omNietOverdragenOfVernietigen

/-- Art. 5:8 lid 3: een gevonden dier. Na twee weken bewaring eerst proberen te verkopen, dan weggeven, en pas daarna afmaken. De twee weken gelden niet bij onevenredig hoge kosten of een geneeskundige noodzaak tot afmaken. -/
@[artikel "5:8" 3]
def art5_8_dier (inBewaring op : Dag) (onevenredigeKosten afmakenGeneeskundigVereist koperGevonden ontvangerGevonden : Bool) : Vondstmaatregel :=
  if !(onevenredigeKosten || afmakenGeneeskundigVereist || decide (inBewaring + 14 ≤ op)) then .bewaren
  else if koperGevonden then .verkopen else if ontvangerGevonden then .omNietOverdragen else .afmaken

/-- **Een gezonde hond die iemand gratis wil hebben, mag de burgemeester nooit laten afmaken**, en de eerste twee weken mag hij bij gewone kosten niets. -/
theorem art5_8_hond (b op : Dag) (k g v : Bool) : art5_8_dier b op k g v true ≠ .afmaken ∧ (op < b + 14 → art5_8_dier b op false false v false = .bewaren) := by
  constructor
  · unfold art5_8_dier; split <;> (try split) <;> simp
  · intro h; simp [art5_8_dier, Nat.not_le.2 h]

/-- **Is een hond te duur om te houden, of moet hij om geneeskundige redenen worden afgemaakt, dan hoeft de burgemeester geen twee weken te wachten** (art. 5:8 lid 3, laatste zin). Elk van de twee redenen is op zichzelf genoeg. Zonder zo'n reden kan het vanaf de veertiende dag na de inbewaringneming. -/
theorem art5_8_lid3_eerder (b : Dag) (o : Bool) : art5_8_dier b (b + 1) true false true o = .verkopen ∧ art5_8_dier b (b + 1) false true false false = .afmaken ∧ art5_8_dier b (b + 13) false false true o = .bewaren ∧ art5_8_dier b (b + 14) false false true o = .verkopen := by simp [art5_8_dier]

/-- Taart en een lekkend vat: de een wordt verkocht, de ander vernietigd; een ring blijft gewoon liggen. -/
theorem art5_8_taart : art5_8_zaak true false true = .verkopen ∧ art5_8_zaak false true false = .omNietOverdragenOfVernietigen ∧ art5_8_zaak false false true = .bewaren := by decide

/-- Art. 5:9 en 5:8 lid 4: wat de gemeente nog moet uitkeren van bewaard geld. De opbrengst van een verkochte zaak treedt in de plaats van die zaak en is zelf geld. Het recht vervalt zodra de burgemeester voor rekening van de gemeente
had mogen verkopen: volgens art. 5:6 of, tegenover de vinder die eigenaar werd, art. 5:11. -/
@[artikel "5:8" 4, artikel "5:9"]
def Vondst.uitTeKeren (v : Vondst) (geldOfOpbrengst : Nat) (vinderGemeldOp : Option Dag) (op : Dag) : Nat :=
  if v.burgemeesterMag op false || v.nietAfgehaald vinderGemeldOp op then 0 else geldOfOpbrengst

/-- **Gevonden geld dat zonder aangifte bij de gemeente ligt, is na een jaar van de gemeente.** Ingeleverd op 12 januari 2025: op 11 januari 2026 krijgt de eigenaar nog alles, een dag later niets. -/
theorem art5_9_geld (n : Nat) : let v : Vondst := { inBewaring := some { op := Datum.nr ⟨2025, 1, 12⟩ } }
    v.uitTeKeren n none (Datum.nr ⟨2026, 1, 11⟩) = n ∧ v.uitTeKeren n none (Datum.nr ⟨2026, 1, 12⟩) = 0 := by
  have h1 : Vondst.burgemeesterMag { inBewaring := some { op := Datum.nr ⟨2025, 1, 12⟩ } } (Datum.nr ⟨2026, 1, 11⟩) false = false := by decide +kernel
  have h2 : Vondst.burgemeesterMag { inBewaring := some { op := Datum.nr ⟨2025, 1, 12⟩ } } (Datum.nr ⟨2026, 1, 12⟩) false = true := by decide +kernel
  have h3 : Vondst.nietAfgehaald { inBewaring := some { op := Datum.nr ⟨2025, 1, 12⟩ } } none (Datum.nr ⟨2026, 1, 11⟩) = false := by decide +kernel
  simp [Vondst.uitTeKeren, h1, h2, h3]

/-! ## Kosten (art. 5:10 lid 1) -/

/-- Art. 5:10 lid 1: moet wie de zaak opeist kosten vergoeden? Alleen aan de gemeente, of aan de vinder die aan art. 5:5 lid 1 voldeed. -/
@[artikel "5:10" 1]
def Vondst.kostenVerschuldigd (v : Vondst) : Bool := v.voldaan || v.inBewaring.isSome

/-- Art. 5:10 lid 1: tot de kosten van bewaring, onderhoud en opsporing zijn betaald, mag de gemeente of de vinder die zijn plichten nakwam de afgifte opschorten. Dat is een retentierecht (art. 3:290). Wie de zaak opeist, moet zelf de kosten vergoeden en is dus altijd de schuldenaar (`Afgifteiser.schuldenaar`), hoe oud zijn recht ook is. -/
@[artikel "5:10" 1]
def Vondst.retentie (v : Vondst) (kosten betaald : Nat) (gevondenOp kostenOp : Dag) : Retentie :=
  { wettelijkGeval := v.kostenVerschuldigd, openstaand := kosten - betaald, vorderingOntstaan := kostenOp, inMachtSinds := gevondenOp }

/-- **De slordige vinder moet de hond meteen teruggeven, de keurige pas na betaling van het voer.** -/
theorem art5_10_voer (g k : Dag) (d : Dag) : let slordig : Vondst := {}; let keurig : Vondst := { terstondGemeldAanEigenaar := some d }
    art5_2_kanOpeisen true (.retentierecht (slordig.retentie 5000 0 g k) .schuldenaar) = true ∧ art5_2_kanOpeisen true (.retentierecht (keurig.retentie 5000 0 g k) .schuldenaar) = false ∧
    art5_2_kanOpeisen true (.retentierecht (keurig.retentie 5000 5000 g k) .schuldenaar) = true := by
  simp [art5_2_kanOpeisen, Houdtitel.geeftRecht, Vondst.retentie, Retentie.werktTegen, Retentie.magOpschorten, Vondst.kostenVerschuldigd, Vondst.voldaan, Vondst.geldigeAangifte]

/-- Art. 5:10 lid 1, laatste zin: wie "de verschuldigde kosten" niet binnen een maand na de opgave betaalt, wordt geacht zijn recht te hebben prijsgegeven. `kosten`: van bewaring, onderhoud en opsporing. -/
@[artikel "5:10" 1]
def art5_10_prijsgegeven (v : Vondst) (kosten : Nat) (opgegeven : Dag) (betaaldOp : Option Dag) (op : Dag) : Bool :=
  v.kostenVerschuldigd && decide (0 < kosten) && (AlgemeneTermijnenwet.einddag opgegeven (.maanden 1)).any fun e => decide (e < op) && !betaaldOp.any (· ≤ e)

/-- **Een maand niet betalen kost de eigenaar zijn hond**, hoe laag de rekening ook is. Opgegeven op 2 maart 2026: betalen kan tot en met 2 april. -/
theorem art5_10_maand : let v : Vondst := { terstondGemeldAanEigenaar := some (Datum.nr ⟨2026, 2, 1⟩) }; let weg := fun k => art5_10_prijsgegeven v k (Datum.nr ⟨2026, 3, 2⟩)
    weg 1 none (Datum.nr ⟨2026, 4, 2⟩) = false ∧ weg 1 none (Datum.nr ⟨2026, 4, 3⟩) = true ∧ weg 1 (some (Datum.nr ⟨2026, 4, 2⟩)) (Datum.nr ⟨2026, 4, 3⟩) = false ∧ weg 0 none (Datum.nr ⟨2026, 4, 3⟩) = false := by decide +kernel

/-- **Een rekening van een vinder die de vondst verzweeg, kan de eigenaar gewoon laten liggen**: er is niets verschuldigd, dus hij geeft niets prijs. Ligt de zaak bij de gemeente, dan is hij de kosten wel verschuldigd, hoe de vinder zich ook gedroeg. -/
theorem art5_10_verzwegen (k : Nat) (o op : Dag) (b : Option Dag) (i : Inbewaringgeving) : art5_10_prijsgegeven {} k o b op = false ∧ Vondst.kostenVerschuldigd {} = false ∧ Vondst.kostenVerschuldigd { inBewaring := some i } = true := by
  simp [art5_10_prijsgegeven, Vondst.kostenVerschuldigd, Vondst.voldaan, Vondst.geldigeAangifte]

/-! ## Een schat (art. 5:13) -/

/-- Art. 5:13 lid 2: "een zaak van waarde, die zolang verborgen is geweest dat daardoor de eigenaar niet meer kan worden opgespoord". -/
@[artikel "5:13" 2]
structure Verborgen where
  vanWaarde : Bool := true
  langVerborgen : Bool := true
  /-- Juist door die lange tijd is de eigenaar niet meer te vinden. -/
  eigenaarDaardoorOnvindbaar : Bool := true
  deriving DecidableEq, Repr

@[artikel "5:13" 2]
def Verborgen.schat (v : Verborgen) : Bool := v.vanWaarde && v.langVerborgen && v.eigenaarDaardoorOnvindbaar

/-- Twee gelijke delen van een bedrag in hele centen, naar beneden afgerond. Ook gebruikt voor de kosten van afpaling en scheidsmuur (art. 5:46 en 5:49). -/
@[artikel "5:13" 1]
def gelijkeHelften (bedrag : Nat) : List Nat := evenredig bedrag [1, 1]

/-- Art. 5:13 lid 1: het deel van de ontdekker en van de eigenaar van de zaak waarin de schat zat. Geen schat: dan gelden de regels voor de vinder en krijgt niemand hier iets. -/
@[artikel "5:13" 1]
def Verborgen.delen (v : Verborgen) (waarde : Nat) : List Nat := if v.schat then gelijkeHelften waarde else []

/-- **De timmerman die onder de vloer gouden munten vindt, krijgt de helft**, en de eigenaar van het huis de andere. Is de eigenaar nog te vinden, dan is het geen schat en moet alles terug. -/
theorem art5_13_vloer : Verborgen.delen {} 1000000 = [500000, 500000] ∧ Verborgen.delen { eigenaarDaardoorOnvindbaar := false } 1000000 = [] ∧
    (∀ w, (gelijkeHelften w).sum ≤ w) := ⟨by decide, by decide, fun w => evenredig_nietMeer w _⟩

/-- Art. 5:13 lid 3, eerste zin: deed de ontdekker aangifte "overeenkomstig artikel 5 lid 1 onder a": met bekwame spoed bij de aangewezen ambtenaar, tenzij hij de rechthebbende terstond inlichtte? Leeskeuze: de vrijstelling van art. 5:12 onder c geldt hier niet, want die noemt alleen de aangifteplicht van art. 5:5. Andere lezing: "overeenkomstig artikel 5 lid 1 onder a" neemt ook die vrijstelling mee. Of de gemeente kan vorderen, verandert daardoor niet. -/
@[artikel "5:13" 3]
def Vondst.ontdekkerVoldeed (v : Vondst) : Bool := v.terstondGemeldAanEigenaar.isSome || v.geldigeAangifte.isSome

/-- Art. 5:13 lid 3, tweede zin: is er geen aangifte gedaan, of is onzeker aan wie de zaak toekomt, dan kan de gemeente de schat opvorderen. Een late aangifte is wel gedaan. Leeskeuze: een mededeling terstond aan wie hij als eigenaar mocht beschouwen telt als aangifte, omdat zij die volgens art. 5:5 lid 1 onder a vervangt; naar de letter is er dan "geen aangifte". -/
@[artikel "5:13" 3]
def art5_13_gemeenteKanVorderen (v : Vondst) (rechthebbendeOnzeker : Bool) : Bool := (v.terstondGemeldAanEigenaar.isNone && v.gedaneAangifte.isNone) || rechthebbendeOnzeker

/-- Art. 5:13 lid 3, slot: de gemeente houdt een opgevorderde schat "totdat vaststaat wie rechthebbende is" (`vastgesteldOp`). -/
@[artikel "5:13" 3]
def art5_13_gemeenteHoudt (inBewaringSinds : Dag) (vastgesteldOp : Option Dag) (op : Dag) : Bool := decide (inBewaringSinds ≤ op) && !vastgesteldOp.any (· ≤ op)

/-- **Wie de schat te laat aangeeft, schendt zijn plicht, maar mag haar thuis houden als vaststaat van wie zij is.** De gemeente vordert alleen als er geen aangifte is of als er twijfel is, en geeft de schat terug zodra vaststaat wie rechthebbende is. -/
theorem art5_13_teLaat (d s op : Dag) (h : s ≤ op) : let laat : Vondst := { aangifte := some ⟨d, .aangewezenAmbtenaar, false⟩ }
    laat.ontdekkerVoldeed = false ∧ art5_13_gemeenteKanVorderen laat false = false ∧ art5_13_gemeenteKanVorderen laat true = true ∧ Vondst.ontdekkerVoldeed { vrijgesteldVanAangifte := true } = false ∧
    Vondst.ontdekkerVoldeed { terstondGemeldAanEigenaar := some d } = true ∧ art5_13_gemeenteKanVorderen { terstondGemeldAanEigenaar := some d } false = false ∧
    art5_13_gemeenteHoudt s none op = true ∧ art5_13_gemeenteHoudt s (some op) op = false ∧ art5_13_gemeenteHoudt s (some (op + 1)) op = true ∧ art5_13_gemeenteHoudt (op + 1) none op = false := by
  simp [Vondst.ontdekkerVoldeed, art5_13_gemeenteKanVorderen, art5_13_gemeenteHoudt, Vondst.geldigeAangifte, Vondst.gedaneAangifte, h]

/-- Melden bij de politieagent op straat is geen aangifte: alleen de aangewezen ambtenaar telt. -/
theorem art5_13_verkeerdeAmbtenaar (d : Dag) : art5_13_gemeenteKanVorderen { aangifte := some ⟨d, .anders, true⟩ } false = true ∧
    art5_13_gemeenteKanVorderen { aangifte := some ⟨d, .aangewezenAmbtenaar, true⟩ } false = false := by
  simp [art5_13_gemeenteKanVorderen, Vondst.gedaneAangifte]

end Wetgeving.BurgerlijkWetboek
