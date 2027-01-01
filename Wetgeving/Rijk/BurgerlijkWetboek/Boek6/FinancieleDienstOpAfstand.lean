import Basis.VerkeerdeVerwijzing
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Bedenktijd

/-!
# Burgerlijk Wetboek Boek 6: financiële producten op afstand of aan de deur (art. 6:230w–6:230z)

Bron: BWBR0005289, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005289/2026-12-09>

Welke algemene bepalingen ook voor financiële contracten gelden (art. 6:230w lid 2), staat als `art6_230w_lid2_geldt` in `Consumenteninformatie.lean`. De informatieplicht zelf staat in art. 4:20 van de Wet op het financieel toezicht, dat nog niet is uitgewerkt. Bedragen in centen.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (maandenLater)

/-- Een financieel contract van een consument met een onderneming, voor de stellingen hieronder. -/
def voorbeeldFinancieel (s : Sluiting) (centen : Nat := 100000) : Consumentencontract := { soort := .dienst, sluiting := s, prestatie := .prijs centen, bijzonder := some .financieel }

/-- Waarover het contract gaat (art. 6:230w lid 1 en 6:230x lid 2). -/
@[artikel "6:230w" 1, artikel "6:230x" 2]
inductive FinancieelContract where
  /-- Een ander financieel product of een financiële dienst, zoals een lening of betaalrekening. -/
  | gewoon
  /-- 6:230x lid 2 onder a. -/
  | levensverzekering (looptijdMeerDanZesMaanden : Bool)
  /-- b -/ | naturaUitvaart
  /-- c: fondsvorming voor een uitvaart, zonder beleggingsrisico voor de verzekeraar. -/ | uitvaartfonds
  /-- d: een fiscaal gefaciliteerd product voor pensioeninkomen, dat niet uit arbeid voortkomt en buiten de drie pensioenwetten valt. -/ | pensioenproduct
  deriving DecidableEq, Repr

/-- Art. 6:230x lid 1 en 2: de bedenktijd in kalenderdagen. -/
@[artikel "6:230x" 1, artikel "6:230x" 2]
def FinancieelContract.bedenkdagen : FinancieelContract → Nat
  | .gewoon | .levensverzekering false => 14
  | .levensverzekering true | .naturaUitvaart | .uitvaartfonds | .pensioenproduct => 30

/-- De dagen die voor de bedenktijd tellen (art. 6:230x lid 1, 2 en 7). -/
@[artikel "6:230x" 1, artikel "6:230x" 2, artikel "6:230x" 7]
structure FinancieleBedenktijd where
  contract : FinancieelContract := .gewoon
  /-- De dag waarop het contract is gesloten. -/
  gesloten : Dag
  /-- Lid 2: de dag waarop de consument bericht kreeg dat het contract er is. -/
  bericht : Dag := gesloten
  /-- De dag waarop hij de informatie van art. 4:20 Wft kreeg; `none`: niet. -/
  informatie : Option Dag
  /-- Lid 7: hij is over zijn recht op ontbinding geïnformeerd. -/
  overRechtGeinformeerd : Bool := true
  deriving DecidableEq, Repr

/-- Art. 6:230x: de laatste dag; `none`: er is geen einde. Leeskeuze: de dag van het sluiten of van de ontvangst telt zelf niet mee, zoals bij art. 6:230o. Andere lezing: "vanaf de dag waarop" telt die dag wel mee, zodat de termijn een dag eerder eindigt.
Art. 6:230w lid 2 noemt art. 6:230i lid 2 niet, dus verlenging bij een weekend of feestdag volgt hier niet uit.
Lid 7: kreeg hij de informatie te laat, dan eindigt de termijn "in elk geval" twaalf maanden en veertien dagen na het sluiten, tenzij hij niet over zijn recht is geïnformeerd. Leeskeuze: die grens geldt ook als de informatie vlak ervoor alsnog komt. Andere lezing:
wie haar voor de grens ontving, is niet iemand die haar "niet heeft ontvangen", en krijgt nog de volle veertien of dertig dagen. De grens telt vanaf het sluiten, niet vanaf het bericht van lid 2: is de informatie te laat, dan maakt een nog later bericht niets uit.
Te laat is zij als haar eigen veertien of dertig dagen voorbij de grens zouden lopen. Was zij op tijd en komt alleen het bericht laat, dan zegt lid 7 niets en telt lid 2. -/
@[artikel "6:230x" 1, artikel "6:230x" 2, artikel "6:230x" 7]
def FinancieleBedenktijd.laatsteDag (b : FinancieleBedenktijd) : Option Dag :=
  let start := if b.contract.bedenkdagen = 30 then b.bericht else b.gesloten
  let grens := maandenLater b.gesloten 12 + 14
  match b.informatie with
  | some i =>
    let volledig := max start i + b.contract.bedenkdagen
    some (if b.overRechtGeinformeerd && decide (grens < i + b.contract.bedenkdagen) then grens else volledig)
  | none => if b.overRechtGeinformeerd then some grens else none

vereist WetOpHetFinancieelToezicht art "4:20" lid 1 voor FinancieleBedenktijd omdat "art. 6:230x lid 1: de informatie die de financiële onderneming moet verstrekken"

/-- **Wie zijn klant nooit over de bedenktijd vertelt, blijft eeuwig met de ontbinding zitten.** Vertelde de bank het wel maar vergat zij de rest, dan is het na een jaar en veertien dagen voorbij. Bij een gewone dienst eindigt het dan altijd,
ook als de handelaar over de bedenktijd zweeg (art. 6:230o lid 2). `h`: twaalf maanden duren langer dan zestien dagen. -/
theorem art6_230x_eeuwig (g : Dag) (h : g + 16 ≤ maandenLater g 12) : (FinancieleBedenktijd.mk .gewoon g g none false).laatsteDag = none ∧ (FinancieleBedenktijd.mk .gewoon g g none true).laatsteDag = some (maandenLater g 12 + 14) ∧ (Bedenktijd.mk .dienst g none none).laatsteDag = some (maandenLater g 12 + 14) ∧
    (FinancieleBedenktijd.mk .naturaUitvaart g g (some g) true).laatsteDag = some (g + 30) := by
  refine ⟨rfl, rfl, by simp [Bedenktijd.laatsteDag, Bedenktijd.beginpunt, Nat.max_eq_right (Nat.le_trans (Nat.le_add_right g 16) h)], ?_⟩
  have h' : ¬ maandenLater g 12 + 14 < g + 30 := Nat.not_lt.2 (Nat.add_le_add_right h 14)
  simp only [FinancieleBedenktijd.laatsteDag, FinancieelContract.bedenkdagen, h', decide_false, Bool.and_false, Nat.max_self, ite_true]; rfl

/-- **Een bank die haar informatie pas na veertien maanden stuurt, wekt de bedenktijd niet weer tot leven.** Gesloten op 1 januari 2026: na 15 januari 2027 is het voorbij, ook als de informatie op 10 januari 2027 of 1 maart 2027 komt, en ook bij een termijn van dertig
dagen. Zei zij niets over het recht om te ontbinden, dan geldt die grens niet. Kwam de informatie na drie maanden, dan loopt de termijn gewoon vanaf dan. -/
theorem art6_230x_lid7_grens : let d (j m dag : Nat) := Datum.nr ⟨j, m, dag⟩; let b (c : FinancieelContract) (bericht info : Dag) (overRecht : Bool) := (FinancieleBedenktijd.mk c (d 2026 1 1) bericht (some info) overRecht).laatsteDag
    b .gewoon (d 2026 1 1) (d 2027 3 1) true = some (d 2027 1 15) ∧ b .gewoon (d 2026 1 1) (d 2027 1 10) true = some (d 2027 1 15) ∧ b .naturaUitvaart (d 2026 1 1) (d 2027 1 1) true = some (d 2027 1 15) ∧
    b .gewoon (d 2026 1 1) (d 2027 3 1) false = some (d 2027 3 15) ∧ b .gewoon (d 2026 1 1) (d 2026 4 1) true = some (d 2026 4 15) ∧ b .naturaUitvaart (d 2027 3 1) (d 2026 1 1) true = some (d 2027 3 31) := by decide +kernel

/-- **Of het bericht dat de polis er is ook te laat komt, maakt voor de grens niet uit**: zij telt vanaf het sluiten. Uitvaartverzekering van 1 januari 2026, bericht op 1 maart 2027: kwam de informatie op 10 januari, 1 maart of 2 maart 2027, dan was het op 15 januari 2027
voorbij. Was de informatie er wel op tijd, uiterlijk dertig dagen voor de grens, dan begint de termijn pas bij het bericht (lid 2). -/
theorem art6_230x_lid7_laatBericht : let d (j m dag : Nat) := Datum.nr ⟨j, m, dag⟩; let b (info : Dag) := (FinancieleBedenktijd.mk .naturaUitvaart (d 2026 1 1) (d 2027 3 1) (some info) true).laatsteDag
    [d 2027 1 10, d 2027 3 1, d 2027 3 2, d 2026 12 17].map b = List.replicate 4 (some (d 2027 1 15)) ∧ [d 2026 1 2, d 2026 12 16].map b = List.replicate 2 (some (d 2027 3 31)) := by decide +kernel

/-- Financiële contracten zonder bedenktijd (art. 6:230x lid 4). -/
@[artikel "6:230x" 4]
inductive GeenFinancieleBedenktijd where
  /-- a: de waarde hangt tijdens de termijn af van een markt, zoals bij aandelen. -/ | marktwaarde
  /-- b -/ | korteVerzekering
  /-- c: op uitdrukkelijk verzoek al volledig uitgevoerd. -/ | volledigUitgevoerd (opUitdrukkelijkVerzoek : Bool)
  /-- d: een krediet dat al op een andere grond is ontbonden. -/ | alOntbonden
  /-- e: krediet volgens afdeling 3 van titel 7.2B (consumentenkrediet voor een woning, art. 7:118). -/ | kredietTitel2b
  /-- f -/ | aangewezenBijAMvB
  deriving DecidableEq, Repr

@[artikel "6:230x" 4]
def GeenFinancieleBedenktijd.geldt : GeenFinancieleBedenktijd → Bool
  | .volledigUitgevoerd v => v
  | _ => true

/-- Art. 6:230x lid 1, 2 en 4: heeft de consument bij dit contract een recht van ontbinding? Alleen bij een financieel contract (art. 6:230w lid 1) op afstand of buiten de verkoopruimte, en als de afdeling geldt: tussen consument en handelaar, en aan de deur
boven € 50 (art. 6:230h lid 1 en lid 2 onder a). Die grens geldt ook hier: lid 2 onder a kent geen uitzondering voor paragraaf 6. -/
@[artikel "6:230x" 1, artikel "6:230x" 2, artikel "6:230x" 4, artikel "6:230h" 1, artikel "6:230h" 2, artikel "6:230w" 1]
def Consumentencontract.heeftFinancieelOntbindingsrecht (c : Consumentencontract) (uitzonderingen : List GeenFinancieleBedenktijd) : Bool :=
  c.bijzonder == some .financieel && c.regelGeldt ("x", 1) && (c.sluiting.opAfstand || c.sluiting.buitenVerkoopruimte) && !uitzonderingen.any (·.geldt)

/-- Art. 6:230x lid 1–4: is het contract op tijd ontbonden? Verzenden voor het einde van de termijn is genoeg (lid 3). -/
@[artikel "6:230x" 1, artikel "6:230x" 3, artikel "6:230x" 4]
def FinancieleBedenktijd.ontbonden (b : FinancieleBedenktijd) (c : Consumentencontract) (uitzonderingen : List GeenFinancieleBedenktijd) (verzonden : Dag) : Bool :=
  c.heeftFinancieelOntbindingsrecht uitzonderingen && b.laatsteDag.all (verzonden ≤ ·)

/-- **Wie online aandelen koopt, kan niet terug als de koers daalt; wie online een lening afsluit wel.** Een brief die op de laatste dag is gepost, is op tijd, hoe laat hij ook aankomt. -/
theorem art6_230x_aandelen (g : Dag) (hg : g ≤ maandenLater g 12) : let web := voorbeeldFinancieel { afstandssysteem := true, opAfstandGesloten := true }
    let b : FinancieleBedenktijd := ⟨.gewoon, g, g, some g, true⟩
    b.ontbonden web [.marktwaarde] g = false ∧ b.ontbonden web [] (g + 14) = true ∧ b.ontbonden web [] (g + 15) = false ∧ b.ontbonden (voorbeeldFinancieel { samenAanwezig := true, inVerkoopruimte := true }) [] g = false := by
  have h : (voorbeeldFinancieel { afstandssysteem := true, opAfstandGesloten := true }).heeftFinancieelOntbindingsrecht [] = true := by decide
  refine ⟨rfl, ?_, ?_, rfl⟩ <;> simp [FinancieleBedenktijd.ontbonden, h, FinancieleBedenktijd.laatsteDag, FinancieelContract.bedenkdagen, Nat.not_lt.2 hg]

/-- **Een verzekering van € 40 die je aan de deur neemt, kun je volgens deze afdeling niet ontbinden, een van € 50,01 wel**; online geldt die grens niet. Een bedrijf dat online leent, heeft geen bedenktijd, en voor een gewone aankoop geldt art. 6:230o in plaats van
art. 6:230x. Wie nooit over zijn recht hoorde, kan ook na jaren nog ontbinden. -/
theorem art6_230x_bereik (d : Dag) : let deur : Sluiting := { samenAanwezig := true }; let web : Sluiting := { afstandssysteem := true, opAfstandGesloten := true }; let b : FinancieleBedenktijd := ⟨.gewoon, 100, 100, some 100, true⟩
    b.ontbonden (voorbeeldFinancieel deur 4000) [] 100 = false ∧ b.ontbonden (voorbeeldFinancieel deur 5000) [] 100 = false ∧ b.ontbonden (voorbeeldFinancieel deur 5001) [] 100 = true ∧ b.ontbonden (voorbeeldFinancieel web 4000) [] 100 = true ∧
    b.ontbonden { voorbeeldFinancieel web with consument := ⟨false, true⟩ } [] 100 = false ∧ b.ontbonden { voorbeeldFinancieel web with bijzonder := none } [] 100 = false ∧
    ({ b with informatie := none, overRechtGeinformeerd := false } : FinancieleBedenktijd).ontbonden (voorbeeldFinancieel web) [] d = true := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, rfl⟩

/-- Art. 6:230w lid 2, tweede zin: heeft de site van de bank de ontbindingsfunctie van art. 6:230oa? Net als daar alleen als er een recht van ontbinding is, hier dat van art. 6:230x. -/
@[artikel "6:230w" 2, artikel "6:230oa" 1]
def art6_230w_lid2_functie (c : Consumentencontract) (uitzonderingen : List GeenFinancieleBedenktijd) (f : Option Ontbindingsfunctie) : Bool :=
  !(c.regelGeldt ("oa", 1) && c.heeftFinancieelOntbindingsrecht uitzonderingen) || f.any (·.compleet)

/-- **Wie online een lening verstrekt, heeft een ontbindingsknop; wie online alleen aandelen verkoopt of telefonisch leent, niet.** -/
theorem art6_230w_lid2_knop : let c (online : Bool) := voorbeeldFinancieel { afstandssysteem := true, opAfstandGesloten := true, viaOnlineInterface := online }
    art6_230w_lid2_functie (c true) [] none = false ∧ art6_230w_lid2_functie (c true) [] (some ⟨true, true, true, true, true⟩) = true ∧ art6_230w_lid2_functie (c true) [] (some ⟨true, true, false, true, true⟩) = false ∧
    art6_230w_lid2_functie (c true) [.marktwaarde] none = true ∧ art6_230w_lid2_functie (c false) [] none = true := by decide

/-- Art. 6:230x lid 5: een verbonden contract eindigt mee, zonder boete, zoals bij art. 6:230q lid 2. -/
@[artikel "6:230x" 5]
def art6_230x_lid5_meeOntbonden (hoofdOntbonden verbonden vanOnderneming derdeMetAfspraak : Bool) : Bool := art6_230q_meeOntbonden hoofdOntbonden verbonden vanOnderneming derdeMetAfspraak

/-- Art. 6:230x lid 6: ook bij financiële diensten begint een verkoopgesprek met naam en doel (art. 6:230v lid 6, eerste zin). -/
@[artikel "6:230x" 6]
def art6_230x_lid6_telefoon (identiteit : Bool) (opdrachtgever : Option Bool) (commercieelDoel : Bool) : Bool := (Afstandseis.telefoongesprek identiteit opdrachtgever commercieelDoel).voldaan

/-- Art. 6:230w lid 3: bewijst de onderneming niet dat zij de informatie op tijd gaf, dan geldt die als niet gegeven. -/
@[artikel "6:230w" 3]
def art6_230w_lid3_informatie (gesteld : Option Dag) (ondernemingBewijst : Bool) : Option Dag := if ondernemingBewijst then gesteld else none

/-- **Kan de bank niet bewijzen dat zij de voorwaarden stuurde, dan loopt de bedenktijd langer.** De bepalingen over de gewone bedenktijd gelden voor haar niet, de knop om online te ontbinden wel. -/
theorem art6_230w_bewijs (g : Dag) : let web : Sluiting := { afstandssysteem := true, opAfstandGesloten := true, viaOnlineInterface := true }
    (FinancieleBedenktijd.mk .gewoon g g (art6_230w_lid3_informatie (some g) false) true).laatsteDag = some (maandenLater g 12 + 14) ∧ art6_230w_lid2_geldt web ("o", 1) = false ∧ art6_230w_lid2_geldt web ("oa", 1) = true ∧
    art6_230w_lid2_geldt web ("i", 2) = false ∧ art6_230x_lid6_telefoon true none false = false ∧ art6_230x_lid5_meeOntbonden true true false true = true := by refine ⟨rfl, by decide, by decide, by decide, rfl, rfl⟩

/-- De afrekening na ontbinding (art. 6:230y). -/
@[artikel "6:230y" 1, artikel "6:230y" 2]
structure FinancieleAfrekening where
  /-- Wat de onderneming voor het geleverde wil hebben. -/
  gevraagd : Nat
  /-- Lid 1 onder a: de prijs van de volledige uitvoering, en welk deel is geleverd. -/
  volledigePrijs : Nat
  geleverd : Nat
  geheel : Nat
  /-- Lid 2 onder a: zij kan aantonen dat zij de consument over de vergoeding informeerde. -/
  aantoonbaarGeinformeerd : Bool
  /-- Lid 2 onder b: zij begon op uitdrukkelijk verzoek binnen de termijn. -/
  begonnenOpVerzoek : Bool
  /-- Wat de consument al had betaald. -/
  betaald : Nat := 0
  /-- Lid 4: de geldbedragen die de consument op grond van de overeenkomst van de onderneming ontving, zoals het geleende geld. -/
  ontvangen : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 6:230y lid 1 en 2: de vergoeding: hoogstens evenredig (en dus nooit een boete), en alleen als aan lid 2 is voldaan. Lid 2 en 3 spreken van "de in lid 2 bedoelde vergoeding"; bedoeld is die van lid 1. -/
@[artikel "6:230y" 1, artikel "6:230y" 2]
def FinancieleAfrekening.vergoeding (a : FinancieleAfrekening) : Nat := if a.aantoonbaarGeinformeerd && a.begonnenOpVerzoek then min a.gevraagd (a.volledigePrijs * a.geleverd / a.geheel) else 0

/-- Art. 6:230y lid 3: wat de onderneming terugbetaalt. -/
@[artikel "6:230y" 3]
def FinancieleAfrekening.terug (a : FinancieleAfrekening) : Nat := a.betaald - a.vergoeding

/-- Art. 6:230y lid 4: wat de consument teruggeeft: "alle geldbedragen" die hij ontving. De vergoeding van lid 1 staat daar los van. -/
@[artikel "6:230y" 4]
def FinancieleAfrekening.doorConsumentTerug (a : FinancieleAfrekening) : Nat := a.ontvangen

/-- Art. 6:230y lid 3 en 4: de uiterste dagen: de onderneming binnen dertig kalenderdagen na ontvangst van de kennisgeving, de consument binnen dertig dagen na verzending ervan. -/
@[artikel "6:230y" 3, artikel "6:230y" 4]
def art6_230y_uiterlijk (verzonden ontvangen : Dag) : Dag × Dag := (ontvangen + 30, verzonden + 30)

/-- **Na een maand opzeggen van een jaarpolis van € 120 kost hoogstens € 10**, wat de verzekeraar ook vraagt, en niets als hij dat niet vooraf vertelde. -/
theorem art6_230y_jaarpolis : let a : FinancieleAfrekening := { gevraagd := 5000, volledigePrijs := 12000, geleverd := 1, geheel := 12, aantoonbaarGeinformeerd := true, begonnenOpVerzoek := true, betaald := 12000 }
    a.vergoeding = 1000 ∧ a.terug = 11000 ∧ ({ a with aantoonbaarGeinformeerd := false } : FinancieleAfrekening).terug = 12000 ∧ art6_230y_uiterlijk 10 12 = (42, 40) := by decide

/-- **Wie een online lening van € 1.000 ontbindt, geeft die € 1.000 helemaal terug**, ook als de bank geen vergoeding mag vragen omdat zij daar niets over zei. De bank geeft de al betaalde € 20 terug. -/
theorem art6_230y_lid4_lening (i : Bool) : let a : FinancieleAfrekening := { gevraagd := 500, volledigePrijs := 6000, geleverd := 1, geheel := 12, aantoonbaarGeinformeerd := i, begonnenOpVerzoek := true, betaald := 2000, ontvangen := 100000 }
    a.doorConsumentTerug = 100000 ∧ a.vergoeding = (if i then 500 else 0) ∧ a.terug = (if i then 1500 else 2000) := by cases i <;> decide

/-- "De in lid 2 bedoelde vergoeding" staat in lid 1; lid 2 geeft alleen de voorwaarden. Zonder lid 1 zou er geen bedrag zijn. -/
@[verkeerdeVerwijzing in "6:230y" lid 2, staat "6:230y" lid 2, bedoeld "6:230y" lid 1]
theorem art6_230y_lid2_verkeerdLid (a : FinancieleAfrekening) (h1 : a.aantoonbaarGeinformeerd = true) (h2 : a.begonnenOpVerzoek = true) : a.vergoeding = min a.gevraagd (a.volledigePrijs * a.geleverd / a.geheel) := by simp [FinancieleAfrekening.vergoeding, h1, h2]

/-! ## Geldkrediet aan de deur (art. 6:230z) -/

/-- Hoe iemand een ander tot een geldkrediet probeert te bewegen (art. 6:230z lid 1–3). -/
@[artikel "6:230z" 1, artikel "6:230z" 2, artikel "6:230z" 3]
inductive Kredietwerving where
  /-- Persoonlijk bezoek. `opInitiatiefVanBezochte`: het bezoek komt vooral van degene die wordt bezocht; `anderOnderwerp`: de bezoeker probeert iets anders te verkopen dan waarom het bezoek was gevraagd, en de bezochte wist dat niet en hoefde dat niet te
  weten. -/
  | bezoek (opInitiatiefVanBezochte anderOnderwerp : Bool)
  /-- In een groep. `daarvoorBijeen`: de groep is niet kennelijk om iets anders bijeengebracht. -/
  | groep (daarvoorBijeen : Bool)
  /-- Een andere weg, zoals een kantoor of een website. -/
  | anders
  deriving DecidableEq, Repr

/-- Art. 6:230z lid 1–3: is dit een kredietgever of kredietbemiddelaar verboden? -/
@[artikel "6:230z" 1, artikel "6:230z" 2, artikel "6:230z" 3]
def Kredietwerving.verboden : Kredietwerving → Bool
  | .bezoek i a => !i || a
  | .groep d => d
  | .anders => false

/-- Art. 6:230z lid 1: wie overtreedt het verbod? Een kredietgever of kredietbemiddelaar die het zelf doet, "dan wel een ander die handelingen [doet] verrichten". -/
@[artikel "6:230z" 1]
def Kredietwerving.overtreden (k : Kredietwerving) (kredietgeverOfBemiddelaar zelf laatAnderDoen : Bool) : Bool := k.verboden && kredietgeverOfBemiddelaar && (zelf || laatAnderDoen)

/-- **Een kredietgever mag ook geen ander langs de deuren sturen.** Een lening op kantoor of via een site aanprijzen mag wel. -/
theorem art6_230z_lid1_eenAnder (z a : Bool) : (Kredietwerving.bezoek false false).overtreden true false true = true ∧ (Kredietwerving.bezoek false false).overtreden true true false = true ∧ (Kredietwerving.bezoek false false).overtreden true false false = false ∧
    (Kredietwerving.bezoek false false).overtreden false z a = false ∧ Kredietwerving.anders.overtreden true true a = false ∧ (Kredietwerving.groep false).overtreden true true a = false := by cases z <;> cases a <;> decide

vereist WetOpHetFinancieelToezicht art "1:1" voor Kredietwerving omdat "art. 6:230z lid 1: wat een geldkrediet is"

/-- Art. 6:230z lid 4 en 5: kan het contract op dag `op` worden vernietigd? Het moet "in strijd met lid 1" zijn gesloten, dus na werving door of namens een kredietgever of kredietbemiddelaar (`overtreden`). Alleen door de consument, en tot een jaar na de dag waarop de kredietgever hem schriftelijk op de vernietigbaarheid wees. Als verweer kan het altijd (art. 3:51 lid 3). -/
@[artikel "6:230z" 4, artikel "6:230z" 5]
def Kredietwerving.vernietigbaar (k : Kredietwerving) (doorConsument : Bool) (schriftelijkGewezenOp : Option Dag) (op : Dag) (alsVerweer : Bool := false)
    (kredietgeverOfBemiddelaar zelf : Bool := true) (laatAnderDoen : Bool := false) : Bool :=
  k.overtreden kredietgeverOfBemiddelaar zelf laatAnderDoen && doorConsument && (alsVerweer || !isVerjaard (schriftelijkGewezenOp.map fun d => ({ feit := d, jaren := 1, dagZelfTeltMee := true } : Verjaringstermijn).laatsteDag) op)

/-- Art. 6:230z lid 4, derde zin: hoeveel moet de consument op dag `op` hebben terugbetaald? Alleen na vernietiging; stelde de rechter termijnen vast (dag en bedrag), dan alleen wat daarvan is vervallen, en anders alles. -/
@[artikel "6:230z" 4]
def art6_230z_lid4_terugTeBetalen (vernietigd : Bool) (schuld : Nat) (termijnen : Option (List (Dag × Nat))) (op : Dag) : Nat :=
  if vernietigd then termijnen.elim schuld fun ts => min schuld ((ts.filter fun t => t.1 ≤ op).map (·.2)).sum else 0

/-- **Na de vernietiging moet het geleende geld terug, maar de rechter kan het spreiden.** € 3.000 in drie maandelijkse termijnen: na de tweede is € 2.000 vervallen. -/
theorem art6_230z_lid4_spreiding : let t := some [(100, 100000), (130, 100000), (160, 100000)]
    art6_230z_lid4_terugTeBetalen true 300000 t 99 = 0 ∧ art6_230z_lid4_terugTeBetalen true 300000 t 130 = 200000 ∧ art6_230z_lid4_terugTeBetalen true 250000 t 160 = 250000 ∧
    art6_230z_lid4_terugTeBetalen true 300000 none 99 = 300000 ∧ art6_230z_lid4_terugTeBetalen false 300000 none 99 = 0 := by decide

/-- Een beding in het kredietcontract (art. 6:230z lid 6). -/
@[artikel "6:230z" 6]
inductive Kredietbeding where
  /-- Het verplicht de consument tot een prestatie. `bijVernietiging`: ook of juist als het contract is vernietigd, zoals een boete; anders is het een gewone verplichting, zoals aflossen. -/
  | prestatie (bijVernietiging : Bool)
  /-- Het ontneemt hem het recht om bij vernietiging terug te vorderen wat hij al betaalde. -/
  | geenTerugvordering
  | ander
  deriving DecidableEq, Repr

/-- Art. 6:230z lid 6: is dit beding nietig? Leeskeuze: "bij vernietiging van de overeenkomst" hoort bij beide delen van de zin. Andere lezing: elk beding dat de consument tot een prestatie verplicht, is nietig; dan zou ook het gewone aflossen eronder vallen, en was de
vernietigbaarheid van lid 4 bijna overbodig. -/
@[artikel "6:230z" 6]
def Kredietbeding.geldigheid : Kredietbeding → Geldigheid
  | .prestatie true | .geenTerugvordering => .nietig
  | .prestatie false | .ander => .geldig

/-- **"Bij vernietiging betaalt u € 500 en krijgt u niets terug" is nietig; de afspraak om af te lossen niet.** -/
theorem art6_230z_lid6_boete : (Kredietbeding.prestatie true).geldigheid = .nietig ∧ Kredietbeding.geenTerugvordering.geldigheid = .nietig ∧ (Kredietbeding.prestatie false).geldigheid = .geldig ∧ Kredietbeding.ander.geldigheid = .geldig := by decide

/-- **Een lening aan de keukentafel is vernietigbaar zolang de kredietgever de klant niet op zijn rechten wees.** Vroeg de klant zelf om het bezoek voor die lening, dan niet. -/
theorem art6_230z_keukentafel (op : Dag) : (Kredietwerving.bezoek false false).vernietigbaar true none op = true ∧ (Kredietwerving.bezoek true false).vernietigbaar true none op = false ∧ (Kredietwerving.bezoek true true).vernietigbaar true none op = true ∧
    (Kredietwerving.bezoek false false).vernietigbaar false none op = false ∧ Kredietbeding.geenTerugvordering.geldigheid.zwaarste .vernietigbaar = .nietig := by
  refine ⟨rfl, rfl, rfl, rfl, by decide⟩

/-- **Leent een tante op huisbezoek geld uit, dan is die lening niet op deze grond vernietigbaar**: zij handelt niet in beroep of bedrijf. Leeskeuze: een kredietgever is hier wat art. 7:57 lid 1 onder b eronder verstaat; art. 6:230z omschrijft het woord zelf niet. Stuurt een kredietgever een ander langs de deur, dan wel. -/
theorem art6_230z_lid4_tante (op : Dag) (z a : Bool) : (Kredietwerving.bezoek false false).vernietigbaar true none op false false z a = false ∧ (Kredietwerving.bezoek false false).vernietigbaar true none op false true false true = true ∧
    (Kredietwerving.bezoek false false).vernietigbaar true none op false true false false = false := by cases z <;> cases a <;> exact ⟨rfl, rfl, rfl⟩

/-- **Een jaar min een dag.** Wijst de kredietgever hem er op 1 februari 2026 op, dan kan de consument tot en met 31 januari 2027 vernietigen, en daarna alleen nog weigeren te betalen. -/
theorem art6_230z_jaar : let k : Kredietwerving := .groep true
    let g := some (Datum.nr ⟨2026, 2, 1⟩)
    k.vernietigbaar true g (Datum.nr ⟨2027, 1, 31⟩) = true ∧ k.vernietigbaar true g (Datum.nr ⟨2027, 2, 1⟩) = false ∧ k.vernietigbaar true g (Datum.nr ⟨2027, 2, 1⟩) true = true := by decide +kernel

/-- Art. 6:230z lid 7: ook een financieel product boven de draagkracht van de consument mag buiten de verkoopruimte niet worden aangeboden. Art. 6:230u geldt voor een financieel contract niet zelf, maar is van overeenkomstige
toepassing: `c` wordt daarvoor behandeld als een gewoon contract, met dezelfde grens van € 50. Leeskeuze: niet voor fondsvorming voor een uitvaart. Die noemt art. 6:230w lid 1 apart, onder c, naast het financiële product (a) en de financiële dienst (b), en lid 7 noemt
alleen die twee. Andere lezing: het is een vergissing en het verbod geldt ook daar. -/
@[artikel "6:230z" 7]
def art6_230z_lid7_verboden (c : Consumentencontract) (soort : FinancieelContract) (weetOfMoetVermoeden bovenDraagkracht : Bool) : Bool :=
  c.bijzonder == some .financieel && soort != .uitvaartfonds && art6_230u_verboden { c with bijzonder := none } weetOfMoetVermoeden bovenDraagkracht

/-- **Een te dure verzekering mag niet aan de deur, maar art. 6:230u verbiedt haar niet op een website, en ook niet aan de deur voor ten hoogste € 50.** Zonder art. 6:230z lid 7 zou art. 6:230u voor een verzekering niet gelden.
Voor een natura-uitvaartverzekering geldt het verbod, voor fondsvorming voor een uitvaart niet. -/
theorem art6_230z_lid7_deur : let deur : Sluiting := { samenAanwezig := true }
    art6_230z_lid7_verboden (voorbeeldFinancieel deur) .gewoon true true = true ∧ art6_230z_lid7_verboden (voorbeeldFinancieel { afstandssysteem := true, opAfstandGesloten := true }) .gewoon true true = false ∧ art6_230z_lid7_verboden (voorbeeldFinancieel deur 4000) .gewoon true true = false ∧
    art6_230z_lid7_verboden (voorbeeldFinancieel deur) .naturaUitvaart true true = true ∧ art6_230z_lid7_verboden (voorbeeldFinancieel deur) .uitvaartfonds true true = false ∧
    art6_230u_verboden (voorbeeldFinancieel deur) true true = false ∧ art6_230z_lid7_verboden { voorbeeldFinancieel deur with bijzonder := none } .gewoon true true = false := by decide

/-! ## Grenzen -/

/-- **Welke algemene bepalingen voor een bank gelden**, en dat de ontbindingsknop alleen bij een contract op afstand via een scherm hoort. Voor een lening die op het bankkantoor is gesloten, geldt er geen een. -/
theorem art6_230w_lid2_lijst : let web : Sluiting := { afstandssysteem := true, opAfstandGesloten := true }; let deur : Sluiting := { samenAanwezig := true }; let kantoor : Sluiting := { samenAanwezig := true, inVerkoopruimte := true }; let artikelen := ["g", "h", "j", "k", "oa"]
    ((List.range 5).filter fun l => art6_230w_lid2_geldt web ("i", l)) = [1, 3] ∧ ((List.range 5).filter fun l => art6_230w_lid2_geldt web ("m", l)) = [3] ∧ (artikelen.map fun a => art6_230w_lid2_geldt web (a, 0)) = [true, true, true, true, false] ∧
    (artikelen.map fun a => art6_230w_lid2_geldt { deur with viaOnlineInterface := true } (a, 0)) = [true, true, true, true, false] ∧ (artikelen.map fun a => art6_230w_lid2_geldt { kantoor with viaOnlineInterface := true } (a, 0)) = [false, false, false, false, false] ∧
    art6_230w_lid2_geldt kantoor ("i", 1) = false ∧ art6_230w_lid2_geldt { web with viaOnlineInterface := true } ("oa", 0) = true := by decide

/-- **Bij een levensverzekering telt de dag waarop de klant bericht kreeg, bij een lening de dag van het sluiten** (art. 6:230x lid 1 en 2). -/
theorem art6_230x_bericht : (FinancieleBedenktijd.mk (.levensverzekering true) 100 110 (some 100) true).laatsteDag = some 140 ∧ (FinancieleBedenktijd.mk .gewoon 100 110 (some 100) true).laatsteDag = some 114 := by decide

end Wetgeving.BurgerlijkWetboek
