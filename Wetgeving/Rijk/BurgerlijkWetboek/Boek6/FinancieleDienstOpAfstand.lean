import Basis.VerkeerdeVerwijzing
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Bedenktijd

/-!
# Burgerlijk Wetboek Boek 6: financiële producten op afstand of aan de deur (art. 6:230w–6:230z)

Bron: BWBR0005289, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005289/2026-12-09>

De informatieplicht zelf staat in art. 4:20 van de Wet op het financieel toezicht, dat nog niet is uitgewerkt. Bedragen in centen.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (maandenLater)

/-- Art. 6:230w lid 2: de algemene bepalingen die ook voor financiële contracten gelden. De functie van art. 6:230oa geldt als het contract via een online-interface is gesloten. -/
@[artikel "6:230w" 2]
def art6_230w_lid2_geldt (r : Consumentenregel) (viaOnlineInterface : Bool) : Bool := ["g", "h", "j", "k"].contains r.1 || [("i", 1), ("i", 3), ("m", 3)].contains r || (viaOnlineInterface && r.1 == "oa")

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
Art. 6:230w lid 2 noemt art. 6:230i lid 2 niet, dus verlenging bij een weekend of feestdag volgt hier niet uit. -/
@[artikel "6:230x" 1, artikel "6:230x" 2, artikel "6:230x" 7]
def FinancieleBedenktijd.laatsteDag (b : FinancieleBedenktijd) : Option Dag :=
  let start := if b.contract.bedenkdagen = 30 then b.bericht else b.gesloten
  match b.informatie with
  | some i => some (max start i + b.contract.bedenkdagen)
  | none => if b.overRechtGeinformeerd then some (maandenLater b.gesloten 12 + 14) else none

vereist WetOpHetFinancieelToezicht art "4:20" lid 1 voor FinancieleBedenktijd omdat "art. 6:230x lid 1: de informatie die de financiële onderneming moet verstrekken"

/-- **Wie zijn klant nooit over de bedenktijd vertelt, blijft eeuwig met de ontbinding zitten.** Vertelde de bank het wel maar vergat zij de rest, dan is het na een jaar en veertien dagen voorbij. Bij gewone aankopen eindigt het altijd na die tijd
(art. 6:230o lid 2). -/
theorem art6_230x_eeuwig (g : Dag) : (FinancieleBedenktijd.mk .gewoon g g none false).laatsteDag = none ∧ (FinancieleBedenktijd.mk .gewoon g g none true).laatsteDag = some (maandenLater g 12 + 14) ∧ ((Bedenktijd.mk .dienst g none none).laatsteDag).isSome = true ∧
    (FinancieleBedenktijd.mk .naturaUitvaart g g (some g) true).laatsteDag = some (g + 30) := by
  refine ⟨rfl, rfl, rfl, by simp [FinancieleBedenktijd.laatsteDag, FinancieelContract.bedenkdagen]⟩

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

/-- Art. 6:230x lid 1–4: is het contract op tijd ontbonden? Verzenden voor het einde van de termijn is genoeg (lid 3). -/
@[artikel "6:230x" 1, artikel "6:230x" 3, artikel "6:230x" 4]
def FinancieleBedenktijd.ontbonden (b : FinancieleBedenktijd) (s : Sluiting) (uitzonderingen : List GeenFinancieleBedenktijd) (verzonden : Dag) : Bool :=
  (s.opAfstand || s.buitenVerkoopruimte) && !uitzonderingen.any (·.geldt) && b.laatsteDag.all (verzonden ≤ ·)

/-- **Wie online aandelen koopt, kan niet terug als de koers daalt; wie online een lening afsluit wel.** Een brief die op de laatste dag is gepost, is op tijd, hoe laat hij ook aankomt. -/
theorem art6_230x_aandelen (g : Dag) : let web : Sluiting := { afstandssysteem := true, opAfstandGesloten := true }
    let b : FinancieleBedenktijd := ⟨.gewoon, g, g, some g, true⟩
    b.ontbonden web [.marktwaarde] g = false ∧ b.ontbonden web [] (g + 14) = true ∧ b.ontbonden web [] (g + 15) = false ∧ b.ontbonden { samenAanwezig := true, inVerkoopruimte := true } [] g = false := by
  simp [FinancieleBedenktijd.ontbonden, FinancieleBedenktijd.laatsteDag, FinancieelContract.bedenkdagen, GeenFinancieleBedenktijd.geldt, Sluiting.opAfstand, Sluiting.buitenVerkoopruimte]

/-- Art. 6:230x lid 5: een verbonden contract eindigt mee, zonder boete, zoals bij art. 6:230q lid 2. -/
@[artikel "6:230x" 5]
def art6_230x_lid5_meeOntbonden (hoofdOntbonden verbonden vanOnderneming derdeMetAfspraak : Bool) : Bool := art6_230q_meeOntbonden hoofdOntbonden verbonden vanOnderneming derdeMetAfspraak

/-- Art. 6:230x lid 6: ook bij financiële diensten begint een verkoopgesprek met naam en doel (art. 6:230v lid 6, eerste zin). -/
@[artikel "6:230x" 6]
def art6_230x_lid6_telefoon (identiteitEnDoelAanHetBegin : Bool) : Bool := (Afstandseis.telefoongesprek identiteitEnDoelAanHetBegin).voldaan

/-- Art. 6:230w lid 3: bewijst de onderneming niet dat zij de informatie op tijd gaf, dan geldt die als niet gegeven. -/
@[artikel "6:230w" 3]
def art6_230w_lid3_informatie (gesteld : Option Dag) (ondernemingBewijst : Bool) : Option Dag := if ondernemingBewijst then gesteld else none

/-- **Kan de bank niet bewijzen dat zij de voorwaarden stuurde, dan loopt de bedenktijd langer.** De bepalingen over de gewone bedenktijd gelden voor haar niet, de knop om online te ontbinden wel. -/
theorem art6_230w_bewijs (g : Dag) : (FinancieleBedenktijd.mk .gewoon g g (art6_230w_lid3_informatie (some g) false) true).laatsteDag = some (maandenLater g 12 + 14) ∧ art6_230w_lid2_geldt ("o", 1) true = false ∧ art6_230w_lid2_geldt ("oa", 1) true = true ∧
    art6_230w_lid2_geldt ("i", 2) true = false ∧ art6_230x_lid6_telefoon false = false ∧ art6_230x_lid5_meeOntbonden true true false true = true := by refine ⟨rfl, by decide, by decide, by decide, rfl, rfl⟩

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
  deriving DecidableEq, Repr

/-- Art. 6:230y lid 1 en 2: de vergoeding: hoogstens evenredig (en dus nooit een boete), en alleen als aan lid 2 is voldaan. Lid 2 en 3 spreken van "de in lid 2 bedoelde vergoeding"; bedoeld is die van lid 1. -/
@[artikel "6:230y" 1, artikel "6:230y" 2]
def FinancieleAfrekening.vergoeding (a : FinancieleAfrekening) : Nat := if a.aantoonbaarGeinformeerd && a.begonnenOpVerzoek then min a.gevraagd (a.volledigePrijs * a.geleverd / a.geheel) else 0

/-- Art. 6:230y lid 3: wat de onderneming terugbetaalt. -/
@[artikel "6:230y" 3]
def FinancieleAfrekening.terug (a : FinancieleAfrekening) : Nat := a.betaald - a.vergoeding

/-- Art. 6:230y lid 3 en 4: de uiterste dagen: de onderneming binnen dertig kalenderdagen na ontvangst van de kennisgeving, de consument binnen dertig dagen na verzending ervan. -/
@[artikel "6:230y" 3, artikel "6:230y" 4]
def art6_230y_uiterlijk (verzonden ontvangen : Dag) : Dag × Dag := (ontvangen + 30, verzonden + 30)

/-- **Na een maand opzeggen van een jaarpolis van € 120 kost hoogstens € 10**, wat de verzekeraar ook vraagt, en niets als hij dat niet vooraf vertelde. -/
theorem art6_230y_jaarpolis : let a : FinancieleAfrekening := { gevraagd := 5000, volledigePrijs := 12000, geleverd := 1, geheel := 12, aantoonbaarGeinformeerd := true, begonnenOpVerzoek := true, betaald := 12000 }
    a.vergoeding = 1000 ∧ a.terug = 11000 ∧ ({ a with aantoonbaarGeinformeerd := false } : FinancieleAfrekening).terug = 12000 ∧ art6_230y_uiterlijk 10 12 = (42, 40) := by decide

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

vereist WetOpHetFinancieelToezicht art "1:1" voor Kredietwerving omdat "art. 6:230z lid 1: wat een geldkrediet is"

/-- Art. 6:230z lid 4–6: kan het contract op dag `op` worden vernietigd? Alleen door de consument, en tot een jaar na de dag waarop de kredietgever hem schriftelijk op de vernietigbaarheid wees. Als verweer kan het altijd (art. 3:51 lid 3); een beding
dat terugvordering uitsluit, is nietig. -/
@[artikel "6:230z" 4, artikel "6:230z" 5]
def Kredietwerving.vernietigbaar (k : Kredietwerving) (doorConsument : Bool) (schriftelijkGewezenOp : Option Dag) (op : Dag) (alsVerweer : Bool := false) : Bool :=
  k.verboden && doorConsument && (alsVerweer || !isVerjaard (schriftelijkGewezenOp.map fun d => ({ feit := d, jaren := 1, dagZelfTeltMee := true } : Verjaringstermijn).laatsteDag) op)

/-- Art. 6:230z lid 6: een beding dat de consument tot een prestatie verplicht of zijn recht op terugbetaling ontneemt. -/
@[artikel "6:230z" 6]
def art6_230z_lid6_beding : Geldigheid := .nietig

/-- **Een lening aan de keukentafel is vernietigbaar zolang de kredietgever de klant niet op zijn rechten wees.** Vroeg de klant zelf om het bezoek voor die lening, dan niet. -/
theorem art6_230z_keukentafel (op : Dag) : (Kredietwerving.bezoek false false).vernietigbaar true none op = true ∧ (Kredietwerving.bezoek true false).vernietigbaar true none op = false ∧ (Kredietwerving.bezoek true true).vernietigbaar true none op = true ∧
    (Kredietwerving.bezoek false false).vernietigbaar false none op = false ∧ art6_230z_lid6_beding.zwaarste .vernietigbaar = .nietig := by
  refine ⟨rfl, rfl, rfl, rfl, by decide⟩

/-- **Een jaar min een dag.** Wijst de kredietgever hem er op 1 februari 2026 op, dan kan de consument tot en met 31 januari 2027 vernietigen, en daarna alleen nog weigeren te betalen. -/
theorem art6_230z_jaar : let k : Kredietwerving := .groep true
    let g := some (Datum.nr ⟨2026, 2, 1⟩)
    k.vernietigbaar true g (Datum.nr ⟨2027, 1, 31⟩) = true ∧ k.vernietigbaar true g (Datum.nr ⟨2027, 2, 1⟩) = false ∧ k.vernietigbaar true g (Datum.nr ⟨2027, 2, 1⟩) true = true := by decide +kernel

/-- Art. 6:230z lid 7: ook een financieel product boven de draagkracht van de consument mag buiten de verkoopruimte niet worden aangeboden (art. 6:230u). -/
@[artikel "6:230z" 7]
def art6_230z_lid7_verboden (s : Sluiting) (weetOfMoetVermoeden bovenDraagkracht : Bool) : Bool := art6_230u_verboden s weetOfMoetVermoeden bovenDraagkracht

/-- **Een te dure verzekering mag niet aan de deur, maar art. 6:230u verbiedt haar niet op een website.** -/
theorem art6_230z_lid7_deur : art6_230z_lid7_verboden { samenAanwezig := true } true true = true ∧ art6_230z_lid7_verboden { afstandssysteem := true, opAfstandGesloten := true } true true = false := by decide

/-! ## Grenzen -/

/-- **Welke algemene bepalingen voor een bank gelden**, en dat de ontbindingsknop alleen bij een contract via een scherm hoort. -/
theorem art6_230w_lid2_lijst : ((List.range 5).filter fun l => art6_230w_lid2_geldt ("i", l) false) = [1, 3] ∧ ((List.range 5).filter fun l => art6_230w_lid2_geldt ("m", l) false) = [3] ∧ (["g", "h", "j", "k", "oa"].map fun a => art6_230w_lid2_geldt (a, 0) false) = [true, true, true, true, false] := by decide

/-- **Bij een levensverzekering telt de dag waarop de klant bericht kreeg, bij een lening de dag van het sluiten** (art. 6:230x lid 1 en 2). -/
theorem art6_230x_bericht : (FinancieleBedenktijd.mk (.levensverzekering true) 100 110 (some 100) true).laatsteDag = some 140 ∧ (FinancieleBedenktijd.mk .gewoon 100 110 (some 100) true).laatsteDag = some 114 := by decide

end Wetgeving.BurgerlijkWetboek
