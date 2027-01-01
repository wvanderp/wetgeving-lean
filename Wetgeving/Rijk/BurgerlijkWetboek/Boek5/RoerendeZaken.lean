import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Gemeenschap
import Wetgeving.Rijk.BurgerlijkWetboek.Boek5.Eigendom

/-!
# Burgerlijk Wetboek Boek 5, titel 2: eigendom van roerende zaken krijgen en verliezen (art. 5:4, 5:14–5:16, 5:18 en 5:19)

Bron: BWBR0005288, toestand 1 januari 2024. <https://wetten.overheid.nl/BWBR0005288/2024-01-01>

De vinder staat in `Vinderschap.lean`, de vruchten (art. 5:17) in `Eigendom.lean`. Mede-eigendom na natrekking is een gewone gemeenschap van Boek 3 (`Deelgenootschap`), met aandelen naar waarde.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Toe-eigenen en prijsgeven (art. 5:4, 5:18 en 5:19) -/

/-- Roerend, of een dier waarvoor de bepalingen over zaken gelden (art. 3:2a lid 2). -/
def Object.roerendOfDier (o : Object) : Bool := art3_2a_zaakbepalingenGelden o && !art3_3_onroerend o

/-- Art. 5:4: wie een roerende zaak van niemand in bezit neemt, wordt eigenaar. Het bezit moet hij krijgen door inbezitneming (art. 3:113). -/
@[artikel "5:4"]
def art5_4_verkrijgt (o : Object) (vanNiemand : Bool) (b : Bezitsverkrijging) : Bool := vanNiemand && o.roerendOfDier && match b with
  | .inbezitneming .. => b.geslaagd
  | _ => false

/-- Art. 5:18: de eigenaar verliest een roerende zaak als hij het bezit prijsgeeft (art. 3:117) met het oogmerk zich van de eigendom te ontdoen. -/
@[artikel "5:18"]
def art5_18_verliest (o : Object) (b : Bezitsverlies) (oogmerk : Bool) : Bool := o.roerendOfDier && b == .kennelijkPrijsgegeven && oogmerk

/-- **De bank bij het grofvuil is van wie hem meeneemt; de verloren ring niet.** Prijsgeven maakt de zaak van niemand, en daarna werkt art. 5:4. Bij verlies ontbreekt het prijsgeven en is de meenemer hoogstens vinder. -/
theorem art5_18_grofvuil (o : Object) (h : o.roerendOfDier = true) (los : Bool) :
    art5_4_verkrijgt o (art5_18_verliest o .kennelijkPrijsgegeven true) (.inbezitneming true false los) = true ∧
    art5_4_verkrijgt o (art5_18_verliest o .anders true) (.inbezitneming true false los) = false := by
  simp [art5_4_verkrijgt, art5_18_verliest, h, Bezitsverkrijging.geslaagd]

/-- **Een zaak van niemand krijg je alleen door haar zelf in bezit te nemen** (art. 5:4). Wie haar van een ander geleverd krijgt of haar als erfgenaam aantreft, wordt niet door dit artikel eigenaar. -/
theorem art5_4_zelfNemen (o : Object) (n b : Bool) (w : Bezitsoverdracht) (p : Bezitspositie) : art5_4_verkrijgt o n (.overdracht b w) = false ∧ art5_4_verkrijgt o n (.algemeneTitel p) = false := by simp [art5_4_verkrijgt]

/-- Een dier dat ontsnapt is (art. 5:19). -/
@[artikel "5:19" 1, artikel "5:19" 2]
inductive OntsnaptDier where
  /-- Lid 1: een tam dier. -/
  | tam (verwilderd : Bool)
  /-- Lid 2: een ander dier, zoals een vos of een bijenzwerm. -/
  | ander (terstondVangenBeproefd pogingenGestaakt : Bool)
  deriving DecidableEq, Repr

@[artikel "5:19" 1, artikel "5:19" 2]
def OntsnaptDier.eigendomVerloren : OntsnaptDier → Bool
  | .tam verwilderd => verwilderd
  | .ander beproefd gestaakt => !beproefd || gestaakt

/-- **De imker blijft eigenaar zolang hij achter zijn zwerm aan rent.** Stopt hij, dan is de zwerm van wie hem schept. Een weggelopen kat blijft van zijn baas tot hij is verwilderd, ook als die niet zoekt. -/
theorem art5_19_zwerm : let schep := Bezitsverkrijging.inbezitneming true false false; let dier : Object := { dier := true }
    art5_4_verkrijgt dier (OntsnaptDier.ander true false).eigendomVerloren schep = false ∧ art5_4_verkrijgt dier (OntsnaptDier.ander true true).eigendomVerloren schep = true ∧
    art5_4_verkrijgt dier (OntsnaptDier.tam false).eigendomVerloren schep = false := by decide

/-- Hoe men een goed verliest zonder dat een ander het verkrijgt (art. 3:80 lid 4). Verkrijgt een ander het, zoals door overdracht of verjaring, dan verliest de vorige het daardoor (`Verkrijgingswijze`). -/
@[artikel "3:80" 4]
inductive Verlieswijze where
  /-- Art. 5:18: het bezit prijsgeven, met of zonder het oogmerk zich van de eigendom te ontdoen. -/
  | prijsgeven (b : Bezitsverlies) (oogmerk : Bool)
  /-- Art. 5:19. -/
  | ontsnapt (d : OntsnaptDier)
  /-- Art. 3:81 lid 2: een beperkt recht gaat teniet. -/
  | teniet (t : Tenietgaan)
  deriving DecidableEq, Repr

/-- Art. 3:80 lid 4: verliest men dit goed zo? Alleen "op de voor iedere soort in de wet aangegeven wijzen": prijsgeven bij roerende zaken, ontsnappen bij dieren en tenietgaan bij beperkte rechten. -/
@[artikel "3:80" 4]
def Verlieswijze.verliest (w : Verlieswijze) (g : Goed) : Bool := match w, g with
  | .prijsgeven b oogmerk, .zaak o _ => art5_18_verliest o b oogmerk
  | .ontsnapt d, .zaak o _ => o.dier && d.eigendomVerloren
  | .teniet t, .beperktRecht r _ => art3_8_beperkt r && t.voltooid
  | _, _ => false

/-- **Een huis kan men niet weggooien, een fiets wel**, en een beperkt recht eindigt door afstand volgens de vorm, niet door het te laten liggen (art. 3:80 lid 4). Een ontsnapte vos is verloren als niemand haar achterna gaat, een weggereden fiets niet. -/
theorem art3_80_lid4_perSoort : let weg := Verlieswijze.prijsgeven .kennelijkPrijsgegeven true; let vos := Verlieswijze.ontsnapt (.ander false false); let afstand := Verlieswijze.teniet (.afstand voorbeeldAfstand); let erfpacht := Goed.beperktRecht .erfpacht voorbeeldGrond
    weg.verliest voorbeeldFiets = true ∧ weg.verliest voorbeeldGrond = false ∧ weg.verliest erfpacht = false ∧ (Verlieswijze.prijsgeven .kennelijkPrijsgegeven false).verliest voorbeeldFiets = false ∧ afstand.verliest erfpacht = true ∧ afstand.verliest voorbeeldGrond = false ∧
    (Verlieswijze.teniet (.afstand { voorbeeldAfstand with levering := .akte })).verliest erfpacht = false ∧ (Verlieswijze.teniet .overig).verliest (.beperktRecht .huur voorbeeldGrond) = false ∧ vos.verliest (.zaak { dier := true } false) = true ∧ vos.verliest voorbeeldFiets = false ∧
    (Verlieswijze.ontsnapt (.tam false)).verliest (.zaak { dier := true } false) = false := by decide

/-! ## Natrekking, vermenging en zaaksvorming (art. 5:14–5:16) -/

/-- Een van twee roerende zaken die samenkomen. -/
@[artikel "5:14" 3]
structure Samenkomend where
  eigenaar : String
  /-- In centen. -/
  waarde : Nat
  /-- Lid 3: volgens verkeersopvatting de hoofdzaak. -/
  hoofdzaakNaarVerkeersopvatting : Bool := false
  deriving DecidableEq, Repr

/-- Van wie het geheel is. -/
@[artikel "5:14" 1, artikel "5:14" 2]
inductive Samenvoeging where
  /-- Er is niets samengegaan; ieder houdt het zijne. -/
  | gescheiden
  | vanEen (eigenaar : String)
  /-- Lid 2: mede-eigenaars, met aandelen naar waarde. -/
  | gemeenschappelijk (g : Deelgenootschap)
  deriving DecidableEq, Repr

/-- Art. 5:14 lid 3: welke van de twee is de hoofdzaak? `aanmerkelijk`: het verschil in waarde is aanmerkelijk. Leeskeuze: wijzen waarde en verkeersopvatting verschillend, dan beslist de verkeersopvatting. -/
@[artikel "5:14" 3]
def hoofdzaak (a b : Samenkomend) (aanmerkelijk : Bool) : Option Samenkomend :=
  if a.hoofdzaakNaarVerkeersopvatting != b.hoofdzaakNaarVerkeersopvatting then some (if a.hoofdzaakNaarVerkeersopvatting then a else b)
  else if aanmerkelijk && a.waarde != b.waarde then some (if b.waarde < a.waarde then a else b) else none

/-- Art. 5:14 lid 1 en 2: een zaak die bestanddeel wordt, volgt de hoofdzaak. Is er geen, dan ontstaat mede-eigendom naar waarde. `nieuw`: het geheel. -/
@[artikel "5:14" 1, artikel "5:14" 2]
def art5_14_natrekking (z : Zaakverband) (a b : Samenkomend) (aanmerkelijk : Bool) (nieuw : Object := {}) : Samenvoeging :=
  if !art3_4_bestanddeel z then .gescheiden else match hoofdzaak a b aanmerkelijk with
    | some h => .vanEen h.eigenaar
    | none => if a.eigenaar = b.eigenaar then .vanEen a.eigenaar
      else .gemeenschappelijk { deelgenoten := [⟨a.eigenaar, a.waarde⟩, ⟨b.eigenaar, b.waarde⟩], goederen := [.zaak nieuw false] }

/-- **De verf wordt van de eigenaar van de auto, hoe duur de verf ook was.** Zit iets niet als bestanddeel vast, dan verandert er niets. -/
theorem art5_14_verf (z : Zaakverband) (hz : art3_4_bestanddeel z = true) (w v : Nat) (m : Bool) :
    art5_14_natrekking z ⟨"auto", w, true⟩ ⟨"verf", v, false⟩ m = .vanEen "auto" ∧ art5_14_natrekking {} ⟨"auto", w, true⟩ ⟨"verf", v, false⟩ m = .gescheiden := by
  have h0 : art3_4_bestanddeel {} = false := rfl
  simp [art5_14_natrekking, hoofdzaak, hz, h0]

/-- **De twee maatstaven van art. 5:14 lid 3 kunnen elkaar tegenspreken.** Een dure steen in een goedkope ring: naar waarde is de steen de hoofdzaak, naar verkeersopvatting kan het de ring zijn. De wet zegt niet welke voorgaat; hier de tweede. -/
theorem art5_14_steenEnRing : (hoofdzaak ⟨"ring", 5000, false⟩ ⟨"steen", 500000, false⟩ true).map (·.eigenaar) = some "steen" ∧
    (hoofdzaak ⟨"ring", 5000, true⟩ ⟨"steen", 500000, false⟩ true).map (·.eigenaar) = some "ring" := by decide

/-- Art. 5:15: door vermenging, zoals van graan of olie, ontstaat ook één zaak. Dan geldt art. 5:14, zonder de vraag naar het bestanddeel. -/
@[artikel "5:15"]
def art5_15_vermenging (a b : Samenkomend) (aanmerkelijk : Bool) (nieuw : Object := {}) : Samenvoeging := art5_14_natrekking { onderdeelNaarVerkeersopvatting := true } a b aanmerkelijk nieuw

/-- **Loopt het graan van twee boeren door elkaar, dan delen zij de hele hoop naar waarde.** Van een opbrengst van € 8.000 krijgt wie € 3.000 van de € 4.000 inbracht € 6.000 (art. 3:172), en elk kan verdeling vorderen (art. 3:178). -/
theorem art5_15_graan (op : Dag) : ∃ g, art5_15_vermenging ⟨"A", 300000, false⟩ ⟨"B", 100000, false⟩ false = .gemeenschappelijk g ∧ g.isGemeenschap = true ∧
    g.deelgenoten.map (g.deel 800000) = [600000, 200000] ∧ (Verdelingseiser.deelgenoot "A").kanVorderen false [] op = true := ⟨_, rfl, by decide, by decide, rfl⟩

/-- De oorspronkelijke zaken waaruit een nieuwe wordt gevormd (art. 5:16 lid 1). -/
@[artikel "5:16" 1]
inductive Stoffen where
  | vanEen (eigenaar : String)
  /-- Van verschillende eigenaars, hier twee zoals bij art. 5:14. `aanmerkelijk`: het verschil in waarde is aanmerkelijk. -/
  | vanVerschillenden (a b : Samenkomend) (aanmerkelijk : Bool)
  deriving DecidableEq, Repr

/-- Art. 5:16 lid 1: van wie de nieuwe zaak in beginsel is. Bij verschillende eigenaars gelden art. 5:14 en 5:15 "van overeenkomstige toepassing": de hoofdzaak beslist, en anders worden zij mede-eigenaars. Er is altijd één nieuwe zaak, dus de vraag naar het bestanddeel vervalt, net als bij vermenging. -/
@[artikel "5:16" 1]
def Stoffen.nieuweZaak : Stoffen → Samenvoeging
  | .vanEen eigenaar => .vanEen eigenaar
  | .vanVerschillenden a b aanmerkelijk => art5_15_vermenging a b aanmerkelijk

/-- Art. 5:16: van wie een nieuwe zaak is. `voorZichzelf`: wie haar voor zichzelf vormde of liet vormen, mede uit zaken van een ander (lid 2). Zijn de kosten van de vorming te gering, dan volgt de nieuwe zaak de stoffen (lid 1). Voor nieuwe stoffen en gekweekte planten geldt hetzelfde (lid 3). -/
@[artikel "5:16" 1, artikel "5:16" 2, artikel "5:16" 3]
def art5_16_zaaksvorming (voorZichzelf : Option String) (kostenTeGering : Bool) (stoffen : Stoffen) : Samenvoeging := match voorZichzelf with
  | some vormer => if kostenTeGering then stoffen.nieuweZaak else .vanEen vormer
  | none => stoffen.nieuweZaak

/-- **Wie van andermans marmer een beeld hakt, is eigenaar van het beeld, zelfs als hij het marmer stal.** Lid 2 vraagt geen goede trouw. Laat een ander het voor zichzelf maken, dan wordt die ander eigenaar. Vormt niemand het voor zichzelf, zoals bij een opdracht van de eigenaar van het marmer, of zijn de kosten van het werk te gering, dan is het beeld van de eigenaar van het marmer. -/
theorem art5_16_beeld (s : Stoffen) (vormer : String) : art5_16_zaaksvorming (some vormer) false s = .vanEen vormer ∧ art5_16_zaaksvorming none false (.vanEen "marmer") = .vanEen "marmer" ∧
    art5_16_zaaksvorming (some vormer) true (.vanEen "marmer") = .vanEen "marmer" := ⟨rfl, rfl, rfl⟩

/-- **Een nieuwe zaak is altijd van iemand, ook als de stoffen van verschillende mensen waren**: van de eigenaar van de hoofdzaak, of van allebei naar waarde. -/
theorem art5_16_altijdEigenaar (v : Option String) (k : Bool) (s : Stoffen) : art5_16_zaaksvorming v k s ≠ .gescheiden ∧
    art5_16_zaaksvorming none false (.vanVerschillenden ⟨"A", 300, true⟩ ⟨"B", 900, false⟩ true) = .vanEen "A" ∧
    art5_16_zaaksvorming none false (.vanVerschillenden ⟨"A", 300, false⟩ ⟨"B", 100, false⟩ false) = .gemeenschappelijk { deelgenoten := [⟨"A", 300⟩, ⟨"B", 100⟩], goederen := [.zaak {} false] } := by
  refine ⟨?_, by decide, by decide⟩
  have hb : art3_4_bestanddeel { onderdeelNaarVerkeersopvatting := true } = true := by decide
  have hs : s.nieuweZaak ≠ .gescheiden := by
    cases s with
    | vanEen e => simp [Stoffen.nieuweZaak]
    | vanVerschillenden a b m =>
      simp only [Stoffen.nieuweZaak, art5_15_vermenging, art5_14_natrekking, hb]
      cases hoofdzaak a b m <;> simp
      split <;> simp
  cases v <;> cases k <;> simp [art5_16_zaaksvorming, hs]

end Wetgeving.BurgerlijkWetboek
