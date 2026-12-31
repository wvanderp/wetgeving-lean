import Basis.Verwijzing
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender

/-!
# Burgerlijk Wetboek Boek 3, titel 11: rechtsvorderingen (art. 3:296–3:305)

Bron: BWBR0005291, toestand 1 juli 2025 (`BWBR0005291_2025-07-01_0.xml`).
<https://wetten.overheid.nl/BWBR0005291/2025-07-01>

De collectieve actie (art. 3:305a–3:305e) staat in `CollectieveActie.lean`, de verjaring in `Verjaring.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Belang (art. 3:303) -/

/-- Art. 3:303: komt hem de rechtsvordering toe? `grondslag`: aan de andere eisen voor deze vordering is voldaan. "Zonder voldoende belang komt niemand een rechtsvordering toe"; of het belang voldoende is, is een oordeel van de rechter. -/
@[artikel "3:303"]
def art3_303_komtToe (grondslag voldoendeBelang : Bool) : Bool := grondslag && voldoendeBelang

/-! ## Veroordeling tot nakoming (art. 3:296 en 3:297) -/

/-- De feiten van art. 3:296. -/
@[artikel "3:296" 1, artikel "3:296" 2]
structure Nakomingsvordering where
  /-- "hij die jegens een ander verplicht is iets te geven, te doen of na te laten" -/
  verplicht : Bool
  /-- "op vordering van de gerechtigde" -/
  gevorderdDoorGerechtigde : Bool
  /-- Art. 3:303: de eiser heeft er voldoende belang bij. -/
  voldoendeBelang : Bool
  /-- "Tenzij uit de wet, uit de aard der verplichting of uit een rechtshandeling anders volgt" -/
  andersVolgt : Bool := false
  /-- Lid 2: hij is er pas "onder een voorwaarde of een tijdsbepaling" toe gehouden, zoals bij een schuld die pas over een jaar opeisbaar is. -/
  voorwaardeOfTijd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3:296 lid 1 en 3:303: is de vordering toewijsbaar, eventueel alleen onder de voorwaarde of tijdsbepaling van lid 2? -/
@[artikel "3:296" 1, artikel "3:303"]
def Nakomingsvordering.toewijsbaar (v : Nakomingsvordering) : Bool := art3_303_komtToe (v.verplicht && v.gevorderdDoorGerechtigde) v.voldoendeBelang && !v.andersVolgt

/-- Art. 3:296 lid 1: veroordeelt de rechter zonder meer tot nakoming? De wet zegt "wordt … veroordeeld": is aan de eisen voldaan, dan heeft de rechter hier geen keuze. Voor een verplichting onder voorwaarde of tijdsbepaling geldt lid 2 (`Nakomingsvordering.uitspraken`). -/
@[artikel "3:296" 1]
def art3_296_lid1_veroordeling (v : Nakomingsvordering) : Bool := v.toewijsbaar && !v.voorwaardeOfTijd

/-- Wat de rechter op de vordering tot nakoming kan beslissen (art. 3:296). -/
@[artikel "3:296" 1, artikel "3:296" 2]
inductive Nakomingsuitspraak where
  | veroordeling
  /-- Lid 2: onder dezelfde voorwaarde of tijdsbepaling als de verplichting. -/
  | veroordelingOnderVoorwaardeOfTijd
  | afwijzing
  deriving DecidableEq, Repr

/-- Art. 3:296 lid 1 en 2: welke uitspraken zijn mogelijk? Wie pas later of onder voorwaarde iets moet, "kan" onder die voorwaarde of tijdsbepaling worden veroordeeld: de rechter mag dat ook laten. -/
@[artikel "3:296" 1, artikel "3:296" 2]
def Nakomingsvordering.uitspraken (v : Nakomingsvordering) : List Nakomingsuitspraak :=
  if art3_296_lid1_veroordeling v then [.veroordeling] else if v.toewijsbaar then [.veroordelingOnderVoorwaardeOfTijd, .afwijzing] else [.afwijzing]

/-- Zonder verplichting geen veroordeling, hoe groot het belang van de eiser ook is. -/
theorem art3_296_geenVerplichting (v : Nakomingsvordering) (h : v.verplicht = false) :
    v.uitspraken = [.afwijzing] := by
  simp [Nakomingsvordering.uitspraken, art3_296_lid1_veroordeling, Nakomingsvordering.toewijsbaar, art3_303_komtToe, h]

/-- **Wie nu al naar de rechter stapt over een schuld van volgend jaar, krijgt hoogstens een veroordeling om dan te betalen**, en de rechter mag ook die weigeren (lid 2). Is de schuld opeisbaar, dan moet de rechter veroordelen, mits de gerechtigde het vordert, er belang bij heeft en niets anders uit wet, aard of afspraak volgt. -/
theorem art3_296_uitspraken : let v : Nakomingsvordering := { verplicht := true, gevorderdDoorGerechtigde := true, voldoendeBelang := true }
    v.uitspraken = [.veroordeling] ∧ { v with voorwaardeOfTijd := true }.uitspraken = [.veroordelingOnderVoorwaardeOfTijd, .afwijzing] ∧ art3_296_lid1_veroordeling { v with voorwaardeOfTijd := true } = false ∧
    { v with gevorderdDoorGerechtigde := false }.uitspraken = [.afwijzing] ∧ { v with andersVolgt := true }.uitspraken = [.afwijzing] ∧ { v with andersVolgt := true, voorwaardeOfTijd := true }.uitspraken = [.afwijzing] := by decide

/-- Art. 3:297: voor hoeveel is de verplichting nagekomen, als er `vrijwillig` is betaald en er `afgedwongen` is met een executoriale titel voor `titel`? Wat is afgedwongen, heeft "dezelfde rechtsgevolgen als … een vrijwillige nakoming van de uit die titel blijkende verplichting", dus niet voor meer dan de titel. Bedragen in dezelfde eenheid. -/
@[artikel "3:297"]
def art3_297_nagekomen (vrijwillig afgedwongen titel : Nat) : Nat := vrijwillig + min afgedwongen titel

/-- **Wat de deurwaarder int, telt net zo als wat iemand zelf betaalt, maar niet verder dan de titel gaat.** Met een vonnis voor 600 kan een schuld van 1000 niet helemaal worden afgedwongen. -/
theorem art3_297_titel (n t : Nat) : art3_297_nagekomen 0 n n = art3_297_nagekomen n 0 t ∧ art3_297_nagekomen 0 1000 600 = 600 ∧ art3_297_nagekomen 0 500 600 = 500 ∧ art3_297_nagekomen 100 1000 600 = 700 := by simp [art3_297_nagekomen]

/-! ## Botsende rechten op levering (art. 3:298) -/

/-- Een recht op levering van één goed. -/
@[artikel "3:298"]
structure Leveringsrecht where
  schuldeiser : String
  ontstaan : Dag
  /-- De volgorde binnen die dag: wie om negen uur kocht heeft een lager nummer dan wie om vijf uur kocht. -/
  volgorde : Nat := 0
  deriving DecidableEq, Repr

/-- Is dit recht op levering ouder? -/
@[artikel "3:298"]
def Leveringsrecht.ouderDan (a b : Leveringsrecht) : Bool := decide (a.ontstaan < b.ontstaan) || (a.ontstaan == b.ontstaan && decide (a.volgorde < b.volgorde))

/-- Welk van twee rechten voorgaat (art. 3:298). -/
@[artikel "3:298"]
inductive Leveringsvoorrang where
  | eerstgenoemde | laatstgenoemde
  /-- Geen van beide gaat voor. -/
  | geen
  deriving DecidableEq, Repr

/-- Art. 3:298: van twee schuldeisers die hetzelfde goed opeisen, gaat het oudste recht op levering voor, tenzij iets anders volgt uit de wet, de aard van hun rechten of redelijkheid en billijkheid (`anders`). Zijn zij precies even oud, dan beslist de tekst niet en gaat geen van beide voor. -/
@[artikel "3:298"]
def art3_298_voorrang (a b : Leveringsrecht) (anders : Option Leveringsvoorrang := none) : Leveringsvoorrang :=
  anders.getD (if a.ouderDan b then .eerstgenoemde else if b.ouderDan a then .laatstgenoemde else .geen)

/-- **Wie het eerst kocht gaat voor**, ook als het om dezelfde dag gaat en ook als de ander eerder naar de rechter stapte. -/
theorem art3_298_dubbeleVerkoop (a b : Leveringsrecht) (h : a.ouderDan b = true) : art3_298_voorrang a b = .eerstgenoemde ∧ art3_298_voorrang b a = .laatstgenoemde := by
  have hb : b.ouderDan a = false := by
    simp only [Leveringsrecht.ouderDan, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with h | ⟨h, h'⟩
    · simp [Leveringsrecht.ouderDan, Nat.lt_asymm h, Nat.ne_of_gt h]
    · simp [Leveringsrecht.ouderDan, h, Nat.le_of_lt h']
  simp [art3_298_voorrang, h, hb]

/-- Verkocht om negen uur en om vijf uur: de koper van negen uur gaat voor. Een latere dag wint nooit door een lager nummer. Volgt uit redelijkheid en billijkheid iets anders, dan geldt dat, ook als dat betekent dat niemand voorgaat. -/
theorem art3_298_zelfdeDag (u : Leveringsvoorrang) : let negen : Leveringsrecht := { schuldeiser := "A", ontstaan := 10 }; let vijf : Leveringsrecht := { schuldeiser := "B", ontstaan := 10, volgorde := 1 }; let morgen : Leveringsrecht := { schuldeiser := "C", ontstaan := 11 }
    art3_298_voorrang negen vijf = .eerstgenoemde ∧ art3_298_voorrang vijf negen = .laatstgenoemde ∧ art3_298_voorrang vijf morgen = .eerstgenoemde ∧ art3_298_voorrang morgen vijf = .laatstgenoemde ∧ art3_298_voorrang negen { negen with schuldeiser := "B" } = .geen ∧ art3_298_voorrang negen vijf (some u) = u := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, rfl⟩

/-! ## De rechter helpt een handje (art. 3:299–3:301) -/

/-- Wat iemand weigert te doen of te laten (art. 3:299 en 3:300). -/
@[artikel "3:299" 1, artikel "3:299" 2, artikel "3:300" 1, artikel "3:300" 2]
inductive Weigering where
  /-- Art. 3:299 lid 1. -/
  | feitelijkeHandeling
  /-- Art. 3:299 lid 2: iets gedaan wat verboden was. -/
  | nalatenGeschonden
  /-- Art. 3:300 lid 1: een rechtshandeling, zoals toestemming; `aardVerzet`: haar aard staat vervanging in de weg. -/
  | rechtshandeling (aardVerzet : Bool)
  /-- Art. 3:300 lid 2: samen met de eiser een akte opmaken. Verricht hij daarmee ook een rechtshandeling, zoals bij de levering van een huis, dan `some`, met of haar aard zich tegen vervanging verzet. `none`: de akte is alleen bewijs. -/
  | gezamenlijkeAkte (rechtshandeling : Option Bool)
  deriving DecidableEq, Repr

/-- Wat de rechter op vordering van de gerechtigde kan doen. -/
@[artikel "3:299" 1, artikel "3:299" 2, artikel "3:300" 1, artikel "3:300" 2]
inductive Vervangingsmiddel where
  /-- De eiser mag het zelf (laten) doen. -/
  | machtigingZelfUitvoeren
  /-- De eiser mag het verbodene ongedaan maken. -/
  | machtigingTenietdoen
  /-- Art. 3:300 lid 1: de uitspraak heeft "dezelfde kracht … als een in wettige vorm opgemaakte akte" van de weigeraar. -/
  | uitspraakMetKrachtVanAkte
  /-- Art. 3:300 lid 1: een vertegenwoordiger verricht de handeling (`art3_300_vertegenwoordigd`). -/
  | vertegenwoordiger
  /-- Art. 3:300 lid 2: de uitspraak treedt "in de plaats van de akte". -/
  | uitspraakInPlaatsVanAkte
  /-- Art. 3:300 lid 2: "of een deel daarvan". -/
  | uitspraakInPlaatsVanDeelAkte
  deriving DecidableEq, Repr

/-- Art. 3:300 lid 1: de middelen bij een rechtshandeling, "tenzij de aard van de rechtshandeling zich hiertegen verzet". -/
@[artikel "3:300" 1]
def art3_300_lid1_middelen (aardVerzet : Bool) : List Vervangingsmiddel := if aardVerzet then [] else [.uitspraakMetKrachtVanAkte, .vertegenwoordiger]

/-- Uit welke middelen de rechter kan kiezen. Bij een gezamenlijke akte geldt lid 2 naast lid 1, als de weigeraar met die akte ook een rechtshandeling moet verrichten. -/
@[artikel "3:299" 1, artikel "3:299" 2, artikel "3:300" 1, artikel "3:300" 2]
def Weigering.middelen : Weigering → List Vervangingsmiddel
  | .feitelijkeHandeling => [.machtigingZelfUitvoeren]
  | .nalatenGeschonden => [.machtigingTenietdoen]
  | .rechtshandeling verzet => art3_300_lid1_middelen verzet
  | .gezamenlijkeAkte r => [.uitspraakInPlaatsVanAkte, .uitspraakInPlaatsVanDeelAkte] ++ (r.map art3_300_lid1_middelen).getD []

/-- Art. 3:299, 3:300 en 3:303: kan de rechter dit middel geven? Alleen "op vordering van de gerechtigde", die er voldoende belang bij heeft. -/
@[artikel "3:299" 1, artikel "3:299" 2, artikel "3:300" 1, artikel "3:300" 2, artikel "3:303"]
def Weigering.kanWorden (w : Weigering) (m : Vervangingsmiddel) (gevorderdDoorGerechtigde voldoendeBelang : Bool) : Bool := art3_303_komtToe gevorderdDoorGerechtigde voldoendeBelang && w.middelen.contains m

/-- **Een verkoper die niet naar de notaris komt, houdt de levering niet tegen**: de uitspraak kan in de plaats treden van de hele akte of van zijn deel, maar de rechter kan ook iemand aanwijzen die voor hem tekent. Verzet de aard van de handeling zich daartegen, of is de akte alleen bewijs, dan blijft lid 2 over. -/
theorem art3_300_notaris (r : Option Bool) : let akte := Weigering.gezamenlijkeAkte; let kan (w : Weigering) (m : Vervangingsmiddel) := w.kanWorden m true true
    kan (akte r) .uitspraakInPlaatsVanAkte = true ∧ kan (akte r) .uitspraakInPlaatsVanDeelAkte = true ∧ kan (akte (some false)) .vertegenwoordiger = true ∧ kan (akte (some false)) .uitspraakMetKrachtVanAkte = true ∧ kan (akte (some true)) .vertegenwoordiger = false ∧ kan (akte (some true)) .uitspraakMetKrachtVanAkte = false ∧
    kan (akte none) .vertegenwoordiger = false ∧ kan (akte none) .uitspraakMetKrachtVanAkte = false := by
  refine ⟨?_, ?_, by decide, by decide, by decide, by decide, by decide, by decide⟩ <;> rcases r with _ | _ | _ <;> decide

/-- **Weigert de aannemer het dak te maken, dan mag de rechter de klant machtigen het zelf te laten doen; staat er een verboden schuur, dan om die weg te halen.** Een toestemming die iemand weigert, kan de uitspraak vervangen, maar niet als de aard ervan zich verzet, zoals bij een testament. Een uitspraak in de plaats van een gezamenlijke akte is er dan niet. -/
theorem art3_299_en_300_middelen : let alle : List Vervangingsmiddel := [.machtigingZelfUitvoeren, .machtigingTenietdoen, .uitspraakMetKrachtVanAkte, .vertegenwoordiger, .uitspraakInPlaatsVanAkte, .uitspraakInPlaatsVanDeelAkte]; let kan (w : Weigering) := alle.map (w.kanWorden · true true)
    kan .feitelijkeHandeling = [true, false, false, false, false, false] ∧ kan .nalatenGeschonden = [false, true, false, false, false, false] ∧ kan (.rechtshandeling false) = [false, false, true, true, false, false] ∧ kan (.rechtshandeling true) = [false, false, false, false, false, false] := by decide

/-- Art. 3:300 lid 1, tweede zin: werkt wat de vertegenwoordiger heeft gedaan voor de weigeraar? De rechter "kan … bepalen dat de door deze te verrichten handeling zijn goedkeuring behoeft"; dan pas als hij die geeft. -/
@[artikel "3:300" 1]
def art3_300_vertegenwoordigd (aangewezen verricht goedkeuringBepaald goedgekeurd : Bool) : Bool := aangewezen && verricht && (!goedkeuringBepaald || goedgekeurd)

/-- **Heeft de rechter bepaald dat hij de handeling van de vertegenwoordiger wil goedkeuren, dan bindt zij de weigeraar pas na die goedkeuring.** Zonder die bepaling meteen. -/
theorem art3_300_goedkeuring (g : Bool) : art3_300_vertegenwoordigd true true false g = true ∧ art3_300_vertegenwoordigd true true true g = g ∧ art3_300_vertegenwoordigd false true g true = false ∧ art3_300_vertegenwoordigd true false g true = false := by cases g <;> decide

/-- Art. 3:299 lid 3: de noodzakelijke kosten van de machtiging komen voor wie niet nakwam. -/
@[artikel "3:299" 3]
def art3_299_kosten (gemaakt noodzakelijk : Nat) : Nat := min gemaakt noodzakelijk

/-- Art. 3:299 lid 3, tweede zin: wat hij op grond van de machtigingsuitspraak zelf moet voldoen, zonder nieuwe uitspraak. De rechter kan dat gelasten "op vertoon van de daartoe nodige, in de uitspraak te vermelden bescheiden": die moeten zijn vermeld, en allemaal getoond. -/
@[artikel "3:299" 3]
def art3_299_opVertoon (gemaakt noodzakelijk : Nat) (gelast : Bool) (vermeld getoond : List String) : Nat :=
  if gelast && !vermeld.isEmpty && vermeld.all getoond.contains then art3_299_kosten gemaakt noodzakelijk else 0

/-- **De klant kan de rekening van de tweede aannemer meteen bij de eerste neerleggen als de rechter dat zo bepaalde en hij de genoemde stukken laat zien.** Ontbreekt er een, dan niet. Onnodige kosten blijven voor hemzelf, hoe dan ook. -/
theorem art3_299_rekening (g : List String) : let stukken := ["factuur", "betaalbewijs"]
    art3_299_opVertoon 500 400 true stukken stukken = 400 ∧ art3_299_opVertoon 300 400 true stukken stukken = 300 ∧ art3_299_opVertoon 500 400 true stukken ["factuur"] = 0 ∧ art3_299_opVertoon 500 400 true stukken ["betaalbewijs"] = 0 ∧ art3_299_opVertoon 500 400 false stukken stukken = 0 ∧
    art3_299_opVertoon 500 400 true [] g = 0 ∧ art3_299_opVertoon 500 400 true ["factuur"] ["offerte", "factuur"] = 400 ∧ art3_299_kosten 500 400 = 400 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, rfl, by decide, by decide⟩

/-- Een uitspraak in plaats van een leveringsakte voor een registergoed (art. 3:301 lid 1). Leeskeuze: het artikel gebruikt de woorden van art. 3:300 lid 2 ("in de plaats treedt van … een … akte of van een deel"). Of het ook geldt voor een uitspraak met "dezelfde kracht" als een akte (art. 3:300 lid 1), zegt de tekst niet. -/
@[artikel "3:301" 1, artikel "3:301" 3]
structure VervangendeUitspraak where
  /-- De dag van betekening aan de veroordeelde. -/
  betekend : Option Dag
  /-- a -/
  inKrachtVanGewijsde : Bool := false
  /-- b: uitvoerbaar bij voorraad. -/
  uitvoerbaarBijVoorraad : Bool := false
  /-- b: "zoveel korter of langer als in de uitspraak is bepaald", in dagen; `none`: niets bepaald, dus veertien dagen. -/
  termijnBepaald : Option Nat := none
  /-- Lid 3: de uitspraak is voorwaardelijk; bij de aanbieding zit een notariële verklaring dat de voorwaarde is vervuld. -/
  voorwaardeMetVerklaring : Option Bool := none
  deriving DecidableEq, Repr

/-- Art. 3:301 lid 1 onder b: de laatste dag van de termijn na betekening op dag `b`. De Algemene termijnenwet verlengt alleen "een in een wet gestelde termijn", dus de veertien dagen, en niet een termijn die de rechter zelf bepaalde. -/
@[artikel "3:301" 1]
def VervangendeUitspraak.termijnTot (u : VervangendeUitspraak) (b : Dag) : Option Dag := match u.termijnBepaald with
  | none => AlgemeneTermijnenwet.einddag b (.dagen 14)
  | some n => some (b + n)

/-- Art. 3:301 lid 1 en 3: kan de bewaarder de uitspraak op dag `op` inschrijven? -/
@[artikel "3:301" 1, artikel "3:301" 3]
def VervangendeUitspraak.inschrijfbaar (u : VervangendeUitspraak) (op : Dag) : Bool := u.voorwaardeMetVerklaring.getD true && u.betekend.any fun b =>
  decide (b ≤ op) && (u.inKrachtVanGewijsde || (u.uitvoerbaarBijVoorraad && (u.termijnTot b).any (· < op)))

/-- **Zonder betekening geen inschrijving, ook niet van een vonnis dat vaststaat.** -/
theorem art3_301_betekening (u : VervangendeUitspraak) (h : u.betekend = none) (op : Dag) : u.inschrijfbaar op = false := by simp [VervangendeUitspraak.inschrijfbaar, h]

/-- **Het vonnis kan het register in op de dag nadat de termijn om is.** Betekend op zaterdag 3 oktober 2026 lopen de veertien dagen van de wet tot en met maandag 19 oktober, want de laatste dag valt op een zaterdag. Bepaalde de rechter zelf veertien dagen, dan wordt er niet verlengd. Betekend op vrijdag 2 oktober met een termijn van
twee dagen, dan kan het op maandag 5 oktober. -/
theorem art3_301_termijn : let u (dag : Nat) (t : Option Nat) : VervangendeUitspraak := { betekend := some (Datum.nr ⟨2026, 10, dag⟩), uitvoerbaarBijVoorraad := true, termijnBepaald := t }; let op (dag : Nat) := Datum.nr ⟨2026, 10, dag⟩
    (u 3 none).inschrijfbaar (op 19) = false ∧ (u 3 none).inschrijfbaar (op 20) = true ∧ (u 3 (some 14)).inschrijfbaar (op 17) = false ∧ (u 3 (some 14)).inschrijfbaar (op 18) = true ∧ (u 2 none).inschrijfbaar (op 16) = false ∧ (u 2 none).inschrijfbaar (op 17) = true ∧ (u 2 (some 2)).inschrijfbaar (op 4) = false ∧ (u 2 (some 2)).inschrijfbaar (op 5) = true := by decide +kernel

/-- **Een vonnis dat vaststaat, kan meteen na de betekening het register in; een vonnis waartegen nog beroep loopt en dat niet uitvoerbaar bij voorraad is, nooit.** Is er een voorwaarde aan verbonden, dan weigert de bewaarder zonder notariële verklaring dat zij is vervuld (lid 3), ook als de uitspraak vaststaat. -/
theorem art3_301_gewijsde (d n : Dag) : let u : VervangendeUitspraak := { betekend := some (d + 1), inKrachtVanGewijsde := true }
    u.inschrijfbaar (d + 1) = true ∧ u.inschrijfbaar d = false ∧ { u with inKrachtVanGewijsde := false }.inschrijfbaar n = false ∧ { u with voorwaardeMetVerklaring := some false }.inschrijfbaar n = false ∧ { u with voorwaardeMetVerklaring := some true }.inschrijfbaar (d + 1) = true := by
  simp [VervangendeUitspraak.inschrijfbaar, Nat.not_succ_le_self]

/-! ## Verklaring voor recht, overdracht en arbiters (art. 3:302–3:305) -/

/-- Art. 3:302 en 3:303: een verklaring voor recht is voor wie onmiddellijk bij de rechtsverhouding is betrokken en er voldoende belang bij heeft. -/
@[artikel "3:302", artikel "3:303"]
def art3_302_verklaringVoorRecht (onmiddellijkBetrokken voldoendeBelang : Bool) : Bool := art3_303_komtToe onmiddellijkBetrokken voldoendeBelang

/-- **Wie er geen belang bij heeft, krijgt van de rechter niets**: geen veroordeling, geen machtiging, geen vervangende uitspraak en geen verklaring voor recht (art. 3:303). Met belang is alleen een betrokkene ontvankelijk voor de verklaring. -/
theorem art3_303_zonderBelang (v : Nakomingsvordering) (h : v.voldoendeBelang = false) (w : Weigering) (m : Vervangingsmiddel) (b : Bool) : v.uitspraken = [.afwijzing] ∧ w.kanWorden m b false = false ∧ art3_302_verklaringVoorRecht b false = false ∧
    w.kanWorden m false b = false ∧ art3_302_verklaringVoorRecht b true = b := by
  simp [Nakomingsvordering.uitspraken, art3_296_lid1_veroordeling, Nakomingsvordering.toewijsbaar, Weigering.kanWorden, art3_302_verklaringVoorRecht, art3_303_komtToe, h]

/-- Art. 3:304: kan een overdracht zo, met de genoemde personen als rechthebbende en als houder van de rechtsvordering daarna? De vordering "kan niet van het recht tot welks bescherming zij dient, worden gescheiden". -/
@[artikel "3:304"]
def art3_304_overdrachtMogelijk (rechtKomtBij vorderingKomtBij : String) : Bool := rechtKomtBij == vorderingKomtBij

/-- **Wie zijn huis verkoopt, kan de vordering om krakers eruit te zetten niet zelf houden, en ook niet los verkopen.** Zij gaat met de eigendom mee. -/
theorem art3_304_nietLos (koper : String) : art3_304_overdrachtMogelijk koper koper = true ∧ art3_304_overdrachtMogelijk "koper" "verkoper" = false ∧ art3_304_overdrachtMogelijk "verkoper" "koper" = false := ⟨by simp [art3_304_overdrachtMogelijk], by decide, by decide⟩

/-- Een bevoegdheid die deze titel aan de rechter geeft (art. 3:296 en 3:299 tot en met 3:302), met het geval waarin hij haar wil gebruiken. -/
@[artikel "3:305"]
inductive Rechtersbevoegdheid where
  | nakoming (v : Nakomingsvordering) (uitspraak : Nakomingsuitspraak)
  | vervanging (w : Weigering) (m : Vervangingsmiddel) (gevorderdDoorGerechtigde voldoendeBelang : Bool)
  | verklaringVoorRecht (onmiddellijkBetrokken voldoendeBelang : Bool)
  /-- Art. 3:299 lid 3: bij de machtiging de betaling van de kosten gelasten, op vertoon van de vermelde bescheiden (`art3_299_opVertoon`). -/
  | kostenOpVertoon (w : Weigering) (m : Vervangingsmiddel) (vermeld : List String) (gevorderdDoorGerechtigde voldoendeBelang : Bool)
  /-- Art. 3:300 lid 1, tweede zin: bij de aanwijzing van een vertegenwoordiger diens handeling aan zijn goedkeuring binden (`art3_300_vertegenwoordigd`). -/
  | goedkeuringVoorbehouden (w : Weigering) (gevorderdDoorGerechtigde voldoendeBelang : Bool)
  /-- Art. 3:301 lid 1 onder b: in een uitspraak in plaats van (een deel van) een akte een kortere of langere termijn dan veertien dagen bepalen (`VervangendeUitspraak.termijnBepaald`). `leveringRegistergoed`: de akte is bestemd tot levering van een registergoed. -/
  | termijnBepalen (w : Weigering) (m : Vervangingsmiddel) (leveringRegistergoed gevorderdDoorGerechtigde voldoendeBelang : Bool)
  deriving DecidableEq, Repr

/-- Art. 3:305: kan de rechter dit in dit geval? De bijkomende bevoegdheden heeft hij alleen als hij ook de uitspraak kan doen waar zij bij horen. -/
@[artikel "3:305", artikel "3:299" 3, artikel "3:300" 1, artikel "3:301" 1]
def Rechtersbevoegdheid.rechterKan : Rechtersbevoegdheid → Bool
  | .nakoming v u => v.uitspraken.contains u
  | .vervanging w m g b => w.kanWorden m g b
  | .verklaringVoorRecht o b => art3_302_verklaringVoorRecht o b
  | .kostenOpVertoon w m vermeld g b => [.machtigingZelfUitvoeren, .machtigingTenietdoen].contains m && !vermeld.isEmpty && w.kanWorden m g b
  | .goedkeuringVoorbehouden w g b => w.kanWorden .vertegenwoordiger g b
  | .termijnBepalen w m registergoed g b => registergoed && [.uitspraakInPlaatsVanAkte, .uitspraakInPlaatsVanDeelAkte].contains m && w.kanWorden m g b

/-- Art. 3:305: kan een arbiter dit ook? De bevoegdheden van de rechter "komen mede aan arbiters toe, tenzij partijen anders zijn overeengekomen". Het artikel maakt niemand arbiter: dat er een arbiter over dit geschil gaat, is invoer. -/
@[artikel "3:305"]
def Rechtersbevoegdheid.arbiterKan (b : Rechtersbevoegdheid) (arbiterInDitGeschil andersOvereengekomen : Bool) : Bool := arbiterInDitGeschil && !andersOvereengekomen && b.rechterKan

/-- **Een arbiter kan wat de rechter kan, en niet meer**: hij kan een verkoper vervangen die niet naar de notaris komt, tenzij partijen dat uitsloten. Zonder arbitrage heeft niemand die bevoegdheid buiten de rechter om. -/
theorem art3_305_arbiter (b : Rechtersbevoegdheid) (a : Bool) : b.arbiterKan true false = b.rechterKan ∧ b.arbiterKan true true = false ∧ b.arbiterKan false a = false ∧ (Rechtersbevoegdheid.vervanging (.gezamenlijkeAkte (some false)) .uitspraakInPlaatsVanAkte true true).arbiterKan true false = true ∧
    (Rechtersbevoegdheid.nakoming { verplicht := true, gevorderdDoorGerechtigde := true, voldoendeBelang := true } .veroordeling).arbiterKan true false = true ∧ (Rechtersbevoegdheid.verklaringVoorRecht true true).arbiterKan true false = true ∧ (Rechtersbevoegdheid.verklaringVoorRecht false true).arbiterKan true false = false := by
  refine ⟨by simp [Rechtersbevoegdheid.arbiterKan], by simp [Rechtersbevoegdheid.arbiterKan], by simp [Rechtersbevoegdheid.arbiterKan], by decide, by decide, by decide, by decide⟩

/-- **Een arbiter die de klant machtigt het dak zelf te laten maken, kan de aannemer meteen laten betalen op vertoon van de factuur** (art. 3:299 lid 3), als hij die stukken noemt. Hij kan ook de handeling van een vertegenwoordiger aan zijn goedkeuring binden (art. 3:300 lid 1), en bij de levering van een huis de termijn voor inschrijving
korter of langer maken (art. 3:301 lid 1 onder b). Zonder de uitspraak waar het bij hoort, kan dat niet. -/
theorem art3_305_bijkomend : let kan (b : Rechtersbevoegdheid) := b.arbiterKan true false; let akte := Weigering.gezamenlijkeAkte (some false)
    kan (.kostenOpVertoon .feitelijkeHandeling .machtigingZelfUitvoeren ["factuur"] true true) = true ∧ kan (.kostenOpVertoon .nalatenGeschonden .machtigingTenietdoen ["factuur"] true true) = true ∧ kan (.kostenOpVertoon .feitelijkeHandeling .machtigingZelfUitvoeren [] true true) = false ∧
    kan (.kostenOpVertoon .feitelijkeHandeling .machtigingZelfUitvoeren ["factuur"] false true) = false ∧ kan (.kostenOpVertoon (.rechtshandeling false) .vertegenwoordiger ["factuur"] true true) = false ∧
    kan (.goedkeuringVoorbehouden (.rechtshandeling false) true true) = true ∧ kan (.goedkeuringVoorbehouden (.rechtshandeling true) true true) = false ∧ kan (.goedkeuringVoorbehouden .feitelijkeHandeling true true) = false ∧
    kan (.termijnBepalen akte .uitspraakInPlaatsVanAkte true true true) = true ∧ kan (.termijnBepalen akte .uitspraakInPlaatsVanDeelAkte true true true) = true ∧ kan (.termijnBepalen akte .uitspraakInPlaatsVanAkte false true true) = false ∧ kan (.termijnBepalen akte .vertegenwoordiger true true true) = false ∧
    kan (.termijnBepalen akte .uitspraakInPlaatsVanAkte true true false) = false := by decide

end Wetgeving.BurgerlijkWetboek
