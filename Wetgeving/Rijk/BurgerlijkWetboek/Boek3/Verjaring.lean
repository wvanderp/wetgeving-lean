import Basis.Kalender
import Basis.Verwijzing

/-!
# Burgerlijk Wetboek Boek 3, titel 11: verjaring van rechtsvorderingen (art. 3:306–3:325)

Bron: BWBR0005291, toestand 1 juli 2025 (`BWBR0005291_2025-07-01_0.xml`).
<https://wetten.overheid.nl/BWBR0005291/2025-07-01>

Voor andere boeken en regelingen:
* `Verjaringstermijn` is één termijn in jaren, `Vordering` geeft per soort vordering haar termijnen, en `Vordering.laatsteDag` de laatste dag waarop zij nog niet is verjaard.
* `verjaringMet` rekent daarna stuiting (art. 3:316–3:319) en verlenging (art. 3:320 en 3:321) door. Het werkt met elke einddag, dus ook voor een termijn uit een ander boek.

Een termijn die "met de aanvang van de dag, volgende op" dag `d` begint en vijf jaar duurt, loopt tot en met dezelfde datum vijf jaar later. De Algemene termijnenwet verlengt termijnen in jaren niet (art. 4 onder a van die wet).
Art. 3:326 staat bij `Schakelbepaling` in `Goederen.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater maandenLater)

/-! ## Eén termijn -/

/-- Een verjaringstermijn van een aantal jaren. -/
structure Verjaringstermijn where
  /-- De dag waarop het feit zich voordeed; de termijn begint de dag erna. -/
  feit : Dag
  jaren : Nat
  /-- De tekst laat de termijn beginnen met de aanvang van de dag van het feit zelf (art. 3:310b en 3:310d). -/
  dagZelfTeltMee : Bool := false
  deriving DecidableEq, Repr

/-- De laatste dag van de termijn. -/
def Verjaringstermijn.laatsteDag (t : Verjaringstermijn) : Dag := jarenLater t.feit t.jaren - (if t.dagZelfTeltMee then 1 else 0)

/-- Van twee termijnen telt de eerste die afloopt; `none` is een termijn die (nog) niet loopt. -/
def eerste : Option Dag → Option Dag → Option Dag
  | some a, some b => some (min a b)
  | some a, none | none, some a => some a
  | none, none => none

/-- De eerste termijn die afloopt, van een korte (die pas loopt bij bekendheid) en een lange. -/
def eersteTermijn (kort lang : Option Verjaringstermijn) : Option Dag := eerste (kort.map (·.laatsteDag)) (lang.map (·.laatsteDag))

/-! ## Termijnen per vordering (art. 3:306–3:315) -/

/-- De rechtsvorderingen waarvoor titel 11 een termijn geeft, met de dagen die daarvoor tellen. `bekend`: de dag waarop de eiser alles wist wat het artikel noemt; `none` zolang hij dat niet weet. -/
@[artikel "3:306", artikel "3:307" 1, artikel "3:307" 2, artikel "3:308", artikel "3:309", artikel "3:310" 1, artikel "3:310" 2, artikel "3:310" 5, artikel "3:310a" 1, artikel "3:310b" 1, artikel "3:310c" 1, artikel "3:310d",
  artikel "3:311" 1, artikel "3:311" 2, artikel "3:313", artikel "3:314" 1, artikel "3:314" 2, artikel "3:315"]
inductive Vordering where
  /-- Art. 3:306 met 3:313 en 3:314 lid 1: geen eigen termijn. `vanaf`: de dag waarop nakoming of opheffing kon worden gevorderd. -/
  | algemeen (vanaf : Dag)
  /-- Art. 3:307 lid 1: een geven of doen uit overeenkomst. -/
  | nakomingOvereenkomst (opeisbaar : Dag)
  /-- Art. 3:307 lid 2: nakoming na onbepaalde tijd, zoals een lening zonder einddatum. `opgeeistTegen`: de dag waartegen is opgeëist; `vroegstMogelijk`: de dag waartegen dat op zijn vroegst kon. -/
  | naOnbepaaldeTijd (opgeeistTegen : Option Dag) (vroegstMogelijk : Dag)
  /-- Art. 3:308: rente, huur, pacht, dividend en wat verder per jaar of korter wordt betaald. -/
  | periodiek (opeisbaar : Dag)
  /-- Art. 3:309. -/
  | onverschuldigdeBetaling (bekend : Option Dag) (ontstaan : Dag)
  /-- Art. 3:310 lid 1: schadevergoeding of een bedongen boete. -/
  | schade (bekend : Option Dag) (gebeurtenis : Dag)
  /-- Art. 3:310 lid 2 en 3: verontreiniging, een gevaarlijke stof (art. 6:175) of bodembeweging (art. 6:177). `gebeurtenis`: bij een voortdurend feit de dag waarop het ophield, bij een reeks het laatste feit. -/
  | milieuschade (bekend : Option Dag) (gebeurtenis : Dag)
  /-- Art. 3:310 lid 5: letsel of overlijden. `meerderjarigOp`: bij een benadeelde die minderjarig was toen hij het wist. -/
  | letselschade (bekend : Option Dag) (meerderjarigOp : Option Dag)
  /-- Art. 3:310a: een EER-staat eist een cultuurgoed op. `beschermdeCollectie`: lid 2, openbare collecties en beschermde kerkelijke goederen. -/
  | cultuurgoedEER (bekend : Option Dag) (buitenGebracht : Dag) (beschermdeCollectie : Bool)
  /-- Art. 3:310b lid 1: de eigenaar eist een cultuurgoed op dat de Erfgoedwet beschermt. -/
  | cultuurgoedErfgoedwet (bekend : Option Dag) (anderBezitter : Dag)
  /-- Art. 3:310c: teruggave op grond van art. 6.7 Erfgoedwet (het Unesco-verdrag van 1970). -/
  | cultuurgoedVerdrag (bekend : Option Dag) (buitenGebracht : Dag) (beschermdeCollectie : Bool)
  /-- Art. 3:310d. -/
  | bedrijfsgeheim (bekend : Option Dag) (inbreukBegonnen : Dag)
  /-- Art. 3:311 lid 1: ontbinding wegens een tekortkoming, of herstel daarvan. -/
  | ontbindingOfHerstel (bekend : Option Dag) (tekortkoming : Dag)
  /-- Art. 3:311 lid 2: ongedaanmaking na ontbinding (art. 6:271). -/
  | ongedaanmaking (ontbonden : Dag)
  /-- Art. 3:314 lid 2 met 3:306: beëindiging van het bezit van een niet-rechthebbende. -/
  | beeindigingBezit (niethebbendeBezitter : Dag)
  /-- Art. 3:315 met 3:306: opeising van een nalatenschap. -/
  | nalatenschap (overlijden : Dag)
  deriving DecidableEq, Repr

/-- De korte termijn van een vordering, die meestal pas bij bekendheid begint. -/
@[artikel "3:307" 1, artikel "3:307" 2, artikel "3:308", artikel "3:309", artikel "3:310" 1, artikel "3:310" 5, artikel "3:310a" 1, artikel "3:310b" 1, artikel "3:310c" 1, artikel "3:310d", artikel "3:311" 1, artikel "3:311" 2]
def Vordering.korteTermijn : Vordering → Option Verjaringstermijn
  | .algemeen _ | .beeindigingBezit _ | .nalatenschap _ => none
  | .nakomingOvereenkomst d | .periodiek d | .ongedaanmaking d => some { feit := d, jaren := 5 }
  | .naOnbepaaldeTijd d _ | .onverschuldigdeBetaling d _ | .schade d _ | .milieuschade d _ | .cultuurgoedVerdrag d _ _ | .bedrijfsgeheim d _ | .ontbindingOfHerstel d _ => d.map ({ feit := ·, jaren := 5 })
  | .letselschade d m => d.map fun d => { feit := m.elim d (max d), jaren := 5 }
  | .cultuurgoedEER d _ _ => d.map ({ feit := ·, jaren := 3 })
  | .cultuurgoedErfgoedwet d _ => d.map ({ feit := ·, jaren := 5, dagZelfTeltMee := true })

/-- De lange termijn ("in ieder geval"), die niet op bekendheid wacht. Art. 3:307 lid 1, 3:308 en 3:311 lid 2 hebben er geen nodig; letselschade heeft er bewust geen. -/
@[artikel "3:306", artikel "3:307" 2, artikel "3:309", artikel "3:310" 1, artikel "3:310" 2, artikel "3:310" 3, artikel "3:310a" 1, artikel "3:310a" 2, artikel "3:310b" 1, artikel "3:310c" 1, artikel "3:310c" 2, artikel "3:310d",
  artikel "3:311" 1, artikel "3:313", artikel "3:314" 1, artikel "3:314" 2, artikel "3:315"]
def Vordering.langeTermijn : Vordering → Option Verjaringstermijn
  | .algemeen d | .beeindigingBezit d | .nalatenschap d | .naOnbepaaldeTijd _ d | .onverschuldigdeBetaling _ d | .schade _ d | .ontbindingOfHerstel _ d => some { feit := d, jaren := 20 }
  | .milieuschade _ d => some { feit := d, jaren := 30 }
  | .cultuurgoedEER _ d beschermd | .cultuurgoedVerdrag _ d beschermd => some { feit := d, jaren := if beschermd then 75 else 30 }
  | .cultuurgoedErfgoedwet _ d => some { feit := d, jaren := 30, dagZelfTeltMee := true }
  | .bedrijfsgeheim _ d => some { feit := d, jaren := 20, dagZelfTeltMee := true }
  | .nakomingOvereenkomst _ | .periodiek _ | .ongedaanmaking _ | .letselschade _ _ => none

/-- De laatste dag waarop de vordering zonder stuiting of verlenging nog niet is verjaard; `none`: er loopt (nog) geen termijn. -/
@[artikel "3:306", artikel "3:307" 1, artikel "3:308", artikel "3:309", artikel "3:310" 1]
def Vordering.laatsteDag (v : Vordering) : Option Dag := eersteTermijn v.korteTermijn v.langeTermijn

/-- Het aantal jaren dat voor een nieuwe termijn na stuiting telt (art. 3:319 lid 2). Leeskeuze: bij een korte en een lange termijn is de korte "de oorspronkelijke"; door het maximum van vijf jaar maakt dat alleen bij art. 3:310a uit. -/
def Vordering.duur : Vordering → Nat
  | .cultuurgoedEER .. => 3
  | .algemeen _ | .beeindigingBezit _ | .nalatenschap _ => 20
  | _ => 5

/-- **Wie niet weet wie hem schade deed, verliest zijn vordering toch na twintig jaar; bij letsel nooit.** -/
theorem art3_310_onbekend (d : Dag) (m : Option Dag) : (Vordering.schade none d).laatsteDag = some (jarenLater d 20) ∧ (Vordering.letselschade none m).laatsteDag = none := ⟨rfl, rfl⟩

/-- **Een kind dat letsel opliep, houdt tijd tot vijf jaar na zijn meerderjarigheid; bij gewone schade loopt de termijn door.** Bekend op 1 juni 2010, meerderjarig op 1 maart 2022. -/
theorem art3_310_lid5_kind :
    ((Vordering.letselschade (some (Datum.nr ⟨2010, 6, 1⟩)) (some (Datum.nr ⟨2022, 3, 1⟩))).laatsteDag.map Kalender.datumVan) = some ⟨2027, 3, 1⟩ ∧
      ((Vordering.schade (some (Datum.nr ⟨2010, 6, 1⟩)) (Datum.nr ⟨2010, 6, 1⟩)).laatsteDag.map Kalender.datumVan) = some ⟨2015, 6, 1⟩ := by decide +kernel

/-- **Een lening zonder einddatum verjaart twintig jaar na de eerst mogelijke opeising, ook als nooit is opgeëist.** Laat opeisen verlengt dat niet: wie op de laatste dag van het twintigste jaar opeist, krijgt geen vijf jaar extra. -/
theorem art3_307_lid2_lening (d : Dag) : (Vordering.naOnbepaaldeTijd none d).laatsteDag = some (jarenLater d 20) ∧
    (Vordering.naOnbepaaldeTijd (some (Datum.nr ⟨2023, 12, 31⟩)) (Datum.nr ⟨2004, 1, 1⟩)).laatsteDag = some (Datum.nr ⟨2024, 1, 1⟩) := ⟨rfl, by decide +kernel⟩

/-- **Bij twee bijna gelijke artikelen over cultuurgoederen scheelt één dag.** Art. 3:310c begint op "de dag volgende op die waarop", art. 3:310b op "de dag waarop". -/
theorem art3_310b_eenDag : (Vordering.cultuurgoedErfgoedwet (some (Datum.nr ⟨2024, 2, 9⟩)) (Datum.nr ⟨2024, 1, 1⟩)).laatsteDag = some (Datum.nr ⟨2029, 2, 8⟩) ∧
    (Vordering.cultuurgoedVerdrag (some (Datum.nr ⟨2024, 2, 9⟩)) (Datum.nr ⟨2024, 1, 1⟩) false).laatsteDag = some (Datum.nr ⟨2029, 2, 9⟩) := by decide +kernel

/-- Art. 3:310 lid 3: wanneer de gebeurtenis van lid 2 telt. -/
@[artikel "3:310" 3]
inductive Schadegebeurtenis where
  | plotseling (dag : Dag)
  /-- `opgehouden`: `none` zolang het feit duurt. -/
  | voortdurend (opgehouden : Option Dag)
  /-- Opeenvolgende feiten met dezelfde oorzaak. -/
  | reeks (laatste : Dag)
  /-- Lid 2, slot (sinds 1 mei 2024): bodembeweging door de gaswinning uit het Groningenveld; `laatste`: de laatste beweging die de winning veroorzaakte. Leeskeuze: ook als juist die beweging dit huis niet raakte. -/
  | groningenveld (laatste : Dag)
  deriving DecidableEq, Repr

@[artikel "3:310" 3]
def Schadegebeurtenis.vanaf : Schadegebeurtenis → Option Dag
  | .plotseling d | .reeks d | .groningenveld d => some d
  | .voortdurend d => d

/-- Art. 3:310 lid 1–3: de laatste dag van de vordering wegens milieuschade. De vijf jaar lopen vanaf bekendheid, ook als het feit nog voortduurt; de dertig jaar vanaf de gebeurtenis van lid 3. -/
@[artikel "3:310" 2, artikel "3:310" 3]
def Schadegebeurtenis.laatsteDag (g : Schadegebeurtenis) (bekend : Option Dag) : Option Dag :=
  eersteTermijn (bekend.map ({ feit := ·, jaren := 5 })) (g.vanaf.map ({ feit := ·, jaren := 30 }))

/-- Zodra de gebeurtenis voorbij is, is dit de termijn van `Vordering.milieuschade`. -/
theorem Schadegebeurtenis.laatsteDag_milieuschade (g : Schadegebeurtenis) (b : Option Dag) (d : Dag) (h : g.vanaf = some d) : g.laatsteDag b = (Vordering.milieuschade b d).laatsteDag := by
  simp [Schadegebeurtenis.laatsteDag, h, Vordering.laatsteDag, Vordering.korteTermijn, Vordering.langeTermijn]

/-- **Schade door een beving in Groningen verjaart dertig jaar na de laatste beving, niet na de beving die haar veroorzaakte.** Een beving van 16 augustus 2012, en als voorbeeld een laatste op 1 juni 2030: tot en met 2060 in plaats van 2042. -/
theorem art3_310_lid2_groningen :
    (Schadegebeurtenis.plotseling (Datum.nr ⟨2012, 8, 16⟩)).laatsteDag none = some (Datum.nr ⟨2042, 8, 16⟩) ∧
      (Schadegebeurtenis.groningenveld (Datum.nr ⟨2030, 6, 1⟩)).laatsteDag none = some (Datum.nr ⟨2060, 6, 1⟩) := by decide +kernel

/-- **Voor wie zijn schade en de veroorzaker kent, helpt dat niet**: na hoogstens vijf jaar is hij te laat, ook in Groningen en ook als de bodem nog beweegt. -/
theorem art3_310_lid2_bekend (g : Schadegebeurtenis) (b : Dag) : ∃ e, g.laatsteDag (some b) = some e ∧ e ≤ jarenLater b 5 := by
  unfold Schadegebeurtenis.laatsteDag eersteTermijn
  cases g.vanaf with
  | none => exact ⟨_, rfl, by simp [Verjaringstermijn.laatsteDag]⟩
  | some d => exact ⟨_, rfl, by simp only [Verjaringstermijn.laatsteDag]; exact Nat.min_le_left _ _⟩

/-- Art. 3:310 lid 4: is de schade veroorzaakt door een strafbaar feit, dan verjaart de vordering tegen de dader niet zolang de strafvervolging nog kan. `strafTot`: de laatste dag van het recht tot strafvordering, `none` als dat niet
verjaart; na de dood van de dader geldt de gewone termijn. `VerjaringStrafbaarFeit.lean` haalt die dag uit het Wetboek van Strafrecht. -/
@[artikel "3:310" 4]
def art3_310_lid4_laatsteDag (gewoon : Option Dag) (strafTot : Option Dag) (daderOverleden : Bool) : Option Dag :=
  if daderOverleden then gewoon else match gewoon, strafTot with
  | some g, some s => some (max g s)
  | _, _ => none

/-- Art. 3:310b lid 2: de vordering van de eigenaar verjaart niet voordat die van de Staat bij een buitenlandse rechter is verjaard. -/
@[artikel "3:310b" 2]
def art3_310b_lid2_laatsteDag (eigen vorderingStaatTot : Dag) : Dag := max eigen vorderingStaatTot

vereist RichtlijnCultuurgoederen art "2" voor Vordering.cultuurgoedEER omdat "art. 3:310a: cultuurgoed en openbare collectie"
vereist Erfgoedwet art "4.22" lid 2 voor Vordering.cultuurgoedErfgoedwet omdat "art. 3:310b: de inventarislijst"
vereist Erfgoedwet art "6.7" voor Vordering.cultuurgoedVerdrag omdat "art. 3:310c: de vordering tot teruggave"
vereist WetBeschermingBedrijfsgeheimen art "5" voor Vordering.bedrijfsgeheim omdat "art. 3:310d: de vorderingen van de houder"

/-- Art. 3:312: nevenvorderingen (schade wegens een tekortkoming, rente, vruchten) verjaren niet later dan de hoofdvordering, of dan die tot herstel als herstel kan. -/
@[artikel "3:312"]
def art3_312_laatsteDag (neven hoofd : Dag) : Dag := min neven hoofd

/-! ## Stuiten (art. 3:316–3:319) -/

/-- Hoe een ingestelde eis is afgelopen (art. 3:316 lid 2 en 4). -/
@[artikel "3:316" 2, artikel "3:316" 4]
inductive Eisafloop where
  | looptNog
  | toegewezen
  /-- Lid 2: niet toegewezen, maar een nieuwe eis leidde alsnog tot toewijzing. -/
  | nieuweEisToegewezen (gedingGeeindigd nieuweEis : Dag)
  /-- Lid 4: het scheidsgerecht of de rechter verklaarde zich onbevoegd om een van de genoemde redenen; de dag van de uitspraak die in kracht van gewijsde ging. -/
  | onbevoegd (uitspraak : Dag)
  /-- Afgewezen, niet-ontvankelijk of ingetrokken. -/
  | mislukt
  deriving DecidableEq, Repr

/-- Wat de schuldeiser of schuldenaar kan doen om de verjaring te stuiten. -/
@[artikel "3:316" 1, artikel "3:316" 3, artikel "3:317" 1, artikel "3:317" 2, artikel "3:318"]
inductive Stuitingshandeling where
  /-- Art. 3:316 lid 1. -/
  | eis (afloop : Eisafloop)
  /-- Art. 3:316 lid 1: een andere daad van rechtsvervolging in de vereiste vorm, zoals een beslag. Lid 2: ingetrokken telt niet. -/
  | rechtsvervolging (inVereisteVorm ingetrokken : Bool)
  /-- Art. 3:316 lid 3: om bindend advies vragen, met spoedige mededeling; `uitgebracht`: de dag van het advies. Zonder advies telt de afloop als bij een eis. -/
  | bindendAdvies (spoedigMeegedeeld : Bool) (uitgebracht : Option Dag) (andersAfloop : Eisafloop)
  /-- Art. 3:317: een schriftelijke aanmaning. `gevolgdOp`: de dag van een daad van art. 3:316 daarna. -/
  | aanmaning (schriftelijk : Bool) (gevolgdOp : Option Dag)
  /-- Art. 3:317 lid 1: een schriftelijke mededeling waarin de schuldeiser zich ondubbelzinnig zijn recht voorbehoudt. -/
  | voorbehoud (schriftelijk ondubbelzinnig : Bool)
  /-- Art. 3:318: erkenning door de schuldenaar, in welke vorm ook. -/
  | erkenning
  deriving DecidableEq, Repr

/-- De uitkomst van een stuitingspoging. -/
inductive Stuitingsgevolg where
  /-- Geen stuiting. -/
  | geen
  /-- Een nieuwe termijn, die begint op de dag na deze (art. 3:319). -/
  | nieuweTermijn (vanaf : Dag)
  /-- Er loopt geen termijn: de eis loopt nog of is toegewezen. Daarna geldt art. 3:324. -/
  | geenTermijn
  deriving DecidableEq, Repr

/-- Art. 3:316 lid 2 en 4 en 3:319 lid 3: het gevolg van een eis naar zijn afloop. Bij lid 2 moet de nieuwe eis binnen zes maanden na het einde van het geding zijn ingesteld. -/
@[artikel "3:316" 1, artikel "3:316" 2, artikel "3:316" 4, artikel "3:319" 1, artikel "3:319" 3]
def Eisafloop.gevolg : Eisafloop → Stuitingsgevolg
  | .looptNog | .toegewezen => .geenTermijn
  | .nieuweEisToegewezen geeindigd nieuw => if nieuw ≤ maandenLater geeindigd 6 then .geenTermijn else .geen
  | .onbevoegd d => .nieuweTermijn d
  | .mislukt => .geen

/-- Art. 3:316–3:319 lid 1: het gevolg van een stuitingshandeling op dag `op`. `nakoming`: het gaat om nakoming van een verbintenis; bij andere vorderingen volstaat een aanmaning alleen als binnen zes maanden een daad van art. 3:316 volgt, en
een voorbehoud nooit (art. 3:317). -/
@[artikel "3:316" 1, artikel "3:316" 2, artikel "3:316" 3, artikel "3:317" 1, artikel "3:317" 2, artikel "3:318", artikel "3:319" 1]
def Stuitingshandeling.gevolg (s : Stuitingshandeling) (nakoming : Bool) (op : Dag) : Stuitingsgevolg := match s with
  | .eis a => a.gevolg
  | .rechtsvervolging vorm ingetrokken => if vorm && !ingetrokken then .nieuweTermijn op else .geen
  | .bindendAdvies meegedeeld advies anders => if !meegedeeld then .geen else match advies with
    | some d => .nieuweTermijn d
    | none => anders.gevolg
  | .aanmaning schriftelijk gevolgd => if schriftelijk && (nakoming || gevolgd.any fun d => decide (op ≤ d) && decide (d ≤ maandenLater op 6)) then .nieuweTermijn op else .geen
  | .voorbehoud schriftelijk ondubbelzinnig => if schriftelijk && ondubbelzinnig && nakoming then .nieuweTermijn op else .geen
  | .erkenning => .nieuweTermijn op

/-- **Een eis die wordt afgewezen, stuit slechter dan een brief.** Dagvaarden en verliezen, bijvoorbeeld op een vormfout, stuit niet zonder nieuwe eis binnen zes maanden; een aanmaning per brief stuit de nakomingsvordering altijd. -/
theorem art3_316_briefOfEis (d : Dag) : (Stuitingshandeling.eis .mislukt).gevolg true d = .geen ∧ (Stuitingshandeling.aanmaning true none).gevolg true d = .nieuweTermijn d := ⟨rfl, rfl⟩

/-- **Een voorbehoud per brief helpt niet bij een eigendomsvordering.** Tegen een bezitter moet een aanmaning binnen zes maanden door een echte daad van rechtsvervolging worden gevolgd. -/
theorem art3_317_revindicatie (s o : Bool) (d : Dag) : (Stuitingshandeling.voorbehoud s o).gevolg false d = .geen ∧ (Stuitingshandeling.aanmaning true none).gevolg false d = .geen := by
  simp [Stuitingshandeling.gevolg]

/-! ## Verlengen (art. 3:320 en 3:321) -/

/-- De verhoudingen die de verjaring verlengen (art. 3:321 lid 1). -/
@[artikel "3:321" 1]
inductive Verlengingsgrond where
  /-- a en g: echtgenoten die niet van tafel en bed zijn gescheiden, en geregistreerde partners. -/
  | echtgenotenOfPartners
  /-- b -/
  | wettelijkeVertegenwoordiger
  /-- c: voor vorderingen over het bewind. -/
  | bewindvoerder
  /-- d -/
  | rechtspersoonEnBestuurder
  /-- e -/
  | beneficiairAanvaardeNalatenschap
  /-- f: de schuldenaar verbergt opzettelijk de schuld of haar opeisbaarheid. -/
  | verborgenSchuld
  /-- Art. 2:19a lid 8 en 2:23c lid 2: de rechtspersoon bestaat tijdelijk niet. -/
  | tijdelijkNietBestaandeRechtspersoon
  /-- Art. 6:193t lid 1: overleg buiten de rechter om over kartelschade, tussen de partijen die eraan deelnemen. -/
  | buitengerechtelijkOverleg
  deriving DecidableEq, Repr

/-- Een verlengingsgrond in de tijd. -/
@[artikel "3:320", artikel "3:321" 1, artikel "3:321" 2]
structure Verlenging where
  grond : Verlengingsgrond
  van : Dag
  /-- De laatste dag waarop de verhouding bestond. -/
  tot : Option Dag := none
  /-- Lid 2: de dag waarop de eindrekening van de vertegenwoordiger of bewindvoerder is gesloten. -/
  eindrekening : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 3:321 lid 2: bij een vertegenwoordiger en een bewindvoerder duurt de grond tot de eindrekening is gesloten. -/
@[artikel "3:321" 2]
def Verlenging.einde (v : Verlenging) : Option Dag := match v.grond with
  | .wettelijkeVertegenwoordiger | .bewindvoerder => v.tot.bind fun t => v.eindrekening.map (max t)
  | _ => v.tot

/-- Art. 3:320 voor een tijdvak van `van` tot `einde` (`none`: het duurt nog). Zou de termijn `e` aflopen tijdens het tijdvak of binnen zes maanden na het einde ervan, dan loopt zij door tot zes maanden na het einde. Dit geldt voor elk tijdvak dat een verlengingsgrond vormt, ook als een andere bepaling het aanwijst (zoals art. 7:761 lid 3, dat zelf alleen een termijn verlengt die tijdens het tijdvak zou aflopen); art. 3:321 telt alleen de gronden van die titel op. `none`: het tijdvak duurt nog, dus er is nog geen einde. -/
@[artikel "3:320", simp]
def verlengTijdvak (van : Dag) (einde : Option Dag) (e : Dag) : Option Dag := match einde with
  | none => if van ≤ e then none else some e
  | some t => if van ≤ e then some (max e (maandenLater t 6)) else some e

/-- Art. 3:320 voor een verlengingsgrond van art. 3:321: het tijdvak van de grond, zie `verlengTijdvak`. -/
@[artikel "3:320"]
def Verlenging.verleng (v : Verlenging) (e : Dag) : Option Dag := verlengTijdvak v.van v.einde e

/-- Verlenging maakt een termijn nooit korter. -/
theorem Verlenging.verleng_nietKorter (v : Verlenging) (e f : Dag) (h : v.verleng e = some f) : e ≤ f := by
  unfold verleng verlengTijdvak at h
  repeat' split at h
  all_goals first | cases h | skip
  all_goals first | exact Nat.le_max_left _ _ | exact Nat.le_refl _

def verlengMet (vs : List Verlenging) (e : Dag) : Option Dag := vs.foldl (fun uit v => uit.bind v.verleng) (some e)

theorem verlengMet_nietKorter (vs : List Verlenging) (e f : Dag) (h : verlengMet vs e = some f) : e ≤ f := by
  have aux : ∀ (vs : List Verlenging) (o : Option Dag) (f : Dag), vs.foldl (fun uit v => uit.bind v.verleng) o = some f → ∃ e, o = some e ∧ e ≤ f := by
    intro vs
    induction vs with
    | nil => intro o f h; exact ⟨f, h, Nat.le_refl _⟩
    | cons v t ih =>
      intro o f h
      obtain ⟨m, hm, hmf⟩ := ih _ _ h
      cases o with
      | none => cases hm
      | some e => exact ⟨e, rfl, Nat.le_trans (v.verleng_nietKorter e m hm) hmf⟩
  obtain ⟨e', he, hf⟩ := aux vs (some e) f h
  cases he; exact hf

/-- **Een huwelijk verlengt niet jaar voor jaar, het geeft alleen een half jaar na afloop.** Voorbeeld: 40 jaar getrouwd en gescheiden op 1 maart 2024, dan verjaart een vordering uit 1990 op 1 september 2024. Liep de termijn van een
latere vordering pas in 2027 af, dan verandert er niets. -/
theorem art3_320_scheiding :
    let huwelijk : Verlenging := { grond := .echtgenotenOfPartners, van := Datum.nr ⟨1984, 3, 1⟩, tot := some (Datum.nr ⟨2024, 3, 1⟩) }
    huwelijk.verleng (Datum.nr ⟨1995, 1, 1⟩) = some (Datum.nr ⟨2024, 9, 1⟩) ∧ huwelijk.verleng (Datum.nr ⟨2027, 1, 1⟩) = some (Datum.nr ⟨2027, 1, 1⟩) := by decide +kernel

/-! ## Alles samen (art. 3:319 en 3:320) -/

/-- Een stuiting op een dag. -/
structure Stuiting where
  op : Dag
  gevolg : Stuitingsgevolg
  deriving DecidableEq, Repr

/-- Eén stuiting verwerken. Te laat stuiten helpt niet; een geldige stuiting geeft een nieuwe termijn van ten hoogste vijf jaar (art. 3:319 lid 2), die nooit eerder afloopt dan de oude. -/
@[artikel "3:319" 1, artikel "3:319" 2, artikel "3:319" 3]
def Stuiting.verwerk (duur : Nat) (vs : List Verlenging) (einde : Option Dag) (s : Stuiting) : Option Dag := match einde with
  | none => none
  | some e => if s.op ≤ e then match s.gevolg with
      | .geen => some e
      | .geenTermijn => none
      | .nieuweTermijn v => (verlengMet vs (jarenLater v (min duur 5))).map (max e)
    else some e

/-- **De laatste dag waarop een vordering niet is verjaard, met stuiting en verlenging.** `basis` is het gewone einde (zoals `Vordering.laatsteDag`), `duur` de lengte van de termijn. Stuitingen en gronden staan op volgorde. `none`: zij is
niet verjaard en er loopt geen termijn die afloopt. -/
@[artikel "3:319" 1, artikel "3:319" 2, artikel "3:320"]
def verjaringMet (basis : Dag) (duur : Nat) (stuitingen : List Stuiting) (verlengingen : List Verlenging := []) : Option Dag :=
  stuitingen.foldl (Stuiting.verwerk duur verlengingen) (verlengMet verlengingen basis)

/-- Is de vordering op dag `op` verjaard? -/
def isVerjaard (laatste : Option Dag) (op : Dag) : Bool := laatste.any (· < op)

/-- **Stuiten is nooit nadelig** (art. 3:319 lid 2, laatste zin): geen stuiting laat de verjaring eerder intreden. -/
theorem verjaringMet_nietKorter (basis : Dag) (duur : Nat) (ss : List Stuiting) (vs : List Verlenging) (f : Dag) (h : verjaringMet basis duur ss vs = some f) : basis ≤ f := by
  have aux : ∀ (ss : List Stuiting) (o : Option Dag) (f : Dag), ss.foldl (Stuiting.verwerk duur vs) o = some f → ∃ e, o = some e ∧ e ≤ f := by
    intro ss
    induction ss with
    | nil => intro o f h; exact ⟨f, h, Nat.le_refl _⟩
    | cons s t ih =>
      intro o f h
      obtain ⟨m, hm, hmf⟩ := ih _ _ h
      cases o with
      | none => cases hm
      | some e =>
        refine ⟨e, rfl, Nat.le_trans ?_ hmf⟩
        simp only [Stuiting.verwerk] at hm
        split at hm
        · split at hm
          · cases hm; exact Nat.le_refl _
          · cases hm
          · simp only [Option.map_eq_some_iff] at hm
            obtain ⟨a, _, rfl⟩ := hm
            exact Nat.le_max_left _ _
        · cases hm; exact Nat.le_refl _
  obtain ⟨e, he, hf⟩ := aux ss _ f h
  exact Nat.le_trans (verlengMet_nietKorter vs basis e he) hf

/-- **Een termijn van twintig jaar wordt door een stuiting in het begin niet langer.** Stuiting in 2010 van een termijn tot 2024 geeft maar vijf jaar vanaf 2010, en die is dan allang om. Wie in 2023 stuit, wint wel tijd. -/
theorem art3_319_vroegStuiten :
    let vanaf := Datum.nr ⟨2004, 1, 1⟩
    let stuit (d : Datum) : Option Dag := verjaringMet (jarenLater vanaf 20) 20 [⟨d.nr, .nieuweTermijn d.nr⟩]
    stuit ⟨2010, 1, 1⟩ = some (Datum.nr ⟨2024, 1, 1⟩) ∧ stuit ⟨2023, 1, 1⟩ = some (Datum.nr ⟨2028, 1, 1⟩) := by decide +kernel

/-! ## Gevolgen (art. 3:322 en 3:323) -/

/-- Art. 3:322 lid 1: de rechter past verjaring niet uit zichzelf toe. Lid 2 en 3: wie haar kan inroepen, kan er afstand van doen, maar pas nadat zij is voltooid. -/
@[artikel "3:322" 1, artikel "3:322" 2, artikel "3:322" 3]
def art3_322_afgewezen (verjaard ingeroepen : Bool) (afstandOp : Option Dag) (voltooidOp : Dag) : Bool := verjaard && ingeroepen && !afstandOp.any (voltooidOp ≤ ·)

/-- **"Ik zal mij nooit op verjaring beroepen" bindt niet als het vooraf is gezegd.** -/
theorem art3_322_vooraf (a v : Dag) (h : a < v) : art3_322_afgewezen true true (some a) v = true := by simp [art3_322_afgewezen, Nat.not_le.2 h]

/-- Art. 3:323 lid 1 en 2: na verjaring van de vordering tot nakoming vallen pand en hypotheek weg. Een vuistpand (een zaak of toonder- of orderpapier in de macht van de pandhouder of een derde) kan nog wel worden uitgewonnen. -/
@[artikel "3:323" 1, artikel "3:323" 2]
def art3_323_zekerheidUitwinbaar (vorderingVerjaard roerendOfToonder inMachtPandhouder : Bool) : Bool := !vorderingVerjaard || (roerendOfToonder && inMachtPandhouder)

/-- Art. 3:323 lid 3: een vordering met hypotheek verjaart niet voordat twintig jaar na het verbinden van de hypotheek om zijn. -/
@[artikel "3:323" 3]
def art3_323_lid3_laatsteDag (gewoon hypotheekVerbonden : Dag) : Dag := max gewoon (jarenLater hypotheekVerbonden 20)

/-! ## Een uitspraak ten uitvoer leggen (art. 3:324 en 3:325) -/

/-- De verjaring van de bevoegdheid om een uitspraak ten uitvoer te leggen. -/
@[artikel "3:324" 1, artikel "3:324" 2, artikel "3:324" 3, artikel "3:324" 4]
structure Tenuitvoerlegging where
  uitspraak : Dag
  /-- Lid 1: de dag waarop vereisten zijn vervuld die niet van de winnaar afhangen. -/
  vereistenVervuld : Option Dag := none
  /-- Lid 2: het einde van een geding over een rechtsmiddel of eis die voor de voltooiing is ingesteld. -/
  aantastingGeeindigd : Option Dag := none
  /-- Lid 3: te betalen per jaar of kortere termijn. -/
  periodiek : Bool := false
  /-- Lid 4: bij rente, boete, dwangsom of een andere bijkomende veroordeling de laatste dag van de hoofdveroordeling. -/
  hoofdveroordelingTot : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 3:324: de laatste dag zonder stuiting of verlenging: twintig jaar, bij periodieke betalingen vijf. -/
@[artikel "3:324" 1, artikel "3:324" 2, artikel "3:324" 3, artikel "3:324" 4]
def Tenuitvoerlegging.laatsteDag (t : Tenuitvoerlegging) : Dag :=
  let begin_ := t.aantastingGeeindigd.getD (t.vereistenVervuld.getD t.uitspraak)
  let einde := jarenLater begin_ (if t.periodiek then 5 else 20)
  t.hoofdveroordelingTot.elim einde (min einde)

/-- Wat de verjaring van art. 3:324 stuit (art. 3:325 lid 2). -/
@[artikel "3:325" 2]
inductive StuitingTenuitvoerlegging where
  /-- a -/
  | betekeningOfSchriftelijkeAanmaning
  /-- b -/
  | erkenning
  /-- c: een daad van tenuitvoerlegging, tijdig aan de wederpartij meegedeeld. -/
  | tenuitvoerlegging (tijdigMeegedeeld : Bool)
  deriving DecidableEq, Repr

/-- Art. 3:325: het gevolg van zo'n stuiting; lid 1 past art. 3:319–3:323 toe. -/
@[artikel "3:325" 1, artikel "3:325" 2]
def StuitingTenuitvoerlegging.gevolg (op : Dag) : StuitingTenuitvoerlegging → Stuitingsgevolg
  | .betekeningOfSchriftelijkeAanmaning | .erkenning => .nieuweTermijn op
  | .tenuitvoerlegging meegedeeld => if meegedeeld then .nieuweTermijn op else .geen

/-- Een ongemelde daad van executie stuit de verjaring niet. Erkenning en een
schriftelijke aanmaning kunnen meteen een nieuwe termijn doen lopen. -/
theorem art3_325_executieMoetGemeld (d : Dag) :
    (StuitingTenuitvoerlegging.tenuitvoerlegging false).gevolg d = .geen ∧
    (StuitingTenuitvoerlegging.tenuitvoerlegging true).gevolg d = .nieuweTermijn d ∧
    StuitingTenuitvoerlegging.erkenning.gevolg d = .nieuweTermijn d ∧
    StuitingTenuitvoerlegging.betekeningOfSchriftelijkeAanmaning.gevolg d = .nieuweTermijn d := by
  simp [StuitingTenuitvoerlegging.gevolg]

/-- **Winnen maakt de termijn langer, behalve voor alimentatie en huur**: de vordering tot betaling verjaart na vijf jaar, het vonnis na twintig, maar maandbedragen in een vonnis weer na vijf. -/
theorem art3_324_vonnis (d : Dag) : (Vordering.nakomingOvereenkomst d).laatsteDag = some (jarenLater d 5) ∧ Tenuitvoerlegging.laatsteDag { uitspraak := d } = jarenLater d 20 ∧
    Tenuitvoerlegging.laatsteDag { uitspraak := d, periodiek := true } = jarenLater d 5 := ⟨rfl, rfl, rfl⟩

/-- Een vonnis uit 2004 is op de peildatum verjaard, tenzij op tijd gestuit: een aanmaning in 2022 geeft nog tot 2027. -/
example : let v : Tenuitvoerlegging := { uitspraak := Datum.nr ⟨2004, 2, 1⟩ }
    isVerjaard (some v.laatsteDag) (Datum.nr ⟨2024, 2, 9⟩) = true ∧
      verjaringMet v.laatsteDag 20 [⟨Datum.nr ⟨2022, 6, 1⟩, StuitingTenuitvoerlegging.betekeningOfSchriftelijkeAanmaning.gevolg (Datum.nr ⟨2022, 6, 1⟩)⟩] = some (Datum.nr ⟨2027, 6, 1⟩) := by decide +kernel

vereist WetboekVanBurgerlijkeRechtsvordering art "1052" lid 5 voor Eisafloop.gevolg omdat "art. 3:316 lid 4 onder a: het scheidsgerecht verklaart zich onbevoegd"
vereist WetboekVanBurgerlijkeRechtsvordering art "1022" lid 1 voor Eisafloop.gevolg omdat "art. 3:316 lid 4 onder b: de rechter verklaart zich onbevoegd wegens arbitrage"

end Wetgeving.BurgerlijkWetboek
