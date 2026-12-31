import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Rechtshandelingen

/-!
# Burgerlijk Wetboek Boek 3, titel 3: volmacht (art. 3:60–3:78)

Bron: BWBR0005291, toestand 1 juli 2025 (`BWBR0005291_2025-07-01_0.xml`).
<https://wetten.overheid.nl/BWBR0005291/2025-07-01>

`Vertegenwoordiging.gebonden` beantwoordt de hoofdvraag: is de volmachtgever gebonden aan wat een ander in zijn naam deed? Dat kan door de volmacht zelf, door schijn (art. 3:61 lid 2), door bekrachtiging (art. 3:69) of doordat het einde van de volmacht
de wederpartij niet kan worden tegengeworpen (art. 3:76). Voor wie uit anderen hoofde vertegenwoordigt, gelden minder van deze regels (`Vertegenwoordigingsgrond`, art. 3:78). Art. 3:79 staat bij `Schakelbepaling`.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater)

/-! ## Verlening en omvang (art. 3:60–3:65) -/

/-- Wat iemand in naam van een ander doet (art. 3:60). -/
@[artikel "3:60" 1, artikel "3:60" 2]
inductive Vertegenwoordigingsaard where
  | rechtshandeling
  /-- Lid 2: het in ontvangst nemen van een verklaring, zoals een opzegging. -/
  | ontvangstVerklaring
  /-- Een feitelijke handeling, zoals iets repareren; daarover gaat de titel niet. -/
  | feitelijk
  deriving DecidableEq, Repr

/-- Art. 3:60: valt dit onder "rechtshandeling" in de titel over volmacht? -/
@[artikel "3:60" 1, artikel "3:60" 2]
def Vertegenwoordigingsaard.rechtshandelingInTitel (a : Vertegenwoordigingsaard) : Bool := a != .feitelijk

/-- Wat een volmacht omvat (art. 3:62). -/
@[artikel "3:62" 1, artikel "3:62" 2]
inductive Volmachtsoort where
  /-- Lid 1: alle zaken en alle rechtshandelingen, behalve wat ondubbelzinnig is uitgesloten. De invoer: is schriftelijk, en is ondubbelzinnig bepaald dat zij ook daden van beschikking omvat? -/
  | algemeen (schriftelijk ondubbelzinnig : Bool)
  /-- Lid 2, eerste zin: bijzonder, in algemene bewoordingen. `ondubbelzinnig`: ondubbelzinnig ook voor beschikking; schriftelijk hoeft niet. -/
  | bijzonder (ondubbelzinnig : Bool)
  /-- Lid 2, tweede zin: voor een bepaald doel. -/
  | bepaaldDoel
  deriving DecidableEq, Repr

/-- De handeling die de gevolmachtigde verricht. -/
@[artikel "3:62" 1, artikel "3:62" 2]
structure Vertegenwoordigingshandeling where
  /-- Een daad van beschikking, zoals verkopen of bezwaren; anders beheer. -/
  beschikking : Bool
  /-- Valt binnen de zaken waarvoor een bijzondere volmacht is gegeven; een algemene volmacht omvat alle zaken. -/
  binnenOmschrijving : Bool := true
  /-- De volmachtgever heeft de handeling ondubbelzinnig uitgesloten, zoals "vestig geen hypotheek". Niet genoemd is niet uitgesloten. -/
  uitdrukkelijkUitgesloten : Bool := false
  /-- Kan dienstig zijn tot het bereiken van het doel van de volmacht. -/
  dienstigVoorDoel : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3:62: dekt de volmacht de handeling? Bij een bepaald doel telt of de handeling daarvoor dienstig kan zijn, ook als de volmacht haar niet noemt. Wat de volmachtgever uitdrukkelijk uitsloot, valt er nooit onder: "niettemin" in lid 2 zet alleen de eis van
ondubbelzinnigheid opzij, niet een beperking (vergelijk art. 3:61 lid 3). -/
@[artikel "3:62" 1, artikel "3:62" 2]
def Volmachtsoort.dekt (v : Volmachtsoort) (h : Vertegenwoordigingshandeling) : Bool := !h.uitdrukkelijkUitgesloten && match v with
  | .algemeen schriftelijk ondubbelzinnig => !h.beschikking || (schriftelijk && ondubbelzinnig)
  | .bijzonder ondubbelzinnig => h.binnenOmschrijving && (!h.beschikking || ondubbelzinnig)
  | .bepaaldDoel => h.dienstigVoorDoel

/-- **"Regel al mijn zaken" is geen toestemming om het huis te verkopen, "verkoop mijn huis" is genoeg voor alles wat daarbij hoort**, ook voor een energielabel waarover niets is gezegd. Wat dat doel niet dient, valt erbuiten. "Verkoop mijn huis, maar vestig er geen hypotheek op" sluit de hypotheek uit, ook als die de verkoop zou helpen; zo ook bij elke andere volmacht. -/
theorem art3_62_huis (b o d : Bool) (v : Volmachtsoort) : (Volmachtsoort.algemeen true false).dekt { beschikking := true } = false ∧ (Volmachtsoort.algemeen true false).dekt { beschikking := false } = true ∧
    Volmachtsoort.bepaaldDoel.dekt ⟨b, o, false, true⟩ = true ∧ Volmachtsoort.bepaaldDoel.dekt ⟨b, o, false, false⟩ = false ∧ v.dekt ⟨b, o, true, d⟩ = false := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Mondeling "je mag ook alles verkopen" volstaat bij een bijzondere volmacht, niet bij een algemene.** En ook dan niet voor wat buiten de volmacht valt of is uitgesloten. -/
theorem art3_62_schriftelijk (b : Bool) : (Volmachtsoort.algemeen false true).dekt { beschikking := true } = false ∧ (Volmachtsoort.algemeen true true).dekt { beschikking := true } = true ∧
    (Volmachtsoort.bijzonder true).dekt { beschikking := true } = true ∧ (Volmachtsoort.bijzonder false).dekt { beschikking := true } = false ∧ (Volmachtsoort.bijzonder false).dekt { beschikking := false } = true ∧
    (Volmachtsoort.algemeen true true).dekt { beschikking := b, uitdrukkelijkUitgesloten := true } = false ∧ (Volmachtsoort.bijzonder true).dekt { beschikking := b, binnenOmschrijving := false } = false := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Hoe een volmacht is verleend (art. 3:61 lid 1). -/
@[artikel "3:61" 1]
inductive Volmachtverlening where
  | uitdrukkelijk
  | stilzwijgend
  deriving DecidableEq, Repr

/-- Een volmacht (art. 3:60 lid 1): de bevoegdheid die iemand aan een ander verleent. -/
@[artikel "3:60" 1, artikel "3:61" 1]
structure Volmacht where
  /-- `none`: er is niets verleend. -/
  verlening : Option Volmachtverlening
  soort : Volmachtsoort
  deriving DecidableEq, Repr

/-- Art. 3:60 lid 1, 3:61 lid 1 en 3:62: is de volmacht toereikend voor deze handeling? Uitdrukkelijk of stilzwijgend verleend maakt niet uit, zolang zij maar is verleend. -/
@[artikel "3:60" 1, artikel "3:61" 1]
def Volmacht.toereikend (v : Volmacht) (h : Vertegenwoordigingshandeling) : Bool := v.verlening.isSome && v.soort.dekt h

/-- Art. 3:63 lid 1: de gebreken van de vertegenwoordiger die voor de handeling tellen. Dat hij voor zichzelf onbekwaam is, hoort daar niet bij; of zijn andere gebreken tellen, zegt art. 3:66 lid 2. Over de onbekwaamheid van wie wordt vertegenwoordigd, zegt dit lid niets. -/
@[artikel "3:63" 1]
def art3_63_lid1_gebreken (vertegenwoordiger : List Gebrek) : List Gebrek := vertegenwoordiger.filter (· != .onbekwaamheid)

/-- Art. 3:63 lid 2: gaf een onbekwame de volmacht, dan staat de handeling ervoor alsof hij haar zelf had verricht. `volmachtgeverBekwaam`: bekwaam voor deze handeling, dus ook als hij er toestemming voor heeft
(`Handelende.bekwaam`). -/
@[artikel "3:63" 2]
def art3_63_lid2_geldigheid (volmachtgeverBekwaam : Bool) (z : Zijdigheid) : Geldigheid := if volmachtgeverBekwaam then .geldig else Gebrek.onbekwaamheid.gevolg z

/-- **Een zestienjarige kan namens zijn oma een auto kopen, maar niet voor zichzelf**; gaf hij zelf zonder toestemming een volmacht, dan helpt de bekwaamheid van de gevolmachtigde niet. Een eenzijdige handeling die tot niemand is gericht, is dan nietig. -/
theorem art3_63_zestien (z : Zijdigheid) : let koop (g : List Gebrek) : Geldigheid := Rechtshandeling.geldigheid { zijdigheid := .meerzijdig, gebreken := g }
    koop (art3_63_lid1_gebreken [.onbekwaamheid]) = .geldig ∧ koop [.onbekwaamheid] = .vernietigbaar ∧ art3_63_lid1_gebreken [.onbekwaamheid, .bedrog] = [.bedrog] ∧
    art3_63_lid2_geldigheid true z = .geldig ∧ art3_63_lid2_geldigheid false .meerzijdig = .vernietigbaar ∧ art3_63_lid2_geldigheid false .eenzijdigOngericht = .nietig := ⟨by decide, by decide, by decide, rfl, rfl, rfl⟩

/-- Tegenover wie een beding over het einde van de volmacht wordt ingeroepen (art. 3:74 lid 2). -/
@[artikel "3:74" 2]
inductive Bedinggezichtspunt where
  /-- Tussen de volmachtgever en de gevolmachtigde; dan telt of het vereiste belang er echt is. -/
  | onderling
  /-- De wederpartij mag aannemen dat het belang er is, tenzij het tegendeel haar duidelijk kenbaar is. -/
  | wederpartij (tegendeelDuidelijkKenbaar : Bool)
  deriving DecidableEq, Repr

/-- Art. 3:74 lid 1: het beding dat de volmacht onherroepelijk is, of dat dood en curatele haar niet beëindigen. Het mag alleen voor zover de volmacht strekt tot een handeling in het belang van de gevolmachtigde of een derde. -/
@[artikel "3:74" 1]
structure Onherroepelijkheid where
  belangGevolmachtigdeOfDerde : Bool
  onherroepelijk : Bool := false
  overleeftDoodEnCuratele : Bool := false
  /-- "Tenzij anders blijkt": onherroepelijk sluit dood en curatele niet in. -/
  uitdrukkelijkNietBijDood : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3:74 lid 1 en 2: kan op het beding een beroep worden gedaan, gelet op het vereiste belang? -/
@[artikel "3:74" 1, artikel "3:74" 2]
def Onherroepelijkheid.geldig (o : Onherroepelijkheid) (g : Bedinggezichtspunt) : Bool := o.belangGevolmachtigdeOfDerde || g == .wederpartij false

/-- Wie de rechtbank om wijziging van het beding vraagt (art. 3:74 lid 4). -/
@[artikel "3:74" 4]
inductive Bedingverzoeker where
  | volmachtgever
  | erfgenaamVolmachtgever
  | curatorVolmachtgever
  /-- Zoals de gevolmachtigde, de wederpartij of een schuldeiser. -/
  | ander
  deriving DecidableEq, Repr

/-- Een verzoek aan de rechtbank over het beding (art. 3:74 lid 4). -/
@[artikel "3:74" 4]
structure Bedingverzoek where
  door : Bedingverzoeker
  gewichtigeRedenen : Bool
  /-- Wat de rechtbank ervan maakt: `none` stelt het beding buiten werking, anders geldt voortaan het gewijzigde beding. -/
  gewijzigd : Option Onherroepelijkheid := none
  deriving DecidableEq, Repr

/-- Art. 3:74 lid 4: het beding na het verzoek. Kan het verzoek niet worden toegewezen, dan blijft het beding zoals het was. -/
@[artikel "3:74" 4]
def Bedingverzoek.uitkomst (v : Bedingverzoek) (o : Onherroepelijkheid) : Option Onherroepelijkheid := if v.door != .ander && v.gewichtigeRedenen then v.gewijzigd else some o

/-- Wanneer een gevolmachtigde de volmacht aan een ander mag doorgeven (art. 3:64 en 3:74 lid 3). -/
@[artikel "3:64", artikel "3:74" 3]
inductive Substitutie where
  /-- Art. 3:64 a: de bevoegdheid volgt noodzakelijk uit de aard van de handelingen of past bij het gebruik. -/
  | aardOfGebruik
  /-- b: noodzakelijk in het belang van de volmachtgever, en die kan zelf geen voorziening treffen. -/
  | belangVolmachtgever (noodzakelijk zelfNietInStaat : Bool)
  /-- c: goederen buiten het land waar de gevolmachtigde woont. -/
  | goederenElders
  /-- Art. 3:74 lid 3: er is een beding over het einde. -/
  | onherroepelijkeVolmacht (o : Onherroepelijkheid)
  | geen
  deriving DecidableEq, Repr

/-- Mag de gevolmachtigde de volmacht doorgeven? `bepaling`: wat bij de verlening anders is bepaald. Art. 3:74 lid 3 geldt alleen voor een volmacht die volgens lid 1 onherroepelijk is, dus met het vereiste belang. -/
@[artikel "3:64", artikel "3:74" 3]
def Substitutie.mag (s : Substitutie) (bepaling : Option Bool) : Bool := bepaling.getD <| match s with
  | .aardOfGebruik | .goederenElders => true
  | .belangVolmachtgever noodzakelijk zelfNiet => noodzakelijk && zelfNiet
  | .onherroepelijkeVolmacht o => o.geldig .onderling && o.onherroepelijk
  | .geen => false

/-- **Een volmacht geef je niet zomaar door.** Alleen in de drie gevallen van art. 3:64, bij een geldig onherroepelijke volmacht, of als het zo is afgesproken; een afspraak kan het ook altijd verbieden. Dat het beding alleen dood en curatele uitsluit, is niet genoeg. -/
theorem art3_64_doorgeven (s : Substitutie) (b : Bool) : s.mag (some b) = b ∧ Substitutie.geen.mag none = false ∧ Substitutie.aardOfGebruik.mag none = true ∧ Substitutie.goederenElders.mag none = true ∧
    (Substitutie.belangVolmachtgever true true).mag none = true ∧ (Substitutie.belangVolmachtgever true false).mag none = false ∧ (Substitutie.belangVolmachtgever false true).mag none = false ∧
    (Substitutie.onherroepelijkeVolmacht { belangGevolmachtigdeOfDerde := true, onherroepelijk := true }).mag none = true ∧ (Substitutie.onherroepelijkeVolmacht { belangGevolmachtigdeOfDerde := false, onherroepelijk := true }).mag none = false ∧
    (Substitutie.onherroepelijkeVolmacht { belangGevolmachtigdeOfDerde := true, overleeftDoodEnCuratele := true }).mag none = false := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Art. 3:65: van gezamenlijk gevolmachtigden mag ieder alleen handelen, tenzij anders is bepaald. -/
@[artikel "3:65"]
def art3_65_alleenBevoegd (andersBepaald : Bool) : Bool := !andersBepaald

/-- **Twee kinderen met samen één volmacht mogen ieder alleen tekenen**, tenzij is bepaald dat zij het samen moeten doen. -/
theorem art3_65_samen : art3_65_alleenBevoegd false = true ∧ art3_65_alleenBevoegd true = false := ⟨rfl, rfl⟩

/-! ## Handelen in naam van een ander (art. 3:66–3:71) -/

/-- Art. 3:66 lid 2: wiens wil, wilsgebreken en kennis tellen, naar zijn aandeel in de totstandkoming en inhoud. -/
@[artikel "3:66" 2]
inductive Bepaler where
  | volmachtgever
  | gevolmachtigde
  | beiden
  deriving DecidableEq, Repr

@[artikel "3:66" 2]
def Bepaler.kennisTelt (b : Bepaler) (volmachtgeverWist gevolmachtigdeWist : Bool) : Bool := match b with
  | .volmachtgever => volmachtgeverWist
  | .gevolmachtigde => gevolmachtigdeWist
  | .beiden => volmachtgeverWist || gevolmachtigdeWist

/-- **Wie een onwetende vertegenwoordiger stuurt, kan zich niet achter hem verschuilen**: speelde de volmachtgever zelf mee, dan telt zijn eigen kennis. -/
theorem art3_66_verschuilen : Bepaler.beiden.kennisTelt true false = true ∧ Bepaler.gevolmachtigde.kennisTelt true false = false := by decide

/-- Raakt dit gebrek de wil (art. 3:66 lid 2)? Onbekwaamheid niet: daarover gaat art. 3:63. -/
@[artikel "3:66" 2]
def Gebrek.raaktWil : Gebrek → Bool
  | .geenWil | .geestelijkeStoornis | .bedreiging | .bedrog | .misbruikVanOmstandigheden | .dwaling => true
  | _ => false

/-- Art. 3:66 lid 2: de gebreken in de wil die voor de handeling tellen, uit die van de volmachtgever en die van de gevolmachtigde. -/
@[artikel "3:66" 2]
def Bepaler.wilsgebreken (b : Bepaler) (volmachtgever gevolmachtigde : List Gebrek) : List Gebrek := (match b with
  | .volmachtgever => volmachtgever
  | .gevolmachtigde => gevolmachtigde
  | .beiden => volmachtgever ++ gevolmachtigde).filter (·.raaktWil)

/-- **Is de inkoper bedrogen die zelf onderhandelde, dan kan de koop worden vernietigd.** Bepaalde de baas alles en gaf de inkoper het alleen door, dan telt alleen of de baas is bedrogen. Bepaalden zij het samen, dan telt het gebrek van ieder. Dat de inkoper minderjarig is, doet er niet toe. -/
theorem art3_66_bedrogen : let koop (b : Bepaler) (baas inkoper : List Gebrek) : Geldigheid := Rechtshandeling.geldigheid { zijdigheid := .meerzijdig, gebreken := b.wilsgebreken baas inkoper }
    koop .gevolmachtigde [] [.bedrog] = .vernietigbaar ∧ koop .volmachtgever [] [.bedrog] = .geldig ∧ koop .volmachtgever [.dwaling] [] = .vernietigbaar ∧ koop .gevolmachtigde [.dwaling] [] = .geldig ∧
    koop .beiden [.bedreiging] [] = .vernietigbaar ∧ koop .beiden [] [.geenWil] = .nietig ∧ koop .gevolmachtigde [] [.onbekwaamheid] = .geldig ∧
    Bepaler.beiden.wilsgebreken [.misbruikVanOmstandigheden] [.geestelijkeStoornis, .verbodenVerkrijger] = [.misbruikVanOmstandigheden, .geestelijkeStoornis] := by decide

/-- Art. 3:67 lid 1: de laatste dag om de volmachtgever te noemen. De termijn uit de wet, de overeenkomst of het gebruik gaat voor, in die volgorde (leeskeuze; de tekst zet ze naast elkaar); alleen zonder zo'n termijn geldt een redelijke. -/
@[artikel "3:67" 1]
def art3_67_termijnTot (wet overeenkomst gebruik : Option Dag) (redelijk : Dag) : Dag := (wet.or (overeenkomst.or gebruik)).getD redelijk

/-- Art. 3:67 lid 2: wordt wie voor een nog te noemen volmachtgever handelde, op dag `op` geacht zelf partij te zijn? Als de termijn voorbij is en hij de naam niet op tijd noemde, tenzij uit de overeenkomst anders voortvloeit. -/
@[artikel "3:67" 1, artikel "3:67" 2]
def art3_67_zelfPartij (genoemdOp : Option Dag) (termijnTot op : Dag) (overeenkomstAnders : Bool) : Bool := decide (termijnTot < op) && !genoemdOp.any (· ≤ termijnTot) && !overeenkomstAnders

/-- **Wie voor "een nader te noemen meester" koopt en te laat zegt wie dat is, heeft het huis zelf gekocht.** Op de laatste dag kan het nog, en zolang de termijn loopt, is hij zelf geen partij. -/
theorem art3_67_meester (g : Option Dag) (t : Dag) : art3_67_zelfPartij none 8 8 false = false ∧ art3_67_zelfPartij none 8 9 false = true ∧ art3_67_zelfPartij (some 8) 8 20 false = false ∧ art3_67_zelfPartij (some 9) 8 20 false = true ∧
    art3_67_zelfPartij g 8 t true = false := by simp [art3_67_zelfPartij]

/-- **Een afgesproken termijn gaat voor een redelijke**, ook als zij korter is; het gebruik telt pas als wet en overeenkomst zwijgen. -/
theorem art3_67_termijn (o g : Option Dag) (d r : Dag) : art3_67_termijnTot none none none r = r ∧ art3_67_termijnTot none none (some d) r = d ∧ art3_67_termijnTot none (some d) g r = d ∧ art3_67_termijnTot (some d) o g r = d := ⟨rfl, rfl, rfl, rfl⟩

/-- Art. 3:68: zelf wederpartij zijn van de volmachtgever kan alleen als de inhoud zo vaststaat dat belangen niet kunnen botsen, tenzij anders is bepaald. -/
@[artikel "3:68"]
def art3_68_selbsteintritt (bepaling : Option Bool) (inhoudStaatVast : Bool) : Bool := bepaling.getD inhoudStaatVast

/-- **Wie jouw auto moet verkopen, koopt hem niet zelf voor een prijs die hij bepaalt.** Staat de inhoud vast, dan mag het; een andere bepaling gaat voor. -/
theorem art3_68_auto (b v : Bool) : art3_68_selbsteintritt none false = false ∧ art3_68_selbsteintritt none true = true ∧ art3_68_selbsteintritt (some b) v = b := ⟨rfl, rfl, rfl⟩

/-- Een handeling in naam van een ander zonder toereikende volmacht, en wat er daarna gebeurt (art. 3:69). -/
@[artikel "3:69" 1, artikel "3:69" 2, artikel "3:69" 3, artikel "3:69" 4]
structure Bekrachtiging where
  op : Dag
  /-- Lid 2: in de vorm die ook voor de volmacht was vereist. -/
  inVereisteVorm : Bool := true
  /-- Lid 3: de dag waarop de wederpartij liet weten de handeling als ongeldig te zien. -/
  wederpartijWeesAf : Option Dag := none
  /-- Lid 3: de wederpartij begreep bij het handelen dat een volmacht ontbrak, of moest dat begrijpen. -/
  wederpartijWistVanOntbreken : Bool := false
  /-- Lid 4: de laatste dag van de gestelde redelijke termijn. -/
  termijnTot : Option Dag := none
  /-- Lid 4: de onmiddellijk belanghebbende die de termijn stelde, stemt in met een bekrachtiging daarna. -/
  termijnstellerStemtIn : Bool := false
  /-- Lid 4: niet gedeeltelijk en niet voorwaardelijk. -/
  geheelEnOnvoorwaardelijk : Bool := true
  /-- Lid 4: de onmiddellijk belanghebbende neemt genoegen met een gedeeltelijke of voorwaardelijke bekrachtiging. Hij hoeft dat niet, of hij nu een termijn stelde of niet. -/
  neemtGenoegen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3:69 lid 1–4: werkt de bekrachtiging tegenover de wederpartij? Leeskeuze: na de gestelde termijn kan alleen nog worden bekrachtigd als wie de termijn stelde daarmee instemt, want de termijn beschermt hem. De tekst zegt niet wat er dan gebeurt.
Andere lezingen: ook met zijn instemming kan het niet meer, of ook zonder zijn instemming nog wel. -/
@[artikel "3:69" 1, artikel "3:69" 2, artikel "3:69" 3, artikel "3:69" 4]
def Bekrachtiging.werkt (b : Bekrachtiging) : Bool :=
  b.inVereisteVorm && (b.wederpartijWistVanOntbreken || !b.wederpartijWeesAf.any (· ≤ b.op)) && (b.termijnTot.all (b.op ≤ ·) || b.termijnstellerStemtIn) && (b.geheelEnOnvoorwaardelijk || b.neemtGenoegen)

/-- **Wie wist dat de volmacht ontbrak, kan niet meer terug**: zijn afwijzing houdt een bekrachtiging niet tegen, die van een onwetende wederpartij wel. -/
theorem art3_69_wist (a op : Dag) (h : a ≤ op) : Bekrachtiging.werkt { op := op, wederpartijWeesAf := some a } = false ∧
    Bekrachtiging.werkt { op := op, wederpartijWeesAf := some a, wederpartijWistVanOntbreken := true } = true := by simp [Bekrachtiging.werkt, h]

/-- **Half bekrachtigen hoeft de wederpartij niet te slikken, maar zij mag het wel aannemen**, met of zonder termijn. -/
theorem art3_69_half (op t : Dag) (h : op ≤ t) (o : Option Dag) (ho : o = none ∨ o = some t) (n : Bool) :
    Bekrachtiging.werkt { op := op, termijnTot := o, geheelEnOnvoorwaardelijk := false, neemtGenoegen := n } = n ∧ Bekrachtiging.werkt { op := op, termijnTot := o, neemtGenoegen := n } = true := by
  rcases ho with rfl | rfl <;> simp [Bekrachtiging.werkt, h]

/-- **Bekrachtigen kan tot en met de laatste dag van de termijn, in de vorm die ook voor de volmacht gold, en zolang de wederpartij niet heeft afgewezen.** Een afwijzing van daarna komt te laat. Na de termijn kan het alleen nog als wie haar stelde het goedvindt; dat neemt een eerdere afwijzing door de wederpartij niet weg. -/
theorem art3_69_opTijd : Bekrachtiging.werkt { op := 8, termijnTot := some 8 } = true ∧ Bekrachtiging.werkt { op := 9, termijnTot := some 8 } = false ∧ Bekrachtiging.werkt { op := 9, termijnTot := some 8, termijnstellerStemtIn := true } = true ∧
    Bekrachtiging.werkt { op := 9, termijnTot := some 8, termijnstellerStemtIn := true, wederpartijWeesAf := some 8 } = false ∧ Bekrachtiging.werkt { op := 8, inVereisteVorm := false } = false ∧
    Bekrachtiging.werkt { op := 8, wederpartijWeesAf := some 9 } = true ∧ Bekrachtiging.werkt { op := 8, wederpartijWeesAf := some 8 } = false := by decide

/-- Art. 3:69 lid 5: rechten die de volmachtgever voor de bekrachtiging aan een derde gaf, blijven. Wie eerst aan een ander leverde, kan de eerdere verkoop door de pseudo-gevolmachtigde niet ten koste van die ander bekrachtigen. -/
@[artikel "3:69" 5]
def art3_69_lid5_blijft (verleendOp bekrachtigdOp : Dag) : Bool := decide (verleendOp < bekrachtigdOp)

/-- Een recht dat pas op de dag van de bekrachtiging of later is verleend, valt niet onder lid 5. -/
theorem art3_69_eerderVerleend (d : Dag) : art3_69_lid5_blijft d (d + 1) = true ∧ art3_69_lid5_blijft d d = false := by simp [art3_69_lid5_blijft]

/-- Art. 3:70: de gevolmachtigde staat in voor de volmacht, tenzij de wederpartij het gebrek kende of moest begrijpen, of de volledige inhoud van de volmacht had gekregen. -/
@[artikel "3:70"]
def art3_70_staatIn (volmachtToereikend wederpartijMoestBegrijpen inhoudVolledigMeegedeeld : Bool) : Bool := !volmachtToereikend && !wederpartijMoestBegrijpen && !inhoudVolledigMeegedeeld

/-- **Wie zegt dat hij mag tekenen, staat daarvoor in**, tenzij de volmacht toereikend was, de wederpartij beter wist of hij haar de hele inhoud liet zien. -/
theorem art3_70_instaan (t b i : Bool) : art3_70_staatIn false false false = true ∧ art3_70_staatIn true b i = false ∧ art3_70_staatIn t true i = false ∧ art3_70_staatIn t b true = false := by
  cases t <;> cases b <;> cases i <;> decide

/-- Een vraag om bewijs van de volmacht (art. 3:71). -/
@[artikel "3:71" 1, artikel "3:71" 2]
structure Bewijsvraag where
  terstondGevraagd : Bool
  /-- Lid 1: onverwijld is een geschrift overgelegd waaruit de volmacht volgt. -/
  geschriftOvergelegd : Bool := false
  /-- Lid 1: de volmachtgever heeft de volmacht onverwijld bevestigd. -/
  bevestigdDoorVolmachtgever : Bool := false
  /-- Lid 2: de volmachtgever had de volmacht ter kennis van de wederpartij gebracht. -/
  gemeldDoorVolmachtgever : Bool := false
  /-- Lid 2: zij was bekendgemaakt op een door wet of gebruik bepaalde wijze. -/
  bekendgemaakt : Bool := false
  /-- Lid 2: zij volgt uit een aanstelling die de wederpartij kent. -/
  bekendeAanstelling : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3:71 lid 2: kan bewijs worden verlangd? Elk van de drie gevallen sluit dat uit. -/
@[artikel "3:71" 2]
def Bewijsvraag.magVerlangen (b : Bewijsvraag) : Bool := !(b.gemeldDoorVolmachtgever || b.bekendgemaakt || b.bekendeAanstelling)

/-- Art. 3:71 lid 1: mag de wederpartij de verklaring als ongeldig van de hand wijzen? -/
@[artikel "3:71" 1, artikel "3:71" 2]
def Bewijsvraag.magAfwijzen (b : Bewijsvraag) : Bool := b.terstondGevraagd && !(b.geschriftOvergelegd || b.bevestigdDoorVolmachtgever) && b.magVerlangen

/-- **Een opzegging "namens de verhuurder" mag je weigeren als je meteen om bewijs vraagt en niets krijgt.** Te laat vragen helpt niet. Een brief met de volmacht of een bevestiging van de verhuurder is allebei genoeg, en wie al wist van de volmacht, kan geen bewijs vragen. -/
theorem art3_71_opzegging : let v : Bewijsvraag := { terstondGevraagd := true }
    v.magAfwijzen = true ∧ { v with terstondGevraagd := false }.magAfwijzen = false ∧ { v with geschriftOvergelegd := true }.magAfwijzen = false ∧ { v with bevestigdDoorVolmachtgever := true }.magAfwijzen = false ∧
    { v with gemeldDoorVolmachtgever := true }.magAfwijzen = false ∧ { v with bekendgemaakt := true }.magAfwijzen = false ∧ { v with bekendeAanstelling := true }.magAfwijzen = false := by decide

/-! ## Einde (art. 3:72–3:77) -/

/-- Waardoor een volmacht eindigt (art. 3:72). -/
@[artikel "3:72"]
inductive Volmachteinde where
  | doodVolmachtgever
  | curateleVolmachtgever
  /-- Faillissement of schuldsanering. -/
  | insolventieVolmachtgever
  /-- b: dood, curatele, faillissement of schuldsanering van de gevolmachtigde; bij de verlening kan anders zijn bepaald. -/
  | doodCurateleOfInsolventieGevolmachtigde (andersBepaald : Bool)
  | herroeping
  | opzegging
  deriving DecidableEq, Repr

/-- Art. 3:72 en 3:74 lid 1 en 2: eindigt de volmacht door deze gebeurtenis? `beding`: het beding van art. 3:74 lid 1, na een beslissing van de rechtbank dat van `Bedingverzoek.uitkomst`. `tegenover`: tussen volmachtgever en gevolmachtigde telt het echte belang,
tegenover de wederpartij wat zij mag aannemen (lid 2). -/
@[artikel "3:72", artikel "3:74" 1, artikel "3:74" 2]
def Volmachteinde.beeindigt (e : Volmachteinde) (beding : Option Onherroepelijkheid) (tegenover : Bedinggezichtspunt := .onderling) : Bool := match e with
  | .doodVolmachtgever | .curateleVolmachtgever => !beding.any fun o => o.geldig tegenover && (o.overleeftDoodEnCuratele || (o.onherroepelijk && !o.uitdrukkelijkNietBijDood))
  | .herroeping => !beding.any fun o => o.geldig tegenover && o.onherroepelijk
  | .doodCurateleOfInsolventieGevolmachtigde anders => !anders
  | .insolventieVolmachtgever | .opzegging => true

/-- **Ook een onherroepelijke volmacht eindigt bij faillissement van de volmachtgever.** Art. 3:74 noemt alleen dood en curatele. De gevolmachtigde kan ook altijd zelf opzeggen. -/
theorem art3_74_faillissement (o : Option Onherroepelijkheid) (t : Bedinggezichtspunt) : Volmachteinde.insolventieVolmachtgever.beeindigt o t = true ∧ Volmachteinde.opzegging.beeindigt o t = true := ⟨rfl, rfl⟩

/-- **Een gewone volmacht helpt je kinderen niet meer zodra je onder curatele staat of overlijdt**, tenzij er een belang van hen of een derde mee gediend is én dat zo is bepaald. Een van beide is niet genoeg. -/
theorem art3_72_gewoon : [Volmachteinde.curateleVolmachtgever, .doodVolmachtgever, .herroeping].map (·.beeindigt none) = [true, true, true] ∧
    [Volmachteinde.curateleVolmachtgever, .doodVolmachtgever].map (·.beeindigt (some { belangGevolmachtigdeOfDerde := false, overleeftDoodEnCuratele := true })) = [true, true] ∧
    [Volmachteinde.curateleVolmachtgever, .doodVolmachtgever].map (·.beeindigt (some { belangGevolmachtigdeOfDerde := true })) = [true, true] ∧
    [Volmachteinde.curateleVolmachtgever, .doodVolmachtgever, .herroeping].map (·.beeindigt (some { belangGevolmachtigdeOfDerde := true, overleeftDoodEnCuratele := true })) = [false, false, true] ∧
    (Volmachteinde.doodCurateleOfInsolventieGevolmachtigde false).beeindigt none = true ∧ (Volmachteinde.doodCurateleOfInsolventieGevolmachtigde true).beeindigt none = false := by decide

/-- **Onherroepelijk betekent ook: niet door dood of curatele, tenzij anders blijkt** (lid 1, laatste zin). Omgekeerd niet. Zonder het vereiste belang kan de volmachtgever gewoon herroepen. -/
theorem art3_74_onherroepelijk : let o : Onherroepelijkheid := { belangGevolmachtigdeOfDerde := true, onherroepelijk := true }; let alle := [Volmachteinde.herroeping, .doodVolmachtgever, .curateleVolmachtgever]
    alle.map (·.beeindigt (some o)) = [false, false, false] ∧ alle.map (·.beeindigt (some { o with uitdrukkelijkNietBijDood := true })) = [false, true, true] ∧
    alle.map (·.beeindigt (some { o with belangGevolmachtigdeOfDerde := false })) = [true, true, true] := by decide

/-- **De wederpartij hoeft niet uit te zoeken of het belang er is.** Ontbreekt het, dan eindigt de volmacht tussen de volmachtgever en de gevolmachtigde wel, maar tegenover haar niet, tenzij het haar duidelijk kenbaar was. Zonder beding mag zij niets aannemen. -/
theorem art3_74_wederpartij (e : Volmachteinde) (he : e = .doodVolmachtgever ∨ e = .curateleVolmachtgever ∨ e = .herroeping) : let o : Onherroepelijkheid := { belangGevolmachtigdeOfDerde := false, onherroepelijk := true }
    e.beeindigt (some o) = true ∧ e.beeindigt (some o) (.wederpartij false) = false ∧ e.beeindigt (some o) (.wederpartij true) = true ∧ e.beeindigt none (.wederpartij false) = true ∧
    e.beeindigt (some { o with belangGevolmachtigdeOfDerde := true }) (.wederpartij true) = false := by
  rcases he with rfl | rfl | rfl <;> decide

/-- **Een erfgenaam kan de rechtbank vragen de onherroepelijke volmacht van zijn vader open te breken; de gevolmachtigde zelf niet.** Er zijn gewichtige redenen voor nodig. De rechtbank kan het beding buiten werking stellen, en dan is herroepen weer mogelijk, of het alleen wijzigen. -/
theorem art3_74_rechtbank : let o : Onherroepelijkheid := { belangGevolmachtigdeOfDerde := true, onherroepelijk := true }; let na (v : Bedingverzoek) : List Bool := [Volmachteinde.herroeping, .doodVolmachtgever].map (·.beeindigt (v.uitkomst o))
    [Bedingverzoeker.volmachtgever, .erfgenaamVolmachtgever, .curatorVolmachtgever, .ander].map (fun d => na { door := d, gewichtigeRedenen := true }) = [[true, true], [true, true], [true, true], [false, false]] ∧
    na { door := .erfgenaamVolmachtgever, gewichtigeRedenen := false } = [false, false] ∧ na { door := .curatorVolmachtgever, gewichtigeRedenen := true, gewijzigd := some { o with uitdrukkelijkNietBijDood := true } } = [false, true] := by decide

/-- Art. 3:73: wat de gevolmachtigde ondanks het einde nog mag, tot een jaar later (lid 3): na dood of curatele van de volmachtgever het nodige voor het beheer van een onderneming (lid 1), en na dood, curatele of eigen opzegging wat niet zonder nadeel kan
worden uitgesteld (lid 2). `gebeurtenis`: de dag van het overlijden, de ondercuratelestelling of de opzegging zelf, ook als tegen een latere dag is opgezegd. -/
@[artikel "3:73" 1, artikel "3:73" 2, artikel "3:73" 3]
def art3_73_nogBevoegd (e : Volmachteinde) (gebeurtenis op : Dag) (beheerOnderneming spoed : Bool) : Bool := decide (op ≤ jarenLater gebeurtenis 1) && match e with
  | .doodVolmachtgever | .curateleVolmachtgever => beheerOnderneming || spoed
  | .opzegging => spoed
  | _ => false

/-- **Na opzegging mag de gevolmachtigde spoedeisende zaken nog afmaken, na een herroeping of faillissement niets meer.** Het gewone beheer van een onderneming mag hij na zijn eigen opzegging niet meer doen. -/
theorem art3_73_herroepen (g op : Dag) (b s : Bool) (h : op ≤ jarenLater g 1) : art3_73_nogBevoegd .herroeping g op b s = false ∧ art3_73_nogBevoegd .insolventieVolmachtgever g op b s = false ∧ art3_73_nogBevoegd .opzegging g op b s = s := by
  simp [art3_73_nogBevoegd, h]

/-- **Sterft de eigenaar van een winkel, dan kan de bedrijfsleider met volmacht nog een jaar doordraaien**, en ook andere zaken doen die geen uitstel dulden. Overleden op 1 maart 2024: tot en met 1 maart 2025. -/
theorem art3_73_winkel : let mag (op : Datum) (b s : Bool) : List Bool := [Volmachteinde.doodVolmachtgever, .curateleVolmachtgever].map (art3_73_nogBevoegd · (Datum.nr ⟨2024, 3, 1⟩) op.nr b s)
    mag ⟨2025, 3, 1⟩ true false = [true, true] ∧ mag ⟨2025, 3, 1⟩ false true = [true, true] ∧ mag ⟨2025, 3, 1⟩ false false = [false, false] ∧ mag ⟨2025, 3, 2⟩ true true = [false, false] := by decide +kernel

/-- Art. 3:75 lid 1, eerste zin: doet de gevolmachtigde wat hij na het einde met geschriften over de volmacht moet doen? Alleen "desgevorderd", en dan geeft hij ze terug of staat hij toe dat de volmachtgever het einde erop aantekent. -/
@[artikel "3:75" 1]
def art3_75_lid1_nagekomen (geeindigd gevorderd teruggegeven aantekeningToegestaan : Bool) : Bool := !(geeindigd && gevorderd) || teruggegeven || aantekeningToegestaan

/-- Art. 3:75 lid 1, tweede zin: tekent de notaris het einde aan op de minuut? Bij een notariële volmacht, op verzoek van de volmachtgever, en alleen de notaris die de minuut onder zich heeft. -/
@[artikel "3:75" 1]
def art3_75_lid1_notarisTekentAan (geeindigd bijNotarieleAkte heeftMinuut verzoekVolmachtgever : Bool) : Bool := geeindigd && bijNotarieleAkte && heeftMinuut && verzoekVolmachtgever

/-- **Na het einde moet het papier terug, maar pas als erom wordt gevraagd**, en een aantekening erop toestaan is ook goed. De notaris tekent alleen aan als de volmachtgever het vraagt. -/
theorem art3_75_papier (t a : Bool) : art3_75_lid1_nagekomen true true false false = false ∧ art3_75_lid1_nagekomen true true true false = true ∧ art3_75_lid1_nagekomen true true false true = true ∧
    art3_75_lid1_nagekomen true false t a = true ∧ art3_75_lid1_nagekomen false true t a = true ∧ art3_75_lid1_notarisTekentAan true true true true = true ∧ art3_75_lid1_notarisTekentAan false true true true = false ∧
    art3_75_lid1_notarisTekentAan true false true true = false ∧ art3_75_lid1_notarisTekentAan true true false true = false ∧ art3_75_lid1_notarisTekentAan true true true false = false := by cases t <;> cases a <;> decide

/-- De gang naar de voorzieningenrechter over de bekendmaking van het einde (art. 3:75 lid 2). -/
@[artikel "3:75" 2]
structure Eindebekendmaking where
  verzoekVolmachtgever : Bool := true
  /-- Te vrezen is dat de gevolmachtigde de volmacht ondanks haar einde zal gebruiken. -/
  misbruikTeVrezen : Bool := true
  /-- Het einde is bekendgemaakt op de wijze die de rechter bepaalde. -/
  bekendgemaaktZoalsBepaald : Bool
  deriving DecidableEq, Repr

/-- Art. 3:75 lid 2, eerste zin: kan de rechter de wijze van bekendmaking bepalen? -/
@[artikel "3:75" 2]
def Eindebekendmaking.toewijsbaar (b : Eindebekendmaking) : Bool := b.verzoekVolmachtgever && b.misbruikTeVrezen

/-- Art. 3:75 lid 2, eerste zin: kan het einde door deze bekendmaking tegen een ieder worden ingeroepen? -/
@[artikel "3:75" 2]
def Eindebekendmaking.werktTegenIedereen (b : Eindebekendmaking) : Bool := b.toewijsbaar && b.bekendgemaaktZoalsBepaald

/-- Art. 3:75 lid 2, tweede zin: laat dit lid een hogere voorziening tegen de beschikking toe? Niet als het verzoek is toegewezen; tegen een afwijzing gelden de gewone regels. -/
@[artikel "3:75" 2]
def art3_75_lid2_hogereVoorziening (toegewezen : Bool) : Bool := !toegewezen

/-- Wat een wederpartij van het einde kon weten (art. 3:76 lid 1). -/
@[artikel "3:76" 1]
structure Eindekennis where
  /-- De wederpartij wist van het einde of van de oorzaak; dan geldt art. 3:76 niet. -/
  wist : Bool := false
  /-- a: het einde of de oorzaak was haar meegedeeld. -/
  meegedeeld : Bool := false
  /-- a: bekendgemaakt op een wijze waardoor het volgens wet of verkeersopvattingen aan haar kan worden tegengeworpen. -/
  bekendgemaakt : Bool := false
  /-- a met art. 3:75 lid 2: bekendgemaakt zoals de voorzieningenrechter bepaalde. -/
  viaRechter : Option Eindebekendmaking := none
  /-- b: de dood van de volmachtgever was algemeen bekend. -/
  doodAlgemeenBekend : Bool := false
  /-- c: de aanstelling waaruit de volmacht volgde, was voor derden kenbaar geëindigd. -/
  aanstellingKenbaarGeeindigd : Bool := false
  /-- d: de wederpartij kende de volmacht alleen van de gevolmachtigde zelf. -/
  alleenVanGevolmachtigde : Bool := false
  deriving DecidableEq, Repr

/-- De gevallen van art. 3:76 lid 1 onder a tot en met d, los van wat de wederpartij wist. -/
@[artikel "3:76" 1, artikel "3:75" 2]
def Eindekennis.gevalLid1 (e : Eindekennis) : Bool := e.meegedeeld || e.bekendgemaakt || e.viaRechter.any (·.werktTegenIedereen) || e.doodAlgemeenBekend || e.aanstellingKenbaarGeeindigd || e.alleenVanGevolmachtigde

/-- Art. 3:76 lid 1: kan het einde tegen de wederpartij worden ingeroepen? -/
@[artikel "3:76" 1]
def Eindekennis.einde_inroepbaar (e : Eindekennis) : Bool := e.wist || e.gevalLid1

/-- Art. 3:76 lid 2: is de gevolmachtigde die doorgaat, schadevergoeding schuldig aan de wederpartij? Alleen "in de gevallen van het vorige lid": zij wist van niets en het einde kan toch tegen haar worden ingeroepen. Kan dat niet, dan is de volmachtgever gewoon gebonden. Hij is niet
aansprakelijk als hij het zelf wist noch behoorde te weten. -/
@[artikel "3:76" 2]
def art3_76_lid2_schade (e : Eindekennis) (gevolmachtigdeWistOfHadMoetenWeten : Bool) : Bool := !e.wist && e.gevalLid1 && gevolmachtigdeWistOfHadMoetenWeten

/-- **Elk van de gevallen a tot en met d is genoeg om het einde in te roepen**, en dan moet de gevolmachtigde die beter wist de schade vergoeden. Wist de wederpartij het zelf, dan krijgt zij niets. -/
theorem art3_76_gevallen : let gevallen : List Eindekennis := [{ meegedeeld := true }, { bekendgemaakt := true }, { viaRechter := some { bekendgemaaktZoalsBepaald := true } }, { doodAlgemeenBekend := true }, { aanstellingKenbaarGeeindigd := true }, { alleenVanGevolmachtigde := true }]
    gevallen.all (·.einde_inroepbaar) = true ∧ gevallen.all (art3_76_lid2_schade · true) = true ∧ gevallen.any (art3_76_lid2_schade · false) = false ∧ gevallen.any (art3_76_lid2_schade { · with wist := true } true) = false := by decide

/-- **Vrees je dat je oude zaakwaarnemer de volmacht blijft gebruiken, dan kan de rechter een advertentie bepalen die tegen iedereen werkt**, ook tegen wie haar nooit zag. Zonder vrees voor misbruik, zonder verzoek van de volmachtgever of zonder de voorgeschreven bekendmaking niet. Tegen de toewijzing staat geen hoger beroep open. -/
theorem art3_75_advertentie : let e (b : Eindebekendmaking) : Bool := Eindekennis.einde_inroepbaar { viaRechter := some b }
    e { bekendgemaaktZoalsBepaald := true } = true ∧ e { bekendgemaaktZoalsBepaald := false } = false ∧ e { misbruikTeVrezen := false, bekendgemaaktZoalsBepaald := true } = false ∧ e { verzoekVolmachtgever := false, bekendgemaaktZoalsBepaald := true } = false ∧
    ({} : Eindekennis).einde_inroepbaar = false ∧ art3_75_lid2_hogereVoorziening true = false ∧ art3_75_lid2_hogereVoorziening false = true := by decide

/-- **Een ontslagen vertegenwoordiger kan zijn oude baas nog aan een vaste klant binden**: die kende de volmacht van de baas zelf en hoorde niets van het ontslag. Wie de volmacht alleen van de vertegenwoordiger kende, is niet beschermd. -/
theorem art3_76_ontslagen : ({} : Eindekennis).einde_inroepbaar = false ∧ ({ alleenVanGevolmachtigde := true } : Eindekennis).einde_inroepbaar = true ∧ ({ wist := true } : Eindekennis).einde_inroepbaar = true := by decide

/-! ## Vertegenwoordiging uit anderen hoofde (art. 3:78) -/

/-- De regels van deze titel die over een vertegenwoordiger en zijn handelingen gaan. -/
@[artikel "3:78"]
inductive Volmachtregel where
  /-- Art. 3:61 lid 2. -/
  | schijn
  /-- Art. 3:61 lid 3. -/
  | ongebruikelijkeBeperking
  /-- Art. 3:63 lid 1. -/
  | onbekwameVertegenwoordiger
  /-- Art. 3:63 lid 2. -/
  | onbekwameVertegenwoordigde
  /-- Art. 3:66 lid 1. -/
  | gevolgen
  /-- Art. 3:66 lid 2. -/
  | wilEnKennis
  /-- Art. 3:67. -/
  | naderTeNoemen
  /-- Art. 3:68. -/
  | zelfWederpartij
  /-- Art. 3:69. -/
  | bekrachtiging
  /-- Art. 3:70. -/
  | instaan
  /-- Art. 3:71. -/
  | bewijs
  /-- Art. 3:75 lid 2. -/
  | bekendmakingEinde
  /-- Art. 3:76. -/
  | eindeNietInroepbaar
  /-- Art. 3:77. -/
  | gebondenNaDood
  deriving DecidableEq, Repr

/-- Art. 3:78: noemt het artikel deze regel? -/
@[artikel "3:78"]
def Volmachtregel.overeenkomstig : Volmachtregel → Bool
  | .onbekwameVertegenwoordiger | .gevolgen | .naderTeNoemen | .bekrachtiging | .instaan | .bewijs | .bekendmakingEinde => true
  | .schijn | .ongebruikelijkeBeperking | .onbekwameVertegenwoordigde | .wilEnKennis | .zelfWederpartij | .eindeNietInroepbaar | .gebondenNaDood => false

/-- Uit welken hoofde iemand een ander vertegenwoordigt. -/
@[artikel "3:78"]
inductive Vertegenwoordigingsgrond where
  | volmacht
  /-- Uit anderen hoofde, zoals een ouder, curator, bestuurder of zaakwaarnemer. `wetAnders`: de regels waarvoor "uit de wet anders voortvloeit". -/
  | anders (wetAnders : List Volmachtregel)
  deriving DecidableEq, Repr

/-- Geldt deze regel uit de titel volmacht? Bij volmacht altijd, anders alleen als art. 3:78 haar noemt en de wet niet anders meebrengt. -/
@[artikel "3:78"]
def Vertegenwoordigingsgrond.geldt (g : Vertegenwoordigingsgrond) (r : Volmachtregel) : Bool := match g with
  | .volmacht => true
  | .anders wetAnders => r.overeenkomstig && !wetAnders.contains r

/-- De uitkomst van een regel uit de titel volmacht voor deze vertegenwoordiger. `none`: de regel geldt voor hem niet, en deze titel zegt dus niets. `uitkomst` is de uitkomst van diezelfde regel `r`. -/
@[artikel "3:78"]
def Vertegenwoordigingsgrond.pasToe {α : Type} (g : Vertegenwoordigingsgrond) (r : Volmachtregel) (uitkomst : α) : Option α := if g.geldt r then some uitkomst else none

/-- Art. 3:75 lid 2, 3:76 en 3:78: kan het einde van de bevoegdheid worden ingeroepen tegen een wederpartij die zich op art. 3:36 beroept? Bij volmacht beslist art. 3:76. Bij een andere vertegenwoordiger geldt dat artikel niet (leeskeuze bij `Vertegenwoordiging.gebonden`): dan helpt
alleen art. 3:36 haar, en ook dat niet als het einde is bekendgemaakt zoals de rechter bepaalde, want dan werkt het "tegen een ieder". `handeldeInVertrouwen`: zij verrichtte deze handeling in redelijk vertrouwen. -/
@[artikel "3:75" 2, artikel "3:78"]
def Vertegenwoordigingsgrond.eindeTegenDerde (g : Vertegenwoordigingsgrond) (e : Eindekennis) (d : Derdenvertrouwen) (handeldeInVertrouwen : Bool) : Bool :=
  if g.geldt .eindeNietInroepbaar then e.einde_inroepbaar
  else (g.geldt .bekendmakingEinde && e.viaRechter.any (·.werktTegenIedereen)) || (d.beschermd [("handeling", handeldeInVertrouwen)]).isEmpty

/-- **Een advertentie die de rechter bepaalde, helpt ook tegen wie op een ontslagen bestuurder vertrouwde.** Zonder die bekendmaking is wie redelijk vertrouwde, beschermd door art. 3:36, en wie dat niet deed niet. Bij een volmacht is de onwetende wederpartij al door art. 3:76 beschermd, ook
zonder zo'n vertrouwen. Brengt de wet voor deze vertegenwoordiger iets anders mee, dan telt de bekendmaking niet. -/
theorem art3_78_bekendmaking : let via : Eindekennis := { viaRechter := some { bekendgemaaktZoalsBepaald := true } }; let bestuurder : Vertegenwoordigingsgrond := .anders []
    bestuurder.eindeTegenDerde {} {} true = false ∧ bestuurder.eindeTegenDerde via {} true = true ∧ bestuurder.eindeTegenDerde {} {} false = true ∧ bestuurder.eindeTegenDerde {} { mochtAannemen := false } true = true ∧
    Vertegenwoordigingsgrond.volmacht.eindeTegenDerde {} {} false = false ∧ Vertegenwoordigingsgrond.volmacht.eindeTegenDerde via {} true = true ∧ (Vertegenwoordigingsgrond.anders [.bekendmakingEinde]).eindeTegenDerde via {} true = false := by decide

/-! ## Is de volmachtgever gebonden? (art. 3:60, 3:61, 3:66 en 3:77) -/

/-- Waarop de wederpartij afging toen zij een volmacht aannam (art. 3:61 lid 2). -/
@[artikel "3:61" 2]
structure Volmachtschijn where
  /-- Er is een verklaring of gedraging van degene in wiens naam is gehandeld; niet alleen van de tussenpersoon. -/
  vanVertegenwoordigde : Bool
  /-- De wederpartij nam op grond daarvan werkelijk aan dat een toereikende volmacht was verleend. -/
  heeftAangenomen : Bool
  /-- Zij mocht dat onder de omstandigheden redelijkerwijs aannemen. -/
  mochtAannemen : Bool
  deriving DecidableEq, Repr

/-- Art. 3:61 lid 2: kan tegen de wederpartij geen beroep worden gedaan op het ontbreken van de volmacht? -/
@[artikel "3:61" 2]
def Volmachtschijn.beschermt (s : Volmachtschijn) : Bool := s.vanVertegenwoordigde && s.heeftAangenomen && s.mochtAannemen

/-- Een beperking in de volmacht waarmee de handeling in strijd is (art. 3:61 lid 3). -/
@[artikel "3:61" 3]
structure Volmachtbeperking where
  /-- De volmacht is volgens wet of gebruik openbaar gemaakt. -/
  openbaarGemaakt : Bool
  /-- Zo ongebruikelijk dat de wederpartij de beperking daarin niet hoefde te verwachten. -/
  ongebruikelijk : Bool
  wederpartijKende : Bool
  deriving DecidableEq, Repr

/-- Art. 3:61 lid 3: kan de beperking aan de wederpartij worden tegengeworpen? -/
@[artikel "3:61" 3]
def Volmachtbeperking.tegenwerpbaar (b : Volmachtbeperking) : Bool := !(b.openbaarGemaakt && b.ongebruikelijk) || b.wederpartijKende

/-- De feiten rond één handeling in naam van een ander. -/
@[artikel "3:60" 1, artikel "3:60" 2, artikel "3:61" 2, artikel "3:61" 3, artikel "3:66" 1, artikel "3:78"]
structure Vertegenwoordiging where
  /-- Art. 3:60 lid 1: "in zijn naam". -/
  inNaamVanAnder : Bool := true
  aard : Vertegenwoordigingsaard := .rechtshandeling
  grondslag : Vertegenwoordigingsgrond := .volmacht
  /-- De volmacht (`Volmacht.toereikend`) of andere bevoegdheid dekt de handeling, afgezien van het einde. -/
  toereikend : Bool
  /-- De bevoegdheid is geëindigd (`Volmachteinde.beeindigt`) en art. 3:73 geldt niet. -/
  geeindigd : Bool := false
  eindekennis : Eindekennis := {}
  /-- Art. 3:61 lid 2. -/
  schijn : Option Volmachtschijn := none
  /-- Art. 3:61 lid 3: de enige reden waarom de volmacht niet toereikend is, is deze beperking. -/
  beperking : Option Volmachtbeperking := none
  bekrachtigd : Option Bekrachtiging := none
  deriving DecidableEq, Repr

/-- Is degene in wiens naam is gehandeld gebonden? Voor wie uit anderen hoofde vertegenwoordigt, tellen alleen de wegen die art. 3:78 noemt. Leeskeuze: art. 3:78 noemt art. 3:76 niet, dus dan werkt het einde tegenover iedereen. Andere lezing: de titel zwijgt daarover, en
dat art. 3:75 lid 2 wel is genoemd, laat zien dat het einde niet vanzelf tegen iedereen werkt. In de gekozen lezing voegt art. 3:75 lid 2 toe dat ook een beroep op een andere bepaling, zoals art. 3:36, niet meer helpt (`Vertegenwoordigingsgrond.eindeTegenDerde`). -/
@[artikel "3:60" 1, artikel "3:60" 2, artikel "3:61" 2, artikel "3:61" 3, artikel "3:66" 1, artikel "3:69" 1, artikel "3:76" 1, artikel "3:78"]
def Vertegenwoordiging.gebonden (v : Vertegenwoordiging) : Bool :=
  let bevoegd := v.toereikend || (v.grondslag.geldt .ongebruikelijkeBeperking && v.beperking.any (!·.tegenwerpbaar))
  let looptNog := !v.geeindigd || (v.grondslag.geldt .eindeNietInroepbaar && !v.eindekennis.einde_inroepbaar)
  v.inNaamVanAnder && v.aard.rechtshandelingInTitel &&
    ((v.grondslag.geldt .gevolgen && bevoegd && looptNog) || (v.grondslag.geldt .schijn && v.schijn.any (·.beschermt)) || (v.grondslag.geldt .bekrachtiging && v.bekrachtigd.any (·.werkt)))

/-- **Wie niet in jouw naam handelt, bindt jou niet**, ook niet met een volmacht (art. 3:60 lid 1). Wel telt een opzegging die hij voor jou in ontvangst neemt als een handeling voor jou (lid 2), maar wat hij feitelijk doet niet. -/
theorem art3_60_inNaam (v : Vertegenwoordiging) : { v with inNaamVanAnder := false }.gebonden = false ∧ { v with aard := .ontvangstVerklaring }.gebonden = { v with aard := .rechtshandeling }.gebonden ∧ { v with aard := .feitelijk }.gebonden = false ∧
    Vertegenwoordiging.gebonden { toereikend := true, aard := .ontvangstVerklaring } = true := by
  refine ⟨by simp [Vertegenwoordiging.gebonden], rfl, by simp [Vertegenwoordiging.gebonden, Vertegenwoordigingsaard.rechtshandelingInTitel], rfl⟩

/-- **Een stilzwijgende volmacht bindt net zo goed als een uitdrukkelijke**, en zonder volmacht is er niets. Wie zijn neef al jaren de huur laat innen, heeft hem gemachtigd. -/
theorem art3_61_stilzwijgend (s : Volmachtsoort) (h : Vertegenwoordigingshandeling) : Vertegenwoordiging.gebonden { toereikend := Volmacht.toereikend ⟨some .stilzwijgend, s⟩ h } = s.dekt h ∧
    Vertegenwoordiging.gebonden { toereikend := Volmacht.toereikend ⟨some .uitdrukkelijk, s⟩ h } = s.dekt h ∧ Vertegenwoordiging.gebonden { toereikend := Volmacht.toereikend ⟨none, s⟩ h } = false := by
  cases hd : s.dekt h <;> simp [Volmacht.toereikend, hd] <;> decide

/-- **De schijn moet van de volmachtgever komen.** Zegt alleen de tussenpersoon dat hij bevoegd is, dan is de opgegeven volmachtgever zonder bekrachtiging nergens aan gebonden, hoe goed de wederpartij het ook geloofde. De tussenpersoon staat dan wel zelf in (art. 3:70). Wekte de volmachtgever de
schijn, dan is hij gebonden, maar alleen als de wederpartij het werkelijk aannam en dat mocht. -/
theorem art3_61_alleenTussenpersoon (a m : Bool) : let v (s : Volmachtschijn) : Vertegenwoordiging := { toereikend := false, schijn := some s }
    (v ⟨false, a, m⟩).gebonden = false ∧ art3_70_staatIn false false false = true ∧ (v ⟨true, true, true⟩).gebonden = true ∧ (v ⟨true, false, m⟩).gebonden = false ∧ (v ⟨true, a, false⟩).gebonden = false := by
  cases a <;> cases m <;> decide

/-- **"Niet boven € 100, tenzij op dinsdag" in een gepubliceerde volmacht werkt niet tegen wie dat niet wist.** Een gewone beperking werkt wel, net als een beperking in een volmacht die niet openbaar is gemaakt of die de wederpartij kende. -/
theorem art3_61_beperking : let v (b : Volmachtbeperking) : Bool := Vertegenwoordiging.gebonden { toereikend := false, beperking := some b }
    v ⟨true, true, false⟩ = true ∧ v ⟨true, true, true⟩ = false ∧ v ⟨false, true, false⟩ = false ∧ v ⟨true, false, false⟩ = false := by decide

/-- **Bekrachtigen geeft hetzelfde gevolg als een volmacht** (art. 3:69 lid 1), en een geëindigde volmacht bindt alleen nog als het einde niet kan worden ingeroepen (art. 3:76). Zonder een van beide is er niets. -/
theorem art3_69_alsofVolmacht (b : Bekrachtiging) (h : b.werkt = true) (e : Eindekennis) : Vertegenwoordiging.gebonden { toereikend := false, bekrachtigd := some b } = Vertegenwoordiging.gebonden { toereikend := true } ∧
    Vertegenwoordiging.gebonden { toereikend := true } = true ∧ Vertegenwoordiging.gebonden { toereikend := false } = false ∧ Vertegenwoordiging.gebonden { toereikend := true, geeindigd := true, eindekennis := e } = !e.einde_inroepbaar := by
  simp [Vertegenwoordiging.gebonden, Vertegenwoordigingsgrond.geldt, Vertegenwoordigingsaard.rechtshandelingInTitel, h]

/-- **De wederpartij krijgt niet allebei**: moet de gevolmachtigde schade vergoeden, dan is de volmachtgever niet gebonden, en is hij gebonden, dan is er geen schadeplicht. Dat geldt zolang alleen het einde speelt: zonder schijn (art. 3:61 lid 2) en zonder
bekrachtiging (art. 3:69). Soms krijgt zij geen van beide, zoals wanneer zij het einde kende. -/
theorem art3_76_nietAllebei (v : Vertegenwoordiging) (w : Bool) (he : v.geeindigd = true) (hs : v.schijn = none) (hb : v.bekrachtigd = none) :
    (art3_76_lid2_schade v.eindekennis w = true → v.gebonden = false) ∧ (v.gebonden = true → art3_76_lid2_schade v.eindekennis w = false) := by
  have h : art3_76_lid2_schade v.eindekennis w = true → v.gebonden = false := by
    intro h
    have hi : v.eindekennis.einde_inroepbaar = true := by simp_all [art3_76_lid2_schade, Eindekennis.einde_inroepbaar]
    simp [Vertegenwoordiging.gebonden, he, hs, hb, hi]
  refine ⟨h, fun hg => ?_⟩
  cases hx : art3_76_lid2_schade v.eindekennis w
  · rfl
  · simp [h hx] at hg

/-- **Bekrachtigt de oude baas alsnog, dan is hij gebonden hoewel het einde kon worden ingeroepen**, en met schijn die hij zelf wekte ook. Art. 3:76 lid 2 zegt niet dat de gevolmachtigde dan vrijuit gaat; of er nog schade is, blijft een feitelijke vraag. -/
theorem art3_76_welAllebei : let v : Vertegenwoordiging := { toereikend := true, geeindigd := true, eindekennis := { alleenVanGevolmachtigde := true } }
    art3_76_lid2_schade v.eindekennis true = true ∧ v.gebonden = false ∧ { v with bekrachtigd := some { op := 1 } }.gebonden = true ∧ { v with schijn := some ⟨true, true, true⟩ }.gebonden = true := by decide

/-- Wie door de handeling wordt gebonden. -/
@[artikel "3:66" 1, artikel "3:77"]
inductive Gebondene where
  | volmachtgever
  | erfgenamenVolmachtgever
  | wederpartij
  deriving DecidableEq, Repr

/-- Art. 3:66 lid 1 en 3:77: wie zijn gebonden? Is ondanks de dood van de volmachtgever krachtens de volmacht geldig gehandeld, dan zijn dat zijn erfgenamen en de wederpartij, "alsof de handeling bij het leven van de volmachtgever was verricht". `volmachtgeverOverleden`: hij was dood toen de handeling
werd verricht. `none`: hij werd uit anderen hoofde vertegenwoordigd en is dood; art. 3:78 noemt art. 3:77 niet, dus deze titel zegt niet wie dan gebonden is. -/
@[artikel "3:66" 1, artikel "3:77"]
def Vertegenwoordiging.gebondenen (v : Vertegenwoordiging) (volmachtgeverOverleden : Bool) : Option (List Gebondene) :=
  if !v.gebonden then some [] else if volmachtgeverOverleden then v.grondslag.pasToe .gebondenNaDood [.erfgenamenVolmachtgever, .wederpartij] else some [.volmachtgever, .wederpartij]

/-- **Verkoopt de gevolmachtigde na de dood van zijn opdrachtgever nog een partij bederfelijke waar, dan zitten de erfgenamen en de koper eraan vast.** Leeft de opdrachtgever, dan is hij het zelf. Kon het wachten, dan is de volmacht geëindigd en is niemand gebonden als de koper van het overlijden wist.
Voor een bewindvoerder of andere vertegenwoordiger zonder volmacht volgt dit niet uit deze titel. -/
theorem art3_77_erfgenamenGebonden (d op : Dag) (h : op ≤ jarenLater d 1) : let verkoop (spoed : Bool) : Vertegenwoordiging := { toereikend := true, geeindigd := Volmachteinde.doodVolmachtgever.beeindigt none && !art3_73_nogBevoegd .doodVolmachtgever d op false spoed, eindekennis := { wist := true } }
    (verkoop true).gebondenen true = some [.erfgenamenVolmachtgever, .wederpartij] ∧ (verkoop false).gebondenen true = some [] ∧ Vertegenwoordiging.gebondenen { toereikend := true } false = some [.volmachtgever, .wederpartij] ∧
    Vertegenwoordiging.gebondenen { toereikend := true, grondslag := .anders [] } true = none ∧ Vertegenwoordiging.gebondenen { toereikend := true, grondslag := .anders [] } false = some [.volmachtgever, .wederpartij] := by
  simp [art3_73_nogBevoegd, h]; decide

/-- **De bescherming van art. 3:61 lid 2 en 3 en art. 3:76 geldt niet bij een ouder, curator of bestuurder.** Wat hij binnen zijn bevoegdheid doet, bindt wel, en een onbevoegde handeling kan worden bekrachtigd. Bescherming tegen schijn moet dus uit een andere bepaling komen, zoals art. 3:36 of
art. 1:442 lid 1. -/
theorem art3_78_geenSchijn (e : Eindekennis) (s : Option Volmachtschijn) (b : Option Volmachtbeperking) : Vertegenwoordiging.gebonden { grondslag := .anders [], toereikend := false, schijn := s, beperking := b } = false ∧
    Vertegenwoordiging.gebonden { grondslag := .anders [], toereikend := true, geeindigd := true, eindekennis := e } = false ∧ Vertegenwoordiging.gebonden { grondslag := .anders [], toereikend := true } = true ∧
    Vertegenwoordiging.gebonden { grondslag := .anders [], toereikend := false, bekrachtigd := some { op := 1 } } = true := by
  simp [Vertegenwoordiging.gebonden, Vertegenwoordigingsgrond.geldt, Volmachtregel.overeenkomstig, Vertegenwoordigingsaard.rechtshandelingInTitel]; decide

/-- **Ook een ouder of bestuurder die te ver gaat, staat in voor zijn bevoegdheid en moet haar op verzoek bewijzen**, en ook hij kan zelf partij worden als hij te laat zegt voor wie hij koopt. Hij mag zelf onbekwaam zijn; dat maakt de handeling niet vernietigbaar (art. 3:63 lid 1). Dat het kind onbekwaam is, haalt de titel er niet bij (lid 2 is niet genoemd). Van de andere regels, zoals over het zelf wederpartij zijn, zegt art. 3:78 niets.
Brengt de wet iets anders mee, dan geldt de regel niet. -/
theorem art3_78_regels {α : Type} (x : α) (r : Volmachtregel) (w : List Volmachtregel) (h : r ∈ w) : let ouder : Vertegenwoordigingsgrond := .anders []
    ouder.pasToe .instaan (art3_70_staatIn false false false) = some true ∧ ouder.pasToe .bewijs (Bewijsvraag.magAfwijzen { terstondGevraagd := true }) = some true ∧ ouder.pasToe .naderTeNoemen (art3_67_zelfPartij none 8 9 false) = some true ∧
    ouder.pasToe .onbekwameVertegenwoordiger (art3_63_lid1_gebreken [.onbekwaamheid]) = some [] ∧ ouder.pasToe .bekendmakingEinde (Eindebekendmaking.werktTegenIedereen { bekendgemaaktZoalsBepaald := true }) = some true ∧
    ouder.pasToe .zelfWederpartij (art3_68_selbsteintritt none false) = none ∧ ouder.pasToe .wilEnKennis (Bepaler.beiden.kennisTelt true false) = none ∧ ouder.pasToe .onbekwameVertegenwoordigde (art3_63_lid2_geldigheid false .meerzijdig) = none ∧
    Vertegenwoordigingsgrond.volmacht.pasToe r x = some x ∧ (Vertegenwoordigingsgrond.anders w).pasToe r x = none := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, rfl, ?_⟩
  simp [Vertegenwoordigingsgrond.pasToe, Vertegenwoordigingsgrond.geldt, h]

end Wetgeving.BurgerlijkWetboek
