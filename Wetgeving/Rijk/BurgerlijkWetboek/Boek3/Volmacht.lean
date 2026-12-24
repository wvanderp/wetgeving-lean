import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Rechtshandelingen

/-!
# Burgerlijk Wetboek Boek 3, titel 3: volmacht (art. 3:60–3:78)

Bron: BWBR0005291, toestand 25 juni 2023 (`BWBR0005291_2023-06-25_0.xml`), geldend op de
peildatum 9 februari 2024. <https://wetten.overheid.nl/BWBR0005291/2024-02-09>

`Vertegenwoordiging.gebonden` beantwoordt de hoofdvraag: is de volmachtgever gebonden aan wat een ander in zijn naam deed? Dat kan door de volmacht zelf, door schijn (art. 3:61 lid 2), door bekrachtiging (art. 3:69) of doordat het einde van de volmacht
de wederpartij niet kan worden tegengeworpen (art. 3:76). Art. 3:79 staat bij `Schakelbepaling`.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater)

/-! ## Verlening en omvang (art. 3:60–3:65) -/

/-- Wat een volmacht omvat (art. 3:62). -/
@[artikel "3:62" 1, artikel "3:62" 2]
inductive Volmachtsoort where
  /-- Lid 1: alle zaken en alle rechtshandelingen, behalve wat ondubbelzinnig is uitgesloten. `beschikkingSchriftelijk`: schriftelijk en ondubbelzinnig ook voor daden van beschikking. -/
  | algemeen (beschikkingSchriftelijk : Bool)
  /-- Lid 2, eerste zin: bijzonder, in algemene bewoordingen. `beschikkingOndubbelzinnig`: ondubbelzinnig ook voor beschikking; schriftelijk hoeft niet. -/
  | bijzonder (beschikkingOndubbelzinnig : Bool)
  /-- Lid 2, tweede zin: voor een bepaald doel. -/
  | bepaaldDoel
  deriving DecidableEq, Repr

/-- De handeling die de gevolmachtigde verricht. Art. 3:60 lid 2: ook een verklaring in ontvangst nemen. -/
@[artikel "3:60" 2, artikel "3:62" 2]
structure Vertegenwoordigingshandeling where
  /-- Een daad van beschikking, zoals verkopen of bezwaren; anders beheer. -/
  beschikking : Bool
  /-- Valt binnen de zaken waarvoor de volmacht is gegeven. -/
  binnenOmschrijving : Bool := true
  /-- Kan dienen om het doel van de volmacht te bereiken. -/
  dienstigVoorDoel : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3:62: dekt de volmacht de handeling? -/
@[artikel "3:62" 1, artikel "3:62" 2]
def Volmachtsoort.dekt (v : Volmachtsoort) (h : Vertegenwoordigingshandeling) : Bool := h.binnenOmschrijving && match v with
  | .algemeen b | .bijzonder b => !h.beschikking || b
  | .bepaaldDoel => h.dienstigVoorDoel

/-- **"Regel al mijn zaken" is geen toestemming om het huis te verkopen, "verkoop mijn huis" is genoeg voor alles wat daarbij hoort.** -/
theorem art3_62_huis : (Volmachtsoort.algemeen false).dekt ⟨true, true, false⟩ = false ∧ Volmachtsoort.bepaaldDoel.dekt ⟨true, true, true⟩ = true := by decide

/-- Hoe een volmacht is verleend (art. 3:61 lid 1). -/
@[artikel "3:60" 1, artikel "3:61" 1]
inductive Volmachtverlening where
  | uitdrukkelijk
  | stilzwijgend
  deriving DecidableEq, Repr

/-- Art. 3:63: een onbekwame kan wel gevolmachtigde zijn (lid 1). Gaf een onbekwame de volmacht, dan staat de handeling ervoor alsof hij haar zelf had verricht (lid 2). -/
@[artikel "3:63" 1, artikel "3:63" 2]
def art3_63_geldigheid (volmachtgeverBekwaam _gevolmachtigdeBekwaam : Bool) (z : Zijdigheid) : Geldigheid := if volmachtgeverBekwaam then .geldig else Gebrek.onbekwaamheid.gevolg z

/-- **Een zestienjarige kan namens zijn oma een auto kopen, maar niet voor zichzelf**; gaf hij zelf een volmacht, dan helpt de bekwaamheid van de gevolmachtigde niet. -/
theorem art3_63_zestien (b : Bool) : art3_63_geldigheid true b .meerzijdig = .geldig ∧ art3_63_geldigheid false b .meerzijdig = .vernietigbaar := ⟨rfl, rfl⟩

/-- Wanneer een gevolmachtigde de volmacht aan een ander mag doorgeven (art. 3:64 en 3:74 lid 3). -/
@[artikel "3:64", artikel "3:74" 3]
inductive Substitutie where
  /-- Art. 3:64 a: nodig door de aard van de handelingen of volgens gebruik. -/
  | aardOfGebruik
  /-- b: noodzakelijk in het belang van de volmachtgever, die zelf niets kan regelen. -/
  | belangVolmachtgever
  /-- c: goederen buiten het land waar de gevolmachtigde woont. -/
  | goederenElders
  /-- Art. 3:74 lid 3: de volmacht is onherroepelijk verleend. -/
  | onherroepelijkeVolmacht
  | geen
  deriving DecidableEq, Repr

/-- `bepaling`: wat bij de verlening anders is bepaald. -/
@[artikel "3:64", artikel "3:74" 3]
def Substitutie.mag (s : Substitutie) (bepaling : Option Bool) : Bool := bepaling.getD (s != .geen)

/-- Art. 3:65: van gezamenlijk gevolmachtigden mag ieder alleen handelen, tenzij anders is bepaald. -/
@[artikel "3:65"]
def art3_65_alleenBevoegd (andersBepaald : Bool) : Bool := !andersBepaald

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

/-- Art. 3:67: wie handelt voor een nog te noemen volmachtgever, noemt hem op tijd (termijn uit wet, overeenkomst of gebruik, anders redelijk). Doet hij dat niet, dan is hij zelf partij, tenzij de overeenkomst anders zegt. -/
@[artikel "3:67" 1, artikel "3:67" 2]
def art3_67_zelfPartij (genoemdOp : Option Dag) (termijnTot : Dag) (overeenkomstAnders : Bool) : Bool := !genoemdOp.any (· ≤ termijnTot) && !overeenkomstAnders

/-- Art. 3:68: zelf wederpartij zijn van de volmachtgever kan alleen als de inhoud zo vaststaat dat belangen niet kunnen botsen, tenzij anders is bepaald. -/
@[artikel "3:68"]
def art3_68_selbsteintritt (bepaling : Option Bool) (inhoudStaatVast : Bool) : Bool := bepaling.getD inhoudStaatVast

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
  /-- Lid 4: gedeeltelijk of voorwaardelijk; een belanghebbende die een termijn stelde, hoeft dat niet te accepteren. -/
  geheelEnOnvoorwaardelijk : Bool := true
  deriving DecidableEq, Repr

/-- Art. 3:69 lid 1–4: werkt de bekrachtiging? -/
@[artikel "3:69" 1, artikel "3:69" 2, artikel "3:69" 3, artikel "3:69" 4]
def Bekrachtiging.werkt (b : Bekrachtiging) : Bool :=
  b.inVereisteVorm && (b.wederpartijWistVanOntbreken || !b.wederpartijWeesAf.any (· ≤ b.op)) && b.termijnTot.all (fun t => decide (b.op ≤ t) && b.geheelEnOnvoorwaardelijk)

/-- **Wie wist dat de volmacht ontbrak, kan niet meer terug**: zijn afwijzing houdt een bekrachtiging niet tegen, die van een onwetende wederpartij wel. -/
theorem art3_69_wist (a op : Dag) (h : a ≤ op) : Bekrachtiging.werkt { op := op, wederpartijWeesAf := some a } = false ∧
    Bekrachtiging.werkt { op := op, wederpartijWeesAf := some a, wederpartijWistVanOntbreken := true } = true := by simp [Bekrachtiging.werkt, h]

/-- Art. 3:69 lid 5: rechten die de volmachtgever voor de bekrachtiging aan een derde gaf, blijven. Wie eerst aan een ander leverde, kan de eerdere verkoop door de pseudo-gevolmachtigde niet ten koste van die ander bekrachtigen. -/
@[artikel "3:69" 5]
def art3_69_lid5_blijft (verleendOp bekrachtigdOp : Dag) : Bool := decide (verleendOp < bekrachtigdOp)

/-- Art. 3:70: de gevolmachtigde staat in voor de volmacht, tenzij de wederpartij het gebrek kende of moest begrijpen, of de volledige inhoud van de volmacht had gekregen. -/
@[artikel "3:70"]
def art3_70_staatIn (volmachtToereikend wederpartijMoestBegrijpen inhoudVolledigMeegedeeld : Bool) : Bool := !volmachtToereikend && !wederpartijMoestBegrijpen && !inhoudVolledigMeegedeeld

/-- Een vraag om bewijs van de volmacht (art. 3:71). -/
@[artikel "3:71" 1, artikel "3:71" 2]
structure Bewijsvraag where
  terstondGevraagd : Bool
  /-- Onverwijld een geschrift getoond of bevestigd door de volmachtgever. -/
  onverwijldGeleverd : Bool
  /-- Lid 2: de volmachtgever had de volmacht zelf gemeld, zij was volgens wet of gebruik bekendgemaakt, of zij volgt uit een aanstelling die de wederpartij kent. -/
  alBekend : Bool := false
  deriving DecidableEq, Repr

@[artikel "3:71" 1, artikel "3:71" 2]
def Bewijsvraag.magAfwijzen (b : Bewijsvraag) : Bool := b.terstondGevraagd && !b.onverwijldGeleverd && !b.alBekend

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

/-- Art. 3:74 lid 1: het beding dat de volmacht onherroepelijk is, of dat dood en curatele haar niet beëindigen. Het mag alleen voor een handeling in het belang van de gevolmachtigde of een derde. -/
@[artikel "3:74" 1]
structure Onherroepelijkheid where
  belangGevolmachtigdeOfDerde : Bool
  onherroepelijk : Bool := false
  overleeftDoodEnCuratele : Bool := false
  /-- "Tenzij anders blijkt": onherroepelijk sluit dood en curatele niet in. -/
  uitdrukkelijkNietBijDood : Bool := false
  /-- Lid 4: de rechtbank heeft de bepaling buiten werking gesteld. -/
  buitenWerkingGesteld : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3:72 en 3:74 lid 1, 2 en 4: eindigt de volmacht door deze gebeurtenis? Lid 2: de wederpartij mag aannemen dat aan het vereiste belang is voldaan, tenzij het tegendeel haar duidelijk was. -/
@[artikel "3:72", artikel "3:74" 1, artikel "3:74" 2, artikel "3:74" 4]
def Volmachteinde.beeindigt (e : Volmachteinde) (o : Option Onherroepelijkheid) (wederpartijMagAannemen : Bool := false) : Bool :=
  let geldig := o.any fun o => (o.belangGevolmachtigdeOfDerde || wederpartijMagAannemen) && !o.buitenWerkingGesteld
  match e with
  | .doodVolmachtgever | .curateleVolmachtgever => !(geldig && o.any fun o => o.overleeftDoodEnCuratele || (o.onherroepelijk && !o.uitdrukkelijkNietBijDood))
  | .herroeping => !(geldig && o.any (·.onherroepelijk))
  | .doodCurateleOfInsolventieGevolmachtigde anders => !anders
  | .insolventieVolmachtgever | .opzegging => true

/-- **Ook een onherroepelijke volmacht eindigt bij faillissement van de volmachtgever.** Art. 3:74 noemt alleen dood en curatele. -/
theorem art3_74_faillissement (o : Option Onherroepelijkheid) (b : Bool) : Volmachteinde.insolventieVolmachtgever.beeindigt o b = true := rfl

/-- **Een gewone volmacht helpt je kinderen niet meer zodra je onder curatele staat of overlijdt**, tenzij er een belang van hen of een derde mee gediend is en dat zo is bepaald. -/
theorem art3_72_gewoon : Volmachteinde.curateleVolmachtgever.beeindigt none = true ∧
    Volmachteinde.curateleVolmachtgever.beeindigt (some { belangGevolmachtigdeOfDerde := false, overleeftDoodEnCuratele := true }) = true := by decide

/-- Art. 3:73: wat de gevolmachtigde na het einde nog mag, tot een jaar later (lid 3): na dood of curatele van de volmachtgever het nodige voor het beheer van een onderneming, en na dood, curatele of eigen opzegging wat niet zonder nadeel kan
wachten. -/
@[artikel "3:73" 1, artikel "3:73" 2, artikel "3:73" 3]
def art3_73_nogBevoegd (e : Volmachteinde) (geeindigd op : Dag) (beheerOnderneming spoed : Bool) : Bool := decide (op ≤ jarenLater geeindigd 1) && match e with
  | .doodVolmachtgever | .curateleVolmachtgever => beheerOnderneming || spoed
  | .opzegging => spoed
  | _ => false

/-- **Na opzegging mag de gevolmachtigde spoedeisende zaken nog afmaken, na een herroeping niets meer.** -/
theorem art3_73_herroepen (g op : Dag) (b s : Bool) : art3_73_nogBevoegd .herroeping g op b s = false := by simp [art3_73_nogBevoegd]

/-- Art. 3:75: na het einde geeft de gevolmachtigde de papieren terug of laat hij het einde erop aantekenen; bij een notariële volmacht doet de notaris dat. Is misbruik te vrezen, dan bepaalt de voorzieningenrechter hoe het einde wordt
bekendgemaakt, zodat het tegen iedereen werkt. -/
@[artikel "3:75" 1, artikel "3:75" 2]
def art3_75_werktTegenIedereen (misbruikTeVrezen bekendgemaaktZoalsRechterBepaalde : Bool) : Bool := misbruikTeVrezen && bekendgemaaktZoalsRechterBepaalde

/-- Wat een wederpartij van het einde kon weten (art. 3:76 lid 1). -/
@[artikel "3:76" 1]
structure Eindekennis where
  /-- De wederpartij wist van het einde of van de oorzaak. -/
  wist : Bool := false
  /-- a: meegedeeld, of bekendgemaakt op een manier die volstaat. -/
  meegedeeldOfBekendgemaakt : Bool := false
  /-- b: de dood was algemeen bekend. -/
  doodAlgemeenBekend : Bool := false
  /-- c: de aanstelling waaruit de volmacht volgde, was kenbaar geëindigd. -/
  aanstellingKenbaarGeeindigd : Bool := false
  /-- d: de wederpartij kende de volmacht alleen van de gevolmachtigde zelf. -/
  alleenVanGevolmachtigde : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3:76 lid 1: kan het einde tegen de wederpartij worden ingeroepen? -/
@[artikel "3:76" 1]
def Eindekennis.einde_inroepbaar (e : Eindekennis) : Bool := e.wist || e.meegedeeldOfBekendgemaakt || e.doodAlgemeenBekend || e.aanstellingKenbaarGeeindigd || e.alleenVanGevolmachtigde

/-- Art. 3:76 lid 2: schadevergoeding door de gevolmachtigde die doorgaat, tegenover een wederpartij die van niets wist; niet als hij het zelf wist noch behoorde te weten. -/
@[artikel "3:76" 2]
def art3_76_lid2_schade (e : Eindekennis) (gevolmachtigdeWistOfHadMoetenWeten : Bool) : Bool := !e.wist && gevolmachtigdeWistOfHadMoetenWeten

/-- Een ontslagen vertegenwoordiger kan zijn oude baas nog aan een vaste klant binden: die kende de volmacht van de baas zelf en hoorde niets van het ontslag. -/
example : ({} : Eindekennis).einde_inroepbaar = false ∧ ({ alleenVanGevolmachtigde := true } : Eindekennis).einde_inroepbaar = true := by decide

/-! ## Is de volmachtgever gebonden? (art. 3:61, 3:66 en 3:77) -/

/-- De feiten rond één handeling in naam van een ander. -/
@[artikel "3:61" 2, artikel "3:61" 3, artikel "3:66" 1]
structure Vertegenwoordiging where
  inNaamVanAnder : Bool := true
  /-- De volmacht dekt de handeling (`Volmachtsoort.dekt`), afgezien van het einde. -/
  toereikend : Bool
  /-- De volmacht is geëindigd (`Volmachteinde.beeindigt`) en art. 3:73 geldt niet. -/
  geeindigd : Bool := false
  eindekennis : Eindekennis := {}
  /-- Art. 3:61 lid 2: de wederpartij nam door een verklaring of gedraging van de volmachtgever een toereikende volmacht aan, en mocht dat redelijkerwijs. -/
  schijn : Bool := false
  /-- Art. 3:61 lid 3: alleen in strijd met een ongebruikelijke beperking in een openbaar gemaakte volmacht, die de wederpartij niet kende. -/
  alleenOngebruikelijkeBeperking : Bool := false
  bekrachtigd : Option Bekrachtiging := none
  deriving DecidableEq, Repr

/-- Is degene in wiens naam is gehandeld gebonden? -/
@[artikel "3:61" 2, artikel "3:61" 3, artikel "3:66" 1, artikel "3:69" 1, artikel "3:76" 1]
def Vertegenwoordiging.gebonden (v : Vertegenwoordiging) : Bool := v.inNaamVanAnder &&
  (((v.toereikend || v.alleenOngebruikelijkeBeperking) && (!v.geeindigd || !v.eindekennis.einde_inroepbaar)) || v.schijn || v.bekrachtigd.any (·.werkt))

/-- **De schijn moet van de volmachtgever komen.** Zegt alleen de tussenpersoon dat hij bevoegd is, dan is er geen schijn in de zin van art. 3:61 lid 2, en is de opgegeven volmachtgever zonder bekrachtiging nergens aan gebonden. De
tussenpersoon staat dan wel zelf in (art. 3:70). -/
theorem art3_61_alleenTussenpersoon : Vertegenwoordiging.gebonden { toereikend := false } = false ∧ art3_70_staatIn false false false = true := by decide

/-- Art. 3:77: is na de dood van de volmachtgever nog geldig gehandeld, dan zijn de erfgenamen en de wederpartij gebonden alsof hij nog leefde. Kon het einde niet worden ingeroepen (art. 3:76), dan is de handeling geldig in die zin. -/
@[artikel "3:77"]
def art3_77_erfgenamenGebonden (v : Vertegenwoordiging) : Bool := v.gebonden

/-- De artikelen die ook gelden voor een vertegenwoordiger zonder volmacht, zoals een ouder, curator of bestuurder (art. 3:78), als de wet niet anders meebrengt. -/
@[artikel "3:78"]
def art3_78_overeenkomstig : List String := ["3:63 lid 1", "3:66 lid 1", "3:67", "3:69", "3:70", "3:71", "3:75 lid 2"]

/-- **De schijn van art. 3:61 lid 2 staat niet in die lijst.** Bij een ouder of bewindvoerder moet bescherming dus uit een andere bepaling komen, zoals art. 3:36 of art. 1:442 lid 2. -/
theorem art3_78_geenSchijn : "3:61 lid 2" ∉ art3_78_overeenkomstig := by decide

end Wetgeving.BurgerlijkWetboek
