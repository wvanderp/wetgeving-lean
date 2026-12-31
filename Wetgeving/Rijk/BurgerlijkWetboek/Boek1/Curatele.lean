import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Mentorschap
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.VoogdijBewind
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Voogdij
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Woonplaats

/-!
# Burgerlijk Wetboek Boek 1, titel 16: curatele (art. 1:380–1:391)

Bron: BWBR0002656, toestand 5 juli 2025 (`BWBR0002656_2025-07-05_0.xml`).
<https://wetten.overheid.nl/BWBR0002656/2025-07-05>

De grond en de werking (art. 1:378 lid 1 en 2, 1:381 lid 1) staan in `CurateleEnGezag.lean`, wat curatele met bewind en mentorschap deelt in `Beschermingsmaatregelen.lean`. Voor de zorg geldt art. 1:453 en 1:454 (`Mentorschap.lean`).
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Het provisionele bewind (art. 1:380) -/

/-- Hoe een rechter bij het verzoek om curatele betrokken is. -/
@[artikel "1:380" 1, artikel "1:380" 4]
inductive RechterBijCurateleverzoek where
  | aanhangig
  /-- Het verzoek was laatstelijk bij hem aanhangig. -/
  | laatstelijkAanhangig
  | andereRechter
  deriving DecidableEq, Repr

/-- Art. 1:380 lid 1 en 4: welke rechter een provisionele bewindvoerder kan benoemen, "desverzocht of ambtshalve", en die beschikking "te allen tijde" kan wijzigen of intrekken. -/
@[artikel "1:380" 1, artikel "1:380" 4]
def art1_380_bevoegd (r : RechterBijCurateleverzoek) : Bool := r != .andereRechter

/-- Over welke goederen het provisionele bewind gaat (lid 2). -/
@[artikel "1:380" 2]
inductive ProvisioneleOmvang where
  | alleGoederen
  | bepaalde (goederen : List String)
  deriving DecidableEq, Repr

/-- Wat de betrokkene met een goed wil doen (lid 2, vierde zin). -/
@[artikel "1:380" 2]
inductive ProvisioneleHandeling where
  | beheer
  /-- Beschikken, of een overeenkomst aangaan die daartoe strekt. -/
  | beschikking
  deriving DecidableEq, Repr

/-- Een tijdelijke bewindvoerder terwijl het verzoek om curatele loopt. -/
@[artikel "1:380" 1, artikel "1:380" 2, artikel "1:380" 3]
structure ProvisioneelBewind where
  omvang : ProvisioneleOmvang
  /-- Lid 1: het tijdstip van inwerkingtreding dat de beschikking vermeldt. -/
  vanaf : Dag
  /-- Het einde: door intrekking (lid 4) of volgens art. 1:383 lid 11 en 12 (`Curateleverzoekuitkomst.provisioneelEinde`). -/
  einde : Option Dag := none
  /-- Wat de rechter de betrokkene toch zelf liet doen, per goed. -/
  zelfToegestaan : List (String × ProvisioneleHandeling) := []
  /-- Andere bevoegdheden die de rechter de bewindvoerder toekende. -/
  andereBevoegdheden : List String := []
  /-- Lid 3: nieuwe schulden zijn niet op deze goederen te verhalen; de dag waarop de benoeming is bekendgemaakt (art. 1:390). -/
  schuldenUitgeslotenSinds : Option Dag := none
  deriving DecidableEq, Repr

def ProvisioneelBewind.omvat (p : ProvisioneelBewind) (goed : String) : Bool := match p.omvang with
  | .alleGoederen => true
  | .bepaalde gs => gs.contains goed

def ProvisioneelBewind.looptOp (p : ProvisioneelBewind) (op : Dag) : Bool := decide (p.vanaf ≤ op) && p.einde.all (op < ·)

/-- Art. 1:380 lid 2: over deze goederen kan de betrokkene alleen met medewerking van de bewindvoerder beheren en beschikken, "voor zover de rechter niet anders bepaalt"; voor de rest is hij nog bekwaam. -/
@[artikel "1:380" 2]
def ProvisioneelBewind.magZelf (p : ProvisioneelBewind) (op : Dag) (goed : String) (h : ProvisioneleHandeling) (medewerking : Bool) : Bool :=
  !(p.looptOp op && p.omvat goed) || p.zelfToegestaan.contains (goed, h) || medewerking

/-- Lid 2, derde zin: heeft de bewindvoerder deze andere bevoegdheid? Alleen als de rechter haar toekende en een curator haar ook zou hebben. -/
@[artikel "1:380" 2]
def ProvisioneelBewind.heeftBevoegdheid (p : ProvisioneelBewind) (op : Dag) (bevoegdheid : String) (curatorHeeftHaar : Bool) : Bool := p.looptOp op && p.andereBevoegdheden.contains bevoegdheid && curatorHeeftHaar

/-- Art. 1:380 lid 3: kan een schuld van dag `schuldOp` op dag `op` op dit goed worden verhaald? Niet als de rechter dat uitsloot, de schuld van na de bekendmaking is en het goed onder het bewind viel, "gedurende dit bewind en de curatele, indien deze volgt". -/
@[artikel "1:380" 3]
def ProvisioneelBewind.verhaalMogelijk (p : ProvisioneelBewind) (goed : String) (schuldOp op : Dag) (gevolgdeCuratele : Option Curatele := none) : Bool :=
  !(p.schuldenUitgeslotenSinds.any (· < schuldOp) && p.omvat goed && (p.looptOp op || gevolgdeCuratele.any (art1_381_onderCuratele · op)))

/-- **Bij een bewind over alles valt ook een later geërfd schilderij eronder.** Mag iemand van de rechter zijn betaalrekening zelf beheren, dan geeft dat zijn huis nog niet vrij. -/
theorem art1_380_magZelf : let p : ProvisioneelBewind := { omvang := .alleGoederen, vanaf := 10, einde := some 50, zelfToegestaan := [("betaalrekening", .beheer)] }
    p.magZelf 20 "schilderij" .beschikking false = false ∧ p.magZelf 20 "betaalrekening" .beheer false = true ∧ p.magZelf 20 "betaalrekening" .beschikking false = false ∧ p.magZelf 20 "huis" .beheer false = false ∧
      p.magZelf 20 "huis" .beschikking true = true ∧ p.magZelf 50 "huis" .beschikking false = true ∧ p.magZelf 9 "huis" .beschikking false = true ∧
      { p with omvang := .bepaalde ["huis"] }.magZelf 20 "auto" .beschikking false = true := by decide

/-- **Een nieuwe schuld is niet te verhalen op het huis onder bewind, wel op de auto daarbuiten**, en na het bewind en de curatele ook weer op het huis. -/
theorem art1_380_verhaal : let p : ProvisioneelBewind := { omvang := .bepaalde ["huis"], vanaf := 10, einde := some 50, schuldenUitgeslotenSinds := some 12 }
    let c : Curatele := { uitgesproken := 49, vervangenOfOpgeheven := some 200 }
    p.verhaalMogelijk "huis" 20 30 = false ∧ p.verhaalMogelijk "auto" 20 30 = true ∧ p.verhaalMogelijk "huis" 11 30 = true ∧ p.verhaalMogelijk "huis" 12 30 = true ∧ p.verhaalMogelijk "huis" 20 60 = true ∧
      p.verhaalMogelijk "huis" 20 60 (some c) = false ∧ p.verhaalMogelijk "huis" 20 200 (some c) = true ∧ { p with schuldenUitgeslotenSinds := none }.verhaalMogelijk "huis" 20 30 = true := by decide

/-- **De rechter kan de provisionele bewindvoerder niets geven wat een curator niet heeft**, en alleen de rechter bij wie het verzoek loopt of het laatst liep, gaat erover. -/
theorem art1_380_grens (p : ProvisioneelBewind) (d : Dag) (b : String) : p.heeftBevoegdheid d b false = false ∧ ({ omvang := .alleGoederen, vanaf := 10, andereBevoegdheden := ["post openen"] } : ProvisioneelBewind).heeftBevoegdheid 10 "post openen" true = true ∧
    [RechterBijCurateleverzoek.aanhangig, .laatstelijkAanhangig, .andereRechter].map art1_380_bevoegd = [true, true, false] := by
  refine ⟨by simp [ProvisioneelBewind.heeftBevoegdheid], by decide, by decide⟩

/-- Hoe het verzoek om curatele afloopt. -/
@[artikel "1:383" 11, artikel "1:383" 12]
inductive Curateleverzoekuitkomst where
  /-- De beschikking waarin de curator is benoemd. -/
  | curatorBenoemd (b : Beschermingsbeschikking)
  /-- `gewijsde`: als de afwijzing al onherroepelijk is; `rechterBepaalt`: een ander tijdstip. -/
  | afgewezen (uitspraak : Dag) (gewijsde : Option Dag) (rechterBepaalt : Option Dag)
  deriving DecidableEq, Repr

/-- Art. 1:383 lid 11 en 12: het provisioneel bewind eindigt op de dag dat de taak van de curator begint, of bij een afwijzing de dag na de uitspraak, tenzij de rechter anders bepaalt; uiterlijk de dag nadat de afwijzing onherroepelijk is. -/
@[artikel "1:383" 11, artikel "1:383" 12]
def Curateleverzoekuitkomst.provisioneelEinde : Curateleverzoekuitkomst → Dag
  | .curatorBenoemd b => b.taakVanaf
  | .afgewezen uitspraak gewijsde rechter =>
      let dag := rechter.getD (uitspraak + 1)
      (gewijsde.map (min dag <| · + 1)).getD dag

/-- **De provisionele bewindvoerder blijft tot de curator begint**, dus ook in de dagen dat de betrokkene al onbekwaam is (`art1_383_gat`). -/
theorem art1_383_provisioneelEinde : let b : Beschermingsbeschikking := { maatregel := .curatele, uitgesproken := 98, verzonden := 100 }
    (Curateleverzoekuitkomst.curatorBenoemd b).provisioneelEinde = 101 ∧ b.werktVanaf = 98 ∧ (Curateleverzoekuitkomst.afgewezen 100 none none).provisioneelEinde = 101 ∧ (Curateleverzoekuitkomst.afgewezen 100 none (some 150)).provisioneelEinde = 150 ∧
      (Curateleverzoekuitkomst.afgewezen 100 (some 130) (some 150)).provisioneelEinde = 131 ∧ (Curateleverzoekuitkomst.afgewezen 100 (some 130) none).provisioneelEinde = 101 := by decide

/-- Art. 1:383 lid 11, derde zin: aan wie de provisionele bewindvoerder rekening aflegt als er een curator komt: aan de curator, "ten overstaan van de kantonrechter", of aan de kantonrechter zelf als hij zelf curator wordt. Bij een afwijzing (lid 12) zegt de wet het niet. -/
@[artikel "1:383" 11]
def Curateleverzoekuitkomst.rekeningAan (u : Curateleverzoekuitkomst) (wordtZelfCurator : Bool) : Option Verantwoordingsontvanger := match u with
  | .curatorBenoemd _ => some (if wordtZelfCurator then .kantonrechter else .opvolger)
  | .afgewezen .. => none

/-- **Niemand keurt zijn eigen rekening goed**: wie van provisioneel bewindvoerder curator wordt, legt rekening af aan de kantonrechter. -/
theorem art1_383_rekening (b : Beschermingsbeschikking) (d : Dag) (g r : Option Dag) (z : Bool) : (Curateleverzoekuitkomst.curatorBenoemd b).rekeningAan true = some .kantonrechter ∧ (Curateleverzoekuitkomst.curatorBenoemd b).rekeningAan false = some .opvolger ∧
    (Curateleverzoekuitkomst.afgewezen d g r).rekeningAan z = none := ⟨rfl, rfl, rfl⟩

/-! ## Handelingsbekwaamheid (art. 1:381 en 1:382) -/

/-- Art. 1:386 lid 1: op het bewind van de curator zijn de regels voor de voogd van toepassing, dus ook de machtigingen van art. 1:345–1:353. -/
@[artikel "1:386" 1]
def art1_386_machtigingNodig (h : Voogdhandeling) : Bool := h.kantonrechterNodig

/-- Is de curator bevoegd de handeling voor de betrokkene te verrichten? Zonder de machtiging die hij nodig heeft niet, tenzij de kantonrechter het goed volgens art. 1:357 aanwees (`maatregel`). -/
@[artikel "1:381" 3, artikel "1:386" 1]
def curatorBevoegd (h : Voogdhandeling) (machtiging : Bool) (maatregel : Option Maatregelkosten := none) : Bool := h.toegestaan machtiging maatregel

/-- Wat iemand onder curatele wil doen. -/
@[artikel "1:381" 2, artikel "1:381" 3, artikel "1:381" 4, artikel "1:381" 5, artikel "1:381" 6, artikel "1:382"]
inductive Curandushandeling where
  /-- Een vermogensrechtelijke handeling. `curatorGemachtigd`: de curator heeft er een machtiging van de kantonrechter voor, of diens aanwijzing van art. 1:357. Standaard een handeling die geen machtiging vraagt, zoals een gewone koop. -/
  | gewoon (h : Voogdhandeling := .overig) (curatorGemachtigd : Bool := false)
  /-- Besteden van geld dat de curator voor levensonderhoud gaf, waarvoor het bedoeld is (lid 5). -/
  | leefgeld (volgensBestemming : Bool)
  /-- Procederen over de curatele zelf (lid 6). -/
  | procederenOverCuratele
  /-- Trouwen op dag `op`; `kantonrechter`: diens toestemming (art. 1:37 en 1:38). -/
  | trouwen (kantonrechter : Option Rechterstoestemming) (op : Dag)
  /-- Een andere familierechtelijke handeling, zoals erkennen (art. 1:382). De curator kan die niet voor hem verrichten. -/
  | familierechtelijk
  /-- Een rechtshandeling over verzorging, verpleging, behandeling en begeleiding: hierop past lid 4 art. 1:453 en 1:454 toe. `bevoegdDoorWet`: uit een wet of verdrag volgt dat hij toch bevoegd is. Gekozen lezing: wie hier niet bevoegd is, is volgens lid 2 onbekwaam (art. 3:32),
want lid 4 noemt art. 1:457 niet, dat bij mentorschap het gevolg regelt. Andere lezing: hij is alleen onbevoegd, zoals onder mentorschap. -/
  | zorg (bevoegdDoorWet : Bool)
  /-- Een handeling waarover een andere bepaling zegt of hij bekwaam is, "voor zover de wet niet anders bepaalt" (lid 2 en art. 1:382): een testament (art. 4:55), erkennen met toestemming van de kantonrechter (art. 1:204 lid 5). -/
  | eldersBepaald (bekwaam : Bool)
  deriving DecidableEq, Repr

/-- De toestemming van de curator (lid 3); `voorDeze`: zij ziet op de handeling waar het om gaat. -/
@[artikel "1:381" 3]
inductive Curatortoestemming where
  | geen
  /-- Voor een bepaalde handeling; vormvrij. -/
  | handeling (voorDeze : Bool)
  /-- Voor een bepaald doel; alleen schriftelijk. -/
  | doel (schriftelijk voorDeze : Bool)
  /-- Voor alles; dat kan niet ("slechts ... voor een bepaalde rechtshandeling of voor een bepaald doel"). -/
  | algemeen
  deriving DecidableEq, Repr

/-- Is er voor deze handeling een geldige toestemming volgens lid 3? -/
@[artikel "1:381" 3]
def Curatortoestemming.geldig : Curatortoestemming → Bool
  | .geen | .algemeen => false
  | .handeling voorDeze => voorDeze
  | .doel schriftelijk voorDeze => schriftelijk && voorDeze

/-- Ziet de toestemming op deze handeling, wat de vorm ook is? Zo telt zij in de zorg, waar art. 1:453 lid 2 geen vorm of bepaaldheid eist. -/
@[artikel "1:381" 4]
def Curatortoestemming.omvatDeze : Curatortoestemming → Bool
  | .geen => false
  | .algemeen => true
  | .handeling voorDeze | .doel _ voorDeze => voorDeze

/-- Art. 1:381 lid 2–6 en 1:382: is iemand onder curatele bekwaam (in de zorg: bevoegd)? Met toestemming alleen "voor zover [de curator] bevoegd is die rechtshandelingen voor de onder curatele gestelde te verrichten". Trouwen volgt art. 1:37 en 1:38. Bij twee gronden: `bepalendeGrond`. -/
@[artikel "1:381" 2, artikel "1:381" 3, artikel "1:381" 4, artikel "1:381" 5, artikel "1:381" 6, artikel "1:382"]
def Curandushandeling.bekwaam (h : Curandushandeling) (grond : Art1_378_Grond) (t : Curatortoestemming) : Bool := match h with
  | .gewoon v gemachtigd => t.geldig && curatorBevoegd v gemachtigd
  | .leefgeld v => v || t.geldig
  | .procederenOverCuratele => true
  | .trouwen kantonrechter op => (({ geboren := ⟨0, 1, 1⟩, curatele := some grond, toestemmingCurator := t.geldig, toestemmingKantonrechter := kantonrechter } : Aanstaande).curatelebeletsel op).isEmpty
  | .familierechtelijk => grond == .drankOfDrugs
  | .zorg wet => ({ over := .zorg, rechtshandeling := true, toestemmingMentor := t.omvatDeze, bevoegdDoorWet := wet } : Mentorhandeling).betrokkeneBevoegd
  | .eldersBepaald b => b

/-- **Een verslaafde onder curatele kan zelf een kind erkennen, iemand met dementie niet zonder rechter.** Met zijn huis kan geen van beiden iets doen zonder de curator. -/
theorem art1_382_verslaafde : Curandushandeling.familierechtelijk.bekwaam .drankOfDrugs .geen = true ∧ Curandushandeling.familierechtelijk.bekwaam .toestand .geen = false ∧
    ∀ g m, (Curandushandeling.gewoon (.beschikken none) m).bekwaam g .geen = false := by refine ⟨rfl, rfl, fun g m => rfl⟩

/-- **"Je mag een auto kopen" kan mondeling, "je mag je inboedel inrichten" alleen op papier, "doe maar wat je wilt" helemaal niet.** Bij een minderjarige (art. 1:234 lid 2) geldt die vormeis niet. -/
theorem art1_381_vorm (g : Art1_378_Grond) : let koop := Curandushandeling.gewoon .overig false
    koop.bekwaam g (.handeling true) = true ∧ koop.bekwaam g (.doel false true) = false ∧ koop.bekwaam g (.doel true true) = true ∧ koop.bekwaam g .algemeen = false ∧ koop.bekwaam g (.handeling false) = false := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **De curator kan geen toestemming geven voor wat hij zelf niet mag.** Vindt hij goed dat de betrokkene zijn huis verkoopt, dan is die pas bekwaam als de kantonrechter de curator had gemachtigd (art. 1:386 lid 1 met 1:345 lid 1 onder a). -/
theorem art1_381_huis (g : Art1_378_Grond) (t : Curatortoestemming) (h : Voogdhandeling) : (art1_386_machtigingNodig h = true → (Curandushandeling.gewoon h false).bekwaam g t = false) ∧
    (Curandushandeling.gewoon (.beschikken none) false).bekwaam g (.handeling true) = false ∧ (Curandushandeling.gewoon (.beschikken none) true).bekwaam g (.handeling true) = true := by
  refine ⟨fun k => by
    have k' : h.kantonrechterNodig = true := k
    simp [Curandushandeling.bekwaam, curatorBevoegd, Voogdhandeling.toegestaan, k'], by cases g <;> rfl, by cases g <;> rfl⟩

/-- **Boodschappen van zijn leefgeld kan iemand onder curatele zelf doen, en hij kan zelf vragen om de curatele op te heffen.** Geeft hij het leefgeld aan iets anders uit, dan heeft hij toestemming nodig. -/
theorem art1_381_leefgeld (g : Art1_378_Grond) (t : Curatortoestemming) : (Curandushandeling.leefgeld true).bekwaam g .geen = true ∧ (Curandushandeling.leefgeld false).bekwaam g .geen = false ∧ (Curandushandeling.leefgeld false).bekwaam g (.handeling true) = true ∧
    Curandushandeling.procederenOverCuratele.bekwaam g t = true := ⟨rfl, rfl, rfl, rfl⟩

/-- **In de zorg telt ook een mondelinge toestemming voor alle behandelingen, en gaat een andere wet voor.** Daar geldt art. 1:453, niet lid 3. -/
theorem art1_381_zorg (g : Art1_378_Grond) (t : Curatortoestemming) : (Curandushandeling.zorg false).bekwaam g (.doel false true) = true ∧ (Curandushandeling.zorg false).bekwaam g .algemeen = true ∧ (Curandushandeling.zorg false).bekwaam g .geen = false ∧
    (Curandushandeling.zorg true).bekwaam g t = true ∧ (Curandushandeling.eldersBepaald true).bekwaam g t = true ∧ (Curandushandeling.eldersBepaald false).bekwaam g t = false := by
  refine ⟨rfl, rfl, rfl, ?_, rfl, rfl⟩
  simp [Curandushandeling.bekwaam, Mentorhandeling.betrokkeneBevoegd]

/-- **Een verslaafde onder curatele kan niet trouwen als zijn curator weigert**, tenzij de kantonrechter het goedvindt; art. 1:382 helpt niet, want art. 1:37 bepaalt anders. Bij een geestelijke toestand helpt de curator niet en moet het van de kantonrechter komen. -/
theorem art1_382_trouwen (op : Dag) : (Curandushandeling.trouwen none op).bekwaam .drankOfDrugs .geen = false ∧ (Curandushandeling.trouwen none op).bekwaam .drankOfDrugs (.handeling true) = true ∧
    (∀ t, (Curandushandeling.trouwen none op).bekwaam .toestand t = false) ∧
    (∀ g, (Curandushandeling.trouwen (some { beschikking := Datum.nr ⟨2024, 3, 1⟩ }) (Datum.nr ⟨2024, 3, 16⟩)).bekwaam g .geen = true) := by
  refine ⟨rfl, rfl, fun t => rfl, fun g => ?_⟩
  cases g <;> decide +kernel

/-! ## De curator (art. 1:385 en 1:386) -/

/-- Art. 1:385 lid 1: welke voogdijregels ook voor de curator gelden: art. 1:250, 1:280 onder b, 1:281 lid 1 a en lid 2 (`Beschermingsmaatregel.ontslagVanaf`), 1:322 lid 1 a en c, 1:324, 1:336 en 1:372–1:377. Hier de ontslaggronden van art. 1:322: onder b, de
pensioenleeftijd, ontbreekt, en lid 2 over twee voogden ook. Een curator heeft ze niet nodig: op eigen verzoek kan hij altijd worden ontslagen (onder d). -/
@[artikel "1:385" 1]
def art1_385_ontslaggrond (o : Ontslaggrond) : Bool := o != .pensioenleeftijd && o.mogelijk false false

/-- **Een voogd heeft een van de drie gronden nodig om te stoppen, en met zijn tweeën moeten zij allebei willen; een curator kan altijd zelf ontslag vragen.** Een overname door iemand die niet bevoegd is, helpt geen van beiden. -/
theorem art1_385_eigenVerzoek (o : Ontslaggrond) (i : Bool) (g : Beschermingsgrond) (b : Beschermer) : o.mogelijk true false = false ∧ (Ontslaggrond.overname false i).mogelijk false false = false ∧ art1_385_ontslaggrond (.overname false i) = false ∧
    art1_385_ontslaggrond (.overname true true) = true ∧ art1_385_ontslaggrond (.gebrekSindsAanvang true) = true ∧ art1_385_ontslaggrond .pensioenleeftijd = false ∧ Beschermingsmaatregel.curatele.ontslaan g .beschermer b false = true := by
  refine ⟨by simp [Ontslaggrond.mogelijk], by cases i <;> rfl, by cases i <;> rfl, rfl, rfl, rfl, by simp [Beschermingsmaatregel.ontslaan]⟩

/-- Art. 1:385 lid 1 onder b: de rechter die bij de voogdij beslist, is bij de curatele de kantonrechter. -/
@[artikel "1:385" 1]
def CuratorBenoemer.bijCuratele (_r : CuratorBenoemer) : CuratorBenoemer := .kantonrechter

/-- Art. 1:385 lid 1 met 1:250: wie een bijzondere curator benoemt als de belangen van de curator en de betrokkene strijden. `none`: niemand, want er is geen strijd of de rechter vindt het niet nodig. -/
@[artikel "1:385" 1]
def art1_385_bijzondereCurator (belangenstrijd noodzakelijk zaakAanhangig overVermogen : Bool) : Option CuratorBenoemer := (art1_250_benoemer false belangenstrijd noodzakelijk zaakAanhangig overVermogen).map (·.bijCuratele)

/-- **Verkoopt de curator het huis aan zichzelf, dan benoemt altijd de kantonrechter een bijzondere curator**, ook waar het bij een kind de rechtbank is. -/
theorem art1_385_belangenstrijd (z v : Bool) : art1_385_bijzondereCurator true true z v = some .kantonrechter ∧ art1_385_bijzondereCurator false true z v = none ∧ art1_250_benoemer false true true false false = some .rechtbank := by cases z <;> cases v <;> decide

/-- Art. 1:385 lid 1 onder a met 1:280 onder b: moet de curator zich eerst bereid verklaren? Een ouder niet; de rechter vergewist zich wel van zijn bereidheid (art. 1:383 lid 1). -/
@[artikel "1:385" 1]
def art1_385_bereidverklaringNodig (ouder : Bool) : Bool := !ouder

/-- Art. 1:385 lid 1 met 1:324 lid 1: staat de curator zelf onder curatele, is hij minderjarig, of zijn zijn geestvermogens blijvend zo gestoord dat hij de taak niet kan uitoefenen (art. 1:246), dan ontslaat de kantonrechter hem; zijn er twee, dan gaat de ander alleen door (art. 1:324 lid 3), tenzij die ook onbevoegd is (`medecuratorOok`). -/
@[artikel "1:385" 1]
def art1_385_onbevoegdOntslag (geboren op : Datum) (curatelen : List Curatele) (stoornis tijdelijk medecurator : Bool) (medecuratorOok : Bool := false) : Bool :=
  art1_324_ontslag (art1_246_onbevoegd geboren op curatelen (stoornis := stoornis) (tijdelijk := tijdelijk)) medecurator medecuratorOok

/-- **Een moeder hoeft geen verklaring af te leggen om curator te worden, maar kan zo niet worden benoemd als zij niet wil.** Komt zij zelf onder curatele of raakt zij blijvend dement, dan ontslaat de kantonrechter haar, ook als haar medecurator hetzelfde overkomt; bij een tijdelijke stoornis niet op deze grond. -/
theorem art1_385_moeder : art1_385_bereidverklaringNodig true = false ∧ art1_385_bereidverklaringNodig false = true ∧ Beschermingsmaatregel.curatele.benoembaar { naaste := true, bereid := false } = false ∧
    art1_385_onbevoegdOntslag ⟨1960, 1, 1⟩ ⟨2024, 2, 9⟩ [{ uitgesproken := Datum.nr ⟨2024, 1, 1⟩ }] false false false = true ∧ art1_385_onbevoegdOntslag ⟨1960, 1, 1⟩ ⟨2024, 2, 9⟩ [] false false false = false ∧
    art1_385_onbevoegdOntslag ⟨1960, 1, 1⟩ ⟨2024, 2, 9⟩ [] true false false = true ∧ art1_385_onbevoegdOntslag ⟨1960, 1, 1⟩ ⟨2024, 2, 9⟩ [] true true false = false ∧
    art1_385_onbevoegdOntslag ⟨1960, 1, 1⟩ ⟨2024, 2, 9⟩ [] true false true = false ∧ art1_385_onbevoegdOntslag ⟨1960, 1, 1⟩ ⟨2024, 2, 9⟩ [] true false true true = true := by decide +kernel

/-- Art. 1:385 lid 1 met 1:336: de curator zorgt dat de betrokkene "overeenkomstig diens vermogen wordt verzorgd"; hij hoeft dat niet zelf te doen. -/
@[artikel "1:385" 1]
def art1_385_verzorging : Verzorgingsplicht := voogdVerzorgingsplicht false

/-- Art. 1:385 lid 1 met 1:373: aan wie de curator de eindrekening doet: aan de betrokkene als de curatele voorbij is, aan zijn erfgenamen, aan de medecurator die alleen doorgaat, of aan zijn opvolger. `vervangenDoorBewind`: er kwam een bewind over zijn vermogen voor in de plaats (art. 1:389 lid 1 onder c); de nieuwe
bewindvoerder is dan "zijn opvolger in het bewind". -/
@[artikel "1:385" 1, artikel "1:389" 1]
def art1_385_eindrekeningAan (betrokkeneOverleden curateleVoorbij vervangenDoorBewind medecuratorGaatDoor : Bool) : Rekeningontvanger :=
  art1_373_aan betrokkeneOverleden (curateleVoorbij && !vervangenDoorBewind) (medecuratorGaatDoor && !vervangenDoorBewind)

/-- Art. 1:385 lid 1 onder e: ten overstaan van welke kantonrechter: "de bij het einde van zijn bewind ter zake bevoegde", dus die van de eigen woonplaats van de betrokkene op dat moment (art. 1:12 lid 4). Bij een voogd is het die van de voogd zelf (art. 1:374 lid 1). -/
@[artikel "1:385" 1]
def art1_385_eindrekeningBij (betrokkeneBijEinde : Woonpersoon) : Option Plaats := betrokkeneBijEinde.woonplaats .bevoegdeRechterBescherming

/-- **De eindrekening gaat naar de rechter van de betrokkene, niet naar die van de curator**, waar die ook woont. De rekening zelf is voor de betrokkene als hij weer vrij is, maar voor de nieuwe bewindvoerder als er een bewind voor de curatele in de plaats komt. -/
theorem art1_385_eindrekening (e : Woonsituatie) (c : Option Plaats) (v m b : Bool) : art1_385_eindrekeningBij { eigen := e, afhankelijk := .curatele c } = e.woonplaats ∧ art1_385_eindrekeningAan true v b m = .erfgenamen ∧ art1_385_eindrekeningAan false false false false = .opvolger ∧
    art1_385_eindrekeningAan false true false m = .meerderjarigGewordene ∧ art1_385_eindrekeningAan false true true m = .opvolger ∧ art1_385_eindrekeningAan false false false true = .overblijvendeVoogd ∧ art1_385_verzorging = .latenVerzorgen := by
  cases m <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Art. 1:385 lid 1 met 1:372: welk deel van de kosten van de eindrekening elk draagt. `.minderjarige` is hier de betrokkene; zie `art1_445_rekeningkosten` over de ouders. -/
@[artikel "1:385" 1]
def art1_385_rekeningkosten (kosten verhaalbaarOpBetrokkene verhaalbaarOpOuders : Nat) : Kostendrager → Nat := art1_372_kosten kosten verhaalbaarOpBetrokkene verhaalbaarOpOuders

/-- Art. 1:385 lid 1 met 1:375: een kwijting die de betrokkene na de curatele geeft voordat de curator rekening heeft afgelegd, is van zijn kant vernietigbaar. -/
@[artikel "1:385" 1]
def art1_385_kwijtingVernietigbaar (a : Voogdafspraak) (beroepDoorBetrokkene : Bool) : Bool := art1_375_vernietigbaar a beroepDoorBetrokkene

/-- Art. 1:385 lid 1 met 1:376: draagt wat de betrokkene de curator schuldig blijft rente? -/
@[artikel "1:385" 1]
def art1_385_rente (rekeningGesloten inVerzuim : Bool) : Bool := art1_376_rente rekeningGesloten inVerzuim

/-- Art. 1:385 lid 1 met 1:377: een vordering over het bewind van de curator verjaart vijf jaar na de dag waarop de taak van deze curator eindigt, maar niet zolang zijn eindrekening niet is gesloten (art. 3:321 lid 1 onder b en lid 2, `voogdijverlenging`). -/
@[artikel "1:385" 1]
def art1_385_vorderingVerjaard (eindeTaak op : Dag) (stuitingen : List Stuiting) (verlengingen : List Verlenging) : Bool := art1_377_verjaard eindeTaak op stuitingen verlengingen

/-- **Tekent iemand na zijn curatele voor akkoord zonder de rekening te hebben gezien, dan kan hij daarop terugkomen**, maar zijn vordering op de curator verjaart na vijf jaar als de eindrekening is gesloten; is zij dat nooit, dan verjaart die niet. Na een stuiting loopt een nieuwe termijn. -/
theorem art1_385_naEinde (v : Bool) (o : Nat) : art1_385_kwijtingVernietigbaar { op := 10 } true = true ∧ art1_385_kwijtingVernietigbaar { op := 10, rekeningAfgelegd := some 9 } true = false ∧ art1_385_kwijtingVernietigbaar { op := 10 } false = false ∧ art1_385_rente false v = false ∧ art1_385_rente true true = true ∧
    art1_385_rekeningkosten 1000 1000 o .minderjarige = 1000 ∧ art1_385_rekeningkosten 1000 400 0 .staat = 600 ∧ art1_385_vorderingVerjaard (Datum.nr ⟨2019, 2, 9⟩) (Datum.nr ⟨2024, 2, 9⟩) [] [] = false ∧ art1_385_vorderingVerjaard (Datum.nr ⟨2019, 2, 9⟩) (Datum.nr ⟨2024, 2, 10⟩) [] [] = true ∧
    (let verjaard (gesloten : Option Dag) := art1_385_vorderingVerjaard (Datum.nr ⟨2019, 2, 9⟩) (Datum.nr ⟨2024, 2, 10⟩) [] [voogdijverlenging (Datum.nr ⟨2015, 1, 1⟩) (Datum.nr ⟨2019, 2, 9⟩) gesloten]; verjaard (some (Datum.nr ⟨2019, 5, 1⟩)) = true ∧ verjaard none = false) ∧
    art1_385_vorderingVerjaard (Datum.nr ⟨2019, 2, 9⟩) (Datum.nr ⟨2024, 2, 10⟩) [{ op := Datum.nr ⟨2023, 1, 1⟩, gevolg := .nieuweTermijn (Datum.nr ⟨2023, 1, 1⟩) }] [] = false := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Art. 1:386 lid 1: de curator legt elk jaar rekening af, tenzij de kantonrechter een ander tijdstip bepaalt, net als een bewindvoerder (art. 1:445 lid 1); een voogd alleen als de kantonrechter dat vraagt (art. 1:359). -/
@[artikel "1:386" 1]
def art1_386_rekeningVoor (vorige : Dag) (andersBepaald : Option Dag) : Dag := art1_445_rekeningVoor vorige andersBepaald

/-- **De curator legt elk jaar rekening af, tenzij de kantonrechter een andere dag kiest**; voor zijn zorg staat hij in zoals een mentor (art. 1:381 lid 4 met 1:454 lid 2). -/
theorem art1_386_jaarlijks (v d : Dag) : art1_386_rekeningVoor (Datum.nr ⟨2024, 2, 9⟩) none = Datum.nr ⟨2025, 2, 9⟩ ∧ art1_386_rekeningVoor v (some d) = d ∧ art1_386_rekeningVoor v none = art1_445_rekeningVoor v ∧
    beschermerAansprakelijk true true = true ∧ beschermerAansprakelijk true false = false := ⟨by decide +kernel, rfl, rfl, rfl, rfl⟩

/-- **De curator heeft voor de verkoop van het huis de kantonrechter nodig, ook als de betrokkene het zelf wil.** Bij bewind volstaat diens toestemming (art. 1:441 lid 2). -/
theorem art1_386_huis : art1_386_machtigingNodig (.beschikken none) = true ∧ art1_441_mag (.beschikken false) (some .rechthebbende) true = true := by decide

/-- **Een curator heeft voor elke belegging de kantonrechter nodig, behalve op een geblokkeerde rekening op naam van de betrokkene; een bewindvoerder alleen als het meer is dan gewoon beheer.** -/
theorem art1_386_beleggen (b : Belegging) : art1_386_machtigingNodig (.beleggen b) = !b.vrij ∧ (Bewindshandeling.beschikken true).toestemmingNodig = false ∧ (Bewindshandeling.beschikken false).toestemmingNodig = true := ⟨rfl, rfl, rfl⟩

/-- Art. 1:386 lid 1 met 1:338 en 1:340: de uiterste dag waarop de curator de gelden en effecten opgeeft en de boedelbeschrijving inlevert, vanaf het begin van zijn taak. -/
@[artikel "1:386" 1]
def art1_386_opgaveVoor (o : Voogdopgave) (beginTaak : Dag) (verlenging : Option Boedeltermijnverlenging := none) : Option Dag := o.uiterlijk beginTaak verlenging

/-- Art. 1:386 lid 1 met 1:339: volstaat een ondertekende verklaring in plaats van de boedelbeschrijving? -/
@[artikel "1:386" 1]
def art1_386_verklaringVolstaat (vermogen : Nat) (rechterVraagtBeschrijving : Bool := false) (ondertekend volgensModel : Bool := true) : Bool := art1_339_verklaringVolstaat [vermogen] rechterVraagtBeschrijving ondertekend volgensModel

/-- Art. 1:386 lid 1 met 1:344: mag de curator effecten aan toonder daar bewaren? -/
@[artikel "1:386" 1]
def art1_386_bewaring (b : Bewaarplaats) (bepaald : Option (List Bewaarplaats) := none) : Bool := b.toegestaan bepaald

/-- Art. 1:386 lid 1 met 1:363 en 1:364: loopt de zekerheid die de curator op bevel van de kantonrechter stelde nog? -/
@[artikel "1:386" 1]
def art1_386_zekerheidLoopt (z : Zekerheidsverloop) (op : Dag) : Bool := art1_364_zekerheidLoopt z op

/-- **Een curator begint met een boedelbeschrijving, net als een voogd**: de gelden binnen acht weken, de beschrijving binnen acht maanden, tenzij het vermogen klein is. Toondereffecten thuis bewaren mag alleen als de kantonrechter dat bepaalt. -/
theorem art1_386_boedel : art1_386_opgaveVoor .geldenEnEffecten (Datum.nr ⟨2024, 2, 9⟩) = some (Datum.nr ⟨2024, 4, 5⟩) ∧ art1_386_opgaveVoor .boedelbeschrijving (Datum.nr ⟨2024, 2, 9⟩) = some (Datum.nr ⟨2024, 10, 9⟩) ∧
    art1_386_verklaringVolstaat 11250 = true ∧ art1_386_verklaringVolstaat 11251 = false ∧ art1_386_verklaringVolstaat 100 true = false ∧ art1_386_verklaringVolstaat 100 false false = false ∧ art1_386_verklaringVolstaat 100 false true false = false ∧ art1_386_bewaring (.anders "thuis") = false ∧ art1_386_bewaring .bankInNederland = true ∧
    art1_386_bewaring (.anders "thuis") (some [.anders "thuis"]) = true ∧ art1_386_zekerheidLoopt { verlengingen := [] } 10 = true ∧ art1_386_zekerheidLoopt { eindrekeningGoedgekeurd := some 10, verlengingen := [] } 10 = false := by decide +kernel

/-- Art. 1:386 lid 1 met 1:347: is wat de curator namens de betrokkene deed vernietigbaar omdat hij de machtiging van de kantonrechter miste? Alleen van de kant van de betrokkene, en niet tegenover een wederpartij te goeder trouw die iets betaalde, of als er geen nadeel is. -/
@[artikel "1:386" 1]
def art1_386_vernietigbaar (h : Voogdhandeling) (machtiging vanBetrokkene goedeTrouw omNiet nadeel : Bool) (maatregel : Option Maatregelkosten := none) : Bool := art1_347_vernietigbaar h machtiging vanBetrokkene goedeTrouw omNiet nadeel maatregel

/-- Art. 1:386 lid 1 met 1:337 lid 2: voert de curator slecht bewind, dan is hij "voor de daardoor veroorzaakte schade aansprakelijk". In hele euro's. -/
@[artikel "1:386" 1]
def art1_386_schadevergoeding (slechtBewind : Bool) (schadeDaardoor : Nat) : Nat := art1_337_schadevergoeding slechtBewind schadeDaardoor

/-- **Verkoopt de curator het huis zonder machtiging aan iemand die beter wist, dan kan de betrokkene de verkoop laten vernietigen; de koper kan dat niet.** Met machtiging is er niets te vernietigen. Een riskante belegging zonder machtiging blijft geldig (art. 1:352), en dan rest de schade die de
curator vergoedt. -/
theorem art1_386_zonderMachtiging (h : Voogdhandeling) (b g o n : Bool) (s : Nat) : art1_386_vernietigbaar (.beschikken none) false true false false true = true ∧ art1_386_vernietigbaar (.beschikken none) false true true false true = false ∧
    art1_386_vernietigbaar h true b g o n = false ∧ art1_386_vernietigbaar h false false g o n = false ∧ art1_386_vernietigbaar h false b g o false = false ∧ art1_386_vernietigbaar (.beleggen {}) false b g o n = false ∧
    art1_386_schadevergoeding true s = s ∧ art1_386_schadevergoeding false s = 0 := by
  refine ⟨by decide, by decide, by simp [art1_386_vernietigbaar, art1_347_vernietigbaar, Voogdhandeling.toegestaan], by simp [art1_386_vernietigbaar, art1_347_vernietigbaar], by simp [art1_386_vernietigbaar, art1_347_vernietigbaar], ?_, rfl, rfl⟩
  cases b <;> cases g <;> cases o <;> cases n <;> decide

/-- Art. 1:386 lid 1 met 1:341: kan de curator een vordering op de betrokkene uitoefenen die hij niet in de boedelbeschrijving of verklaring opgaf? Gekozen lezing: pas als de curatele voorbij is, zoals bij een kind na "diens meerderjarigheid". Andere lezing: een grens ontbreekt, want de betrokkene is al
meerderjarig. -/
@[artikel "1:386" 1]
def art1_386_vorderingOpeisbaar (opgegeven curateleVoorbij : Bool) (naOpgave : Bool := false) : Bool := art1_341_vorderingOpeisbaar opgegeven curateleVoorbij naOpgave

/-- Art. 1:386 lid 1 met 1:341 lid 2: de rente over de tijd waarin de curator zijn vordering wel of niet kon uitoefenen. -/
@[artikel "1:386" 1]
def art1_386_renteOverVordering (opgegeven curateleVoorbij : Bool) (rente : Nat) (naOpgave : Bool := false) : Nat := art1_341_rente opgegeven curateleVoorbij rente naOpgave

/-- Art. 1:386 lid 1 met 1:342 lid 1: de uiterste dag voor de opgave van wat de betrokkene tijdens de curatele door schenking, erfopvolging of making krijgt. `none`: er hoeft niet opnieuw te worden beschreven. -/
@[artikel "1:386" 1]
def art1_386_aanwasOpgaveVoor (a : Vermogensaanwas) (o : Voogdopgave) (verkregen beginTaak : Dag) (eindeTaak : Option Dag := none) (verlenging : Option Boedeltermijnverlenging := none) : Option Dag := a.opgaveVoor o verkregen beginTaak eindeTaak verlenging

/-- Art. 1:386 lid 1 met 1:346: is het in orde dat de curator zelf een goed van de betrokkene koopt, huurt of pacht? Hij heeft vooraf goedkeuring nodig; na een openbare verkoop, verhuur of verpachting vraagt hij haar binnen een maand. -/
@[artikel "1:386" 1]
def art1_386_goedgekeurd (k : Eigenvoogdkoop) : Bool := k.inOrde

/-- **Leende de curator de betrokkene geld en gaf hij dat niet op, dan wacht hij tot na de curatele, zonder rente.** Erft de betrokkene, dan komt er een nieuwe opgave; en koopt de curator op de veiling zelf het huis, dan moet hij binnen een maand naar de kantonrechter. -/
theorem art1_386_eigenBelang (r : Nat) (v : Bool) : let begin' := Datum.nr ⟨2020, 1, 1⟩; let dag := Datum.nr ⟨2024, 2, 9⟩; let koop : Eigenvoogdkoop := { gesloten := dag, openbaar := true, aangevraagd := Datum.nr ⟨2024, 3, 11⟩, goedgekeurd := some (dag + 60) }
    art1_386_vorderingOpeisbaar false false = false ∧ art1_386_vorderingOpeisbaar false true = true ∧ art1_386_vorderingOpeisbaar true v = true ∧ art1_386_renteOverVordering false false r = 0 ∧ art1_386_renteOverVordering true v r = r ∧
    art1_386_aanwasOpgaveVoor .erfopvolging .boedelbeschrijving dag begin' = some (Datum.nr ⟨2024, 10, 9⟩) ∧ art1_386_aanwasOpgaveVoor .anders .boedelbeschrijving dag begin' = none ∧
    art1_386_vernietigbaar .zelfKopenOfHuren (art1_386_goedgekeurd koop) true false false true = false ∧ art1_386_vernietigbaar .zelfKopenOfHuren (art1_386_goedgekeurd { koop with aangevraagd := Datum.nr ⟨2024, 3, 12⟩ }) true false false true = true ∧ art1_386_vernietigbaar .zelfKopenOfHuren (art1_386_goedgekeurd { koop with openbaar := false }) true false false true = true := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Art. 1:386 lid 1 met 1:358 lid 1 en 2: mag de curator deze uitgave in rekening brengen? Loon volgt niet uit art. 1:358 lid 3: volgens art. 1:386 lid 1 heeft hij "aanspraak op beloning overeenkomstig de regels" van de minister (`toegekend`). -/
@[artikel "1:386" 1]
def art1_386_uitgaveMag (u : Voogduitgave) : Bool := u.mag

/-- Art. 1:386 lid 1 met 1:359 lid 3: diende een van twee curatoren de rekening alleen in, dan heeft de ander twee maanden voor bezwaren. -/
@[artikel "1:386" 1]
def art1_386_bezwaarTot (afschriftOntvangen : Dag) : Option Dag := art1_359_bezwaarTot afschriftOntvangen

/-- Art. 1:386 lid 1 met 1:360 lid 3: de kosten van een onderzoek door deskundigen die voor de curator komen: bij slecht bewind zoveel als de kantonrechter oplegt. -/
@[artikel "1:386" 1]
def art1_386_kostenVoorCurator (slechtBewind : Bool) (kosten opgelegd : Nat) : Nat := art1_360_kostenVoorVoogd slechtBewind kosten opgelegd

/-- Art. 1:386 lid 1 met 1:362: tot welk bedrag de kantonrechter de curator kan veroordelen, op verzoek van de medecurator (`.andereVoogd`) of ambtshalve. -/
@[artikel "1:386" 1]
def art1_386_veroordeling (door : Rekeninginitiatief) (slechtBewind : Bool) (schadeBlijkensRekening : Nat) : Nat := art1_362_veroordeling door slechtBewind schadeBlijkensRekening

/-- **Blijkt uit de jaarrekening dat de curator schade aanrichtte, dan kan de kantonrechter hem uit zichzelf veroordelen en een deel van het onderzoek laten betalen.** Zonder slecht bewind betaalt hij niets. -/
theorem art1_386_rekeningcontrole (d : Rekeninginitiatief) (s k o : Nat) : art1_386_veroordeling .ambtshalve true s = s ∧ art1_386_veroordeling d false s = 0 ∧ art1_386_kostenVoorCurator true 1000 500 = 500 ∧ art1_386_kostenVoorCurator false k o = 0 ∧ art1_386_uitgaveMag .verantwoord = true ∧
    art1_386_uitgaveMag .anders = false ∧ art1_386_uitgaveMag (.binnenJaarbedrag false) = false ∧ art1_386_bezwaarTot (Datum.nr ⟨2024, 2, 9⟩) = some (Datum.nr ⟨2024, 4, 9⟩) := by
  refine ⟨rfl, by cases d <;> rfl, rfl, rfl, rfl, rfl, rfl, by decide +kernel⟩

/-- Art. 1:386 lid 1 met 1:337 lid 3, 1:369 en 1:370: valt een goed onder het bewind van de curator? Niet zolang een ander er het bewind over voert. -/
@[artikel "1:386" 1]
def art1_386_onderCurator (g : Voogdijgoed) : Bool := g.onderVoogd

/-- Art. 1:386 lid 1 met 1:337 lid 3: kan de curator van de bewindvoerder over een geschonken of vermaakt goed rekening en verantwoording vorderen? -/
@[artikel "1:386" 1]
def art1_386_rekeningVorderen (g : Voogdijgoed) : Bool := g.rekeningVorderen

/-- Art. 1:386 lid 1 met 1:340 lid 2: levert de curator geen boedelbeschrijving of verklaring in, dan roept de kantonrechter hem op: de uiterste dag. -/
@[artikel "1:386" 1]
def art1_386_oproepenVoor (eindeTermijn : Dag) (ingeleverd : Option Dag) : Option Dag := art1_340_oproepenVoor eindeTermijn ingeleverd

/-- Art. 1:386 lid 1 met 1:344: bewaart de curator dit zoals voorgeschreven? Ook gelden en spaarbankboekjes, en wat de betrokkene met anderen bezit als de curator het onder zich heeft. -/
@[artikel "1:386" 1]
def art1_386_juistBewaard (g : Bewaargoed) (bij : Bewaarplaats) (bepaald : Option (List Bewaarplaats)) (gedeeld bijCurator : Bool) : Bool := g.juistBewaard bij bepaald gedeeld bijCurator

/-- Art. 1:386 lid 1 met 1:356: dekt de machtiging van de kantonrechter deze handeling op deze dag? Hij kan voorwaarden stellen en haar intrekken. -/
@[artikel "1:386" 1]
def art1_386_machtigingDekt (m : Voogdmachtiging) (h : Voogdhandeling) (onderwerp : String) (op : Dag) : Bool := m.dekt h onderwerp op

/-- Art. 1:386 lid 1 met 1:370 lid 1: kan de kantonrechter vermogen van de betrokkene onder bewind van een ander stellen? Bij twee curatoren alleen als beiden het vragen. -/
@[artikel "1:386" 1]
def art1_386_anderBewind (nodigVoorBetrokkene tweeCuratoren verzoekVanBeiden : Bool) : Bool := art1_370_magInstellen nodigVoorBetrokkene tweeCuratoren verzoekVanBeiden

/-- **Trekt de kantonrechter de machtiging in, dan kan de curator het huis niet meer verkopen, tenzij hij het aanwees om een maatregel te betalen.** Geld bewaart hij waar de kantonrechter het zegt, en over een erfenis onder bewind van een ander gaat hij niet, al kan hij er rekening over vragen. -/
theorem art1_386_toezicht (v : Bool) : let huis : Voogdmachtiging := { voor := some (.beschikken none, "huis"), vanaf := 10, ingetrokken := some 20 }
    curatorBevoegd (.beschikken none) (art1_386_machtigingDekt huis (.beschikken none) "huis" 19) = true ∧ curatorBevoegd (.beschikken none) (art1_386_machtigingDekt huis (.beschikken none) "huis" 20) = false ∧ curatorBevoegd (.beschikken none) false (some {}) = true ∧
    art1_386_vernietigbaar (.beschikken none) false true false false true (some {}) = false ∧ art1_386_juistBewaard .gelden (.anders "thuis") (some [.bankInNederland]) false true = false ∧ art1_386_juistBewaard .gelden (.anders "thuis") (some [.bankInNederland]) true false = true ∧
    art1_386_onderCurator (.onderAnderBewind v) = v ∧ art1_386_rekeningVorderen (.onderAnderBewind v) = true ∧ art1_386_onderCurator (.onderBewindKantonrechter true) = false ∧ art1_386_anderBewind true true false = false ∧ art1_386_anderBewind true false v = true ∧
    art1_386_oproepenVoor (Datum.nr ⟨2024, 10, 9⟩) none = some (Datum.nr ⟨2024, 10, 21⟩) ∧ art1_386_oproepenVoor (Datum.nr ⟨2024, 10, 9⟩) (some (Datum.nr ⟨2024, 10, 9⟩)) = none := by
  refine ⟨by decide, by decide, rfl, rfl, by decide, by decide, rfl, rfl, rfl, rfl, by cases v <;> rfl, by decide +kernel, by decide +kernel⟩

/-- Art. 1:386 lid 4: bij wangedrag van een curator gaat de melding niet naar de raad maar naar de officier van justitie, en volgt ontslag. De tekst spreekt nog van "de ontzetting van de voogd op grond van artikel 327 lid 1 onder b"; ontzetting bestaat sinds 2015 niet meer en art. 1:327 heeft geen leden. -/
@[artikel "1:386" 4]
inductive MeldingBewind where
  | raadVoorDeKinderbescherming
  | officierVanJustitie
  deriving DecidableEq, Repr

/-- Art. 1:385 lid 1 onder c: bij curatele heeft de raad voor de kinderbescherming "geen bevoegdheden", bij voogdij wel. -/
@[artikel "1:385" 1]
def art1_385_raadBevoegd (bijCuratele : Bool) : Bool := !bijCuratele

@[artikel "1:386" 4]
def art1_386_meldenBij (bijCuratele : Bool) : MeldingBewind := if art1_385_raadBevoegd bijCuratele then .raadVoorDeKinderbescherming else .officierVanJustitie

/-- Art. 1:386 lid 4 met 1:367: de uiterste dag waarop de officier van justitie na de melding aan de kantonrechter voorlegt of de curator moet worden ontslagen (art. 1:385 lid 1 onder d): zes weken na de dagtekening, zoals de raad bij een voogd. -/
@[artikel "1:386" 4]
def art1_386_ontslagVoorleggenVoor (dagtekeningMelding : Dag) : Option Dag := art1_367_voorleggenVoor dagtekeningMelding

/-- **Meldt de kantonrechter ontrouw, dan moet de officier van justitie binnen zes weken het ontslag van de curator aan hem voorleggen.** Het openbaar ministerie kan dat ontslag ook zelf vragen, als er een gewichtige reden is. -/
theorem art1_386_officier (g : Beschermingsgrond) (b : Beschermer) : art1_386_meldenBij true = .officierVanJustitie ∧ art1_386_ontslagVoorleggenVoor (Datum.nr ⟨2024, 2, 9⟩) = some (Datum.nr ⟨2024, 3, 22⟩) ∧
    Beschermingsmaatregel.curatele.ontslaan g (.verzoeker .openbaarMinisterie) b true = true := by
  refine ⟨rfl, by decide +kernel, by simp [Beschermingsmaatregel.ontslaan, Initiatief.mag, Beschermingsmaatregel.magVerzoeken]⟩

/-- Art. 1:386 lid 4, tweede zin: gaan de stukken naar de griffier van het arrondissement van de curator, zoals bij een voogd (art. 1:371a)? Alleen als art. 1:12 lid 4 op de curatele niet van toepassing is; volgens dat lid telt voor de bevoegde rechter de woonplaats van de betrokkene. -/
@[artikel "1:386" 4]
def art1_386_stukkenDoorzenden (art12lid4VanToepassing : Bool) (arrondissementStukken arrondissementCurator : String) : Bool := !art12lid4VanToepassing && art1_371a_stukkenDoorzenden arrondissementStukken arrondissementCurator

/-- **Verhuist de curator, dan blijft het dossier bij de rechter van de betrokkene; bij een voogd verhuist het mee.** -/
@[verkeerdeVerwijzing in "1:386" lid 4, staat "1:327" lid 1 onder "b", bedoeld "1:327" onder "b"]
theorem art1_386_dossier (a b : String) : art1_386_stukkenDoorzenden true a b = false ∧ art1_386_stukkenDoorzenden false "Utrecht" "Zwolle" = true ∧ art1_371a_stukkenDoorzenden "Utrecht" "Zwolle" = true ∧
    art1_386_meldenBij true = .officierVanJustitie ∧ art1_386_meldenBij false = .raadVoorDeKinderbescherming := ⟨rfl, by decide, by decide, rfl, rfl⟩

/-- Art. 1:386 lid 5: hadden echtgenoten of partners het bestuur over een goed anders verdeeld dan volgens de wet en hun voorwaarden, dan bepaalt de rechter "of en in hoeverre" dat ook voor de curator geldt. `gehandhaafd`: de goederen waarvoor hij dat bepaalde. -/
@[artikel "1:386" 5]
def art1_386_verdelingBindtCurator (gehandhaafd : List String) (goed : String) (afwijkendVerdeeld : Bool) : Bool := afwijkendVerdeeld && gehandhaafd.contains goed

/-- **De rechter kan de vrouw haar bedrijf laten besturen en het huis aan de curator geven.** Zegt hij niets, dan bindt de afspraak de curator niet. -/
theorem art1_386_bedrijf (g : String) : art1_386_verdelingBindtCurator ["bedrijf"] "bedrijf" true = true ∧ art1_386_verdelingBindtCurator ["bedrijf"] "huis" true = false ∧ art1_386_verdelingBindtCurator [] g true = false := ⟨rfl, by decide, rfl⟩

/-! ## Bekendmaking (art. 1:390 en 1:391) -/

/-- Een beslissing van de rechter rond een beschermingsmaatregel. -/
@[artikel "1:390"]
inductive Curatelebeslissing where
  | verleend
  | opgeheven
  /-- De uitspraak tot ondercuratelestelling is vernietigd. -/
  | vernietigd
  /-- Een beschikking als in art. 1:380: over de provisionele bewindvoerder. -/
  | provisioneel
  /-- Alleen een andere curator, een afwijzing, een verlenging, of een bewind of mentorschap. -/
  | andere
  deriving DecidableEq, Repr

/-- Art. 1:390: staat deze beslissing in de Staatscourant? -/
@[artikel "1:390"]
def Curatelebeslissing.inStaatscourant (b : Curatelebeslissing) : Bool := b != .andere

/-- Art. 1:390: binnen tien dagen nadat de uitspraak ten uitvoer kan worden gelegd in de Staatscourant. -/
@[artikel "1:390"]
def art1_390_bekendmakenVoor (b : Curatelebeslissing) (uitvoerbaar : Dag) : Option Dag := if b.inStaatscourant then AlgemeneTermijnenwet.einddag uitvoerbaar (.dagen 10) else none

/-- **Een curatele staat binnen tien dagen in de Staatscourant, een nieuwe curator of een mentorschap niet.** -/
theorem art1_390_wat (u : Dag) : art1_390_bekendmakenVoor .andere u = none ∧ [Curatelebeslissing.verleend, .opgeheven, .vernietigd, .provisioneel].map (art1_390_bekendmakenVoor · (Datum.nr ⟨2024, 2, 9⟩)) = List.replicate 4 (some (Datum.nr ⟨2024, 2, 19⟩)) := by
  refine ⟨rfl, by decide +kernel⟩

/-- Een maatregel die in het Centraal Curatele- en bewindregister kan staan. -/
@[artikel "1:391" 1, artikel "1:436" 3]
structure Registermaatregel where
  soort : Beschermingsmaatregel
  grond : Beschermingsgrond := .toestand
  /-- Het bewind gaat over "alle goederen ..., die de rechthebbende toebehoren of zullen toebehoren". -/
  alleGoederen : Bool := false
  /-- Art. 1:436 lid 3: de kantonrechter bepaalde dat een bewind wegens lichamelijke of geestelijke toestand wordt ingeschreven, en van wie dat uitging. -/
  inschrijvingBepaald : Option Initiatief := none
  deriving DecidableEq, Repr

/-- Art. 1:391 lid 1 en 1:436 lid 3: curatele altijd; bewind wegens schulden altijd; bewind wegens de toestand alleen als het alle goederen betreft en de rechter het bepaalde, ambtshalve of op verzoek van de bewindvoerder of van wie het bewind kan vragen; mentorschap nooit. -/
@[artikel "1:391" 1, artikel "1:436" 3]
def Registermaatregel.ingeschreven (r : Registermaatregel) : Bool := match r.soort with
  | .curatele => true
  | .bewind => r.grond == .verkwistingOfSchulden || (r.grond == .toestand && r.alleGoederen && r.inschrijvingBepaald.any (·.mag .bewind r.grond))
  | .mentorschap => false

/-- **Dat iemand een mentor heeft, staat niet in het register van art. 1:391**, terwijl een rechtshandeling wel vernietigbaar is tegenover wie het had moeten weten (art. 1:457). -/
theorem art1_391_mentor (r : Registermaatregel) (h : r.soort = .mentorschap) : r.ingeschreven = false := by simp [Registermaatregel.ingeschreven, h]

/-- **Een bewind over alleen het huis komt niet in het register als het om een lichamelijke of geestelijke toestand gaat**, ook niet als de rechter het zou bepalen; gaat het over alles, dan kan de bewindvoerder erom vragen. -/
theorem art1_391_bewind (i : Initiatief) (v : Verwantschap) : let b : Registermaatregel := { soort := .bewind, inschrijvingBepaald := some i }
    b.ingeschreven = false ∧ { b with alleGoederen := true, inschrijvingBepaald := none }.ingeschreven = false ∧ { b with alleGoederen := true, inschrijvingBepaald := some .beschermer }.ingeschreven = true ∧
      { b with alleGoederen := true, inschrijvingBepaald := some (.verzoeker (.aanverwant v)) }.ingeschreven = false ∧ ({ soort := .bewind, grond := .verkwistingOfSchulden } : Registermaatregel).ingeschreven = true := by
  refine ⟨rfl, rfl, rfl, ?_, rfl⟩
  simp [Registermaatregel.ingeschreven, Initiatief.mag, Beschermingsmaatregel.magVerzoeken]

/-- **Publicatie maakt het verschil.** Schuldenbewind staat in het openbare register. Rekent de rechter een webwinkel die toch op krediet levert aan wat daar te vinden is, dan kan die haar geld niet uit de goederen onder bewind halen; staat het bewind er niet in, dan meestal wel. Wat
iemand "had behoren te kennen", blijft een oordeel van de rechter. -/
theorem art1_440_kenbaar (a : Bool) : let kenbaar (r : Registermaatregel) := kendeOfBehoordeTeKennen false r.ingeschreven
    art1_440_verhaal true false (kenbaar { soort := .bewind, grond := .verkwistingOfSchulden }) true a = false ∧ art1_440_verhaal true false (kenbaar { soort := .bewind, grond := .toestand }) true a = true := by cases a <;> decide

/-- Wat er over een maatregel in het register komt (art. 1:391 lid 1 onder 1° tot en met 7°). -/
@[artikel "1:391" 1, artikel "1:391" 3]
inductive Registergegeven where
  /-- 1°: van de betrokkene. -/
  | naamEnGeboortedatum
  /-- 2° en 3°: een uittreksel van de beslissing die instelt, verlengt of opheft. -/
  | uittrekselMaatregel
  /-- 4°: alleen bij curatele. -/
  | grondCuratele
  /-- 5°: "voor zover van toepassing". -/
  | einddatum
  /-- 6°: een uittreksel van benoeming, schorsing of ontslag. -/
  | uittrekselBenoeming
  /-- 7°: naam en woonplaats van de curator of bewindvoerder. -/
  | naamBeschermer
  /-- 7°: als de rechter die heeft vastgesteld. -/
  | taakverdeling
  deriving DecidableEq, Repr

/-- Art. 1:391 lid 1: wat er is ingeschreven; niets als de maatregel niet in het register komt. -/
@[artikel "1:391" 1]
def Registermaatregel.gegevens (r : Registermaatregel) (heeftEinddatum taakverdelingVastgesteld : Bool) : List Registergegeven :=
  if !r.ingeschreven then [] else [.naamEnGeboortedatum, .uittrekselMaatregel, .uittrekselBenoeming, .naamBeschermer] ++ (if r.soort == .curatele then [.grondCuratele] else []) ++
    (if heeftEinddatum then [.einddatum] else []) ++ if taakverdelingVastgesteld then [.taakverdeling] else []

/-- Art. 1:391 lid 3: wat de griffier van de rechtbank aan het register doorgeeft: die gegevens, en het bericht van overlijden. -/
@[artikel "1:391" 3]
inductive Griffiersbericht where
  | gegeven (g : Registergegeven)
  | overlijden
  deriving DecidableEq, Repr

@[artikel "1:391" 3]
def Registermaatregel.doorTeGeven (r : Registermaatregel) (heeftEinddatum taakverdelingVastgesteld berichtVanOverlijden : Bool) : List Griffiersbericht :=
  (r.gegevens heeftEinddatum taakverdelingVastgesteld).map .gegeven ++ if r.ingeschreven && berichtVanOverlijden then [.overlijden] else []

/-- **Het register zegt van iemand onder curatele of dat door drank of drugs komt; bij een bewind staat de grond er niet apart in.** -/
theorem art1_391_grond (r : Registermaatregel) (e t o : Bool) : (({ soort := .curatele, grond := .drankOfDrugs } : Registermaatregel).gegevens e t).contains .grondCuratele = true ∧
    (({ soort := .bewind, grond := .verkwistingOfSchulden } : Registermaatregel).gegevens e t).contains .grondCuratele = false ∧ (r.soort = .mentorschap → r.doorTeGeven e t o = []) ∧
    (({ soort := .curatele } : Registermaatregel).doorTeGeven e t true).contains .overlijden = true ∧ (({ soort := .curatele } : Registermaatregel).gegevens e false).contains .taakverdeling = false := by
  refine ⟨by cases e <;> cases t <;> decide, by cases e <;> cases t <;> decide, fun h => by simp [Registermaatregel.doorTeGeven, Registermaatregel.gegevens, Registermaatregel.ingeschreven, h], by cases e <;> cases t <;> decide, by cases e <;> decide⟩

/-- Wat iemand bij het register vraagt. -/
@[artikel "1:391" 2]
inductive Registervraag where
  | inzage
  | uittreksel
  deriving DecidableEq, Repr

/-- Art. 1:391 lid 2: inzage is voor "een ieder" kosteloos; een uittreksel krijgt hij "tegen betaling". -/
@[artikel "1:391" 2]
def Registervraag.geleverd (v : Registervraag) (betaald : Bool) : Bool := v == .inzage || betaald

/-- **Iedereen kan gratis opzoeken of iemand onder curatele staat; alleen voor een bewijs op papier moet je betalen.** -/
theorem art1_391_inzage (b : Bool) : Registervraag.inzage.geleverd b = true ∧ Registervraag.uittreksel.geleverd b = b := by cases b <;> decide

/-- Art. 1:391 lid 4: de dag waarop de inschrijving wordt doorgehaald: de dag na afloop van de termijn, bij gewijsde van de opheffing, of na bericht van overlijden, wat het eerst komt. -/
@[artikel "1:391" 4]
def art1_391_doorhalen (termijnEinde opheffingGewijsde berichtOverlijden : Option Dag) : Option Dag := ([termijnEinde.map (· + 1), opheffingGewijsde, berichtOverlijden].filterMap id).min?

/-- **Wordt een curatele voor bepaalde tijd eerder opgeheven, dan verdwijnt zij meteen uit het register**, niet pas aan het einde van de termijn. -/
theorem art1_391_eersteEinde : art1_391_doorhalen (some 1000) (some 300) none = some 300 ∧ art1_391_doorhalen (some 1000) none (some 200) = some 200 ∧ art1_391_doorhalen (some 1000) none none = some 1001 ∧
    art1_391_doorhalen none (some 300) (some 200) = some 200 ∧ art1_391_doorhalen none none none = none := by decide

vereist WetGriffierechtenBurgerlijkeZaken voor Registervraag.geleverd omdat "art. 1:391 lid 2: de kosten van een uittreksel"

end Wetgeving.BurgerlijkWetboek
