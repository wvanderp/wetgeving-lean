import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Beschermingsbewind
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.Executeurs

/-!
# Burgerlijk Wetboek Boek 4, titel 5, afdeling 7: testamentair bewind (art. 4:153–4:181)

Bron: BWBR0002761, toestand 1 juli 2025.
<https://wetten.overheid.nl/BWBR0002761/2025-07-01>

In wiens belang het bewind is ingesteld (`Bewindbelang`) beslist wat de rechthebbende mag, wie de goederen kan uitwinnen en hoe het eindigt.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater maandenLater)

/-! ## Instellen en omvang (art. 4:153–4:156) -/

/-- Art. 4:153: werkt het bewind op dag `op`? Vanaf het overlijden, tenzij de erflater een ander moment koos. -/
@[artikel "4:153" 1, artikel "4:153" 2]
def art4_153_inWerking (overleden : Dag) (andersBepaald : Option Dag) (op : Dag) : Bool := decide (andersBepaald.getD overleden ≤ op)

/-- **Voor een testamentair bewind is geen rechter nodig**: het werkt op de sterfdag zelf, ook als er nog geen bewindvoerder is. -/
theorem art4_153_sterfdag (d : Dag) : art4_153_inWerking d none d = true ∧ (0 < d → art4_153_inWerking d none (d - 1) = false) := by
  refine ⟨by simp [art4_153_inWerking], fun h => ?_⟩
  simp only [art4_153_inWerking, Option.getD_none, decide_eq_false_iff_not]; exact Nat.not_le.2 (Nat.sub_lt h Nat.one_pos)

/-- Een goed bij het bewind (art. 4:154). -/
@[artikel "4:154"]
inductive TestamentairBewindsgoed where
  | aangewezen
  /-- In de plaats van een goed onder bewind gekomen. -/
  | inDePlaats
  /-- Een vrucht of ander voordeel; `uitgekeerd`: al uitgekeerd volgens art. 4:162. -/
  | vrucht (uitgekeerd : Bool)
  | ander
  deriving DecidableEq, Repr

/-- Art. 4:154: valt het onder het bewind, als bij de instelling niets anders is bepaald? -/
@[artikel "4:154"]
def TestamentairBewindsgoed.onderBewind : TestamentairBewindsgoed → Bool
  | .aangewezen | .inDePlaats => true
  | .vrucht uitgekeerd => !uitgekeerd
  | .ander => false

/-- **De verkoopprijs van het huis blijft onder bewind, de uitgekeerde huur niet.** -/
theorem art4_154_huur : TestamentairBewindsgoed.inDePlaats.onderBewind = true ∧ (TestamentairBewindsgoed.vrucht true).onderBewind = false ∧ (TestamentairBewindsgoed.vrucht false).onderBewind = true := by decide

/-- In wiens belang het bewind is ingesteld (art. 4:155). Meer belangen tegelijk kan. -/
@[artikel "4:155" 1, artikel "4:155" 2, artikel "4:155" 3, artikel "4:155" 4]
structure Bewindbelang where
  rechthebbende : Bool := false
  ander : Bool := false
  gemeenschappelijk : Bool := false
  deriving DecidableEq, Repr

/-- Waarover het bewind is ingesteld. -/
@[artikel "4:155" 1, artikel "4:155" 2, artikel "4:155" 3, artikel "4:155" 4]
inductive Bewindvoorwerp where
  | erfdeelOfLegaat
  /-- Vruchtgebruik, gebruik of bewoning. -/
  | vruchtgebruik
  | voorwaardelijkeMaking
  | gemeenschappelijkBeheer
  deriving DecidableEq, Repr

/-- Art. 4:155: het vermoeden als de erflater niets zegt. -/
@[artikel "4:155" 1, artikel "4:155" 2, artikel "4:155" 3, artikel "4:155" 4]
def Bewindvoorwerp.vermoeden : Bewindvoorwerp → Bewindbelang
  | .erfdeelOfLegaat => { rechthebbende := true }
  | .vruchtgebruik | .voorwaardelijkeMaking => { rechthebbende := true, ander := true }
  | .gemeenschappelijkBeheer => { gemeenschappelijk := true }

/-- Art. 4:156: wordt de ander voor wie het bewind er mede is, behandeld als iemand die zijn wil niet kan bepalen? Zolang niet vaststaat wie hij is; dan beslist de kantonrechter in zijn plaats. -/
@[artikel "4:156"]
def art4_156_wilonbekwaam (b : Bewindbelang) (vastgesteldWie : Bool) : Bool := (b.ander || b.gemeenschappelijk) && !vastgesteldWie

/-- **"Tot mijn kleinkind dertig is" is een bewind voor het kleinkind zelf**; bij een voorwaarde is het er ook voor de verwachter, die misschien nog niet geboren is. -/
theorem art4_155_kleinkind : Bewindvoorwerp.erfdeelOfLegaat.vermoeden = { rechthebbende := true } ∧ art4_156_wilonbekwaam Bewindvoorwerp.erfdeelOfLegaat.vermoeden false = false ∧
    art4_156_wilonbekwaam Bewindvoorwerp.voorwaardelijkeMaking.vermoeden false = true := by decide

/-! ## De bewindvoerder (art. 4:157–4:165) -/

/-- Hoe de bewindvoerder is aangewezen (art. 4:157). -/
@[artikel "4:157" 1, artikel "4:157" 5, artikel "4:157" 6]
inductive Bewindvoerdersbenoeming where
  /-- Door of volgens de uiterste wil; `aanvaard`: de dag van aanvaarding. -/
  | uitersteWil (aanvaard : Dag)
  /-- Door de kantonrechter, omdat de uiterste wil niets regelt. `later`: een later tijdstip in de beschikking. Hij kan tijdelijk zijn (lid 4). -/
  | kantonrechter (meegedeeld : Dag) (later : Option Dag)
  deriving DecidableEq, Repr

/-- Art. 4:157 lid 5 en 6: de dag waarop hij bewindvoerder wordt: de dag na de mededeling of de aanvaarding. -/
@[artikel "4:157" 5, artikel "4:157" 6]
def Bewindvoerdersbenoeming.vanaf : Bewindvoerdersbenoeming → Dag
  | .uitersteWil a => a + 1
  | .kantonrechter m later => later.getD (m + 1)

/-- Wie benoemd kan worden (art. 4:157 lid 2–4). -/
@[artikel "4:157" 2, artikel "4:157" 3]
inductive Kandidaatbewindvoerder where
  | mens (beletsels : List Beheerbeletsel) (bereid : Bool)
  | rechtspersoon (volledigeRechtsbevoegdheid bereid : Bool)
  deriving DecidableEq, Repr

/-- Art. 4:157 lid 1–3: kan de kantonrechter hem benoemen, op verzoek van een belanghebbende of de executeur? -/
@[artikel "4:157" 1, artikel "4:157" 2, artikel "4:157" 3]
def Kandidaatbewindvoerder.benoembaar : Kandidaatbewindvoerder → Bool
  | .mens bs bereid => bereid && bs.all (!·.verhindertBenoeming .bewindvoerder)
  | .rechtspersoon volledig bereid => volledig && bereid

/-- **Een stichting kan bewindvoerder zijn, een informele vereniging niet**, en een failliet of een zorgverlener evenmin. Wie ja zegt, begint de volgende dag. -/
theorem art4_157_stichting : (Kandidaatbewindvoerder.rechtspersoon true true).benoembaar = true ∧ (Kandidaatbewindvoerder.rechtspersoon false true).benoembaar = false ∧ (Kandidaatbewindvoerder.mens [.zorgverlener] true).benoembaar = false ∧
    (Kandidaatbewindvoerder.mens [] true).benoembaar = true ∧ (Bewindvoerdersbenoeming.uitersteWil 9).vanaf = 10 ∧ (Bewindvoerdersbenoeming.kantonrechter 9 (some 20)).vanaf = 20 := by decide

/-- Art. 4:157 lid 4: een tijdelijke bewindvoerder: zijn hoedanigheid loopt tot en met de laatste dag waarvoor hij is benoemd (art. 4:164 lid 1 onder b); `none`: niet tijdelijk. -/
@[artikel "4:157" 4, artikel "4:164" 1]
def Bewindvoerdersbenoeming.inFunctie (b : Bewindvoerdersbenoeming) (tijdelijkTot : Option Dag) (op : Dag) : Bool := decide (b.vanaf ≤ op) && tijdelijkTot.all (op ≤ ·)

/-- **Een tijdelijke bewindvoerder houdt vanzelf op**, zonder ontslag; een gewone blijft tot er een andere grond is. -/
theorem art4_157_tijdelijk : (Bewindvoerdersbenoeming.kantonrechter 9 none).inFunctie (some 20) 20 = true ∧ (Bewindvoerdersbenoeming.kantonrechter 9 none).inFunctie (some 20) 21 = false ∧ (Bewindvoerdersbenoeming.kantonrechter 9 none).inFunctie none 9 = false ∧
    (Bewindvoerdersbenoeming.kantonrechter 9 none).inFunctie none 500 = true ∧ Beheerderseinde.tijdverloop.eindigt .bewindvoerder = true := by decide

/-- Art. 4:159 lid 1 en 3: het jaarloon van de bewindvoerders samen: een procent van het vermogen aan het einde van dat jaar. -/
@[artikel "4:159" 1, artikel "4:159" 3]
def bewindvoerdersloon (vermogenEindJaar : Nat) (uitersteWil kantonrechter : Option Nat) : Nat := kantonrechter.getD (uitersteWil.getD (eenPercent vermogenEindJaar))

/-- **Een bewindvoerder kost elk jaar een procent, een executeur één keer.** Na tien jaar bij gelijk vermogen is dat tien keer zoveel. -/
theorem art4_159_elkJaar (v : Nat) : (List.replicate 10 (bewindvoerdersloon v none none)).sum = 10 * executeursloon v none none ∧ loonPerBeheerder (bewindvoerdersloon 100000 none none) 2 = 500 := by
  refine ⟨by simp only [bewindvoerdersloon, executeursloon, Option.getD_none, List.sum_replicate_nat], by decide⟩

/-- Wat onder bewind staat, voor de inschrijving (art. 4:160 lid 2). -/
@[artikel "4:160" 2]
inductive Inschrijfplicht where
  | openbareRegisters
  | aandeelhoudersregister
  | handelsregister
  deriving DecidableEq, Repr

/-- Art. 4:160 lid 2: waar de bewindvoerder het bewind en zijn benoeming laat inschrijven. -/
@[artikel "4:160" 2]
def art4_160_inschrijven (registergoederen aandelenOpNaam onderneming : Bool) : List Inschrijfplicht :=
  (if registergoederen then [.openbareRegisters] else []) ++ (if aandelenOpNaam then [.aandeelhoudersregister] else []) ++ if onderneming then [.handelsregister] else []

vereist Handelsregisterwet2007 voor art4_160_inschrijven omdat "bewind over een onderneming of een aandeel in een vennootschap staat in het handelsregister"

/-- Art. 4:160 lid 1: de plichten bij het begin: altijd een beschrijving; een afschrift naar de griffie alleen bij benoeming door de rechter, en zekerheid alleen als dat bij de instelling is bepaald. -/
@[artikel "4:160" 1]
def art4_160_begin (doorRechter zekerheidBepaald : Bool) : Bool × Bool × Bool := (true, doorRechter, zekerheidBepaald)

/-- **Een bewind over een huis moet in het kadaster staan, over een spaarrekening nergens.** Een bewindvoerder uit het testament hoeft niets bij de rechtbank in te leveren. -/
theorem art4_160_kadaster : art4_160_inschrijven true false false = [.openbareRegisters] ∧ art4_160_inschrijven false false false = [] ∧ art4_160_begin false false = (true, false, false) ∧ (art4_160_begin true false).2.1 = true := by decide

/-- Wie de rekening en verantwoording opneemt (art. 4:161 lid 1 en 2). -/
@[artikel "4:161" 1, artikel "4:161" 2]
inductive Rekeningopnemer where
  | rechthebbendeEnBelanghebbenden
  | kantonrechter
  deriving DecidableEq, Repr

/-- Art. 4:161 lid 1 en 2: aan de kantonrechter als de rechthebbende of belanghebbende het niet kan of onbekend is (tenzij de wil anders bepaalt), en ten overstaan van hem als hij benoemde. De maatstaf voor onvermogen is die van art. 1:445. -/
@[artikel "4:161" 1, artikel "4:161" 2]
def art4_161_opnemer (doorRechterBenoemd kanOpnemen bekendWie wilAnders : Bool) : Rekeningopnemer :=
  if doorRechterBenoemd || (art1_445_aanKantonrechter kanOpnemen bekendWie && !wilAnders) then .kantonrechter else .rechthebbendeEnBelanghebbenden

/-- Art. 4:161 lid 1 en 3: is de volgende rekening al verschuldigd? Jaarlijks, tenzij anders bepaald; de kantonrechter kan bij rekening te zijnen overstaan vrijstellen of om de zoveel jaar laten afleggen. -/
@[artikel "4:161" 1, artikel "4:161" 3]
def art4_161_verschuldigd (vorige op : Dag) (omDeJaren : Nat := 1) (vrijgesteld : Bool := false) : Bool := !vrijgesteld && decide (jarenLater vorige omDeJaren ≤ op)

/-- Art. 4:161 lid 2, tweede zin: kan de rechthebbende na het bewind opnieuw rekening vragen over een tijd die de kantonrechter al goedkeurde? Voor zover niet onredelijk, zoals bij een afwezige (art. 1:410 lid 3). -/
@[artikel "4:161" 2]
def art4_161_opnieuw (onredelijk : Bool) : Bool := !onredelijk

/-- **Een kind krijgt zelf geen jaarrekening, de kantonrechter wel; na het bewind mag het alsnog alles nakijken.** -/
theorem art4_161_kind : art4_161_opnemer false false true false = .kantonrechter ∧ art4_161_opnemer false true true false = .rechthebbendeEnBelanghebbenden ∧ art4_161_opnieuw false = true ∧
    art4_161_verschuldigd (Datum.nr ⟨2025, 1, 1⟩) (Datum.nr ⟨2026, 1, 1⟩) = true ∧ art4_161_verschuldigd (Datum.nr ⟨2025, 1, 1⟩) (Datum.nr ⟨2026, 1, 1⟩) 3 = false := by decide +kernel

/-- Art. 4:161 lid 4 met art. 1:377: de laatste dag van vorderingen over het bewind: vijf jaar na het einde, zoals bij de voogdij. -/
@[artikel "4:161" 4]
def art4_161_lid4_verjaard (eindeBewind op : Dag) : Bool := art1_377_verjaard eindeBewind op

theorem art4_161_lid4_vijfJaar : art4_161_lid4_verjaard (Datum.nr ⟨2020, 1, 1⟩) (Datum.nr ⟨2025, 1, 1⟩) = false ∧ art4_161_lid4_verjaard (Datum.nr ⟨2020, 1, 1⟩) (Datum.nr ⟨2025, 1, 2⟩) = true := by decide +kernel

/-- Art. 4:162: wat bij elke rekening wordt uitgekeerd: de netto-opbrengst min het loon, zoals bij beschermingsbewind (art. 1:446). Is onzeker wie recht heeft of kan die niets ontvangen, dan blijft het onder bewind (lid 2). -/
@[artikel "4:162" 1, artikel "4:162" 2]
def art4_162_uitkering (nettoVruchten loon : Nat) (rechthebbendeBekend kanOntvangen andersBepaald : Bool) : Nat := if (rechthebbendeBekend && kanOntvangen) || andersBepaald then art1_446_uitkering nettoVruchten loon else 0

/-- **De bewindvoerder kan de rente niet jaren oppotten**: elk jaar gaat zij, na aftrek van zijn loon, naar de rechthebbende, tenzij die niet kan ontvangen. -/
theorem art4_162_rente : art4_162_uitkering 3000 1000 true true false = 2000 ∧ art4_162_uitkering 3000 1000 true false false = 0 := by decide

/-- Art. 4:163: is de bewindvoerder aansprakelijk? Dezelfde maatstaf als bij beschermingsbewind (art. 1:444). -/
@[artikel "4:163"]
def art4_163_aansprakelijk (schietTekort toerekenbaar : Bool) : Bool := beschermerAansprakelijk schietTekort toerekenbaar

/-- Art. 4:165 lid 1: moet de gewezen bewindvoerder de goederen nu afgeven? Hij mag wachten tot een saldo dat hij te goed heeft is betaald. -/
@[artikel "4:165" 1]
def art4_165_afgeven (openstaandSaldo : Nat) : Bool := openstaandSaldo == 0

/-- **Wie zijn loon nog krijgt, mag de sleutels zolang houden**, maar moet wel doen wat niet kan wachten (art. 4:165 lid 2). -/
theorem art4_165_loon (n : Nat) (k : Bool) : art4_165_afgeven (n + 1) = false ∧ art4_165_afgeven 0 = true ∧ Beheerderseinde.voltooid.waarnemer k = some .gewezenBeheerder ∧ art4_163_aansprakelijk true false = false := by
  refine ⟨rfl, rfl, by cases k <;> rfl, by decide⟩

/-! ## Wat de rechthebbende nog mag (art. 4:166–4:168) -/

/-- Wat de rechthebbende wil doen. -/
@[artikel "4:166", artikel "4:167" 1]
inductive Rechthebbendehandeling where
  /-- Gewoon onderhoud van goederen die hij in gebruik heeft. -/
  | onderhoudInGebruik
  | geenUitstel
  /-- Ander beheer. -/
  | beheer
  /-- Een andere handeling die een goed onder bewind rechtstreeks betreft, zoals verkopen; bij een vruchtgebruiker alles wat verder gaat dan gebruiken. -/
  | beschikken
  deriving DecidableEq, Repr

/-- Hoe hij het kan doen. -/
@[artikel "4:166", artikel "4:167" 1, artikel "4:167" 2, artikel "4:167" 3]
inductive Handelwijze where
  | vrij
  /-- Alleen met medewerking of toestemming van de bewindvoerder. -/
  | metBewindvoerder
  /-- Zelf, maar het goed blijft onder bewind. -/
  | onderLastVanBewind
  | metBewindvoerderEnOnderLast
  /-- Dit komt alleen de bewindvoerder toe. -/
  | niet
  deriving DecidableEq, Repr

/-- Art. 4:166 en 4:167: hoe de rechthebbende kan handelen. -/
@[artikel "4:166", artikel "4:167" 1, artikel "4:167" 2, artikel "4:167" 3]
def Rechthebbendehandeling.wijze (h : Rechthebbendehandeling) (b : Bewindbelang) : Handelwijze := match h with
  | .onderhoudInGebruik | .geenUitstel => .vrij
  | .beheer => .niet
  | .beschikken => if b.ander || b.gemeenschappelijk then (if b.rechthebbende then .metBewindvoerderEnOnderLast else .onderLastVanBewind) else .metBewindvoerder

/-- **Is het bewind er voor de zoon zelf, dan kan hij het huis niet alleen verkopen; is het er voor een ander, dan wel, maar de koper krijgt het bewind erbij.** Bij een voorwaardelijke making geldt allebei. -/
theorem art4_167_huis : Rechthebbendehandeling.beschikken.wijze Bewindvoorwerp.erfdeelOfLegaat.vermoeden = .metBewindvoerder ∧ Rechthebbendehandeling.beschikken.wijze { ander := true } = .onderLastVanBewind ∧
    Rechthebbendehandeling.beschikken.wijze Bewindvoorwerp.voorwaardelijkeMaking.vermoeden = .metBewindvoerderEnOnderLast ∧ ∀ b, Rechthebbendehandeling.onderhoudInGebruik.wijze b = .vrij := ⟨by decide, by decide, by decide, fun _ => rfl⟩

/-- Een onbevoegd verrichte handeling van de rechthebbende (art. 4:168). -/
@[artikel "4:168" 1, artikel "4:168" 2]
inductive OnbevoegdGevolg where
  | ongeldig
  /-- Geldig, maar niemand kan tot levering of bezwaring worden veroordeeld. -/
  | geldigZonderLevering
  | geldig
  deriving DecidableEq, Repr

/-- Art. 4:168 lid 1: het gevolg voor de wederpartij. `totVervreemding`: er volgt een plicht uit om een goed onder bewind te vervreemden of bezwaren. -/
@[artikel "4:168" 1]
def art4_168_gevolg (wederpartijKendeOfBehoorde totVervreemding : Bool) : OnbevoegdGevolg :=
  if art1_439_tegenTeWerpen true wederpartijKendeOfBehoorde then .ongeldig else if totVervreemding then .geldigZonderLevering else .geldig

/-- Art. 4:168 lid 2: is een latere verkrijger van een goed als bedoeld in art. 3:88 veilig, als de eerste verkoop door het bewind ongeldig was? Alleen te goeder trouw. -/
@[artikel "4:168" 2]
def art4_168_lid2_derde (w : Wetenschap) : Bool := w.teGoederTrouw

/-- **Wie niets van het bewind wist, heeft een geldige koop maar kan het huis niet afdwingen**; hij houdt een vordering tot schadevergoeding over. Bij beschermingsbewind (art. 1:439) staat die beperking er niet. -/
theorem art4_168_koper : art4_168_gevolg false true = .geldigZonderLevering ∧ art4_168_gevolg true true = .ongeldig ∧ art4_168_gevolg false false = .geldig ∧ art4_168_lid2_derde {} = true ∧ art4_168_lid2_derde { redenTotTwijfel := true } = false := by decide

/-! ## Wat de bewindvoerder mag (art. 4:169–4:174) -/

/-- Handelingen van de bewindvoerder die toestemming vragen (art. 4:169 lid 1 en 4:170). -/
@[artikel "4:169" 1, artikel "4:170" 1, artikel "4:170" 2]
inductive TestamentaireBewindshandeling where
  /-- Onder a: vervreemden, bezwaren en andere handelingen die een goed rechtstreeks betreffen, buiten het beheer. -/
  | beschikken
  /-- Onder b: geld lenen, of de rechthebbende borg of hoofdelijk schuldenaar maken. -/
  | lenenOfBorg
  /-- Onder c: een geschil beëindigen; `rv87`: ter zitting. In hele euro's. -/
  | schikken (waarde : Nat) (rv87 : Bool)
  /-- Art. 4:170 lid 1: verdeling vorderen. -/
  | verdelingVorderen
  /-- Art. 4:170 lid 1: afspreken een tijd niet te verdelen. -/
  | verdelingUitsluiten
  /-- Art. 4:170 lid 2: aan een verdeling meewerken. -/
  | meewerkenAanVerdeling
  | beheren
  deriving DecidableEq, Repr

/-- Heeft hij toestemming nodig? -/
@[artikel "4:169" 1, artikel "4:170" 1, artikel "4:170" 2]
def TestamentaireBewindshandeling.toestemmingNodig : TestamentaireBewindshandeling → Bool
  | .schikken waarde rv87 => !(rv87 || decide (waarde ≤ 700))
  | .verdelingVorderen | .beheren => false
  | _ => true

/-- Art. 4:169 en 4:170 lid 3: is de handeling toegestaan? Is het bewind er ook voor een ander, dan moet ook die instemmen (lid 2). De kantonrechter kan elke geweigerde toestemming vervangen (lid 3). -/
@[artikel "4:169" 1, artikel "4:169" 2, artikel "4:169" 3, artikel "4:170" 3]
def TestamentaireBewindshandeling.mag (h : TestamentaireBewindshandeling) (b : Bewindbelang) (rechthebbende ander kantonrechter : Bool) : Bool :=
  !h.toestemmingNodig || ((rechthebbende || kantonrechter) && (!(b.ander || b.gemeenschappelijk) || ander || kantonrechter))

vereist WetboekVanBurgerlijkeRechtsvordering art "87" voor TestamentaireBewindshandeling.toestemmingNodig omdat "een schikking ter zitting heeft geen toestemming nodig"

/-- **De bewindvoerder mag het huis alleen verkopen als de erfgenaam het goed vindt, en als er een verwachter is ook die.** Een geschil tot en met € 700 schikt hij zelf; die grens is dezelfde als bij beschermingsbewind. -/
theorem art4_169_verkoop (w : Nat) (r : Bool) : TestamentaireBewindshandeling.beschikken.mag { rechthebbende := true, ander := true } true false false = false ∧ TestamentaireBewindshandeling.beschikken.mag { rechthebbende := true } true false false = true ∧
    TestamentaireBewindshandeling.beschikken.mag { rechthebbende := true, ander := true } false false true = true ∧ (TestamentaireBewindshandeling.schikken w r).toestemmingNodig = (Bewindshandeling.schikken w r).toestemmingNodig :=
  ⟨by decide, by decide, by decide, rfl⟩

/-- **Verdeling eisen mag de bewindvoerder alleen, eraan meewerken niet.** Bij beschermingsbewind is voor beide vormen van verdelen toestemming nodig. -/
theorem art4_170_verdeling (b : Bewindbelang) : TestamentaireBewindshandeling.verdelingVorderen.mag b false false false = true ∧ TestamentaireBewindshandeling.meewerkenAanVerdeling.mag b false false false = false ∧ Bewindshandeling.verdelen.toestemmingNodig = true := by
  simp [TestamentaireBewindshandeling.mag, TestamentaireBewindshandeling.toestemmingNodig, Bewindshandeling.toestemmingNodig]

/-- Art. 4:171: welke regel geldt: die van de kantonrechter bij onvoorziene omstandigheden, anders die van de uiterste wil, anders de wet. -/
@[artikel "4:171" 1, artikel "4:171" 2]
def art4_171_regel (wet : Bool) (uitersteWil : Option Bool) (kantonrechter : Option Bool) (onvoorzien : Bool) : Bool := if onvoorzien then kantonrechter.getD (uitersteWil.getD wet) else uitersteWil.getD wet

/-- **Het testament kan de bewindvoerder vrij laten verkopen zonder toestemming**, en de rechter kan dat later alleen bij iets onvoorziens terugdraaien. -/
theorem art4_171_ruimer (w : Bool) : art4_171_regel w (some true) (some false) false = true ∧ art4_171_regel w (some true) (some false) true = false ∧ art4_171_regel w none none false = w := ⟨rfl, rfl, rfl⟩

/-- Art. 4:172: is de rechthebbende gebonden aan een handeling van de bewindvoerder? Beperkingen die de wederpartij niet kende en niet hoefde te kennen, tellen niet. De bewindvoerder kan in naam van de rechthebbende of in eigen naam optreden. -/
@[artikel "4:172" 1, artikel "4:172" 2]
def art4_172_gebonden (binnenBevoegdheid wederpartijKendeBeperking : Bool) : Bool := art1_442_bindt binnenBevoegdheid wederpartijKendeBeperking

/-- Art. 4:173: kan hij in een geding over goederen onder bewind optreden? Altijd; een machtiging (zo nodig van de kantonrechter) dekt alleen zijn eigen verantwoording. Zo ook bij beschermingsbewind (art. 1:443). -/
@[artikel "4:173"]
def art4_173_ontvankelijk (gemachtigd : Bool) : Bool := art1_443_ontvankelijk gemachtigd

/-- **Verkoopt de bewindvoerder zonder de vereiste toestemming aan iemand die dat niet kon weten, dan zit de erfgenaam eraan vast.** Procederen mag hij zonder iets te vragen, op eigen risico. -/
theorem art4_172_derde : art4_172_gebonden false false = true ∧ art4_172_gebonden false true = false ∧ art4_173_ontvankelijk false = true := by decide

/-- Art. 4:174: het bedrag dat op de overige goederen van de rechthebbende kan worden verhaald voor schulden uit handelingen van de bewindvoerder in zijn naam. Wijst hij goederen onder bewind aan die volstaan, dan niets. -/
@[artikel "4:174" 1, artikel "4:174" 2]
def art4_174_opEigenVermogen (schuld : Nat) (goederenAangewezen voldoendeVerhaal : Bool) : Nat := if art1_442_overigVermogenVrij goederenAangewezen voldoendeVerhaal then 0 else schuld

/-- **De erfgenaam staat met alles in voor wat de bewindvoerder in zijn naam koopt, maar kan de schuldeiser eerst naar het bewind sturen.** -/
theorem art4_174_doorsturen (s : Nat) : art4_174_opEigenVermogen s true true = 0 ∧ art4_174_opEigenVermogen s false true = s ∧ art4_174_opEigenVermogen s true false = s := ⟨rfl, rfl, rfl⟩

/-! ## Uitwinnen (art. 4:175 en 4:176) -/

/-- Schulden waarvoor iemand de goederen onder bewind wil uitwinnen (art. 4:175 lid 1). -/
@[artikel "4:175" 1, artikel "4:176"]
inductive Bewindsschuld where
  /-- a: van de nalatenschap, voor zover die op deze goederen drukt. -/
  | nalatenschap
  /-- b -/
  | overDeGoederen
  /-- c: uit een handeling die de rechthebbende mocht verrichten. -/
  | bevoegdRechthebbende
  /-- d: uit een handeling die door art. 4:168 lid 1 toch geldig is; `anderVerhaal`: de bewindvoerder wijst goederen buiten het bewind aan die verhaal bieden. -/
  | onbevoegdMaarGeldig (anderVerhaal : Bool)
  /-- e: door gedragingen van de bewindvoerder (art. 4:174). -/
  | doorBewindvoerder
  /-- Elke andere schuld van de rechthebbende. -/
  | priveschuld
  deriving DecidableEq, Repr

/-- Hoe een schuldeiser kan uitwinnen. -/
@[artikel "4:175" 1, artikel "4:175" 3, artikel "4:176"]
inductive Uitwinning where
  | niet
  | vrijVanBewind
  | onderLastVanBewind
  deriving DecidableEq, Repr

/-- Art. 4:175 lid 1 en 3 en 4:176: kan deze schuld op de goederen worden verhaald, en vervalt het bewind dan? Privéschulden alleen als het bewind niet voor de rechthebbende zelf is, en dan onder de last ervan. -/
@[artikel "4:175" 1, artikel "4:175" 3, artikel "4:176"]
def Bewindsschuld.uitwinning (s : Bewindsschuld) (b : Bewindbelang) : Uitwinning :=
  let voorAnder := b.ander || b.gemeenschappelijk
  match s with
  | .priveschuld => if voorAnder && !b.rechthebbende then .onderLastVanBewind else .niet
  | .onbevoegdMaarGeldig true => .niet
  | _ => if voorAnder then .onderLastVanBewind else .vrijVanBewind

/-- **Een bewind "voor zijn eigen bestwil" houdt de schuldeisers van de zoon buiten de deur**; de deurwaarder van een oude lening kan er niet bij. Is het bewind er voor een ander, dan wel, maar de koper krijgt het bewind mee. -/
theorem art4_175_schuldeisers : Bewindsschuld.priveschuld.uitwinning { rechthebbende := true } = .niet ∧ Bewindsschuld.priveschuld.uitwinning { ander := true } = .onderLastVanBewind ∧
    Bewindsschuld.priveschuld.uitwinning { rechthebbende := true, ander := true } = .niet ∧ Bewindsschuld.nalatenschap.uitwinning { rechthebbende := true } = .vrijVanBewind := by decide

/-- Art. 4:175 lid 2: volgt de schuld het goed naar een nieuwe rechthebbende die het onder last van het bewind kreeg? Alleen schulden onder e. -/
@[artikel "4:175" 2]
def Bewindsschuld.volgtGoed (s : Bewindsschuld) (overgegaanOnderLast : Bool) : Bool := s == .doorBewindvoerder && overgegaanOnderLast

/-- **Wie een huis koopt met het bewind erop, koopt ook de rekeningen van de bewindvoerder.** -/
theorem art4_175_koper : Bewindsschuld.doorBewindvoerder.volgtGoed true = true ∧ Bewindsschuld.bevoegdRechthebbende.volgtGoed true = false ∧ Bewindsschuld.doorBewindvoerder.volgtGoed false = false := by decide

/-! ## Het einde (art. 4:177–4:181) -/

/-- Een gebeurtenis die het bewind kan beëindigen. -/
@[artikel "4:177" 1, artikel "4:177" 2, artikel "4:178" 1, artikel "4:179" 1, artikel "4:180" 1]
inductive Bewindseinde where
  | termijnVerstreken
  /-- Verwerping van de nalatenschap of het legaat; `belangVervalt`: daarmee vervalt ook het belang. Zij werkt niet terug. -/
  | verwerping (belangVervalt : Bool)
  /-- De rechthebbende sterft, of wordt als rechtspersoon ontbonden. -/
  | eindeRechthebbende
  /-- Het belang van een ander vervalt. -/
  | belangAnderVervalt
  /-- Het gemeenschappelijk belang vervalt. -/
  | gemeenschappelijkBelangVervalt
  /-- De rechthebbende en de ander besluiten samen tot opheffing en schrijven dat aan de bewindvoerder; het kan ook over een deel van de goederen gaan. -/
  | gemeenschappelijkBesluit
  deriving DecidableEq, Repr

/-- Bestaat er nog een belang waarvoor het bewind doorloopt? -/
def Bewindbelang.bestaat (b : Bewindbelang) : Bool := b.rechthebbende || b.ander || b.gemeenschappelijk

/-- Art. 4:177–4:180: welk belang na de gebeurtenis overblijft. Het einde door overlijden vraagt dat het bewind uitsluitend voor de rechthebbende was; de andere gronden werken "voor zover" dat belang gediend werd. -/
@[artikel "4:177" 1, artikel "4:177" 2, artikel "4:178" 1, artikel "4:179" 1, artikel "4:180" 1]
def Bewindseinde.rest (e : Bewindseinde) (b : Bewindbelang) : Bewindbelang := match e with
  | .termijnVerstreken => {}
  | .verwerping vervalt => if vervalt then {} else b
  | .eindeRechthebbende => if b.ander || b.gemeenschappelijk then b else {}
  | .belangAnderVervalt | .gemeenschappelijkBesluit => { b with ander := false }
  | .gemeenschappelijkBelangVervalt => { b with gemeenschappelijk := false }

/-- **Sterft de zoon voor wie het bewind was, dan erven zijn kinderen vrij; was het er ook voor een ander, dan erven zij het bewind mee.** -/
theorem art4_178_kleinkinderen (b : Bewindbelang) (h : b.ander = true) : (Bewindseinde.eindeRechthebbende.rest { rechthebbende := true }).bestaat = false ∧ Bewindseinde.eindeRechthebbende.rest b = b ∧
    (Bewindseinde.belangAnderVervalt.rest { ander := true }).bestaat = false ∧ (Bewindseinde.gemeenschappelijkBesluit.rest { rechthebbende := true, ander := true }).bestaat = true := by
  refine ⟨by decide, by simp [Bewindseinde.rest, h], by decide, by decide⟩

/-- **Een bewind kan niet worden ontlopen door de erfenis te weigeren, zolang een ander er belang bij houdt.** De termijn beëindigt het altijd. -/
theorem art4_177_verwerpen (b : Bewindbelang) : (Bewindseinde.verwerping false).rest b = b ∧ ((Bewindseinde.verwerping true).rest b).bestaat = false ∧ (Bewindseinde.termijnVerstreken.rest b).bestaat = false := ⟨rfl, rfl, rfl⟩

/-- Waarom de rechtbank een bewind opheft dat alleen voor de rechthebbende is (art. 4:178 lid 2). -/
@[artikel "4:178" 2]
inductive Opheffingsreden where
  | onvoorzieneOmstandigheden
  /-- Aannemelijk is dat hij de goederen zelf verantwoord kan besturen. -/
  | kanHetZelf
  deriving DecidableEq, Repr

/-- Art. 4:178 lid 2: is het verzoek mogelijk? De bewindvoerder kan het altijd vragen; de rechthebbende pas na vijf jaar, en alleen omdat hij het zelf kan. Wijst de rechtbank af, dan kan zij wel de regels wijzigen. -/
@[artikel "4:178" 2]
def Opheffingsreden.verzoekMogelijk (r : Opheffingsreden) (doorBewindvoerder : Bool) (b : Bewindbelang) (overleden op : Dag) : Bool :=
  b.rechthebbende && !b.ander && !b.gemeenschappelijk && (doorBewindvoerder || (r == .kanHetZelf && decide (jarenLater overleden 5 < op)))

/-- **Wie vindt dat hij best met geld kan omgaan, moet vijf jaar wachten voor hij dat aan de rechter kan vragen**; zijn bewindvoerder kan het meteen. -/
theorem art4_178_vijfJaar : let o := Datum.nr ⟨2020, 3, 1⟩
    Opheffingsreden.kanHetZelf.verzoekMogelijk false { rechthebbende := true } o (Datum.nr ⟨2025, 3, 1⟩) = false ∧ Opheffingsreden.kanHetZelf.verzoekMogelijk false { rechthebbende := true } o (Datum.nr ⟨2025, 3, 2⟩) = true ∧
    Opheffingsreden.onvoorzieneOmstandigheden.verzoekMogelijk false { rechthebbende := true } o (Datum.nr ⟨2030, 3, 2⟩) = false ∧ Opheffingsreden.kanHetZelf.verzoekMogelijk true { rechthebbende := true } o o = true := by decide +kernel

/-- Een bewind dat door opzegging kan eindigen (art. 4:178 lid 1, 4:179 lid 2 en 4:180 lid 2). -/
@[artikel "4:178" 1, artikel "4:179" 2, artikel "4:180" 2]
inductive Opzegbaarbewind where
  /-- Alleen voor de rechthebbende, die een rechtspersoon is. -/
  | voorRechtspersoon
  /-- Voor wie een legaat onder opschortende tijdsbepaling of voorwaarde kreeg, of door een last is bevoordeeld. -/
  | voorToekomstigeOfLast
  | gemeenschappelijkBelang
  /-- Elk ander bewind, zoals dat voor een mens zelf. -/
  | overig
  deriving DecidableEq, Repr

/-- Na hoeveel jaar vanaf het overlijden opzeggen kan; `none`: niet. -/
@[artikel "4:178" 1, artikel "4:179" 2, artikel "4:180" 2]
def Opzegbaarbewind.naJaren : Opzegbaarbewind → Option Nat
  | .voorRechtspersoon | .voorToekomstigeOfLast => some 30
  | .gemeenschappelijkBelang => some 5
  | .overig => none

/-- Een opzegging (art. 4:181). -/
@[artikel "4:181" 1, artikel "4:181" 2]
structure Bewindsopzegging where
  doorRechthebbende : Bool := true
  schriftelijk : Bool := true
  aanBewindvoerder : Bool := true
  /-- Ook aan alle belanghebbenden, als die er zijn. -/
  aanBelanghebbenden : Bool := true
  gedaan : Dag
  deriving DecidableEq, Repr

/-- Art. 4:181: de dag waarop het bewind door de opzegging eindigt: een maand later. `none`: de opzegging werkt niet. -/
@[artikel "4:178" 1, artikel "4:179" 2, artikel "4:180" 2, artikel "4:181" 1, artikel "4:181" 2]
def Bewindsopzegging.eindigtOp (z : Bewindsopzegging) (b : Opzegbaarbewind) (overleden : Dag) : Option Dag :=
  if z.doorRechthebbende && z.schriftelijk && z.aanBewindvoerder && z.aanBelanghebbenden && b.naJaren.any (jarenLater overleden · < z.gedaan) then some (maandenLater z.gedaan 1) else none

/-- **Een bewind over een familiebedrijf kan elke deelgenoot na vijf jaar opzeggen; een bewind voor jezelf nooit.** Opzeggen kan alleen op papier, met een maand termijn. -/
theorem art4_181_opzeggen (z : Bewindsopzegging) (d : Dag) : ({ gedaan := Datum.nr ⟨2025, 3, 2⟩ } : Bewindsopzegging).eindigtOp .gemeenschappelijkBelang (Datum.nr ⟨2020, 3, 1⟩) = some (Datum.nr ⟨2025, 4, 2⟩) ∧
    ({ gedaan := Datum.nr ⟨2025, 3, 2⟩ } : Bewindsopzegging).eindigtOp .voorRechtspersoon (Datum.nr ⟨2020, 3, 1⟩) = none ∧ ({ gedaan := Datum.nr ⟨2025, 3, 2⟩, schriftelijk := false } : Bewindsopzegging).eindigtOp .gemeenschappelijkBelang (Datum.nr ⟨2020, 3, 1⟩) = none ∧
    z.eindigtOp .overig d = none := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by simp [Bewindsopzegging.eindigtOp, Opzegbaarbewind.naJaren]⟩

/-- **Een stichting kan een bewind na dertig jaar opzeggen**, niet op de dag dat die dertig jaar vol zijn maar de dag erna; een gemeenschappelijk bewind na vijf. -/
theorem art4_178_dertigJaar : ({ gedaan := Datum.nr ⟨2050, 3, 2⟩ } : Bewindsopzegging).eindigtOp .voorRechtspersoon (Datum.nr ⟨2020, 3, 1⟩) = some (Datum.nr ⟨2050, 4, 2⟩) ∧
    ({ gedaan := Datum.nr ⟨2050, 3, 1⟩ } : Bewindsopzegging).eindigtOp .voorToekomstigeOfLast (Datum.nr ⟨2020, 3, 1⟩) = none ∧ ({ gedaan := Datum.nr ⟨2025, 3, 1⟩ } : Bewindsopzegging).eindigtOp .gemeenschappelijkBelang (Datum.nr ⟨2020, 3, 1⟩) = none := by decide +kernel

end Wetgeving.BurgerlijkWetboek
