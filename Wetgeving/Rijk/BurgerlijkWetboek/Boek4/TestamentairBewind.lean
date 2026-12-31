import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Derdenbescherming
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

/-- Art. 4:153: werkt een bij uiterste wil ingesteld bewind over nagelaten of vermaakte goederen op dag `op`? Vanaf het overlijden, tenzij de erflater een ander moment koos; vóór zijn dood werkt een uiterste wil niet (art. 4:42 lid 1). -/
@[artikel "4:153" 1, artikel "4:153" 2]
def art4_153_inWerking (overleden : Dag) (andersBepaald : Option Dag) (op : Dag) : Bool := decide (max overleden (andersBepaald.getD overleden) ≤ op)

/-- **Voor een testamentair bewind is geen rechter nodig**: het werkt op de sterfdag zelf, ook als er nog geen bewindvoerder is. -/
theorem art4_153_sterfdag (d : Dag) : art4_153_inWerking d none d = true ∧ (0 < d → art4_153_inWerking d none (d - 1) = false) ∧ art4_153_inWerking 10 (some 20) 19 = false ∧ art4_153_inWerking 10 (some 20) 20 = true ∧ art4_153_inWerking 10 (some 5) 6 = false := by
  refine ⟨by simp [art4_153_inWerking], fun h => ?_, by decide, by decide, by decide⟩
  simp only [art4_153_inWerking, Option.getD_none, Nat.max_self, decide_eq_false_iff_not]; exact Nat.not_le.2 (Nat.sub_lt h Nat.one_pos)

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

/-- Art. 4:154: valt het onder het bewind? `bijInstelling`: wat bij de instelling over zulke vervangende goederen of vruchten is bepaald; `none`: niets, dan geldt de wet. -/
@[artikel "4:154"]
def TestamentairBewindsgoed.onderBewind (bijInstelling : Option Bool := none) : TestamentairBewindsgoed → Bool
  | .aangewezen => true
  | .inDePlaats => bijInstelling.getD true
  | .vrucht uitgekeerd => bijInstelling.getD (!uitgekeerd)
  | .ander => false

/-- **De verkoopprijs van het huis blijft onder bewind, de uitgekeerde huur niet.** De erflater kan de huur ook meteen vrij laten. -/
theorem art4_154_huur : TestamentairBewindsgoed.inDePlaats.onderBewind = true ∧ (TestamentairBewindsgoed.vrucht true).onderBewind = false ∧ (TestamentairBewindsgoed.vrucht false).onderBewind = true ∧ (TestamentairBewindsgoed.vrucht false).onderBewind (some false) = false ∧
    TestamentairBewindsgoed.inDePlaats.onderBewind (some false) = false ∧ TestamentairBewindsgoed.aangewezen.onderBewind (some false) = true ∧ TestamentairBewindsgoed.ander.onderBewind = false := by decide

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

/-- Art. 4:155: in wiens belang het bewind is: wat de erflater bepaalde of wat is bewezen, en anders het vermoeden. Vallen de goederen onder meer dan een van lid 2 tot en met 4, dan gelden die vermoedens samen; lid 1 geldt alleen als geen ander lid geldt. -/
@[artikel "4:155" 1, artikel "4:155" 2, artikel "4:155" 3, artikel "4:155" 4]
def art4_155_belang (voorwerpen : List Bewindvoorwerp) (bepaaldOfBewezen : Option Bewindbelang) : Bewindbelang :=
  let bijzonder := (voorwerpen.filter (· != .erfdeelOfLegaat)).map (·.vermoeden)
  bepaaldOfBewezen.getD (if bijzonder.isEmpty then Bewindvoorwerp.erfdeelOfLegaat.vermoeden
    else { rechthebbende := bijzonder.any (·.rechthebbende), ander := bijzonder.any (·.ander), gemeenschappelijk := bijzonder.any (·.gemeenschappelijk) })

/-- **Schrijft vader dat het bewind er voor de zus van zijn zoon is, dan geldt dat**; het vermoeden is er alleen als hij zwijgt. Een voorwaardelijk legaat van een gezamenlijk familiebedrijf dient alle drie de belangen. -/
theorem art4_155_bepaald (l : List Bewindvoorwerp) (b : Bewindbelang) : art4_155_belang l (some b) = b ∧ art4_155_belang [.erfdeelOfLegaat] none = { rechthebbende := true } ∧
    art4_155_belang [.erfdeelOfLegaat, .gemeenschappelijkBeheer] none = { gemeenschappelijk := true } ∧ art4_155_belang [.voorwaardelijkeMaking, .gemeenschappelijkBeheer] none = ⟨true, true, true⟩ := ⟨rfl, by decide, by decide, by decide⟩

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
  /-- Door of volgens de uiterste wil; `aanvaard`: de dag van aanvaarding. Zij werkt niet voor het overlijden (`overleden`). -/
  | uitersteWil (aanvaard : Dag) (overleden : Dag := 0)
  /-- Door de kantonrechter, omdat de uiterste wil niets regelt. `later`: een later tijdstip in de beschikking. Hij kan tijdelijk zijn (lid 4). -/
  | kantonrechter (meegedeeld : Dag) (later : Option Dag)
  deriving DecidableEq, Repr

/-- Art. 4:157 lid 5 en 6: de dag waarop hij bewindvoerder wordt: de dag na de mededeling of de aanvaarding. -/
@[artikel "4:157" 5, artikel "4:157" 6]
def Bewindvoerdersbenoeming.vanaf : Bewindvoerdersbenoeming → Dag
  | .uitersteWil a o => max (a + 1) o
  | .kantonrechter m later => max (m + 1) (later.getD 0)

/-- Wie benoemd kan worden (art. 4:157 lid 2–4). -/
@[artikel "4:157" 2, artikel "4:157" 3]
inductive Kandidaatbewindvoerder where
  | mens (beletsels : List Beheerbeletsel) (bereid : Bool)
  /-- Een rechtspersoon; ook die kan failliet zijn, of een instelling van art. 4:59 lid 2 exploiteren. -/
  | rechtspersoon (volledigeRechtsbevoegdheid bereid : Bool) (beletsels : List Beheerbeletsel := [])
  deriving DecidableEq, Repr

/-- Art. 4:157 lid 2 en 3: kan hij tot bewindvoerder worden benoemd, door wie dan ook? -/
@[artikel "4:157" 2, artikel "4:157" 3]
def Kandidaatbewindvoerder.geschikt : Kandidaatbewindvoerder → Bool
  | .mens bs _ => bs.all (!·.verhindertBenoeming .bewindvoerder)
  | .rechtspersoon volledig _ bs => volledig && bs.all (!·.verhindertBenoeming .bewindvoerder)

/-- Is hij bereid? Daarvan vergewist de kantonrechter zich (lid 1). -/
@[artikel "4:157" 1]
def Kandidaatbewindvoerder.bereid : Kandidaatbewindvoerder → Bool
  | .mens _ b | .rechtspersoon _ b _ => b

/-- Art. 4:157 lid 1–3: kan de kantonrechter hem benoemen? Alleen als de uiterste wil de benoeming niet regelt, en op verzoek van de rechthebbende, een erfgenaam, legataris of andere belanghebbende, of de executeur. -/
@[artikel "4:157" 1, artikel "4:157" 2, artikel "4:157" 3]
def Kandidaatbewindvoerder.benoembaar (k : Kandidaatbewindvoerder) (wilVoorzietErin : Bool := false) (verzoekGerechtigde : Bool := true) : Bool := !wilVoorzietErin && verzoekGerechtigde && k.geschikt && k.bereid

/-- **Een stichting kan bewindvoerder zijn, een informele vereniging niet**, en een failliet, een zorgverlener of de stichting achter het verpleeghuis evenmin. Regelt het testament de benoeming zelf, dan komt de kantonrechter er niet aan te pas. Wie ja zegt, begint de volgende dag. -/
theorem art4_157_stichting : (Kandidaatbewindvoerder.rechtspersoon true true).benoembaar = true ∧ (Kandidaatbewindvoerder.rechtspersoon false true).benoembaar = false ∧ (Kandidaatbewindvoerder.mens [.zorgverlener] true).benoembaar = false ∧
    (Kandidaatbewindvoerder.rechtspersoon true true [.zorgverlener]).benoembaar = false ∧ (Kandidaatbewindvoerder.mens [] false).benoembaar = false ∧ (Kandidaatbewindvoerder.mens [] true).benoembaar true = false ∧ (Kandidaatbewindvoerder.mens [] true).benoembaar false false = false ∧
    (Kandidaatbewindvoerder.mens [] true).benoembaar = true ∧ (Bewindvoerdersbenoeming.uitersteWil 9).vanaf = 10 ∧ (Bewindvoerdersbenoeming.kantonrechter 9 (some 20)).vanaf = 20 ∧ (Bewindvoerdersbenoeming.kantonrechter 9 (some 5)).vanaf = 10 := by decide

/-- Art. 4:157 lid 2, 4, 5 en 6: is deze persoon op dag `op` bewindvoerder? Wie niet kan worden benoemd, wordt het ook door aanwijzing in het testament niet. Een tijdelijke bewindvoerder is het tot en met de laatste dag waarvoor hij is benoemd (art. 4:164 lid 1 onder b); `none`: niet tijdelijk. -/
@[artikel "4:157" 2, artikel "4:157" 4, artikel "4:157" 5, artikel "4:157" 6, artikel "4:164" 1]
def Bewindvoerdersbenoeming.inFunctie (b : Bewindvoerdersbenoeming) (tijdelijkTot : Option Dag) (op : Dag) (wie : Kandidaatbewindvoerder := .mens [] true) : Bool := wie.geschikt && decide (b.vanaf ≤ op) && tijdelijkTot.all (op ≤ ·)

/-- **Een tijdelijke bewindvoerder houdt vanzelf op**, zonder ontslag; een gewone blijft tot er een andere grond is. Wijst vader in zijn testament een failliete vriend aan, dan wordt die het niet. -/
theorem art4_157_tijdelijk : (Bewindvoerdersbenoeming.kantonrechter 9 none).inFunctie (some 20) 20 = true ∧ (Bewindvoerdersbenoeming.kantonrechter 9 none).inFunctie (some 20) 21 = false ∧ (Bewindvoerdersbenoeming.kantonrechter 9 none).inFunctie none 9 = false ∧
    (Bewindvoerdersbenoeming.kantonrechter 9 none).inFunctie none 500 = true ∧ (Bewindvoerdersbenoeming.uitersteWil 9).inFunctie none 10 (.mens [.failliet] true) = false ∧ Beheerderseinde.tijdverloop.eindigt .bewindvoerder = true ∧
    (Bewindvoerdersbenoeming.uitersteWil 9 20).inFunctie none 10 = false ∧ (Bewindvoerdersbenoeming.uitersteWil 9 20).inFunctie none 20 = true := by decide

/-- Art. 4:159 lid 1 en 3: het jaarloon van de bewindvoerders samen: een procent van het vermogen aan het einde van dat jaar, tenzij de uiterste wil anders zegt of de kantonrechter het om onvoorziene omstandigheden anders regelt. `eindJaar`: de dag waarover de vraag gaat. -/
@[artikel "4:159" 1, artikel "4:159" 3]
def bewindvoerdersloon (vermogenEindJaar : Nat) (uitersteWil : Option Nat) (kantonrechter : Option Beloningsbeslissing) (eindJaar : Dag := 0) : Nat := beheerdersloon vermogenEindJaar uitersteWil kantonrechter eindJaar

/-- **Een bewindvoerder kost elk jaar een procent, een executeur één keer.** Na tien jaar bij gelijk vermogen is dat tien keer zoveel. Meer krijgt hij van de rechter alleen als er iets onvoorziens is, ook op verzoek van een rechthebbende. -/
theorem art4_159_elkJaar (v : Nat) : (List.replicate 10 (bewindvoerdersloon v none none)).sum = 10 * executeursloon v none none ∧ ({ aantal := 2 } : Loonverdeling).verdeel (bewindvoerdersloon 100000 none none) = [500, 500] ∧
    bewindvoerdersloon 100000 none (some { bedrag := 5000, onvoorzieneOmstandigheden := false }) = 1000 ∧ bewindvoerdersloon 100000 none (some { bedrag := 500, verzoeker := .rechthebbende }) = 500 := by
  refine ⟨by simp only [bewindvoerdersloon, executeursloon, List.sum_replicate_nat], by decide, by decide, by decide⟩

/-- Wat onder bewind staat, voor de inschrijving (art. 4:160 lid 2). -/
@[artikel "4:160" 2]
inductive Inschrijfplicht where
  | openbareRegisters
  | aandeelhoudersregister
  | handelsregister
  deriving DecidableEq, Repr

/-- Art. 4:160 lid 2: waar de bewindvoerder het bewind en zijn benoeming laat inschrijven, tenzij bij de instelling anders is bepaald. `ondernemingOfVennootschapsaandeel`: een onderneming of een aandeel in een vennootschap, zoals een vof. -/
@[artikel "4:160" 2]
def art4_160_inschrijven (registergoederen aandelenOpNaam ondernemingOfVennootschapsaandeel : Bool) (andersBepaald : Bool := false) : List Inschrijfplicht :=
  if andersBepaald then [] else
    (if registergoederen then [.openbareRegisters] else []) ++ (if aandelenOpNaam then [.aandeelhoudersregister] else []) ++ if ondernemingOfVennootschapsaandeel then [.handelsregister] else []

vereist Handelsregisterwet2007 voor art4_160_inschrijven omdat "bewind over een onderneming of een aandeel in een vennootschap staat in het handelsregister"

/-- Wat een bewindvoerder bij het begin moet doen (art. 4:160 lid 1). -/
@[artikel "4:160" 1]
inductive Bewindbeginplicht where
  /-- "Zo spoedig mogelijk" een beschrijving van de goederen. -/
  | beschrijving
  /-- Een afschrift inleveren, tegen ontvangstbewijs, ter griffie van de rechtbank van deze woonplaats: die van de rechthebbende. -/
  | afschriftBijGriffie (woonplaatsRechthebbende : String)
  | zekerheid
  deriving DecidableEq, Repr

/-- Art. 4:160 lid 1: de plichten bij het begin: altijd een beschrijving; een afschrift naar de griffie alleen bij benoeming door de rechter, en zekerheid alleen als dat bij de instelling is bepaald. -/
@[artikel "4:160" 1]
def art4_160_begin (doorRechter zekerheidBepaald : Bool) (woonplaatsRechthebbende : String) : List Bewindbeginplicht :=
  .beschrijving :: (if doorRechter then [.afschriftBijGriffie woonplaatsRechthebbende] else []) ++ if zekerheidBepaald then [.zekerheid] else []

/-- **Een bewind over een huis moet in het kadaster staan, over een spaarrekening nergens.** Een bewindvoerder uit het testament hoeft niets bij de rechtbank in te leveren; een door de rechter benoemde levert het in waar de rechthebbende woont. -/
theorem art4_160_kadaster (r a o : Bool) : art4_160_inschrijven true false false = [.openbareRegisters] ∧ art4_160_inschrijven false true true = [.aandeelhoudersregister, .handelsregister] ∧ art4_160_inschrijven false false false = [] ∧ art4_160_inschrijven r a o true = [] ∧
    art4_160_begin false false "Delft" = [.beschrijving] ∧ art4_160_begin true false "Delft" = [.beschrijving, .afschriftBijGriffie "Delft"] ∧ art4_160_begin false true "Delft" = [.beschrijving, .zekerheid] := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Wie de rekening en verantwoording opneemt (art. 4:161 lid 1 en 2). -/
@[artikel "4:161" 1, artikel "4:161" 2]
inductive Rekeningopnemer where
  /-- De rechthebbende en degenen in wier belang het bewind is ingesteld. -/
  | rechthebbendeEnBelanghebbenden
  | kantonrechter
  /-- Aan het einde ook wie hem in het beheer opvolgt. -/
  | opvolger
  deriving DecidableEq, Repr

/-- Art. 4:161 lid 1 en 2: aan wie de rekening wordt afgelegd: aan de rechthebbende en belanghebbenden, of aan de kantonrechter als een van hen het niet kan of onbekend is (tenzij de wil anders bepaalt); aan het einde "mede" aan de opvolger. De maatstaf voor onvermogen is die van art. 1:445. -/
@[artikel "4:161" 1, artikel "4:161" 2]
def art4_161_opnemers (kanOpnemen bekendWie wilAnders eindeMetOpvolger : Bool) : List Rekeningopnemer :=
  (if art1_445_aanKantonrechter kanOpnemen bekendWie && !wilAnders then .kantonrechter else .rechthebbendeEnBelanghebbenden) :: if eindeMetOpvolger then [.opvolger] else []

/-- Art. 4:161 lid 1 en 3: hoe vaak de rekening moet. -/
@[artikel "4:161" 1, artikel "4:161" 3]
structure Rekeningplicht where
  /-- De vorige rekening, of de eerste dag van het bewind. -/
  vorige : Dag
  /-- De vorige rekening ten overstaan van de rechter, als dat een andere is. -/
  vorigeVoorRechter : Option Dag := none
  /-- De volgende dag die bij de instelling is bepaald, in plaats van een jaar later. -/
  volgende : Option Dag := none
  /-- De dag waarop zijn bewind eindigde. -/
  einde : Option Dag := none
  /-- De rechter benoemde hem; dan legt hij de rekening ten overstaan van de rechter af. -/
  doorRechterBenoemd : Bool := false
  /-- Lid 3: de kantonrechter stelde hem vrij van de periodieke rekening te zijnen overstaan. -/
  vrijgesteld : Bool := false
  /-- Lid 3: of liet die maar eens in dit aantal jaren zo afleggen; `none`: elke keer. -/
  omDeJaren : Option Nat := none
  deriving DecidableEq, Repr

/-- Art. 4:161 lid 1: is er op deze dag weer een rekening verschuldigd? Jaarlijks of op de bepaalde tijdstippen, en altijd aan het einde van zijn bewind. -/
@[artikel "4:161" 1]
def Rekeningplicht.verschuldigd (r : Rekeningplicht) (op : Dag) : Bool := r.einde.any (· ≤ op) || decide (r.volgende.getD (jarenLater r.vorige 1) ≤ op)

/-- Art. 4:161 lid 1, derde zin, en lid 3: moet die rekening ten overstaan van de rechter? Een vrijstelling geldt alleen voor de periodieke rekening op die wijze, niet voor de rekening zelf en niet voor die aan het einde. -/
@[artikel "4:161" 1, artikel "4:161" 3]
def Rekeningplicht.tenOverstaanVanRechter (r : Rekeningplicht) (op : Dag) : Bool :=
  r.doorRechterBenoemd && r.verschuldigd op && (r.einde.any (· ≤ op) || (!r.vrijgesteld && r.omDeJaren.all fun n => decide (jarenLater (r.vorigeVoorRechter.getD r.vorige) n ≤ op)))

/-- Art. 4:161 lid 2, tweede zin: kan de rechthebbende opnieuw rekening vragen over een tijd die de kantonrechter al goedkeurde? Pas na het einde van het bewind, en voor zover niet onredelijk, zoals bij een afwezige (art. 1:410 lid 3). -/
@[artikel "4:161" 2]
def art4_161_opnieuw (bewindGeeindigd onredelijk : Bool) : Bool := bewindGeeindigd && !onredelijk

/-- **Een kind krijgt zelf geen jaarrekening, de kantonrechter wel; na het bewind mag het alsnog alles nakijken.** Volgt een ander de bewindvoerder op, dan krijgt die de eindrekening ook. -/
theorem art4_161_kind (o : Bool) : art4_161_opnemers false true false false = [.kantonrechter] ∧ art4_161_opnemers true false false false = [.kantonrechter] ∧ art4_161_opnemers false true true false = [.rechthebbendeEnBelanghebbenden] ∧ art4_161_opnemers true true false false = [.rechthebbendeEnBelanghebbenden] ∧
    art4_161_opnemers true true false true = [.rechthebbendeEnBelanghebbenden, .opvolger] ∧ art4_161_opnieuw true false = true ∧ art4_161_opnieuw false o = false ∧ art4_161_opnieuw true true = false := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Vrijstelling van de kantonrechter betekent niet dat de zoon geen rekening meer krijgt**: die blijft jaarlijks, en aan het einde kijkt de rechter weer mee. Stopt het bewind na een half jaar, dan is er meteen een eindrekening. -/
theorem art4_161_vrijgesteld : let r : Rekeningplicht := { vorige := Datum.nr ⟨2025, 1, 1⟩, doorRechterBenoemd := true }; let na := Datum.nr ⟨2026, 1, 1⟩
    r.verschuldigd na = true ∧ r.verschuldigd (na - 1) = false ∧ r.tenOverstaanVanRechter na = true ∧ { r with vrijgesteld := true }.verschuldigd na = true ∧ { r with vrijgesteld := true }.tenOverstaanVanRechter na = false ∧
    { r with vrijgesteld := true, einde := some (Datum.nr ⟨2025, 7, 1⟩) }.tenOverstaanVanRechter (Datum.nr ⟨2025, 7, 1⟩) = true ∧ { r with omDeJaren := some 3 }.tenOverstaanVanRechter na = false ∧
    { r with vorige := Datum.nr ⟨2027, 1, 1⟩, vorigeVoorRechter := some (Datum.nr ⟨2025, 1, 1⟩), omDeJaren := some 3 }.tenOverstaanVanRechter (Datum.nr ⟨2028, 1, 1⟩) = true ∧ { r with volgende := some (Datum.nr ⟨2025, 4, 1⟩) }.tenOverstaanVanRechter (Datum.nr ⟨2025, 4, 1⟩) = true ∧
    { r with volgende := some (Datum.nr ⟨2025, 4, 1⟩) }.verschuldigd (Datum.nr ⟨2025, 4, 1⟩) = true ∧ { r with doorRechterBenoemd := false }.tenOverstaanVanRechter na = false := by decide +kernel

/-- Art. 4:161 lid 4 met art. 1:377: zijn vorderingen over het bewind verjaard? Vijf jaar na de dag waarop de taak van deze bewindvoerder eindigt (`eindeBewind`), ook als het bewind met een ander doorgaat, zoals bij de voogdij, maar niet zolang de eindrekening niet is gesloten (art. 3:321 lid 1 onder c en lid 2, `verlengingen`). -/
@[artikel "4:161" 4]
def art4_161_lid4_verjaard (eindeBewind op : Dag) (stuitingen : List Stuiting := []) (verlengingen : List Verlenging := []) : Bool := art1_377_verjaard eindeBewind op stuitingen verlengingen

/-- Art. 4:161 lid 4: wat er uit de voogdijrekening (paragraaf 10 en 11: art. 1:360–1:362 en 1:372–1:376) verder overeenkomstig geldt. Art. 1:374 lid 3 (niet meewerken) verwijst naar art. 771 en volgende Rv en staat hier niet in. -/
@[artikel "4:161" 4]
inductive Voogdijrekeningregel where
  /-- Art. 1:372: de kosten van de eindrekening zijn voor de rechthebbende, voor zover zij op hem te verhalen zijn (hoeveel: `art1_372_kosten`); de bewindvoerder schiet ze voor. De ouders en de Staat, die art. 1:372 bij een kind noemt, passen niet bij een bewind. -/
  | kostenVoorRechthebbende (kosten verhaalbaar : Nat)
  /-- Art. 1:375: een kwijting voordat er rekening is afgelegd, is vernietigbaar; `rekeningAfgelegd`: dat was toen al gebeurd. -/
  | kwijtingVooraf (rekeningAfgelegd : Bool)
  /-- Art. 1:376: rente over wat de rechthebbende de bewindvoerder schuldig is, pas na sluiting en verzuim. -/
  | renteRechthebbende (rekeningGesloten inVerzuim : Bool)
  /-- Art. 1:360 lid 1 en 1:374 lid 2: bij verschil van mening over de rekening beslist de kantonrechter, die verbetering kan gelasten. -/
  | kantonrechterBeslistGeschil (verschilVanMening : Bool)
  /-- Art. 1:360 lid 2 en 3: de kosten van een deskundig onderzoek ten laste van de bewindvoerder. -/
  | onderzoekskostenVoorBewindvoerder (slechtBewind : Bool)
  /-- Art. 1:361: de periodieke rekening of een afschrift blijft ter griffie, als zij daar is ingediend. -/
  | blijftTerGriffie (periodiek : Bool)
  /-- Art. 1:362: de kantonrechter stelt schade vast die uit de rekening blijkt en veroordeelt de bewindvoerder tot vergoeding. -/
  | schadeVaststellen (blijktUitRekening doorSlechtBewind : Bool)
  /-- Art. 1:373 lid 1: na het overlijden van de rechthebbende gaat de eindrekening naar diens erfgenamen. -/
  | eindrekeningAanErfgenamen (rechthebbendeOverleden : Bool)
  deriving DecidableEq, Repr

/-- Art. 4:161 lid 4: treedt het gevolg van die bepaling in, of kan de kantonrechter het bevelen? -/
@[artikel "4:161" 4]
def Voogdijrekeningregel.gevolg : Voogdijrekeningregel → Bool
  | .kostenVoorRechthebbende kosten verhaalbaar => decide (0 < art1_372_kosten kosten verhaalbaar 0 .minderjarige)
  | .kwijtingVooraf afgelegd => art1_375_vernietigbaar { op := 1, rekeningAfgelegd := if afgelegd then some 0 else none } true
  | .renteRechthebbende gesloten verzuim => art1_376_rente gesloten verzuim
  | .kantonrechterBeslistGeschil verschil => verschil
  | .onderzoekskostenVoorBewindvoerder slecht => Rekeningmaatregel.kostenVoorVoogd.kan false slecht false
  | .blijftTerGriffie periodiek => periodiek
  | .schadeVaststellen blijkt slecht => blijkt && slecht
  | .eindrekeningAanErfgenamen overleden => art1_373_aan overleden true false == .erfgenamen

/-- **Tekent de zoon op zijn dertigste dat alles in orde was zonder ooit een rekening te hebben gezien, dan kan hij daarop terugkomen**, net als een pupil bij zijn voogd. -/
theorem art4_161_lid4_kwijting : (Voogdijrekeningregel.kwijtingVooraf false).gevolg = true ∧ (Voogdijrekeningregel.kwijtingVooraf true).gevolg = false ∧ (Voogdijrekeningregel.renteRechthebbende false true).gevolg = false ∧ (Voogdijrekeningregel.renteRechthebbende true true).gevolg = true ∧
    (Voogdijrekeningregel.kostenVoorRechthebbende 1000 400).gevolg = true ∧ (Voogdijrekeningregel.kostenVoorRechthebbende 1000 0).gevolg = false ∧ (Voogdijrekeningregel.onderzoekskostenVoorBewindvoerder false).gevolg = false ∧ (Voogdijrekeningregel.onderzoekskostenVoorBewindvoerder true).gevolg = true ∧ (Voogdijrekeningregel.schadeVaststellen true false).gevolg = false ∧
    (Voogdijrekeningregel.schadeVaststellen true true).gevolg = true ∧ (Voogdijrekeningregel.eindrekeningAanErfgenamen true).gevolg = true ∧ (Voogdijrekeningregel.eindrekeningAanErfgenamen false).gevolg = false := by decide

/-- **Vorderingen op een bewindvoerder verjaren vijf jaar na het einde van zijn taak als zijn eindrekening is gesloten; is zij dat nooit, dan niet.** Na een stuiting loopt een nieuwe termijn. -/
theorem art4_161_lid4_vijfJaar : art4_161_lid4_verjaard (Datum.nr ⟨2020, 1, 1⟩) (Datum.nr ⟨2025, 1, 1⟩) = false ∧ art4_161_lid4_verjaard (Datum.nr ⟨2020, 1, 1⟩) (Datum.nr ⟨2025, 1, 2⟩) = true ∧
    art4_161_lid4_verjaard (Datum.nr ⟨2020, 1, 1⟩) (Datum.nr ⟨2025, 1, 2⟩) [] [{ grond := .bewindvoerder true, van := Datum.nr ⟨2015, 1, 1⟩, tot := some (Datum.nr ⟨2020, 1, 1⟩) }] = false ∧
    art4_161_lid4_verjaard (Datum.nr ⟨2020, 1, 1⟩) (Datum.nr ⟨2025, 1, 2⟩) [] [{ grond := .bewindvoerder true, van := Datum.nr ⟨2015, 1, 1⟩, tot := some (Datum.nr ⟨2020, 1, 1⟩), eindrekening := some (Datum.nr ⟨2020, 3, 1⟩) }] = true ∧
    art4_161_lid4_verjaard (Datum.nr ⟨2020, 1, 1⟩) (Datum.nr ⟨2025, 1, 2⟩) [{ op := Datum.nr ⟨2024, 1, 1⟩, gevolg := .nieuweTermijn (Datum.nr ⟨2024, 1, 1⟩) }] = false := by decide +kernel

/-- Art. 4:162: wat bij elke rekening wordt uitgekeerd: de netto-opbrengst min het loon, zoals bij beschermingsbewind (art. 1:446). `bijInstelling`: hoeveel er volgens de instelling van het bewind wordt uitgekeerd, als die iets anders bepaalt (lid 1). Is onzeker wie recht heeft of kan die niets ontvangen, dan
blijft het onder bewind, tenzij de uiterste wil of de kantonrechter anders bepaalt (`tochUitkeren`, lid 2). -/
@[artikel "4:162" 1, artikel "4:162" 2]
def art4_162_uitkering (nettoVruchten loon : Nat) (rechthebbendeBekend kanOntvangen tochUitkeren : Bool) (bijInstelling : Option Nat := none) : Nat :=
  if (rechthebbendeBekend && kanOntvangen) || tochUitkeren then bijInstelling.getD (art1_446_uitkering nettoVruchten loon) else 0

/-- **De bewindvoerder kan de rente niet uit zichzelf oppotten**: elk jaar gaat zij, na aftrek van zijn loon, naar de rechthebbende, tenzij die niet kan ontvangen of het testament haar laat bijschrijven. -/
theorem art4_162_rente : art4_162_uitkering 3000 1000 true true false = 2000 ∧ art4_162_uitkering 3000 1000 true false false = 0 ∧ art4_162_uitkering 3000 1000 false true false = 0 ∧ art4_162_uitkering 3000 1000 true false true = 2000 ∧
    art4_162_uitkering 3000 1000 true true false (some 0) = 0 := by decide

/-- Art. 4:162 lid 1: op welke dagen wordt uitgekeerd: "telkens bij het afleggen van de rekening", of op de dagen die bij de instelling zijn bepaald (`bijInstelling`), of op andere tijdstippen die de kantonrechter op verzoek van de gerechtigde vaststelt. -/
@[artikel "4:162" 1]
def art4_162_dagen (rekeningdagen : List Dag) (verzoekGerechtigde : Bool) (doorKantonrechter : Option (List Dag)) (bijInstelling : Option (List Dag) := none) : List Dag := ((if verzoekGerechtigde then doorKantonrechter else none).or bijInstelling).getD rekeningdagen

/-- De zoon die elke maand van de huur moet leven, kan de kantonrechter om maandelijkse uitkering vragen. -/
theorem art4_162_maandelijks (r m t : List Dag) : art4_162_dagen r true (some m) = m ∧ art4_162_dagen r true none = r ∧ art4_162_dagen r false (some m) = r ∧ art4_162_dagen r false none (some t) = t ∧ art4_162_dagen r true (some m) (some t) = m := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Art. 4:163: is de bewindvoerder aansprakelijk? Dezelfde maatstaf als bij beschermingsbewind (art. 1:444). -/
@[artikel "4:163"]
def art4_163_aansprakelijk (schietTekort toerekenbaar : Bool) : Bool := beschermerAansprakelijk schietTekort toerekenbaar

/-- Art. 4:165 lid 1: aan wie de gewezen bewindvoerder de goederen nu moet afgeven: aan degene die na hem tot het beheer bevoegd is: na het einde van het bewind de rechthebbende, en anders zijn opvolger of een medebewindvoerder. `none`: hij draagt nog niet af, omdat een saldo dat hij te goed heeft nog niet is betaald, of omdat het bewind doorloopt en er nog niemand anders bevoegd is. -/
@[artikel "4:165" 1]
def art4_165_afgevenAan (bewindGeeindigd : Bool) (andereBewindvoerder : Option String) (openstaandSaldo : Nat) : Option String := if openstaandSaldo != 0 then none else if bewindGeeindigd then some "rechthebbende" else andereBewindvoerder

/-- **Wie zijn loon nog krijgt, mag de sleutels zolang houden**, maar moet wel doen wat niet kan wachten (art. 4:165 lid 2). -/
theorem art4_165_loon (n : Nat) (k : Bool) (o : Option String) : art4_165_afgevenAan k o (n + 1) = none ∧ art4_165_afgevenAan true o 0 = some "rechthebbende" ∧ art4_165_afgevenAan false (some "stichting") 0 = some "stichting" ∧ art4_165_afgevenAan false none 0 = none ∧ Beheerderseinde.voltooid.waarnemer k = some .gewezenBeheerder ∧
    art4_163_aansprakelijk true false = false := by
  refine ⟨rfl, rfl, rfl, rfl, by cases k <;> rfl, by decide⟩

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

/-- Wat een derde na een ongeldige beschikking van de rechthebbende verkreeg (art. 4:168 lid 2). -/
@[artikel "4:168" 2]
inductive Latereverkrijging where
  | overdracht
  /-- Vestiging, overdracht of afstand van een beperkt recht op het goed. -/
  | beperktRecht
  /-- Iets anders, zoals een huurrecht. -/
  | anders
  deriving DecidableEq, Repr

/-- Art. 4:168 lid 2: is een latere verkrijger veilig, als de eerste beschikking door het bewind ongeldig was? Alleen te goeder trouw, en bij een goed als bedoeld in art. 3:88: een registergoed, recht op naam of ander goed waarop art. 3:86 niet van toepassing is. Zoals bij art. 3:88 zelf (`Overdracht.beschermd88`) telt ook hoe is geleverd: een roerende zaak die met een akte wordt geleverd omdat zij niet in de macht van de vervreemder is, valt eronder. `o`: de latere verkrijging. Alleen de "uit het bewind voortvloeiende ongeldigheid" wordt gedekt. `verderBevoegd`: afgezien daarvan was de vervreemder bij deze latere verkrijging bevoegd; is de tussenkoper zelf failliet, dan helpt dit lid niet. `o.bevoegd` telt daarom niet mee. Het goed, de titel en de levering moeten verder in orde zijn (art. 3:83 en 3:84), en een voorwaarde moet het toelaten. -/
@[artikel "4:168" 2]
def art4_168_lid2_derde (o : Overdracht) (v : Latereverkrijging) (w : Wetenschap) (verderBevoegd : Bool) (s : Overdrachtsstand := {}) : Bool :=
  verderBevoegd && o.inOrdeBuitenBevoegdheid s.titelVernietigd && o.voorwaardeLaatToe s && !o.valtOnderArt86 && !o.goed.pandVolgensArt3_238 && v != .anders && w.teGoederTrouw

/-- **Wie niets van het bewind wist, heeft een geldige koop maar kan de rechter niet om levering van het huis vragen.** Bij beschermingsbewind (art. 1:439) staat die beperking er niet. Wist de koper wel van het bewind, dan is pas een volgende koper te goeder trouw veilig, en de bank die van die koper te goeder trouw een hypotheek kreeg. Zonder goede levering of geldige titel is niemand veilig: niet met een onderhandse akte voor het huis, en ook niet met een akte voor een fiets die de verkoper gewoon had kunnen afgeven. Was die eerste koper zelf failliet toen hij doorverkocht, dan is ook een koper te goeder trouw niet veilig. -/
theorem art4_168_koper : let huis : Overdracht := { goed := voorbeeldGrond, levering := .akteEnInschrijving }; let fiets : Overdracht := { goed := voorbeeldFiets, levering := .bezitsverschaffing }; art4_168_gevolg false true = .geldigZonderLevering ∧ art4_168_gevolg true true = .ongeldig ∧ art4_168_gevolg false false = .geldig ∧ art4_168_lid2_derde huis .overdracht {} true = true ∧
    art4_168_lid2_derde { huis with goed := .beperktRecht .hypotheek voorbeeldGrond, handeling := .vestiging } .beperktRecht {} true = true ∧
    art4_168_lid2_derde huis .anders {} true = false ∧ art4_168_lid2_derde fiets .overdracht {} true = false ∧ art4_168_lid2_derde { fiets with goed := .aandeel voorbeeldFiets } .overdracht {} true = false ∧
    art4_168_lid2_derde { fiets with levering := .akte, omstandigheden := { inMachtVervreemder := false } } .overdracht {} true = true ∧ art4_168_lid2_derde { fiets with goed := .beperktRecht .pand voorbeeldFiets, handeling := .vestiging, levering := .akte, omstandigheden := { inMachtVervreemder := false } } .beperktRecht {} true = false ∧
    art4_168_lid2_derde { huis with levering := .akte } .overdracht {} true = false ∧ art4_168_lid2_derde { fiets with levering := .akte } .overdracht {} true = false ∧ art4_168_lid2_derde { huis with titel := { geldigheid := .nietig } } .overdracht {} true = false ∧
    art4_168_lid2_derde { huis with titel := { geldigheid := .vernietigbaar } } .overdracht {} true { titelVernietigd := true } = false ∧ art4_168_lid2_derde { huis with omstandigheden := { voorwaarde := some .opschortend } } .overdracht {} true = false ∧ art4_168_lid2_derde { huis with bevoegd := false } .overdracht {} true = true ∧
    art4_168_lid2_derde huis .overdracht { redenTotTwijfel := true } true = false ∧ art4_168_lid2_derde huis .overdracht {} false = false := by decide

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

/-- Hoe het met de toestemming van één persoon staat (art. 4:169 lid 3). -/
@[artikel "4:169" 1, artikel "4:169" 2, artikel "4:169" 3]
inductive Bewindstoestemming where
  | gegeven
  /-- Niet gegeven, en ook niet vervangen. -/
  | geen
  /-- Op verzoek vervangen door een machtiging van de kantonrechter; `voorwaardenVervuld`: aan de voorwaarden die hij eraan verbond is voldaan (ook waar als er geen zijn). -/
  | machtiging (voorwaardenVervuld : Bool)
  deriving DecidableEq, Repr

/-- Art. 4:169 lid 3: telt zij? -/
@[artikel "4:169" 3]
def Bewindstoestemming.telt : Bewindstoestemming → Bool
  | .gegeven => true
  | .geen => false
  | .machtiging v => v

/-- Art. 4:169 en 4:170 lid 3: is de handeling toegestaan, als het testament niets anders regelt? Is het bewind er ook voor een ander, dan moet ook die instemmen (lid 2). De kantonrechter vervangt per persoon de toestemming die ontbreekt (lid 3). -/
@[artikel "4:169" 1, artikel "4:169" 2, artikel "4:169" 3, artikel "4:170" 3]
def TestamentaireBewindshandeling.mag (h : TestamentaireBewindshandeling) (b : Bewindbelang) (rechthebbende ander : Bewindstoestemming) : Bool :=
  !h.toestemmingNodig || (rechthebbende.telt && (!(b.ander || b.gemeenschappelijk) || ander.telt))

vereist WetboekVanBurgerlijkeRechtsvordering art "87" voor TestamentaireBewindshandeling.toestemmingNodig omdat "een schikking ter zitting heeft geen toestemming nodig"

/-- **De bewindvoerder mag het huis alleen verkopen als de erfgenaam het goed vindt, en als er een verwachter is ook die.** Een geschil tot en met € 700 schikt hij zelf; die grens is dezelfde als bij beschermingsbewind. -/
theorem art4_169_verkoop (w : Nat) (r : Bool) : let mede : Bewindbelang := { rechthebbende := true, ander := true }
    TestamentaireBewindshandeling.beschikken.mag mede .gegeven .geen = false ∧ TestamentaireBewindshandeling.beschikken.mag { rechthebbende := true } .gegeven .geen = true ∧ TestamentaireBewindshandeling.beschikken.mag mede .gegeven (.machtiging true) = true ∧
    TestamentaireBewindshandeling.beschikken.mag { gemeenschappelijk := true } .gegeven .geen = false ∧ (TestamentaireBewindshandeling.schikken w r).toestemmingNodig = (Bewindshandeling.schikken w r).toestemmingNodig :=
  ⟨by decide, by decide, by decide, by decide, rfl⟩

/-- **Vervangt de rechter alleen de toestemming van de verwachter, dan moet de erfgenaam zelf nog steeds ja zeggen.** Verbond hij er voorwaarden aan, dan telt de machtiging pas als daaraan is voldaan. -/
theorem art4_169_perPersoon : let mede : Bewindbelang := { rechthebbende := true, ander := true }
    TestamentaireBewindshandeling.beschikken.mag mede .geen (.machtiging true) = false ∧ TestamentaireBewindshandeling.beschikken.mag mede (.machtiging true) (.machtiging true) = true ∧ TestamentaireBewindshandeling.beschikken.mag mede (.machtiging false) .gegeven = false := by decide

/-- **Verdeling eisen mag de bewindvoerder alleen, eraan meewerken niet.** Ook bij beschermingsbewind is voor de verdeling zelf toestemming nodig (art. 1:441 lid 4). -/
theorem art4_170_verdeling (b : Bewindbelang) (a : Bewindstoestemming) : TestamentaireBewindshandeling.verdelingVorderen.mag b .geen a = true ∧ TestamentaireBewindshandeling.meewerkenAanVerdeling.mag b .geen a = false ∧ TestamentaireBewindshandeling.verdelingUitsluiten.mag b .geen a = false ∧
    TestamentaireBewindshandeling.lenenOfBorg.mag b .geen a = false ∧ Bewindshandeling.verdelen.toestemmingNodig = true := by
  simp [TestamentaireBewindshandeling.mag, TestamentaireBewindshandeling.toestemmingNodig, Bewindshandeling.toestemmingNodig, Bewindstoestemming.telt]

/-- Een wijziging van de regels van het bewind door de kantonrechter (art. 4:171 lid 2). `R`: de regel waar het om gaat. -/
@[artikel "4:171" 2]
structure Bewindwijziging (R : Type) where
  nieuw : R
  onvoorzieneOmstandigheden : Bool := true
  /-- Op verzoek van de bewindvoerder, de rechthebbende of iemand in wiens belang het bewind is ingesteld. -/
  verzoekGerechtigde : Bool := true
  /-- Aan de voorwaarden die de kantonrechter stelde, is voldaan; ook waar als er geen zijn. -/
  voorwaardenVervuld : Bool := true

/-- Art. 4:171 lid 2: geldt de wijziging? -/
@[artikel "4:171" 2]
def Bewindwijziging.geldt {R : Type} (w : Bewindwijziging R) : Bool := w.onvoorzieneOmstandigheden && w.verzoekGerechtigde && w.voorwaardenVervuld

/-- Art. 4:171: welke regel geldt: die van de kantonrechter, anders die van de uiterste wil (ruimer of beperkter dan de wet), anders de wet. -/
@[artikel "4:171" 1, artikel "4:171" 2]
def art4_171_regel {R : Type} (wet : R) (uitersteWil : Option R) (kantonrechter : Option (Bewindwijziging R)) : R := ((kantonrechter.filter (·.geldt)).map (·.nieuw)).getD (uitersteWil.getD wet)

/-- Art. 4:169–4:171: is de handeling toegestaan, gezien wat het testament of de kantonrechter over de toestemming bepaalde? De regel waar het om gaat, is of er toestemming nodig is. -/
@[artikel "4:171" 1, artikel "4:171" 2]
def TestamentaireBewindshandeling.magVolgensRegeling (h : TestamentaireBewindshandeling) (b : Bewindbelang) (rechthebbende ander : Bewindstoestemming) (nodigVolgensWil : Option Bool) (kantonrechter : Option (Bewindwijziging Bool)) : Bool :=
  !art4_171_regel h.toestemmingNodig nodigVolgensWil kantonrechter || (rechthebbende.telt && (!(b.ander || b.gemeenschappelijk) || ander.telt))

/-- Zwijgen testament en kantonrechter, dan is het de regel van art. 4:169. -/
theorem art4_171_zwijgt (h : TestamentaireBewindshandeling) (b : Bewindbelang) (r a : Bewindstoestemming) : h.magVolgensRegeling b r a none none = h.mag b r a := rfl

/-- **Het testament kan de bewindvoerder vrij laten verkopen zonder toestemming**, en de rechter kan dat later alleen bij iets onvoorziens en op verzoek terugdraaien. Het kan hem ook strenger binden, zodat zelfs beheer toestemming vraagt. -/
theorem art4_171_ruimer (b : Bewindbelang) (a : Bewindstoestemming) : TestamentaireBewindshandeling.beschikken.magVolgensRegeling b .geen a (some false) none = true ∧ TestamentaireBewindshandeling.beschikken.magVolgensRegeling b .geen a (some false) (some { nieuw := true }) = false ∧
    TestamentaireBewindshandeling.beschikken.magVolgensRegeling b .geen a (some false) (some { nieuw := true, onvoorzieneOmstandigheden := false }) = true ∧ TestamentaireBewindshandeling.beschikken.magVolgensRegeling b .geen a (some false) (some { nieuw := true, verzoekGerechtigde := false }) = true ∧
    TestamentaireBewindshandeling.beschikken.magVolgensRegeling b .geen a (some false) (some { nieuw := true, voorwaardenVervuld := false }) = true ∧ TestamentaireBewindshandeling.beheren.magVolgensRegeling b .geen a (some true) none = false := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Hoe de bewindvoerder optreedt (art. 4:172 lid 1). -/
@[artikel "4:172" 1]
inductive Bewindoptreden where
  /-- Als vertegenwoordiger, in naam van de rechthebbende. -/
  | inNaamVanRechthebbende
  /-- In eigen naam ten behoeve van de rechthebbende; dan is hij zelf partij. -/
  | inEigenNaam
  deriving DecidableEq, Repr

/-- Art. 4:172 lid 2: is de rechthebbende tegenover de wederpartij gebonden? Alleen bij vertegenwoordiging, volgens de regels over volmacht, ook over bekrachtiging (art. 3:69). Beperkingen die de wederpartij niet kende en niet hoefde te kennen, tellen niet. -/
@[artikel "4:172" 1, artikel "4:172" 2]
def Bewindoptreden.bindtRechthebbende (o : Bewindoptreden) (binnenBevoegdheid wederpartijKendeBeperking : Bool) (bekrachtigd : Option Bekrachtiging := none) : Bool :=
  o == .inNaamVanRechthebbende && art1_442_bindt binnenBevoegdheid wederpartijKendeBeperking bekrachtigd

/-- Art. 4:172 lid 2, tweede zin: kan een gebrek in de bevoegdheid aan de wederpartij worden tegengeworpen? Alleen als die de regel of het feit kende of behoorde te kennen. Dat geldt ook als de bewindvoerder in eigen naam handelde. -/
@[artikel "4:172" 2]
def art4_172_tegenwerpen (binnenBevoegdheid wederpartijKendeBeperking : Bool) : Bool := !binnenBevoegdheid && wederpartijKendeBeperking

/-- Wie niet kon weten dat de bewindvoerder toestemming nodig had, hoeft daar niets van te merken; ook de rechthebbende is dan bij vertegenwoordiging gebonden. -/
theorem art4_172_onbekend (b : Bool) : art4_172_tegenwerpen b false = false ∧ art4_172_tegenwerpen false true = true ∧ Bewindoptreden.inNaamVanRechthebbende.bindtRechthebbende false false = true := by cases b <;> decide

/-- Art. 4:173, eerste zin: kan hij in een geding over goederen onder bewind optreden? Altijd, ook zonder machtiging, zoals bij beschermingsbewind (art. 1:443). -/
@[artikel "4:173"]
def art4_173_ontvankelijk (gemachtigd : Bool) : Bool := art1_443_ontvankelijk gemachtigd

/-- Art. 4:173, tweede en derde zin: is hij door een machtiging tegenover hen gedekt? Zij moet komen van de rechthebbende én van degenen in wier belang het bewind er uitsluitend of mede is; wat een van hen niet geeft, kan de kantonrechter vervangen. -/
@[artikel "4:173"]
def art4_173_gedekt (b : Bewindbelang) (rechthebbende ander : Bewindstoestemming) : Bool := rechthebbende.telt && (!(b.ander || b.gemeenschappelijk) || ander.telt)

/-- **Verkoopt de bewindvoerder zonder de vereiste toestemming aan iemand die dat niet kon weten, dan zit de erfgenaam eraan vast.** Koopt hij op eigen naam, dan heeft de verkoper alleen hem. Procederen mag hij zonder iets te vragen, op eigen risico; wil hij gedekt zijn, dan moet ook de verwachter instemmen. -/
theorem art4_172_derde (b k : Bool) : Bewindoptreden.inNaamVanRechthebbende.bindtRechthebbende false false = true ∧ Bewindoptreden.inNaamVanRechthebbende.bindtRechthebbende false true = false ∧ Bewindoptreden.inNaamVanRechthebbende.bindtRechthebbende false true (some { op := 5 }) = true ∧
    Bewindoptreden.inEigenNaam.bindtRechthebbende b k = false ∧ art4_173_ontvankelijk false = true ∧ art4_173_gedekt { rechthebbende := true, ander := true } .gegeven .geen = false ∧ art4_173_gedekt { rechthebbende := true, ander := true } .gegeven (.machtiging true) = true ∧
    art4_173_gedekt { rechthebbende := true } .gegeven .geen = true := ⟨by decide, by decide, by decide, rfl, rfl, by decide, by decide, by decide⟩

/-- Art. 4:174: het bedrag dat op de overige goederen van de rechthebbende kan worden verhaald voor schulden uit handelingen die de bewindvoerder in zijn naam verrichtte. "Voor zover" hij goederen onder bewind aanwijst die verhaal bieden (`aangewezenVerhaal`: hun waarde), blijven zijn andere goederen vrij. Voor een
fout van de bewindvoerder tegenover derden kan ook art. 6:172 gelden. -/
@[artikel "4:174" 1, artikel "4:174" 2]
def art4_174_opEigenVermogen (o : Bewindoptreden) (schuld aangewezenVerhaal : Nat) : Nat := if o == .inNaamVanRechthebbende then schuld - aangewezenVerhaal else 0

/-- **De erfgenaam staat met alles in voor wat de bewindvoerder in zijn naam koopt, maar kan de schuldeiser eerst naar het bewind sturen.** Dekt dat maar een deel, dan blijft de rest voor hem. Bij beschermingsbewind telt aanwijzen alleen als het genoeg is (art. 1:442 lid 2). -/
theorem art4_174_doorsturen (s : Nat) : art4_174_opEigenVermogen .inNaamVanRechthebbende s s = 0 ∧ art4_174_opEigenVermogen .inNaamVanRechthebbende s 0 = s ∧ art4_174_opEigenVermogen .inNaamVanRechthebbende 100000 60000 = 40000 ∧ art4_174_opEigenVermogen .inEigenNaam s 0 = 0 ∧
    art1_442_overigVermogenVrij true false = false := ⟨Nat.sub_self s, rfl, rfl, rfl, rfl⟩

/-! ## Uitwinnen (art. 4:175 en 4:176) -/

/-- Schulden waarvoor iemand de goederen onder bewind wil uitwinnen (art. 4:175 lid 1). -/
@[artikel "4:175" 1, artikel "4:176"]
inductive Bewindsschuld where
  /-- a: van de nalatenschap; `drukt`: zij kan ten laste van deze goederen worden gebracht. Is dat maar voor een deel zo, neem dan dat deel. -/
  | nalatenschap (drukt : Bool)
  /-- b -/
  | overDeGoederen
  /-- c: uit een handeling die de rechthebbende mocht verrichten. -/
  | bevoegdRechthebbende
  /-- d: uit een handeling die door art. 4:168 lid 1 toch geldig is; `anderVerhaal`: de bewindvoerder wijst goederen buiten het bewind aan die geheel of gedeeltelijk verhaal bieden. -/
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

/-- Art. 4:175 lid 1 en 3 en 4:176: kan deze schuld op de goederen worden verhaald, en vervalt het bewind dan? "Andere schulden" alleen als het bewind niet voor de rechthebbende zelf is, en dan onder de last ervan; dat geldt ook voor een schuld die door een uitzondering buiten lid 1 valt. Leeskeuze:
"uitsluitend" in art. 4:176 slaat ook op het gemeenschappelijke belang, zodat een bewind dat er mede voor de rechthebbende is, privéschulden tegenhoudt. -/
@[artikel "4:175" 1, artikel "4:175" 3, artikel "4:176"]
def Bewindsschuld.uitwinning (s : Bewindsschuld) (b : Bewindbelang) : Uitwinning :=
  let voorAnder := b.ander || b.gemeenschappelijk
  match s with
  | .priveschuld | .onbevoegdMaarGeldig true | .nalatenschap false => if voorAnder && !b.rechthebbende then .onderLastVanBewind else .niet
  | _ => if voorAnder then .onderLastVanBewind else .vrijVanBewind

/-- **Een bewind "voor zijn eigen bestwil" houdt de schuldeisers van de zoon buiten de deur**; de deurwaarder van een oude lening kan er niet bij. Is het bewind er voor een ander, dan wel, maar de koper krijgt het bewind mee. -/
theorem art4_175_schuldeisers : Bewindsschuld.priveschuld.uitwinning { rechthebbende := true } = .niet ∧ Bewindsschuld.priveschuld.uitwinning { ander := true } = .onderLastVanBewind ∧
    Bewindsschuld.priveschuld.uitwinning { rechthebbende := true, ander := true } = .niet ∧ (Bewindsschuld.nalatenschap true).uitwinning { rechthebbende := true } = .vrijVanBewind ∧ (Bewindsschuld.nalatenschap false).uitwinning { rechthebbende := true } = .niet ∧
    (Bewindsschuld.onbevoegdMaarGeldig true).uitwinning { rechthebbende := true } = .niet ∧ (Bewindsschuld.onbevoegdMaarGeldig true).uitwinning { ander := true } = .onderLastVanBewind ∧ (Bewindsschuld.onbevoegdMaarGeldig false).uitwinning { rechthebbende := true } = .vrijVanBewind ∧
    Bewindsschuld.overDeGoederen.uitwinning { rechthebbende := true, ander := true } = .onderLastVanBewind := by decide

/-- Art. 4:175 lid 2: kan het goed voor deze schuld nog worden uitgewonnen nadat het onder last van het bewind op een ander overging? Alleen voor schulden onder e. -/
@[artikel "4:175" 2]
def Bewindsschuld.volgtGoed (s : Bewindsschuld) (overgegaanOnderLast : Bool) : Bool := s == .doorBewindvoerder && overgegaanOnderLast

/-- **Wie een huis koopt met het bewind erop, kan het kwijtraken aan de schuldeisers met wie de bewindvoerder zaken deed**, al wordt hij zelf niet hun schuldenaar. Het gaat om schulden van de vorige rechthebbende (art. 4:174), niet om eigen schulden van de bewindvoerder. -/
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
  /-- De rechthebbende en de ander besluiten samen tot opheffing. `schriftelijkAanBewindvoerder`: zij brachten het schriftelijk ter kennis van de bewindvoerder; `ditGoed`: het besluit betreft het goed waar het om gaat, want het "kan ook slechts een of meer" goederen betreffen. -/
  | gemeenschappelijkBesluit (schriftelijkAanBewindvoerder ditGoed : Bool)
  deriving DecidableEq, Repr

/-- Bestaat er nog een belang waarvoor het bewind doorloopt? -/
def Bewindbelang.bestaat (b : Bewindbelang) : Bool := b.rechthebbende || b.ander || b.gemeenschappelijk

/-- Art. 4:177–4:180: welk belang na de gebeurtenis overblijft. Het einde door overlijden vraagt dat het bewind uitsluitend voor de rechthebbende was; de andere gronden werken "voor zover" dat belang gediend werd. -/
@[artikel "4:177" 1, artikel "4:177" 2, artikel "4:178" 1, artikel "4:179" 1, artikel "4:180" 1]
def Bewindseinde.rest (e : Bewindseinde) (b : Bewindbelang) : Bewindbelang := match e with
  | .termijnVerstreken => {}
  | .verwerping vervalt => if vervalt then {} else b
  | .eindeRechthebbende => if b.ander || b.gemeenschappelijk then b else {}
  | .belangAnderVervalt => { b with ander := false }
  | .gemeenschappelijkBesluit schriftelijk ditGoed => if schriftelijk && ditGoed then { b with ander := false } else b
  | .gemeenschappelijkBelangVervalt => { b with gemeenschappelijk := false }

/-- **Sterft de zoon voor wie het bewind was, dan erven zijn kinderen vrij; was het er ook voor een ander, dan erven zij het bewind mee.** -/
theorem art4_178_kleinkinderen (b : Bewindbelang) (h : b.ander = true) : (Bewindseinde.eindeRechthebbende.rest { rechthebbende := true }).bestaat = false ∧ Bewindseinde.eindeRechthebbende.rest b = b ∧
    (Bewindseinde.belangAnderVervalt.rest { ander := true }).bestaat = false ∧ ((Bewindseinde.gemeenschappelijkBesluit true true).rest { rechthebbende := true, ander := true }).bestaat = true ∧
    ((Bewindseinde.gemeenschappelijkBesluit true true).rest { ander := true }).bestaat = false ∧ (Bewindseinde.gemeenschappelijkBesluit false true).rest b = b ∧ (Bewindseinde.gemeenschappelijkBesluit true false).rest b = b ∧
    (Bewindseinde.gemeenschappelijkBelangVervalt.rest { gemeenschappelijk := true }).bestaat = false := by
  refine ⟨by decide, by simp [Bewindseinde.rest, h], by decide, by decide, by decide, rfl, rfl, by decide⟩

/-- Art. 4:177 lid 2, tweede zin: gold het bewind op deze dag nog, na een verwerping waardoor het belang verviel? Het eindigt op de dag van de verwerping; die heeft hier "geen terugwerkende kracht", anders dan de verwerping van de erfenis zelf (art. 4:190 lid 4). -/
@[artikel "4:177" 2]
def art4_177_goldNog (verworpenOp op : Dag) : Bool := decide (op < verworpenOp)

/-- Wat de bewindvoerder verkocht voordat de zoon verwierp, blijft geldig. -/
theorem art4_177_nietTerug (v op : Dag) (h : op < v) : art4_177_goldNog v op = true ∧ art4_177_goldNog v v = false := by simp [art4_177_goldNog, h]

/-- **Een bewind kan niet worden ontlopen door de erfenis te weigeren, zolang een ander er belang bij houdt.** De termijn beëindigt het altijd. -/
theorem art4_177_verwerpen (b : Bewindbelang) : (Bewindseinde.verwerping false).rest b = b ∧ ((Bewindseinde.verwerping true).rest b).bestaat = false ∧ (Bewindseinde.termijnVerstreken.rest b).bestaat = false := ⟨rfl, rfl, rfl⟩

/-- Waarom de rechtbank een bewind opheft dat alleen voor de rechthebbende is (art. 4:178 lid 2). -/
@[artikel "4:178" 2]
inductive Opheffingsreden where
  | onvoorzieneOmstandigheden
  /-- Aannemelijk is dat hij de goederen zelf verantwoord kan besturen. -/
  | kanHetZelf
  deriving DecidableEq, Repr

/-- Art. 4:178 lid 2: is het verzoek mogelijk? De bewindvoerder kan het altijd vragen; de rechthebbende pas na vijf jaar, en alleen omdat hij het zelf kan. Wijst de rechtbank af, dan `art4_178_regelsWijzigen`. -/
@[artikel "4:178" 2]
def Opheffingsreden.verzoekMogelijk (r : Opheffingsreden) (doorBewindvoerder : Bool) (b : Bewindbelang) (overleden op : Dag) : Bool :=
  b.rechthebbende && !b.ander && !b.gemeenschappelijk && (doorBewindvoerder || (r == .kanHetZelf && decide (jarenLater overleden 5 < op)))

/-- Art. 4:178 lid 2, derde zin: kan de rechtbank de regels van het bewind wijzigen? Bij afwijzing van een verzoek tot opheffing, en als daarom wordt verzocht; zij kan er voorwaarden aan verbinden. Iets onvoorziens, zoals bij art. 4:171 lid 2, is hier niet nodig. -/
@[artikel "4:178" 2]
def art4_178_regelsWijzigen (opheffingAfgewezen desverzocht : Bool) : Bool := opheffingAfgewezen && desverzocht

/-- Is de zoon nog niet zover, dan kan de rechtbank hem op zijn verzoek alvast zelf over de rente laten beslissen. -/
theorem art4_178_tussenweg (b : Bool) : art4_178_regelsWijzigen true true = true ∧ art4_178_regelsWijzigen true false = false ∧ art4_178_regelsWijzigen false b = false := ⟨rfl, rfl, rfl⟩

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

/-- Welk belang overblijft als het bewind door opzegging eindigt. Opzegging na vijf jaar raakt alleen het gemeenschappelijke belang ("voor zover", art. 4:180 lid 1); die na dertig jaar het belang van de ander (art. 4:179), of een bewind dat uitsluitend voor een rechtspersoon was (art. 4:178 lid 1). Leeskeuze: "voor zover" uit
lid 1 van art. 4:179 en 4:180 werkt door in lid 2. -/
@[artikel "4:178" 1, artikel "4:179" 2, artikel "4:180" 1, artikel "4:180" 2]
def Opzegbaarbewind.restNaOpzegging (o : Opzegbaarbewind) (b : Bewindbelang) : Bewindbelang := match o with
  | .voorRechtspersoon => if b.ander || b.gemeenschappelijk then b else {}
  | .voorToekomstigeOfLast => { b with ander := false }
  | .gemeenschappelijkBelang => { b with gemeenschappelijk := false }
  | .overig => b

/-- **Zegt een zus na vijf jaar het bewind over het familiehuis op, dan houdt het deel dat haar zelf moest beschermen aan.** -/
theorem art4_180_deelBlijft (b : Bewindbelang) : (Opzegbaarbewind.gemeenschappelijkBelang.restNaOpzegging { rechthebbende := true, gemeenschappelijk := true }) = { rechthebbende := true } ∧ (Opzegbaarbewind.gemeenschappelijkBelang.restNaOpzegging { gemeenschappelijk := true }).bestaat = false ∧
    (Opzegbaarbewind.voorToekomstigeOfLast.restNaOpzegging { ander := true }).bestaat = false ∧ (Opzegbaarbewind.voorRechtspersoon.restNaOpzegging { rechthebbende := true }).bestaat = false ∧ (Opzegbaarbewind.voorRechtspersoon.restNaOpzegging { rechthebbende := true, ander := true }).bestaat = true ∧
    Opzegbaarbewind.overig.restNaOpzegging b = b := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Een opzegging (art. 4:181). -/
@[artikel "4:181" 1, artikel "4:181" 2]
structure Bewindsopzegging where
  doorRechthebbende : Bool := true
  schriftelijk : Bool := true
  aanBewindvoerder : Bool := true
  /-- Ook aan alle belanghebbenden, als die er zijn. -/
  aanBelanghebbenden : Bool := true
  gedaan : Dag
  /-- De dag waartegen hij opzegt, als hij een latere noemt. -/
  tegen : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 4:181: de dag waarop het bewind door de opzegging eindigt: een maand later, of op de latere dag waartegen is opgezegd. `none`: de opzegging werkt niet. Bij een bewind in gemeenschappelijk belang dat er ook voor de rechthebbende zelf is, beëindigt zij alleen het gemeenschappelijke deel (`Opzegbaarbewind.restNaOpzegging`). -/
@[artikel "4:178" 1, artikel "4:179" 2, artikel "4:180" 2, artikel "4:181" 1, artikel "4:181" 2]
def Bewindsopzegging.eindigtOp (z : Bewindsopzegging) (b : Opzegbaarbewind) (overleden : Dag) : Option Dag :=
  if z.doorRechthebbende && z.schriftelijk && z.aanBewindvoerder && z.aanBelanghebbenden && b.naJaren.any (jarenLater overleden · < z.gedaan) then some (max (maandenLater z.gedaan 1) (z.tegen.getD 0)) else none

/-- Zegt hij op tegen het einde van het jaar, dan eindigt het bewind dan; opzeggen tegen volgende week kort de maand niet in. -/
theorem art4_181_later : let o := Datum.nr ⟨2020, 3, 1⟩; let z : Bewindsopzegging := { gedaan := Datum.nr ⟨2025, 3, 2⟩ }
    { z with tegen := some (Datum.nr ⟨2025, 12, 31⟩) }.eindigtOp .gemeenschappelijkBelang o = some (Datum.nr ⟨2025, 12, 31⟩) ∧ { z with tegen := some (Datum.nr ⟨2025, 3, 9⟩) }.eindigtOp .gemeenschappelijkBelang o = some (Datum.nr ⟨2025, 4, 2⟩) ∧
    { z with doorRechthebbende := false }.eindigtOp .gemeenschappelijkBelang o = none ∧ { z with aanBewindvoerder := false }.eindigtOp .gemeenschappelijkBelang o = none ∧ { z with aanBelanghebbenden := false }.eindigtOp .gemeenschappelijkBelang o = none := by decide +kernel

/-- **Een bewind over een familiebedrijf kan de rechthebbende na vijf jaar opzeggen; een mens kan een bewind dat er alleen voor hemzelf is, niet opzeggen**, een rechtspersoon wel na dertig jaar. Opzeggen kan alleen op papier, met een maand termijn. -/
theorem art4_181_opzeggen (z : Bewindsopzegging) (d : Dag) : ({ gedaan := Datum.nr ⟨2025, 3, 2⟩ } : Bewindsopzegging).eindigtOp .gemeenschappelijkBelang (Datum.nr ⟨2020, 3, 1⟩) = some (Datum.nr ⟨2025, 4, 2⟩) ∧
    ({ gedaan := Datum.nr ⟨2025, 3, 2⟩ } : Bewindsopzegging).eindigtOp .voorRechtspersoon (Datum.nr ⟨2020, 3, 1⟩) = none ∧ ({ gedaan := Datum.nr ⟨2025, 3, 2⟩, schriftelijk := false } : Bewindsopzegging).eindigtOp .gemeenschappelijkBelang (Datum.nr ⟨2020, 3, 1⟩) = none ∧
    z.eindigtOp .overig d = none := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by simp [Bewindsopzegging.eindigtOp, Opzegbaarbewind.naJaren]⟩

/-- **Een stichting kan een bewind na dertig jaar opzeggen**, niet op de dag dat die dertig jaar vol zijn maar de dag erna; een gemeenschappelijk bewind na vijf. -/
theorem art4_178_dertigJaar : ({ gedaan := Datum.nr ⟨2050, 3, 2⟩ } : Bewindsopzegging).eindigtOp .voorRechtspersoon (Datum.nr ⟨2020, 3, 1⟩) = some (Datum.nr ⟨2050, 4, 2⟩) ∧
    ({ gedaan := Datum.nr ⟨2050, 3, 1⟩ } : Bewindsopzegging).eindigtOp .voorToekomstigeOfLast (Datum.nr ⟨2020, 3, 1⟩) = none ∧ ({ gedaan := Datum.nr ⟨2025, 3, 1⟩ } : Bewindsopzegging).eindigtOp .gemeenschappelijkBelang (Datum.nr ⟨2020, 3, 1⟩) = none := by decide +kernel

end Wetgeving.BurgerlijkWetboek
