import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Volmacht
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.Aanvaarding

/-!
# Burgerlijk Wetboek Boek 4, titel 6, afdeling 3: vereffening van de nalatenschap (art. 4:202–4:226)

Bron: BWBR0002761, toestand 1 juli 2025.
<https://wetten.overheid.nl/BWBR0002761/2025-07-01>

De vereffenaar brengt de schulden in kaart, verkoopt zo nodig goederen en betaalt uit in de rangen van art. 4:7 (`Boedel.voldoening`). De
afdeling leunt op artikelen van de Faillissementswet die nog geen regel in Lean hebben; die verbanden staan er met `vereist` bij.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater maandenLater)

/-! ## Wanneer er wordt vereffend (art. 4:202–4:205) -/

/-- De feiten voor de vraag of er volgens de wet moet worden vereffend (art. 4:202). -/
@[artikel "4:202" 1, artikel "4:202" 2, artikel "4:202" 3]
structure Vereffeningsvraag where
  keuzes : List (Option Erfkeuze)
  /-- Lid 1 onder a: een executeur die opeisbare schulden en legaten mag voldoen, toont aan dat de goederen ruimschoots toereikend zijn. -/
  executeurToontRuimschoots : Bool := false
  /-- Lid 1 onder b. -/
  rechtbankBenoemdeVereffenaar : Bool := false
  /-- Lid 2: een wettelijke vertegenwoordiger aanvaardde voor een erfgenaam beneficiair. -/
  beneficiairDoorVertegenwoordiger : Bool := false
  /-- Lid 2: de kantonrechter onthief op zijn verzoek van de plicht om volgens de wet te vereffenen; dat kan alleen bij een positief saldo. -/
  ontheven : Bool := false
  saldoPositief : Bool := true
  /-- Lid 3: verdeeld volgens art. 4:13, en wat de echtgenoot koos. -/
  verdeeldNaar13 : Bool := false
  keuzeEchtgenoot : Option Erfkeuze := none
  deriving DecidableEq, Repr

/-- Art. 4:202 lid 1 onder a, 2 en 3: moet er worden vereffend omdat er beneficiair is aanvaard? -/
@[artikel "4:202" 1, artikel "4:202" 2, artikel "4:202" 3]
def Vereffeningsvraag.moetWegensBeneficiair (v : Vereffeningsvraag) : Bool :=
  let beneficiair := if v.verdeeldNaar13 then v.keuzeEchtgenoot == some .beneficiair else v.keuzes.contains (some .beneficiair)
  beneficiair && !v.executeurToontRuimschoots && !(v.beneficiairDoorVertegenwoordiger && v.ontheven && v.saldoPositief)

/-- Art. 4:202: moet de nalatenschap volgens de wet worden vereffend? -/
@[artikel "4:202" 1, artikel "4:202" 2, artikel "4:202" 3]
def Vereffeningsvraag.moet (v : Vereffeningsvraag) : Bool := v.rechtbankBenoemdeVereffenaar || v.moetWegensBeneficiair

/-- Art. 4:202 lid 1 onder a, slot: toont de executeur aan dat er ruim genoeg is? Is daar geschil over, dan beslist de kantonrechter (`beslissing`). -/
@[artikel "4:202" 1]
def art4_202_ruimschoots (executeurMaaktAannemelijk : Bool) (beslissing : Option Bool) : Bool := beslissing.getD executeurMaaktAannemelijk

/-- **Bij een wettelijke verdeling dwingt een beneficiair kind moeder niet tot een vereffening**; dat gebeurt alleen als zij zelf zo aanvaardt. Een executeur met genoeg geld voorkomt haar ook, tenzij de kantonrechter het anders ziet. -/
theorem art4_202_moeder (b : Bool) : ({ keuzes := [some .beneficiair, some .zuiver] } : Vereffeningsvraag).moet = true ∧ ({ keuzes := [some .beneficiair, some .zuiver], verdeeldNaar13 := true, keuzeEchtgenoot := some .zuiver } : Vereffeningsvraag).moet = false ∧
    ({ keuzes := [some .beneficiair], executeurToontRuimschoots := art4_202_ruimschoots true none } : Vereffeningsvraag).moet = false ∧ ({ keuzes := [some .beneficiair], executeurToontRuimschoots := art4_202_ruimschoots b (some false) } : Vereffeningsvraag).moet = true ∧
    ({ keuzes := [some .zuiver], rechtbankBenoemdeVereffenaar := true } : Vereffeningsvraag).moet = true := by cases b <;> decide

/-- **Alleen de ouder die voor een minderjarig kind beneficiair aanvaardde, kan om ontheffing van de hele papierwinkel vragen**, en alleen als er geld overblijft. -/
theorem art4_202_ontheffing : let v : Vereffeningsvraag := { keuzes := [some .beneficiair], beneficiairDoorVertegenwoordiger := true, ontheven := true }
    v.moet = false ∧ { v with saldoPositief := false }.moet = true ∧ { v with beneficiairDoorVertegenwoordiger := false }.moet = true ∧ { v with ontheven := false }.moet = true := by decide

/-- **Moet er wegens een beneficiaire aanvaarding worden vereffend, dan is de executeur zijn taak kwijt en worden alle erfgenamen vereffenaar**, tenzij de rechtbank iemand benoemde: dan alleen die (art. 4:203 lid 2). -/
theorem art4_202_gevolgen (v : Vereffeningsvraag) (h : v.moetWegensBeneficiair = true) (hk : v.keuzes.contains (some .beneficiair) = true) :
    art4_195_vereffenaar v.keuzes v.moetWegensBeneficiair .erfgenaam v.rechtbankBenoemdeVereffenaar = !v.rechtbankBenoemdeVereffenaar ∧ Beheerderseinde.vereffeningVerplicht.eindigt .executeur = true := by
  refine ⟨?_, by decide⟩
  simp only [art4_195_vereffenaar, h, hk]; simp [Vereffeningspersoon.alsErfgenaam]

/-- Wie de rechtbank om een vereffenaar vraagt. -/
@[artikel "4:203" 1, artikel "4:204" 1]
inductive Benoemingsverzoeker where
  | erfgenaam
  | belanghebbende
  | openbaarMinisterie
  | schuldeiserNalatenschap
  /-- Een andere schuldeiser van een erfgenaam. -/
  | priveschuldeiserErfgenaam
  deriving DecidableEq, Repr

/-- Wat er mis is met de afwikkeling (art. 4:203 lid 1 en 4:204 lid 1). -/
@[artikel "4:203" 1, artikel "4:204" 1]
inductive Afwikkelingsprobleem where
  | geen
  /-- Art. 4:203 onder b: de beheerder schiet ernstig tekort, is ongeschikt of stelde de gelaste zekerheid niet. -/
  | slechteBeheerder
  /-- Art. 4:203 onder b: de schulden blijken hoger dan de baten. -/
  | tekort
  /-- Art. 4:203 onder b: er wordt al verdeeld voordat de nalatenschap is vereffend. -/
  | verdeeldVoorVereffening
  /-- Art. 4:204 onder b: er wordt al verdeeld voordat de opeisbare schulden zijn voldaan. -/
  | verdeeldVoorBetaling
  /-- Art. 4:204 onder a: er zijn geen erfgenamen, dat is niet bekend, of er is geen executeur die beheert en de bekende erfgenamen laten de nalatenschap geheel of ten dele onbeheerd. -/
  | onbeheerd
  /-- Art. 4:204 onder b: gevaar niet ten volle of niet op tijd te worden betaald, om een van de genoemde redenen. -/
  | gevaarVoorBetaling
  /-- Art. 4:204 onder c: gedrag van erfgenamen of executeur schaadt hun belangen ernstig. -/
  | ernstigGeschaad
  deriving DecidableEq, Repr

/-- Art. 4:203 en 4:204: kan de rechtbank een vereffenaar benoemen? `beneficiair`: de nalatenschap is onder voorrecht van boedelbeschrijving aanvaard. Bij een wettelijke verdeling: zie `Vereffeningsobject.omvat`. -/
@[artikel "4:203" 1, artikel "4:204" 1]
def Benoemingsverzoeker.kan (v : Benoemingsverzoeker) (beneficiair : Bool) (p : Afwikkelingsprobleem) : Bool :=
  if beneficiair then match v with
    | .erfgenaam => true
    | _ => [Afwikkelingsprobleem.slechteBeheerder, .tekort, .verdeeldVoorVereffening].contains p
  else match p with
    | .onbeheerd => true
    | .verdeeldVoorBetaling | .gevaarVoorBetaling => v == .schuldeiserNalatenschap
    | .ernstigGeschaad => v == .priveschuldeiserErfgenaam
    | _ => false

/-- **Na een beneficiaire aanvaarding kan een erfgenaam zonder reden om een vereffenaar vragen, na een zuivere niet.** Een schuldeiser die op zijn geld moet wachten, kan het dan wel. -/
theorem art4_203_erfgenaam : Benoemingsverzoeker.erfgenaam.kan true .geen = true ∧ Benoemingsverzoeker.erfgenaam.kan false .geen = false ∧ Benoemingsverzoeker.erfgenaam.kan false .tekort = false ∧
    Benoemingsverzoeker.schuldeiserNalatenschap.kan false .gevaarVoorBetaling = true ∧ Benoemingsverzoeker.priveschuldeiserErfgenaam.kan false .gevaarVoorBetaling = false ∧
    Benoemingsverzoeker.schuldeiserNalatenschap.kan false .verdeeldVoorVereffening = false ∧ Benoemingsverzoeker.schuldeiserNalatenschap.kan false .verdeeldVoorBetaling = true ∧ Benoemingsverzoeker.belanghebbende.kan true .verdeeldVoorVereffening = true ∧
    Benoemingsverzoeker.openbaarMinisterie.kan false .onbeheerd = true ∧ Benoemingsverzoeker.belanghebbende.kan true .geen = false := by decide

/-- Waarover een vereffening na een wettelijke verdeling gaat (art. 4:204 lid 2). -/
@[artikel "4:204" 2]
inductive Vereffeningsobject where
  /-- Een goed dat hoorde tot de huwelijksgemeenschap van de erflater en zijn echtgenoot, of een schuld die daarin viel of daarop verhaalbaar is. -/
  | gemeenschap
  /-- Wat daarvoor in de plaats is getreden. -/
  | inDePlaatsVanGemeenschap
  /-- Een goed van de nalatenschap dat nooit gemeenschappelijk was. -/
  | alleenVanErflater
  /-- Iets dat altijd alleen van de echtgenoot was. -/
  | eigenVermogenEchtgenoot
  deriving DecidableEq, Repr

/-- Art. 4:204 lid 2: valt het onder de vereffening die op grond van lid 1 onder b of c wordt bevolen, als de nalatenschap volgens art. 4:13 is verdeeld? Dan gaat het om "het geheel" van de gemeenschap, niet alleen om de helft van de erflater. Voor de andere gronden, en zonder wettelijke verdeling, is er deze uitbreiding niet:
dan alleen wat van de nalatenschap is; `helftVanErflater`: het gaat om het aandeel van de erflater. -/
@[artikel "4:204" 2]
def Vereffeningsobject.omvat (o : Vereffeningsobject) (verdeeldNaar13 : Bool) (p : Afwikkelingsprobleem) (helftVanErflater : Bool) : Bool :=
  let uitbreiding := verdeeldNaar13 && [Afwikkelingsprobleem.verdeeldVoorBetaling, .gevaarVoorBetaling, .ernstigGeschaad].contains p
  match o with
  | .alleenVanErflater => true
  | .eigenVermogenEchtgenoot => false
  | .gemeenschap | .inDePlaatsVanGemeenschap => uitbreiding || helftVanErflater

/-- **Kreeg moeder bij de wettelijke verdeling alles en dreigen vaders schuldeisers niets te krijgen, dan omvat de vereffening ook haar helft van het huis**; wat altijd alleen van haar was niet. -/
theorem art4_204_lid2_huis (h : Bool) : Vereffeningsobject.gemeenschap.omvat true .gevaarVoorBetaling false = true ∧ Vereffeningsobject.inDePlaatsVanGemeenschap.omvat true .ernstigGeschaad false = true ∧ Vereffeningsobject.gemeenschap.omvat true .onbeheerd false = false ∧
    Vereffeningsobject.gemeenschap.omvat false .gevaarVoorBetaling false = false ∧ Vereffeningsobject.eigenVermogenEchtgenoot.omvat true .gevaarVoorBetaling h = false ∧ Vereffeningsobject.gemeenschap.omvat true .verdeeldVoorBetaling false = true := by cases h <;> decide

/-- Art. 3:193 geeft bij een zuiver aanvaarde nalatenschap hetzelfde middel als art. 4:204: een schuldeiser van de nalatenschap kan om een vereffenaar vragen als er wordt verdeeld voordat de opeisbare schulden zijn voldaan of als hij om een van de genoemde redenen gevaar loopt, en een geschade privéschuldeiser ook. -/
theorem art4_204_als3_193 : (Schuldeiserspositie.middelen { verhaalbaarOpGemeenschap := true, verdelingVoorBetaling := true } .nalatenschap).contains .vereffenaar = Benoemingsverzoeker.schuldeiserNalatenschap.kan false .verdeeldVoorBetaling ∧
    [Gevaaroorzaak.ontoereikend, .slechtBeheerdOfAfgewikkeld, .anderVerhaalOpGoederen].all (fun o => (Schuldeiserspositie.middelen { verhaalbaarOpGemeenschap := true, gevaar := some o } .nalatenschap).contains .vereffenaar == Benoemingsverzoeker.schuldeiserNalatenschap.kan false .gevaarVoorBetaling) = true ∧
    (Schuldeiserspositie.middelen { verhaalbaarOpGemeenschap := false, ernstigGeschaadDoorDeelgenoten := true } .nalatenschap).contains .vereffenaar = Benoemingsverzoeker.priveschuldeiserErfgenaam.kan false .ernstigGeschaad := by decide

/-- Art. 4:205: kan de rechtbank ook laten vereffenen voor de schuldeisers van wie verwierp? Als die een van hen klaarblijkelijk benadeelt en hij het vraagt. -/
@[artikel "4:205"]
def art4_205_medeVoorSchuldeisers (verworpen klaarblijkelijkBenadeeld verzoek : Bool) : Bool := verworpen && klaarblijkelijkBenadeeld && verzoek

/-- Art. 4:205, slot: kan zij daarbij een vereffenaar benoemen? "Zo nodig": als er zo'n bepaling is en er geen vereffenaar is die het kan doen. -/
@[artikel "4:205"]
def art4_205_vereffenaarBenoemen (medeVoorHen alGeschikteVereffenaar : Bool) : Bool := medeVoorHen && !alGeschikteVereffenaar

/-- Art. 4:219, slot: kan de vereffenaar verdeling van de nalatenschap vorderen en daaraan deelnemen? Alleen als er mede voor deze schuldeisers wordt vereffend, en voor zover nodig om het deel van hun schuldenaar vast te stellen. -/
@[artikel "4:219"]
def art4_219_verdelingVorderen (medeVoorHen nodig : Bool) : Bool := medeVoorHen && nodig

/-- Art. 4:219: wat de schuldeisers van wie verwierp samen krijgen: hoogstens wat hem van het overschot zou zijn toegekomen. -/
@[artikel "4:219"]
def art4_219_voorSchuldeisersVerwerper (medeVoorHen : Bool) (overschot : Nat) (deelTeller deelNoemer : Nat) (vorderingen : List Nat) : List Nat := if medeVoorHen then verdeelGroep (overschot * deelTeller / deelNoemer) vorderingen else vorderingen.map fun _ => 0

/-- **Een erfenis weigeren om je schuldeisers dwars te zitten, helpt niet.** Zij kunnen de verwerping niet vernietigen (art. 4:190 lid 4), maar wel bij jouw deel van het overschot, en nooit bij dat van je broer. -/
theorem art4_205_dwars (o : Nat) (v : List Nat) : art4_205_medeVoorSchuldeisers true true true = true ∧ art4_190_vernietigbaar .benadeling = .geldig ∧ (art4_219_voorSchuldeisersVerwerper true o 1 2 v).sum ≤ o * 1 / 2 ∧
    art4_219_voorSchuldeisersVerwerper true 60000 1 2 [40000] = [30000] ∧ art4_219_voorSchuldeisersVerwerper false 60000 1 2 [40000] = [0] ∧ art4_205_vereffenaarBenoemen true false = true ∧ art4_205_vereffenaarBenoemen true true = false ∧ art4_205_vereffenaarBenoemen false false = false ∧
    art4_219_verdelingVorderen true true = true ∧ art4_219_verdelingVorderen false true = false ∧ art4_219_verdelingVorderen true false = false :=
  ⟨by decide, by decide, verdeelGroep_nietMeer _ _, by decide, by decide, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## De vereffenaar en de rechter (art. 4:206–4:210) -/

/-- Een beslissing om een vereffenaar te benoemen (art. 4:206 lid 1 en 4). -/
@[artikel "4:206" 1, artikel "4:206" 4]
structure Vereffenaarsbenoeming where
  /-- Verzoeker, bekende erfgenamen, boedelnotaris en executeur zijn gehoord of opgeroepen. -/
  allenGehoordOfOpgeroepen : Bool := true
  gewijsde : Option Dag := none
  /-- Uitvoerbaar bij voorraad, en de dag waarop de griffier het meedeelde. -/
  meegedeeldBijVoorraad : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 4:206 lid 1: mag de rechtbank op het verzoek beslissen? Pas na verhoor of behoorlijke oproeping. -/
@[artikel "4:206" 1]
def Vereffenaarsbenoeming.magBeslissen (v : Vereffenaarsbenoeming) : Bool := v.allenGehoordOfOpgeroepen

/-- Art. 4:206 lid 4: de dag waarop hij vereffenaar wordt: bij gewijsde op de dag zelf, bij voorraad de dag na de mededeling. Is een verhoor verzuimd en komt niemand daartegen op, dan verandert dat hier niets aan. -/
@[artikel "4:206" 4]
def Vereffenaarsbenoeming.vanaf (v : Vereffenaarsbenoeming) : Option Dag := (v.meegedeeldBijVoorraad.map (· + 1)).or v.gewijsde

/-- Art. 4:206 lid 2: kan deze persoon als vereffenaar optreden? Een erfgenaam, een executeur of een ander, mits hij de waarborgen stelt die de rechtbank bepaalde (`true` als zij er geen nodig vond). -/
@[artikel "4:206" 2]
def art4_206_kanOptreden (benoemd waarborgenGesteld : Bool) : Bool := benoemd && waarborgenGesteld

/-- Art. 4:206 lid 3: het loon: wat de kantonrechter "vóór het opmaken van de uitdelingslijst" vaststelt. Een vast percentage kent de wet niet, anders dan bij executeur en bewindvoerder. -/
@[artikel "4:206" 3]
def art4_206_loon (doorRechterBenoemd : Bool) (vastgesteld : Nat) (voorUitdelingslijst : Bool) : Nat := if doorRechterBenoemd && voorUitdelingslijst then vastgesteld else 0

/-- **Een kind dat vereffenaar is omdat het beneficiair aanvaardde, krijgt er niets voor.** Een benoemde vereffenaar wel, en zijn loon gaat voor alle legaten en legitieme porties. -/
theorem art4_206_kind (n : Nat) (f b : Bool) : art4_206_loon false n b = 0 ∧ art4_206_loon true n true = n ∧ art4_206_loon true n false = 0 ∧ Nalatenschapsschuld.vereffening.rang f < Nalatenschapsschuld.legitieme.rang f ∧ Nalatenschapsschuld.vereffening.rang f < Nalatenschapsschuld.legaat.rang f ∧
    art4_206_kanOptreden true true = true ∧ art4_206_kanOptreden true false = false := by cases f <;> cases b <;> simp [art4_206_loon, Nalatenschapsschuld.rang, art4_206_kanOptreden]

/-- Een vereffenaar begint op de dag dat zijn benoeming vaststaat, of de dag na het bericht van de griffier. -/
theorem art4_206_begin : ({ meegedeeldBijVoorraad := some 9 } : Vereffenaarsbenoeming).vanaf = some 10 ∧ ({ gewijsde := some 9 } : Vereffenaarsbenoeming).vanaf = some 9 ∧ ({ allenGehoordOfOpgeroepen := false, gewijsde := some 9 } : Vereffenaarsbenoeming).vanaf = some 9 ∧
    ({ allenGehoordOfOpgeroepen := false } : Vereffenaarsbenoeming).magBeslissen = false := ⟨rfl, rfl, rfl, rfl⟩

/-- Art. 4:206 lid 5, tweede zin: ook een vereffenaar kan hangende het onderzoek naar zijn ontslag worden geschorst, hier door de rechtbank; dat werkt als bij een executeur (art. 4:149 lid 2). -/
@[artikel "4:206" 5]
def art4_206_inFunctie (benoemd : Vereffenaarsbenoeming) (ontslag : Option Ontslagprocedure) (op : Dag) : Bool := benoemd.vanaf.any (· ≤ op) && ontslag.all (·.inFunctie op)

/-- Een geschorste vereffenaar mag niets meer verkopen, ook al is over zijn ontslag nog niet beslist. -/
theorem art4_206_geschorst : let v : Vereffenaarsbenoeming := { gewijsde := some 9 }
    art4_206_inFunctie v none 9 = true ∧ art4_206_inFunctie v none 8 = false ∧ art4_206_inFunctie v (some { onderzoekSinds := 20, geschorstSinds := some 25 }) 25 = false ∧ art4_206_inFunctie v (some { onderzoekSinds := 20, geschorstSinds := some 25 }) 24 = true := by decide

/-- Of er een nieuwe vereffenaar komt (art. 4:206 lid 5, vierde zin). -/
@[artikel "4:206" 5]
inductive Vereffenaarsopvolging where
  /-- De rechter "benoemt": er is geen vereffenaar meer. -/
  | moet
  /-- De rechter "kan een opengevallen plaats doen bezetten": er is er nog een. -/
  | kan
  | nietNodig
  deriving DecidableEq, Repr

/-- Art. 4:206 lid 5: wat er gebeurt als de taak van een vereffenaar hierdoor eindigt. -/
@[artikel "4:206" 5]
def Beheerderseinde.vereffenaarOpvolging (e : Beheerderseinde) (vereffeningGeeindigd andereVereffenaarOver : Bool) : Vereffenaarsopvolging :=
  if !e.eindigt .vereffenaar || vereffeningGeeindigd then .nietNodig else if andereVereffenaarOver then .kan else .moet

/-- Hoe een benoeming, het einde van een vereffenaar of een opheffing naar buiten komt (art. 4:206 lid 6 en 4:209 lid 4). -/
@[artikel "4:206" 6, artikel "4:209" 4]
inductive Vereffeningsbericht where
  /-- De griffier, "onverwijld". -/
  | boedelregisterDoorGriffier
  /-- De vereffenaar. -/
  | staatscourantDoorVereffenaar
  deriving DecidableEq, Repr

/-- Wat er bekend moet worden. -/
@[artikel "4:206" 6, artikel "4:209" 4]
inductive Vereffeningsgebeurtenis where
  | benoeming
  | eindeHoedanigheid
  | opheffing
  deriving DecidableEq, Repr

/-- Art. 4:206 lid 6 en 4:209 lid 4: waar het komt te staan. Leeskeuze: "haar" in de tweede zin van art. 4:206 lid 6 is de benoeming; het einde van de hoedanigheid staat alleen in het register. Een opheffing gaat "op dezelfde wijze als de benoeming". -/
@[artikel "4:206" 6, artikel "4:209" 4]
def Vereffeningsgebeurtenis.bekendmaken : Vereffeningsgebeurtenis → List Vereffeningsbericht
  | .benoeming | .opheffing => [.boedelregisterDoorGriffier, .staatscourantDoorVereffenaar]
  | .eindeHoedanigheid => [.boedelregisterDoorGriffier]

/-- **Gaat de enige vereffenaar failliet, dan moet de rechter een ander benoemen**; waren er twee, dan hoeft dat niet. Hij legt rekening af aan zijn opvolger (art. 4:207), en de benoeming komt in het register en de Staatscourant. -/
theorem art4_206_failliet (b : Bool) : (Beheerderseinde.beletsel .failliet).vereffenaarOpvolging false false = .moet ∧ (Beheerderseinde.beletsel .failliet).vereffenaarOpvolging false true = .kan ∧ Beheerderseinde.dood.vereffenaarOpvolging true b = .nietNodig ∧
    Beheerderseinde.tijdverloop.vereffenaarOpvolging false false = .nietNodig ∧ rekeningAan (some "nieuwe vereffenaar") = "nieuwe vereffenaar" ∧ Vereffeningsgebeurtenis.opheffing.bekendmaken = Vereffeningsgebeurtenis.benoeming.bekendmaken ∧
    Vereffeningsgebeurtenis.benoeming.bekendmaken.contains .staatscourantDoorVereffenaar = true ∧ Vereffeningsgebeurtenis.eindeHoedanigheid.bekendmaken = [.boedelregisterDoorGriffier] := by cases b <;> decide

/-- Art. 4:208 lid 1: kan deze persoon tot rechter-commissaris worden benoemd? De rechtbank benoemt "een harer leden", bij de benoeming van een vereffenaar of later. -/
@[artikel "4:208" 1]
def art4_208_kanRechterCommissaris (doorRechtbank lidVanDieRechtbank vereffenaarBenoemd : Bool) : Bool := doorRechtbank && lidVanDieRechtbank && vereffenaarBenoemd

/-- Wie in de vereffening beslist (art. 4:208 lid 2 en 4:209 lid 1). -/
@[artikel "4:208" 1, artikel "4:208" 2, artikel "4:209" 1]
inductive Vereffeningsrechter where
  | kantonrechter
  | rechterCommissaris
  | rechtbank
  deriving DecidableEq, Repr

/-- De onderwerpen. -/
@[artikel "4:208" 2, artikel "4:209" 1, artikel "4:218" 3]
inductive Vereffeningsbeslissing where
  /-- Taken die deze afdeling aan de kantonrechter geeft. -/
  | gewoneTaak
  /-- Art. 4:209: kosteloos vereffenen of opheffen. -/
  | kosteloosOfOpheffen
  /-- Art. 4:218 lid 3: het verzet tegen de rekening of uitdelingslijst. -/
  | verzet
  deriving DecidableEq, Repr

@[artikel "4:208" 1, artikel "4:208" 2, artikel "4:209" 1, artikel "4:218" 3]
def Vereffeningsbeslissing.rechter (b : Vereffeningsbeslissing) (rechterCommissarisBenoemd : Bool) : Vereffeningsrechter :=
  if !rechterCommissarisBenoemd then .kantonrechter else match b with
    | .gewoneTaak => .rechterCommissaris
    | .kosteloosOfOpheffen | .verzet => .rechtbank

/-- Art. 4:208 lid 2 onder b, 4:211 lid 3, 4:214 lid 5 en 4:218 lid 1: waar de stukken ter inzage liggen. -/
@[artikel "4:208" 2, artikel "4:211" 3, artikel "4:214" 5, artikel "4:218" 1]
def stukkenTerInzage (boedelnotaris : Option String) : String := boedelnotaris.getD "griffie van de rechtbank"

/-- **Is er een rechter-commissaris, dan beslist die niet over klachten tegen zijn eigen lijst, maar de rechtbank.** Zolang er geen vereffenaar is benoemd, komt er ook geen rechter-commissaris. -/
theorem art4_208_verzet : art4_208_kanRechterCommissaris true true true = true ∧ art4_208_kanRechterCommissaris true true false = false ∧ art4_208_kanRechterCommissaris true false true = false ∧ Vereffeningsbeslissing.verzet.rechter true = .rechtbank ∧ Vereffeningsbeslissing.gewoneTaak.rechter true = .rechterCommissaris ∧ (∀ b, Vereffeningsbeslissing.rechter b false = .kantonrechter) ∧
    stukkenTerInzage none = "griffie van de rechtbank" := ⟨rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩

/-- Een verzoek om kosteloos te vereffenen of de vereffening op te heffen (art. 4:209 lid 1). -/
@[artikel "4:209" 1]
structure Opheffingsverzoek where
  /-- De geringe waarde van de baten geeft aanleiding. -/
  geringeBaten : Bool := true
  /-- Door de vereffenaar of een belanghebbende. -/
  doorVereffenaarOfBelanghebbende : Bool := true
  /-- `true`: opheffing; `false`: kosteloze vereffening. -/
  opheffing : Bool := true
  /-- Verzoeker, bekende erfgenamen, vereffenaar en boedelnotaris zijn gehoord of opgeroepen. -/
  allenGehoordOfOpgeroepen : Bool := true
  rechterCommissarisBenoemd : Bool := false
  /-- De rechter-commissaris droeg het voor. -/
  voordrachtRechterCommissaris : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:209 lid 1: kan het bevel worden gegeven, en door welke rechter? Het horen is alleen voor opheffing voorgeschreven. Is er een rechter-commissaris, dan beslist de rechtbank, op zijn voordracht. Leeskeuze: die voordracht komt in de plaats van het verzoek. -/
@[artikel "4:209" 1]
def Opheffingsverzoek.rechter (o : Opheffingsverzoek) : Option Vereffeningsrechter :=
  if o.geringeBaten && (!o.opheffing || o.allenGehoordOfOpgeroepen) && (if o.rechterCommissarisBenoemd then o.voordrachtRechterCommissaris else o.doorVereffenaarOfBelanghebbende)
  then some (Vereffeningsbeslissing.kosteloosOfOpheffen.rechter o.rechterCommissarisBenoemd) else none

/-- **Een boedel met alleen oude meubels kan de kantonrechter laten stoppen**, na de familie te hebben gehoord. Met een rechter-commissaris gaat het via de rechtbank, maar niet zonder dat hij het voordraagt. -/
theorem art4_209_oudeMeubels : ({} : Opheffingsverzoek).rechter = some .kantonrechter ∧ ({ geringeBaten := false } : Opheffingsverzoek).rechter = none ∧ ({ doorVereffenaarOfBelanghebbende := false } : Opheffingsverzoek).rechter = none ∧
    ({ allenGehoordOfOpgeroepen := false } : Opheffingsverzoek).rechter = none ∧ ({ allenGehoordOfOpgeroepen := false, opheffing := false } : Opheffingsverzoek).rechter = some .kantonrechter ∧ ({ rechterCommissarisBenoemd := true } : Opheffingsverzoek).rechter = none ∧
    ({ rechterCommissarisBenoemd := true, voordrachtRechterCommissaris := true } : Opheffingsverzoek).rechter = some .rechtbank := by decide

/-- Art. 4:209 lid 2: hoe de vastgestelde kosten na opheffing worden gedragen: eerst de boedel, de rest door erfgenamen "voor zover dezen met hun gehele vermogen aansprakelijk zijn" (art. 4:184 lid 2). Eerst het deel van de boedel, dan dat van hen. Wie alleen voor een uitgestelde legitieme met zijn hele vermogen instaat (art. 4:87 lid 5), doet dat niet voor deze kosten. -/
@[artikel "4:209" 2]
def art4_209_kosten (kosten baten : Nat) (erfgenamen : List Erfgenaamgedrag) : Nat × Nat := (min kosten baten, if erfgenamen.any (fun e => { e with uitstelLegitieme := .geen }.metEigenVermogen) then kosten - baten else 0)

/-- Art. 4:209 lid 5: kan na de opheffing opnieuw om een vereffenaar worden gevraagd? Alleen als de verzoeker aantoont dat er genoeg baten zijn voor de kosten. Wat na de opheffing overblijft, gaat naar wie art. 4:226 aanwijst (lid 3, `art4_226_ontvanger`). -/
@[artikel "4:209" 5]
def art4_209_opnieuw (aangetoondeBaten kosten : Nat) : Bool := decide (kosten ≤ aangetoondeBaten)

/-- **Een lege boedel wordt niet eindeloos afgewikkeld**: de rechter heft op, en wie beneficiair aanvaardde en netjes handelde, betaalt niets bij; wie zuiver aanvaardde of spullen verstopte wel. -/
theorem art4_209_leeg : art4_209_kosten 3000 500 [{ keuze := some .beneficiair }] = (500, 0) ∧ art4_209_kosten 3000 500 [{ keuze := some .zuiver }] = (500, 2500) ∧ art4_209_kosten 3000 500 [{ keuze := some .beneficiair, goederenOnttrokken := true }] = (500, 2500) ∧ art4_209_kosten 3000 500 [{ keuze := some .beneficiair, uitstelLegitieme := .wettelijkeVerdeling }] = (500, 0) ∧
    art4_209_opnieuw 2000 3000 = false ∧ art4_209_opnieuw 3000 3000 = true := by decide

/-- Art. 4:210 met art. 4:208 lid 2 onder a: aan wie de vereffenaar alle gewenste inlichtingen geeft en wiens aanwijzingen hij volgt, en of die rechter getuigen en deskundigen kan horen; dat laatste alleen een rechter-commissaris (lid 2). -/
@[artikel "4:210" 1, artikel "4:210" 2, artikel "4:208" 2]
def art4_210_toezicht (rechterCommissarisBenoemd : Bool) : Vereffeningsrechter × Bool := (Vereffeningsbeslissing.gewoneTaak.rechter rechterCommissarisBenoemd, rechterCommissarisBenoemd)

vereist Faillissementswet art "66" voor art4_210_toezicht omdat "getuigen en deskundigen horen zoals een rechter-commissaris in een faillissement"

theorem art4_210_getuigen : art4_210_toezicht false = (.kantonrechter, false) ∧ art4_210_toezicht true = (.rechterCommissaris, true) := ⟨rfl, rfl⟩

/-! ## Beheren en schulden verzamelen (art. 4:211–4:214) -/

/-- Art. 4:211 lid 1: als welke schuld een last in de vereffening telt: als een legaat, als hij tot een uitgave van geld of van een goed uit de nalatenschap verplicht; anders is het geen schuld van de nalatenschap (`none`). -/
@[artikel "4:211" 1]
def art4_211_last : Lastuitgave → Option Nalatenschapsschuld
  | .geld | .goedUitNalatenschap => some .legaat
  | .goedBuitenNalatenschap | .anders => none

/-- Art. 4:211 lid 1 en 2: schiet de vereffenaar tekort? Hij moet beheren en vereffenen "als een goed vereffenaar". -/
@[artikel "4:211" 1]
def art4_211_tekortgeschoten (handeldeAlsGoedVereffenaar : Bool) : Bool := !handeldeAlsGoedVereffenaar

/-- Art. 4:211 lid 2: vertegenwoordigt hij de erfgenamen, ook voor de rechter? "Bij de vervulling van zijn taak." -/
@[artikel "4:211" 2]
def art4_211_vertegenwoordigt (bijZijnTaak : Bool) : Bool := bijZijnTaak

/-- Art. 4:211 lid 2: kan een erfgenaam tijdens de vereffening over de goederen of zijn aandeel beschikken? Alleen met medewerking van de vereffenaar of een machtiging; net als onder een executeur (art. 4:145). -/
@[artikel "4:211" 2]
def art4_211_erfgenaamBeschikt (medewerkingOfMachtiging : Bool) : Bool := ({ medewerkingExecuteur := medewerkingOfMachtiging } : Beheerblokkade).erfgenaamBeschikt

/-- Een boedelbeschrijving van een vereffenaar (art. 4:211 lid 3). -/
@[artikel "4:211" 3]
structure Vereffeningsbeschrijving where
  /-- "Met bekwame spoed" opgemaakt. -/
  metSpoed : Bool := true
  /-- De schulden staan erin, als voorlopige staat. -/
  metSchulden : Bool := true
  /-- Neergelegd bij de boedelnotaris of, als die er niet is, ter griffie (`stukkenTerInzage`). -/
  neergelegd : Bool := true
  deriving DecidableEq, Repr

/-- Art. 4:211 lid 3 en 4: voldoet zij? Onderhands of notarieel maakt niet uit. `onthevenVanInzage`: de kantonrechter onthief de erfgenamen van het ter inzage leggen; dat kan alleen "in geval van aanvaarding onder voorrecht van boedelbeschrijving", als zij zelf vereffenen (`erfgenamenVereffenen`). -/
@[artikel "4:211" 3, artikel "4:211" 4]
def Vereffeningsbeschrijving.voldoet (b : Vereffeningsbeschrijving) (erfgenamenVereffenen onthevenVanInzage : Bool) : Bool := b.metSpoed && b.metSchulden && (b.neergelegd || (erfgenamenVereffenen && onthevenVanInzage))

/-- **Ook met ontheffing moet er een lijst van bezit en schulden komen**; zij hoeft alleen niet ter inzage te liggen. Een benoemde vereffenaar krijgt die ontheffing niet. -/
theorem art4_211_lijst (o e : Bool) : ({} : Vereffeningsbeschrijving).voldoet e o = true ∧ ({ neergelegd := false } : Vereffeningsbeschrijving).voldoet true true = true ∧ ({ neergelegd := false } : Vereffeningsbeschrijving).voldoet false true = false ∧ ({ neergelegd := false } : Vereffeningsbeschrijving).voldoet true false = false ∧
    ({ metSchulden := false } : Vereffeningsbeschrijving).voldoet e o = false ∧ ({ metSpoed := false } : Vereffeningsbeschrijving).voldoet e o = false ∧ art4_211_tekortgeschoten false = true ∧ art4_211_vertegenwoordigt true = true ∧ art4_211_vertegenwoordigt false = false := by cases o <;> cases e <;> decide

/-- Wie de boedelbeschrijving mag inzien (art. 4:211 lid 3). -/
@[artikel "4:211" 3, artikel "4:211" 4]
inductive Inzagevrager where
  | erfgenaam
  | schuldeiserNalatenschap
  /-- Een andere schuldeiser van een erfgenaam. -/
  | priveschuldeiser (gemachtigd : Bool)
  | ander
  deriving DecidableEq, Repr

/-- Art. 4:211 lid 3 en 4: mag hij de beschrijving inzien? `ontheven`: de kantonrechter onthief de erfgenamen van de terinzagelegging; dat kan alleen als zij door een beneficiaire aanvaarding zelf vereffenen. -/
@[artikel "4:211" 3, artikel "4:211" 4]
def Inzagevrager.inzage (i : Inzagevrager) (ontheven : Bool) (erfgenamenVereffenen : Bool := true) : Bool := !(ontheven && erfgenamenVereffenen) && match i with
  | .erfgenaam | .schuldeiserNalatenschap => true
  | .priveschuldeiser g => g
  | .ander => false

/-- **De incassant van je broer mag niet zomaar in vaders boedel kijken, de schuldeiser van vader wel.** Verkopen kan een erfgenaam intussen niet. De last om het asiel geld te geven deelt mee met de legaten, de last om de hond te verzorgen niet. -/
theorem art4_211_inzage : (Inzagevrager.priveschuldeiser false).inzage false = false ∧ Inzagevrager.schuldeiserNalatenschap.inzage false = true ∧ Inzagevrager.schuldeiserNalatenschap.inzage true = false ∧
    Inzagevrager.schuldeiserNalatenschap.inzage true false = true ∧ art4_211_erfgenaamBeschikt false = false ∧ art4_211_erfgenaamBeschikt true = true ∧ art4_211_last .geld = some .legaat ∧ art4_211_last .goedUitNalatenschap = some .legaat ∧ art4_211_last .anders = none := by decide

/-- Art. 4:211 lid 5: wie wijst de boedelnotaris aan als die er nog niet is? De door de rechter benoemde vereffenaar kan dat; is er al een, dan blijft die. -/
@[artikel "4:211" 5]
def art4_211_boedelnotaris (bestaande aangewezenDoorVereffenaar : Option String) (doorRechterBenoemd : Bool) : Option String := bestaande.or (if doorRechterBenoemd then aangewezenDoorVereffenaar else none)

/-- Art. 4:211 lid 5, tweede zin: wat de notaris doet die de opdracht heeft aanvaard: zich inschrijven in het boedelregister en alle erfgenamen berichten. -/
@[artikel "4:211" 5]
def art4_211_notarisplichten (aanvaard : Bool) (erfgenamen : List String) : List Notarisplicht := if aanvaard then .inschrijven :: erfgenamen.map .kennisgeven else []

theorem art4_211_notarisBlijft (a : String) (b : Option String) (r : Bool) (e : List String) : art4_211_boedelnotaris (some a) b r = some a ∧ art4_211_boedelnotaris none b false = none ∧ art4_211_boedelnotaris none b true = b ∧ art4_211_notarisplichten true ["Anna"] = [.inschrijven, .kennisgeven "Anna"] ∧ art4_211_notarisplichten false e = [] := ⟨rfl, rfl, by cases b <;> rfl, rfl, rfl⟩

/-- Wie goederen aan de schuldeisers onttrok (art. 4:212). -/
@[artikel "4:212"]
inductive Onttrekker where
  | wettelijkeVertegenwoordigerVanErfgenaam
  | doorRechterBenoemdeVereffenaar
  /-- Een erfgenaam, ook als hij zelf vereffent; voor hem geldt art. 4:184 lid 2 onder c. -/
  | erfgenaam
  deriving DecidableEq, Repr

/-- Art. 4:212: wat een vertegenwoordiger of benoemde vereffenaar moet betalen die opzettelijk goederen aan de schuldeisers onttrok: de hele vordering, tenzij hij bewijst dat de schade lager is. -/
@[artikel "4:212"]
def art4_212_aansprakelijkVoor (wie : Onttrekker) (opzet : Bool) (vordering : Nat) (bewezenSchade : Option Nat) : Nat := if wie != .erfgenaam && opzet then (bewezenSchade.elim vordering (min vordering)) else 0

/-- **Wie sjoemelt, moet zelf bewijzen dat het meeviel.** Voor een erfgenaam die spullen verstopt, is er een eigen regel. -/
theorem art4_212_bewijs (v : Nat) (b : Option Nat) (w : Onttrekker) (o : Bool) : art4_212_aansprakelijkVoor .doorRechterBenoemdeVereffenaar true v none = v ∧ art4_212_aansprakelijkVoor .wettelijkeVertegenwoordigerVanErfgenaam true 8000 (some 3000) = 3000 ∧ art4_212_aansprakelijkVoor w false v b = 0 ∧
    art4_212_aansprakelijkVoor .erfgenaam o v b = 0 ∧ ({ keuze := some .beneficiair, goederenOnttrokken := true } : Erfgenaamgedrag).metEigenVermogen = true := ⟨rfl, by decide, by cases w <;> rfl, rfl, by decide⟩

/-- Art. 4:213: kan de rechtbank ook een vereffenaar voor de ontbonden huwelijksgemeenschap benoemen, die haar dan volgens de regels van deze afdeling vereffent? Op verzoek van de vereffenaar, zolang de gemeenschap niet al voor het overlijden was verdeeld. -/
@[artikel "4:213"]
def art4_213_ookGemeenschap (inGemeenschapGehuwd verzoekVereffenaar alVoorOverlijdenVerdeeld : Bool) : Bool := inGemeenschapGehuwd && verzoekVereffenaar && !alVoorOverlijdenVerdeeld

/-- Ook als beide echtgenoten afstand van de gemeenschap deden, volgt vereffening volgens Boek 4 (art. 1:108). -/
theorem art4_213_enAfstand : art4_213_ookGemeenschap true true false = true ∧ art4_213_ookGemeenschap true true true = false ∧ art1_108_vereffenen true true = true := by decide

/-- Hoe de vereffenaar een schuldeiser oproept (art. 4:214 lid 1 en 2). -/
@[artikel "4:214" 1, artikel "4:214" 2]
inductive Oproepwijze where
  | openlijk
  | perBrief
  /-- Zijn adres bleef onbekend: melden aan de kantonrechter. -/
  | meldenAanKantonrechter
  deriving DecidableEq, Repr

/-- Art. 4:214 lid 1 en 2 met 4:221 lid 1: wat hij moet doen. De openlijke oproep hoeft niet als zij al is gedaan, en erfgenamen-vereffenaars hoeven haar alleen als de kantonrechter dat bepaalt; de brief aan bekende schuldeisers moet altijd. -/
@[artikel "4:214" 1, artikel "4:214" 2, artikel "4:221" 1]
def oproepen (doorRechterBenoemd kantonrechterBepaalt bekendeSchuldeiser adresBekend : Bool) (alOpenlijkOpgeroepen : Bool := false) : List Oproepwijze :=
  (if (doorRechterBenoemd || kantonrechterBepaalt) && !alOpenlijkOpgeroepen then [.openlijk] else []) ++ if bekendeSchuldeiser then [if adresBekend then .perBrief else .meldenAanKantonrechter] else []

/-- **Erfgenamen die zelf vereffenen, hoeven geen advertentie te zetten, maar moeten bekende schuldeisers wel schrijven.** -/
theorem art4_214_schrijven : oproepen false false true true = [.perBrief] ∧ oproepen true false true true = [.openlijk, .perBrief] ∧ oproepen true false true true true = [.perBrief] ∧ oproepen false true false false = [.openlijk] ∧ oproepen false false true false = [.meldenAanKantonrechter] ∧ oproepen false false false false = [] := by decide

/-- De openlijke oproep (art. 4:214 lid 1). -/
@[artikel "4:214" 1]
structure OpenlijkeOproep where
  /-- De datum die de kantonrechter bepaalde; indienen moet "vóór" die datum. -/
  datum : Dag
  boedelnotaris : Option String := none
  /-- Op dezelfde wijze bekendgemaakt als de beneficiaire aanvaarding of de benoeming, dus in de Staatscourant. -/
  inStaatscourant : Bool := true
  /-- Zoveel mogelijk tegelijk daarmee. -/
  tegelijkVoorZoverMogelijk : Bool := true
  deriving DecidableEq, Repr

/-- Art. 4:214 lid 1: waar de vordering wordt ingediend: bij de boedelnotaris of, als die er niet is, bij de vereffenaar zelf. -/
@[artikel "4:214" 1]
def OpenlijkeOproep.indienenBij (o : OpenlijkeOproep) : String := o.boedelnotaris.getD "de vereffenaar"

/-- Art. 4:214 lid 1: is een vordering op deze dag op tijd ingediend? -/
@[artikel "4:214" 1]
def OpenlijkeOproep.opTijd (o : OpenlijkeOproep) (ingediend : Dag) : Bool := decide (ingediend < o.datum)

/-- Art. 4:214 lid 1, tweede zin: is de oproep op de juiste wijze gedaan? -/
@[artikel "4:214" 1]
def OpenlijkeOproep.juist (o : OpenlijkeOproep) : Bool := o.inStaatscourant && o.tegelijkVoorZoverMogelijk

/-- Wie op de genoemde datum zelf nog komt, is te laat. Een oproep in de buurtkrant is niet genoeg. -/
theorem art4_214_datum (d : Dag) : ({ datum := d + 1 } : OpenlijkeOproep).opTijd d = true ∧ ({ datum := d } : OpenlijkeOproep).opTijd d = false ∧ ({ datum := d } : OpenlijkeOproep).indienenBij = "de vereffenaar" ∧ ({ datum := d, boedelnotaris := some "Kok" } : OpenlijkeOproep).indienenBij = "Kok" ∧
    ({ datum := d, inStaatscourant := false } : OpenlijkeOproep).juist = false ∧ ({ datum := d, tegelijkVoorZoverMogelijk := false } : OpenlijkeOproep).juist = false := by simp [OpenlijkeOproep.opTijd, OpenlijkeOproep.indienenBij, OpenlijkeOproep.juist]

/-- Een ingediende vordering (art. 4:214 lid 4 en 5). De aanmelding stuit de verjaring (lid 3, `aanmeldingStuit`). -/
@[artikel "4:214" 4, artikel "4:214" 5]
structure IngediendeVordering where
  bedrag : Nat
  /-- De vereffenaar kan zich niet met de vordering verenigen. -/
  betwist : Bool := false
  /-- De vordering is akkoord, maar niet de voorrang die de schuldeiser inroept. -/
  voorrangBetwist : Bool := false
  /-- Onverwijld en met redenen bericht (lid 4). -/
  berichtVerstuurd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:214 lid 4: heeft de vereffenaar de schuldeiser behandeld zoals het hoort? Betwist hij de vordering of een ingeroepen voorrang, dan moet hij dat onverwijld met redenen laten weten. -/
@[artikel "4:214" 4]
def IngediendeVordering.berichtInOrde (v : IngediendeVordering) : Bool := !(v.betwist || v.voorrangBetwist) || v.berichtVerstuurd

/-- Hoe een vordering op de lijst staat (art. 4:214 lid 5). -/
@[artikel "4:214" 5]
inductive Lijstvermelding where
  | erkend
  | voorrangBetwist
  | betwist
  deriving DecidableEq, Repr

/-- Art. 4:214 lid 5: elke ingediende vordering komt op de lijst "van de door hem erkende en betwiste vorderingen en aanspraken op voorrang", ook als het bericht van lid 4 uitbleef. -/
@[artikel "4:214" 5]
def IngediendeVordering.vermelding (v : IngediendeVordering) : Lijstvermelding := if v.betwist then .betwist else if v.voorrangBetwist then .voorrangBetwist else .erkend

/-- Betwist de vereffenaar een rekening of een pandrecht, dan mag de schuldeiser dat niet pas op de lijst ontdekken; op de lijst staat hij hoe dan ook. -/
theorem art4_214_betwist : ({ bedrag := 500, betwist := true } : IngediendeVordering).berichtInOrde = false ∧ ({ bedrag := 500, betwist := true } : IngediendeVordering).vermelding = .betwist ∧ ({ bedrag := 500, betwist := true, berichtVerstuurd := true } : IngediendeVordering).berichtInOrde = true ∧
    ({ bedrag := 500, voorrangBetwist := true } : IngediendeVordering).berichtInOrde = false ∧ ({ bedrag := 500, voorrangBetwist := true } : IngediendeVordering).vermelding = .voorrangBetwist ∧ ({ bedrag := 500 } : IngediendeVordering).berichtInOrde = true ∧ ({ bedrag := 500 } : IngediendeVordering).vermelding = .erkend := by decide

/-- Wie een stuk van de vereffenaar mag inzien (art. 4:214 lid 5 en 4:218 lid 1). -/
@[artikel "4:214" 5, artikel "4:218" 1]
inductive Lijstlezer where
  | erfgenaam
  | legataris
  | aangemeldeSchuldeiser
  | ander
  deriving DecidableEq, Repr

/-- Art. 4:214 lid 5: mag hij de lijst van vorderingen inzien, en krijgt hij bericht van de neerlegging? -/
@[artikel "4:214" 5]
def Lijstlezer.vorderingenlijst (l : Lijstlezer) : Bool := l != .ander

/-- Art. 4:218 lid 1 en 2: mag hij rekening en uitdelingslijst inzien ("een ieder"), en krijgt hij een brief over de neerlegging? -/
@[artikel "4:218" 1, artikel "4:218" 2]
def Lijstlezer.uitdelingslijst (l : Lijstlezer) : Bool × Bool := (true, l != .ander)

/-- Art. 4:214 lid 5 en 4:221 lid 1: moet deze vereffenaar de lijst van vorderingen neerleggen, "zo spoedig mogelijk" na de indieningstermijn? Erfgenamen die zelf vereffenen alleen als de kantonrechter dat bepaalt. -/
@[artikel "4:214" 5, artikel "4:221" 1]
def art4_214_lijstNeerleggen (doorRechterBenoemd kantonrechterBepaalt indieningstermijnVoorbij : Bool) : Bool := indieningstermijnVoorbij && (doorRechterBenoemd || kantonrechterBepaalt)

/-- **De uitdelingslijst mag iedereen lezen, de lijst van vorderingen alleen wie erbij betrokken is.** -/
theorem art4_214_lezers (k : Bool) : Lijstlezer.ander.vorderingenlijst = false ∧ Lijstlezer.legataris.vorderingenlijst = true ∧ Lijstlezer.ander.uitdelingslijst = (true, false) ∧ Lijstlezer.aangemeldeSchuldeiser.uitdelingslijst = (true, true) ∧
    art4_214_lijstNeerleggen true k true = true ∧ art4_214_lijstNeerleggen false false true = false ∧ art4_214_lijstNeerleggen false true true = true ∧ art4_214_lijstNeerleggen true k false = false := by cases k <;> decide

/-! ## Te gelde maken, terughalen en verrekenen (art. 4:215–4:217) -/

/-- Een goed dat de vereffenaar wil verkopen (art. 4:215 lid 1–3). -/
@[artikel "4:215" 1, artikel "4:215" 2, artikel "4:215" 3]
structure Vereffeningsverkoop where
  nodigVoorSchulden : Bool
  /-- Een schuldeiser, zoals een legataris, kan juist dit goed opeisen; dan komt het zoveel mogelijk als laatste. -/
  opeisbaarDoorSchuldeiser : Bool := false
  andereGoederenOver : Bool := false
  /-- Lid 2 en 3: hij overlegde zoveel mogelijk met de erfgenamen en met wie het vruchtgebruik van de nalatenschap of een aandeel daarin is vermaakt. -/
  overlegd : Bool := true
  /-- Een erfgenaam, vruchtgebruiker van de nalatenschap (lid 3) of die schuldeiser heeft bezwaar. -/
  bezwaar : Bool := false
  gelegenheidKantonrechter : Bool := false
  /-- Is de beslissing van de kantonrechter ingeroepen, dan wachtte hij haar af. -/
  beslissingAfgewacht : Bool := true
  /-- De kantonrechter besliste over het bezwaar; `false`: de verkoop mag zo niet. -/
  kantonrechterStaatToe : Option Bool := none
  deriving DecidableEq, Repr

/-- Art. 4:215 lid 1–3: handelt de vereffenaar hiermee zoals het hoort? -/
@[artikel "4:215" 1, artikel "4:215" 2, artikel "4:215" 3]
def Vereffeningsverkoop.correct (v : Vereffeningsverkoop) : Bool := v.nodigVoorSchulden && !(v.opeisbaarDoorSchuldeiser && v.andereGoederenOver) && v.overlegd && (!v.bezwaar || (v.gelegenheidKantonrechter && v.beslissingAfgewacht && v.kantonrechterStaatToe.getD true))

/-- **Het schilderij dat aan de nicht is vermaakt, wordt als laatste verkocht.** De vereffenaar heeft dezelfde grens als de executeur: alleen wat voor de schulden nodig is. -/
theorem art4_215_schilderij (n b g o a : Bool) (k : Option Bool) : ({ nodigVoorSchulden := true, opeisbaarDoorSchuldeiser := true, andereGoederenOver := true } : Vereffeningsverkoop).correct = false ∧
    ({ nodigVoorSchulden := n, bezwaar := b, gelegenheidKantonrechter := g, overlegd := o, beslissingAfgewacht := a, kantonrechterStaatToe := k } : Vereffeningsverkoop).correct = ({ nodigVoorSchulden := n, bezwaar := b, gelegenheidGegeven := g, overlegd := o, beslissingAfgewacht := a, kantonrechterStaatToe := k } : Tegeldemaking).correct ∧
    ({ nodigVoorSchulden := true, bezwaar := true, gelegenheidKantonrechter := true, kantonrechterStaatToe := some false } : Vereffeningsverkoop).correct = false := by
  cases n <;> cases b <;> cases g <;> cases o <;> cases a <;> cases k <;> simp [Vereffeningsverkoop.correct, Tegeldemaking.correct, Executeurshandeling.bevoegd, Executeurstaak.beheert]

/-- Art. 4:215 lid 4: kan de vereffenaar zelf koper zijn? Als de inhoud van de handeling zo vaststaat dat strijd van belangen is uitgesloten, "tenzij anders is bepaald" (art. 3:68). -/
@[artikel "4:215" 4]
def art4_215_zelfKopen (andersBepaald : Option Bool) (inhoudStaatVast : Bool) : Bool := art3_68_selbsteintritt andersBepaald inhoudStaatVast

/-- Art. 4:215 lid 5: wie bij een sommenverzekering welke rol uit art. 22a van de Faillissementswet heeft. Alleen als er geen onherroepelijk geworden aanwijzing van een derde als begunstigde is; anders `none`. Is er een rechter-commissaris benoemd, dan doet die wat de kantonrechter zou doen (art. 4:208 lid 2 onder a). -/
@[artikel "4:215" 5]
def art4_215_lid5_rol (onherroepelijkeBegunstigde verdeeldNaar13 rechterCommissarisBenoemd : Bool) (rol : String) : Option String := if onherroepelijkeBegunstigde then none else match rol with
  | "curator" => some "vereffenaar"
  | "rechter-commissaris" => some (if rechterCommissarisBenoemd then "rechter-commissaris" else "kantonrechter")
  | "verzekeringnemer" => some (if verdeeldNaar13 then "echtgenoot" else "erfgenamen")
  | _ => none

vereist Faillissementswet art "22a" voor art4_215_lid5_rol omdat "wat er met een sommenverzekering in de boedel gebeurt"

/-- De vereffenaar verkoopt het huis niet aan zichzelf voor een prijs die hij zelf bepaalt. -/
theorem art4_215_zichzelf (r : String) (v c : Bool) : art4_215_zelfKopen none false = false ∧ art4_215_zelfKopen none true = true ∧ art4_215_zelfKopen (some true) false = true ∧ art4_215_lid5_rol false true false "verzekeringnemer" = some "echtgenoot" ∧
    art4_215_lid5_rol false false false "verzekeringnemer" = some "erfgenamen" ∧ art4_215_lid5_rol false v c "curator" = some "vereffenaar" ∧ art4_215_lid5_rol false false false "rechter-commissaris" = some "kantonrechter" ∧ art4_215_lid5_rol false false true "rechter-commissaris" = some "rechter-commissaris" ∧
    art4_215_lid5_rol true v c r = none := ⟨by decide, by decide, by decide, by decide, by decide, rfl, by decide, by decide, rfl⟩

/-- Art. 4:216: wat een benoemde vereffenaar van een legataris kan terugvorderen: tot drie jaar na de uitkering, voor zover nodig voor de schulden a tot en met g. De legataris mag het goed houden als hij het bedrag betaalt (art. 4:122 lid 1). -/
@[artikel "4:216"]
def art4_216_terug (doorRechterBenoemd : Bool) (uitgekeerd tekortAtotG : Nat) (uitkering op : Dag) : Nat := if doorRechterBenoemd && decide (op ≤ jarenLater uitkering 3) then min uitgekeerd tekortAtotG else 0

/-- **Een legaat is drie jaar lang niet helemaal zeker**, maar alleen een door de rechter benoemde vereffenaar kan het terughalen, niet de erfgenamen zelf. -/
theorem art4_216_drieJaar : art4_216_terug true 5000 2000 (Datum.nr ⟨2024, 5, 1⟩) (Datum.nr ⟨2027, 5, 1⟩) = 2000 ∧ art4_216_terug true 5000 2000 (Datum.nr ⟨2024, 5, 1⟩) (Datum.nr ⟨2027, 5, 2⟩) = 0 ∧
    art4_216_terug false 5000 2000 (Datum.nr ⟨2024, 5, 1⟩) (Datum.nr ⟨2024, 5, 2⟩) = 0 ∧ (Verminderkeuze.bijbetalen.gevolg 5000 2000) = (true, -2000) := by decide +kernel

/-- Art. 4:217: welke bepalingen van de Faillissementswet over verrekening gelden: art. 53 tot en met 55 voor wie schuldenaar en schuldeiser van de nalatenschap is, en daarnaast art. 56 voor wie met de erflater deelgenoot was in een gemeenschap die tijdens de vereffening wordt verdeeld. -/
@[artikel "4:217" 1, artikel "4:217" 2]
def art4_217_verrekening (schuldenaarEnSchuldeiser deelgenootInVerdeeldeGemeenschap : Bool) : List Nat := (if schuldenaarEnSchuldeiser then [53, 54, 55] else []) ++ if deelgenootInVerdeeldeGemeenschap then [56] else []

vereist Faillissementswet art "53" voor art4_217_verrekening omdat "verrekenen kan als schuld en vordering voor het overlijden ontstonden of voortvloeien uit handelingen van daarvoor"
vereist Faillissementswet art "54" voor art4_217_verrekening omdat "wie een schuld of vordering overneemt om te kunnen verrekenen, krijgt die bevoegdheid niet"
vereist Faillissementswet art "55" voor art4_217_verrekening omdat "art. 4:217 lid 1 verklaart art. 53 tot en met 55 van overeenkomstige toepassing"
vereist Faillissementswet art "56" voor art4_217_verrekening omdat "toerekening bij verdeling van een gemeenschap tijdens de vereffening"

/-- Wie met vader samen een boot had en ook nog geld van hem kreeg, heeft met beide regels te maken. -/
theorem art4_217_boot : art4_217_verrekening true true = [53, 54, 55, 56] ∧ art4_217_verrekening true false = [53, 54, 55] ∧ art4_217_verrekening false true = [56] ∧ art4_217_verrekening false false = [] := by decide

/-! ## Uitdelen (art. 4:218–4:221) -/

/-- Art. 4:218 lid 3: kan hij in verzet komen? "Iedere belanghebbende", tegen de rekening en verantwoording of tegen de uitdelingslijst, binnen de maand van `art4_218_termijnen`, bij de rechter van `Vereffeningsbeslissing.verzet`. -/
@[artikel "4:218" 3]
def art4_218_verzet (belanghebbende tegenRekeningOfLijst : Bool) (bekendgemaakt op : Dag) : Bool := belanghebbende && tegenRekeningOfLijst && (AlgemeneTermijnenwet.einddag bekendgemaakt (.maanden 1)).any (op ≤ ·)

/-- Wie als erfgenaam vindt dat de vereffenaar te veel declareerde, heeft een maand om dat te zeggen; een nieuwsgierige buurman kan het niet. -/
theorem art4_218_declaratie (d op : Dag) (b : Bool) : art4_218_verzet true true (Datum.nr ⟨2026, 9, 1⟩) (Datum.nr ⟨2026, 10, 1⟩) = true ∧ art4_218_verzet true true (Datum.nr ⟨2026, 9, 1⟩) (Datum.nr ⟨2026, 10, 2⟩) = false ∧ art4_218_verzet false b d op = false := ⟨by decide +kernel, by decide +kernel, rfl⟩

/-- Art. 4:218 lid 1 en 3: de laatste dag voor rekening en uitdelingslijst (zes maanden na de indientermijn, of verlengd) en voor verzet (een maand na de bekendmaking). -/
@[artikel "4:218" 1, artikel "4:218" 3]
def art4_218_termijnen (indienenTot : Dag) (verlengdTot : Option Dag) (bekendgemaakt : Dag) : Dag × Option Dag := (verlengdTot.getD (maandenLater indienenTot 6), AlgemeneTermijnenwet.einddag bekendgemaakt (.maanden 1))

theorem art4_218_voorbeeld : art4_218_termijnen (Datum.nr ⟨2026, 3, 31⟩) none (Datum.nr ⟨2026, 9, 1⟩) = (Datum.nr ⟨2026, 9, 30⟩, some (Datum.nr ⟨2026, 10, 1⟩)) := by decide +kernel

/-- Een vordering die niet gewoon in geld en opeisbaar is (art. 4:218 lid 4). -/
@[artikel "4:218" 4]
inductive BijzondereVordering where
  | geld
  /-- Levering van een goed, of een beperkt recht daarop; `tekort`: voor welk bedrag een tekort omzetting in geld nodig maakt. -/
  | goed (tekort : Nat)
  /-- Niet in geld, of onder een opschortende voorwaarde; `verzoek`: de schuldeiser wil op de lijst. -/
  | nietInGeldOfVoorwaardelijk (verzoek : Bool)
  /-- De legitieme die nog niet opeisbaar is door art. 4:81 lid 2, 4:82 of 4:83. -/
  | uitgesteldeLegitieme
  deriving DecidableEq, Repr

/-- Hoe zij op de uitdelingslijst komt. -/
@[artikel "4:218" 4]
inductive Lijstplaats where
  | inGeld
  /-- Het goed zelf wordt geleverd. -/
  | inNatura
  | nietOpgenomen
  deriving DecidableEq, Repr

@[artikel "4:218" 4]
def BijzondereVordering.plaats : BijzondereVordering → Lijstplaats
  | .geld => .inGeld
  | .goed tekort => if tekort == 0 then .inNatura else .inGeld
  | .nietInGeldOfVoorwaardelijk verzoek => if verzoek then .inGeld else .nietOpgenomen
  | .uitgesteldeLegitieme => .nietOpgenomen

vereist Faillissementswet art "180" voor BijzondereVordering.plaats omdat "de uitdelingslijst, de berekening van vorderingen en het verzet volgen de Faillissementswet (art. 4:218 lid 5)"

/-- Art. 4:218 lid 4, eerste zin: hoeveel van een plicht om een goed te leveren in geld wordt omgezet: "voor zover een tekort dit nodig maakt". -/
@[artikel "4:218" 4]
def art4_218_inGeldOmgezet (waardeGoed tekort : Nat) : Nat := min waardeGoed tekort

/-- Art. 4:218 lid 4: voor welk bedrag de vordering in geld op de lijst staat. Een goed alleen voor zover een tekort dat nodig maakt; de rest wordt in natura geleverd. -/
@[artikel "4:218" 4]
def BijzondereVordering.inGeld (b : BijzondereVordering) (bedrag : Nat) : Nat := match b with
  | .goed tekort => art4_218_inGeldOmgezet bedrag tekort
  | _ => if b.plaats == .inGeld then bedrag else 0

/-- Een regel van de uitdelingslijst: de schuld met wat er bijzonder aan is. -/
@[artikel "4:218" 4]
structure Lijstregel where
  soort : Nalatenschapsschuld
  bedrag : Nat
  bijzonder : BijzondereVordering := .geld
  deriving DecidableEq, Repr

/-- Art. 4:218 lid 4 en 5: wat ieder op de lijst krijgt: in de rangen van art. 4:7 lid 2, en binnen een rang naar evenredigheid, over alleen wat in geld op de lijst komt. Of er schulden onder f zijn, hangt af van alle schulden, ook die in natura worden voldaan. Goederen die in natura worden geleverd, tellen niet bij
`goederen`. Voorrang uit Boek 3: `Voorrangsschuld.verdeling`; de rekenregels van de Faillissementswet staan hier niet in. -/
@[artikel "4:218" 4, artikel "4:218" 5]
def uitdelingslijst (goederen : Nat) (regels : List Lijstregel) : List (List Nat) :=
  let metF := ({ goederen := goederen, schulden := regels.map fun r => (r.soort, r.bedrag) } : Boedel).metF
  let geld := (regels.map fun r => (r.soort, r.bijzonder.inGeld r.bedrag)).filter (0 < ·.2)
  verdeelOpbrengst goederen ([0, 1, 2, 3, 4, 5].map fun r => (geld.filter (·.1.rang metF == r)).map (·.2))

/-- **Een onterfd kind dat op moeders dood moet wachten, staat niet op de lijst van vader**, zodat een legataris nu alles krijgt; het kind heeft zijn verhaal later (art. 4:220 lid 4). Een goed gaat pas in geld over voor zover er te weinig is. -/
theorem art4_218_lijst (g : Nat) (rs : List Lijstregel) : uitdelingslijst 100 [⟨.legitieme, 50, .uitgesteldeLegitieme⟩, ⟨.legaat, 100, .geld⟩] = [[], [], [], [], [], [100]] ∧ uitdelingslijst 100 [⟨.legitieme, 50, .geld⟩, ⟨.legaat, 100, .geld⟩] = [[], [50], [], [], [], [50]] ∧
    uitdelingslijst 1000 [⟨.legaat, 1000, .goed 300⟩] = [[], [], [], [], [], [300]] ∧ uitdelingslijst 1000 [⟨.legaat, 1000, .goed 0⟩] = [[], [], [], [], [], []] ∧ (BijzondereVordering.goed 0).plaats = .inNatura ∧ (BijzondereVordering.goed 1).plaats = .inGeld ∧
    (BijzondereVordering.nietInGeldOfVoorwaardelijk false).plaats = .nietOpgenomen ∧ (BijzondereVordering.nietInGeldOfVoorwaardelijk true).inGeld 70 = 70 ∧ art4_218_inGeldOmgezet 1000 300 = 300 ∧ art4_218_inGeldOmgezet 200 300 = 200 ∧
    ((uitdelingslijst g rs).map List.sum).sum ≤ g := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, rfl, rfl, rfl, rfl, by decide, by decide, art3_277_nietMeer _ _⟩

/-- **Een gift op papier die niet meer te herroepen was, gaat ook op de uitdelingslijst voor een legaat**, en ook een vordering van één euro komt op de lijst (art. 4:7 lid 2 en 4:218 lid 4 en 5). -/
theorem art4_218_giftVoorLegaat : uitdelingslijst 100 [⟨.legaat, 100, .geld⟩, ⟨.giftAlsLegaat, 100, .geld⟩] = [[], [], [], [100], [], [0]] ∧ uitdelingslijst 100 [⟨.legaat, 1, .geld⟩] = [[], [], [], [], [], [1]] := by decide +kernel

/-- **Ook als de weduwe haar vruchtgebruik gewoon in natura krijgt, gaat de executele voor de legitieme**: er is dan een schuld onder f, en dan zijn de rangen anders (art. 4:7 lid 2). Zonder zo'n schuld delen zij gelijk. -/
theorem art4_218_vruchtgebruikInNatura : uitdelingslijst 100 [⟨.executele, 100, .geld⟩, ⟨.legitieme, 100, .geld⟩, ⟨.wettelijkeRechten, 50, .goed 0⟩] ≠ uitdelingslijst 100 [⟨.executele, 100, .geld⟩, ⟨.legitieme, 100, .geld⟩] ∧
    ((uitdelingslijst 100 [⟨.executele, 100, .geld⟩, ⟨.legitieme, 100, .geld⟩, ⟨.wettelijkeRechten, 50, .goed 0⟩]).flatten) = [100, 0] ∧ ((uitdelingslijst 100 [⟨.executele, 100, .geld⟩, ⟨.legitieme, 100, .geld⟩]).flatten) = [50, 50] := by decide +kernel

/-- Art. 4:218 lid 2: hoe de vereffenaar de neerlegging bekendmaakt: openlijk, op dezelfde wijze als de oproep om vorderingen aan te melden, en met een brief aan wie `Lijstlezer.uitdelingslijst` noemt. De maand voor verzet (lid 3) loopt vanaf de openlijke bekendmaking. -/
@[artikel "4:218" 2]
def art4_218_bekendmaken (l : Lijstlezer) (adresBekend : Bool) : List Oproepwijze := .openlijk :: if l.uitdelingslijst.2 && adresBekend then [.perBrief] else []

/-- Een buurman moet het uit de openlijke bekendmaking hebben; een schuldeiser die zich meldde, krijgt een brief. -/
theorem art4_218_brief : art4_218_bekendmaken .ander true = [.openlijk] ∧ art4_218_bekendmaken .aangemeldeSchuldeiser true = [.openlijk, .perBrief] := by decide

/-- Art. 4:220 lid 1, eerste zin: moet de vereffenaar nu uitkeren wat de lijst iemand toekent? Vanaf het verbindend worden. -/
@[artikel "4:220" 1]
def art4_220_uitkeren (volgensLijst : Nat) (lijstVerbindend : Option Dag) (op : Dag) : Nat := if lijstVerbindend.any (· ≤ op) then volgensLijst else 0

/-- Art. 4:220 lid 1, tweede zin: moet dit geld in consignatie? Alleen een door de rechter benoemde vereffenaar geeft het in bewaring: geld waarover niet binnen zes maanden is beschikt, en gereserveerd geld meteen. Leeskeuze: de zes maanden lopen vanaf het verbindend worden van de lijst. -/
@[artikel "4:220" 1]
def art4_220_consigneren (doorRechterBenoemd : Bool) (lijstVerbindend op : Dag) (opgehaald gereserveerd : Bool) : Bool := doorRechterBenoemd && decide (lijstVerbindend ≤ op) && (gereserveerd || (!opgehaald && decide (maandenLater lijstVerbindend 6 < op)))

/-- Geld voor een schuldeiser over wiens vordering nog wordt geprocedeerd, hoeft geen half jaar op de rekening van de vereffenaar te staan. -/
theorem art4_220_reservering : let l := Datum.nr ⟨2024, 5, 1⟩
    art4_220_consigneren true l (Datum.nr ⟨2024, 11, 2⟩) false false = true ∧ art4_220_consigneren true l (Datum.nr ⟨2024, 11, 1⟩) false false = false ∧ art4_220_consigneren true l (Datum.nr ⟨2024, 11, 2⟩) true false = false ∧ art4_220_consigneren true l l false true = true ∧
    art4_220_consigneren false l (Datum.nr ⟨2024, 11, 2⟩) false true = false ∧ art4_220_uitkeren 500 (some l) l = 500 ∧ art4_220_uitkeren 500 none l = 0 ∧ art4_220_uitkeren 500 (some l) (l - 1) = 0 := by decide +kernel

/-- Een schuldeiser die te laat opkwam of te weinig kreeg (art. 4:220 lid 2 en 3). -/
@[artikel "4:220" 2, artikel "4:220" 3]
structure LateSchuldeiser where
  /-- Wat hij nog te vorderen heeft. -/
  schuld : Nat
  soort : Nalatenschapsschuld
  /-- Onverkochte goederen en saldo van de nalatenschap. -/
  nogInBoedel : Nat
  /-- Wat hij op eigen goederen kan verhalen van erfgenamen die met hun gehele vermogen aansprakelijk zijn (art. 4:184 lid 2). -/
  bijErfgenamen : Nat := 0
  /-- Wat een legataris volgens de lijst kreeg. -/
  legaatUitgekeerd : Nat := 0
  /-- Lid 3: voor hoeveel verhaal de legataris goederen als bedoeld in lid 2 aanwijst. -/
  legatarisWijstAan : Nat := 0
  lijstVerbindend : Dag
  op : Dag
  deriving DecidableEq, Repr

/-- Waar een schuldeiser zijn geld kan halen, telkens tot welk bedrag. -/
@[artikel "4:220" 2, artikel "4:220" 3]
structure Laatverhaal where
  boedel : Nat
  erfgenamen : Nat
  legataris : Nat
  deriving DecidableEq, Repr

/-- Art. 4:220 lid 2 en 3: tot welk bedrag hij elk kan aanspreken; samen nooit meer dan zijn schuld (`Laatverhaal.hoogstens`). Verhaal op een legataris is er alleen voor schulden a tot en met g, tot drie jaar na het verbindend worden van de lijst, en voor zover die geen voldoende goederen aanwijst "als bedoeld in het vorige lid": van de nalatenschap, of van erfgenamen die geheel aansprakelijk zijn. Leeskeuze: dat geldt ook voor wie wel op de lijst stond maar niet is voldaan; op wat er in de boedel over is, houdt die zijn verhaal van art. 4:184 lid 1. -/
@[artikel "4:220" 2, artikel "4:220" 3]
def LateSchuldeiser.verhaal (l : LateSchuldeiser) : Laatverhaal :=
  { boedel := if decide (l.lijstVerbindend ≤ l.op) then min l.schuld l.nogInBoedel else 0
    erfgenamen := min l.schuld l.bijErfgenamen
    legataris := if !l.soort.alsLegaat && decide (l.lijstVerbindend ≤ l.op) && decide (l.op ≤ jarenLater l.lijstVerbindend 3) then min (l.schuld - min l.legatarisWijstAan (l.nogInBoedel + l.bijErfgenamen)) l.legaatUitgekeerd else 0 }

/-- Wat hij in totaal kan krijgen. -/
def Laatverhaal.hoogstens (v : Laatverhaal) (schuld : Nat) : Nat := min schuld (v.boedel + v.erfgenamen + v.legataris)

/-- **De loodgieter die zich te laat meldt, moet het doen met wat er nog is, en kan drie jaar lang bij de legatarissen terecht.** Wijst een legataris spullen uit de boedel aan, dan moet hij daar eerst heen. Een zoon die zuiver aanvaardde, kan hij ook aanspreken; een vergeten legataris kan andere legatarissen niet aanspreken. -/
theorem art4_220_loodgieter : let l : LateSchuldeiser := { schuld := 3000, soort := .vanErflater, nogInBoedel := 1000, legaatUitgekeerd := 5000, lijstVerbindend := Datum.nr ⟨2024, 5, 1⟩, op := Datum.nr ⟨2027, 5, 1⟩ }
    l.verhaal = ⟨1000, 0, 3000⟩ ∧ l.verhaal.hoogstens 3000 = 3000 ∧ { l with legatarisWijstAan := 1000 }.verhaal = ⟨1000, 0, 2000⟩ ∧ { l with legatarisWijstAan := 9000 }.verhaal = ⟨1000, 0, 2000⟩ ∧ { l with op := Datum.nr ⟨2027, 5, 2⟩ }.verhaal = ⟨1000, 0, 0⟩ ∧
    { l with soort := .legaat }.verhaal = ⟨1000, 0, 0⟩ ∧ { l with nogInBoedel := 0, legaatUitgekeerd := 0, bijErfgenamen := 9000 }.verhaal = ⟨0, 3000, 0⟩ ∧ { l with op := Datum.nr ⟨2024, 4, 30⟩ }.verhaal = ⟨0, 0, 0⟩ ∧
    { l with nogInBoedel := 0, bijErfgenamen := 9000, legatarisWijstAan := 9000 }.verhaal = ⟨0, 3000, 0⟩ := by decide +kernel

/-- Art. 4:220 lid 2, tweede zin: wat late schuldeisers uit de boedel krijgen: "naar gelang zij zich aanmelden", dus wie eerst komt gaat voor, zonder evenredigheid of rang. De lijst staat in volgorde van aanmelding. -/
@[artikel "4:220" 2]
def art4_220_naarAanmelding (nogInBoedel : Nat) (vorderingen : List Nat) : List (List Nat) := verdeelOpbrengst nogInBoedel (vorderingen.map ([·]))

/-- Twee late schuldeisers van € 1.000 bij een restje van € 1.000: de eerste krijgt alles. -/
theorem art4_220_eersteKomt : art4_220_naarAanmelding 1000 [1000, 1000] = [[1000], [0]] := by decide

/-- Art. 4:220 lid 4: tot welk bedrag de legitimaris een erfgenaam of legataris aanspreekt als zijn uitgestelde vordering opeisbaar wordt: het deel dat volgens art. 4:87 lid 5 en 6 op die persoon rust. Alleen voor een vordering die door het uitstel van art. 4:81 lid 2, 4:82 of 4:83 niet op de lijst stond
(art. 4:218 lid 4). Het verhaal van lid 2 en 3 houdt hij daarnaast. -/
@[artikel "4:220" 4]
def art4_220_legitimaris (nietOpLijst : BijzondereVordering) (o : Legitiemeopeisbaarheid) (op : Dag) (deelOpHem : Nat) : Nat := if nietOpLijst == .uitgesteldeLegitieme && o.opeisbaar op then deelOpHem else 0

/-- Overlijdt de weduwe, dan kan het kind de uitgestelde legitieme alsnog bij haar nalatenschap halen; eerder niet. -/
theorem art4_220_naOverlijden (b d : Dag) (n : Nat) (h : maandenLater b 6 < d) : art4_220_legitimaris .uitgesteldeLegitieme { begin' := b, voorwaarde82 := some .echtgenoot, langstlevende := { overleden := some d } } d n = n ∧
    art4_220_legitimaris .uitgesteldeLegitieme { begin' := b, voorwaarde82 := some .echtgenoot } d n = 0 ∧ art4_220_legitimaris .geld { begin' := b } d n = 0 := by simp [art4_220_legitimaris, Legitiemeopeisbaarheid.opeisbaar, Uitstelgerechtigde.uitstelMogelijk, h]

/-- Art. 4:221: moet deze vereffenaar rekening en uitdelingslijst neerleggen? Erfgenamen alleen als de kantonrechter dat bepaalt (lid 1); een benoemde niet als alle schulden die hem vóór het einde van de termijn van art. 4:218 lid 1 bekend werden ten volle zijn betaald (`allesVoldaan`), of hij is vrijgesteld, wat niet kan als een
schuldeiser bezwaar maakt (lid 2). -/
@[artikel "4:221" 1, artikel "4:221" 2]
def art4_221_neerleggen (doorRechterBenoemd kantonrechterBepaalt allesVoldaan vrijgesteld bezwaarSchuldeiser : Bool) : Bool :=
  if doorRechterBenoemd then !(allesVoldaan || (vrijgesteld && !bezwaarSchuldeiser)) else kantonrechterBepaalt

/-- Art. 4:221 lid 2: zijn alle schulden voldaan die tellen? Elke schuld met de dag waarop zij hem bekend werd en of zij is betaald; wat pas na de termijn van art. 4:218 lid 1 bekend werd, telt niet. -/
@[artikel "4:221" 2]
def art4_221_allesVoldaan (termijnTot : Dag) (schulden : List (Dag × Bool)) : Bool := schulden.all fun (bekend, betaald) => betaald || decide (termijnTot < bekend)

/-- Art. 4:221 lid 3: aan wie de rekening gaat als zij niet wordt neergelegd: aan hen die recht op het overschot hebben, op de wijze van een bewindvoerder, dus zo nodig aan de kantonrechter (art. 4:161 lid 2). `none`: zij wordt neergelegd. -/
@[artikel "4:221" 3]
def art4_221_rekeningAan (neergelegd : Bool) (gerechtigdenTotOverschot : String) (kanOpnemenEnBekend : Bool) : Option String := if neergelegd then none else some (rekeningAan (some gerechtigdenTotOverschot) kanOpnemenEnBekend)

/-- **Familie die zelf vereffent, kan het meestal zonder papierwinkel; een benoemde vereffenaar als iedereen zijn geld heeft, of als de kantonrechter hem vrijstelt en geen schuldeiser protesteert.** Wie recht heeft op wat overblijft, krijgt dan toch rekening. -/
theorem art4_221_papier : art4_221_neerleggen false false false false false = false ∧ art4_221_neerleggen false true true true false = true ∧ art4_221_neerleggen true false false false false = true ∧ art4_221_neerleggen true false true false true = false ∧ art4_221_neerleggen true false false true true = true ∧
    art4_221_neerleggen true false false true false = false ∧ art4_221_allesVoldaan 100 [(90, true), (101, false)] = true ∧ art4_221_allesVoldaan 100 [(100, false)] = false ∧ art4_221_rekeningAan false "erfgenamen" true = some "erfgenamen" ∧ art4_221_rekeningAan false "erfgenamen" false = some "de kantonrechter" ∧
    art4_221_rekeningAan true "erfgenamen" true = none := by decide

/-! ## Tijdens en na de vereffening (art. 4:222–4:226) -/

/-- Art. 4:222: welke artikelen over de gemeenschap (Boek 3, titel 7) tijdens de vereffening gelden. Van art. 3:170 alleen lid 1, van art. 3:194 alleen lid 2. -/
@[artikel "4:222"]
def art4_222_geldt (artikelnummer lid : Nat) : Bool := [166, 167, 169].contains artikelnummer || (artikelnummer == 170 && lid == 1) || (artikelnummer == 194 && lid == 2)

/-- **Zolang er wordt vereffend, kan geen erfgenaam verdeling eisen**, maar wie opzettelijk iets achterhoudt, verliest zijn aandeel daarin toch: art. 3:178 geldt niet, art. 3:194 lid 2 wel. -/
theorem art4_222_achterhouden : art4_222_geldt 178 1 = false ∧ art4_222_geldt 194 2 = true ∧ art4_222_geldt 194 1 = false ∧ voorbeeldBoedel.verzwegenGoed .nalatenschap 6000 "A" true { naam := "A" } = 0 := by decide

/-- Een schuldeiser die tijdens de vereffening tegen de goederen optreedt (art. 4:223). -/
@[artikel "4:223" 1, artikel "4:223" 2, artikel "4:223" 3]
inductive Executiepoging where
  /-- Lid 1: hij kon het ook in een faillissement, zoals een pand- of hypotheekhouder; wie een retentierecht heeft pas nadat hij de vereffenaar een redelijke termijn stelde (art. 60 lid 3 van de Faillissementswet). -/
  | separatist
  | gewoneSchuldeiser
  /-- Lid 2: laten vaststellen dat hij een vordering of voorrang heeft. -/
  | vonnisVragen
  /-- Lid 2: een vonnis tegen de vereffenaar uitvoeren op eigen goederen van een geheel aansprakelijke erfgenaam; `wasPartij`: die was zelf partij in het geding. -/
  | opErfgenaam (geheelAansprakelijk wasPartij : Bool)
  deriving DecidableEq, Repr

/-- Art. 4:223 lid 1 en 2: kan het? Beslagen die er al lagen, kan de kantonrechter voor de vereffening opheffen (lid 3). -/
@[artikel "4:223" 1, artikel "4:223" 2]
def Executiepoging.kan : Executiepoging → Bool
  | .separatist | .vonnisVragen => true
  | .gewoneSchuldeiser => false
  | .opErfgenaam a p => a && p

/-- Art. 4:223 lid 3: kan de kantonrechter een beslag opheffen? Op verzoek van de vereffenaar, voor zover nodig voor de vereffening. -/
@[artikel "4:223" 3]
def art4_223_beslagOpheffen (verzoekVereffenaar nodig : Bool) : Bool := verzoekVereffenaar && nodig

/-- Art. 4:223 lid 1, tweede zin: wie de bevoegdheden van de rechter-commissaris uit de Faillissementswet uitoefent, voor de daar genoemde bepalingen: art. 58 lid 1, 59a lid 3 en 5 en 60 lid 3. Is er een rechter-commissaris benoemd, dan die, anders de kantonrechter. `none`: een andere bepaling, waarover art. 4:223 niets zegt. -/
@[artikel "4:223" 1]
def art4_223_rechter (faillissementswetArtikel : String) (lid : Nat) (rechterCommissarisBenoemd : Bool) : Option Vereffeningsrechter :=
  if [("58", 1), ("59a", 3), ("59a", 5), ("60", 3)].contains (faillissementswetArtikel, lid) then some (Vereffeningsbeslissing.gewoneTaak.rechter rechterCommissarisBenoemd) else none

/-- De bank die te lang wacht met veilen, krijgt van de kantonrechter te horen of zij meer tijd heeft. -/
theorem art4_223_termijn (b : Bool) : art4_223_rechter "58" 1 false = some .kantonrechter ∧ art4_223_rechter "60" 3 true = some .rechterCommissaris ∧ (art4_223_rechter "59a" 3 b).isSome = true ∧ (art4_223_rechter "59a" 5 b).isSome = true ∧ art4_223_rechter "57" 1 b = none := by cases b <;> decide

vereist Faillissementswet art "57" voor Executiepoging.kan omdat "art. 57 tot en met 60 gelden tijdens de vereffening, met de kantonrechter als er geen rechter-commissaris is"

/-- **De bank mag het huis veilen, de energieleverancier moet op de lijst wachten**, en ook een zuiver aanvaard hebbende zoon kan pas thuis een deurwaarder krijgen als hij zelf in de procedure zat. -/
theorem art4_223_bank : Executiepoging.separatist.kan = true ∧ Executiepoging.gewoneSchuldeiser.kan = false ∧ (Executiepoging.opErfgenaam true false).kan = false ∧ Executiepoging.vonnisVragen.kan = true ∧ art4_223_beslagOpheffen true false = false := by decide

/-- Art. 4:224: wat er van de goederen voor andere schuldeisers van een erfgenaam is: pas als de bekende schuldeisers van de nalatenschap volledig zijn voldaan. Die laatsten gaan onderling in de rangen van art. 4:7 lid 2. -/
@[artikel "4:224"]
def art4_224_opbrengst (b : Boedel) (priveschulden : List Nat) : List (List Nat) := verdeelOpbrengst b.goederen (b.rangen ++ [priveschulden])

/-- **Vaders schuldeisers gaan voor die van zijn zoon**, hoe groot de schulden van de zoon ook zijn. -/
theorem art4_224_vaderEerst : art4_224_opbrengst { goederen := 1000, schulden := [(.vanErflater, 1000), (.legaat, 1000)] } [500] = [[1000], [], [], [], [], [0], [0]] ∧ art4_224_opbrengst { goederen := 1200, schulden := [(.vanErflater, 1000)] } [500] = [[1000], [], [], [], [], [], [200]] := by decide +kernel

/-- Zolang de schulden van de nalatenschap de goederen opeten, krijgt de privéschuldeiser niets. -/
theorem art4_224_niets (b : Boedel) (p : List Nat) (h : b.goederen ≤ (b.rangen.map List.sum).sum) : ((art4_224_opbrengst b p).getLast?.getD []).sum = 0 := by
  have voeg (n : Nat) (gs : List (List Nat)) (q : List Nat) : (verdeelOpbrengst n (gs ++ [q])).getLast?.getD [] = verdeelGroep (n - (gs.map List.sum).sum) q := by
    induction gs generalizing n with
    | nil => simp [verdeelOpbrengst]
    | cons g gs ih =>
      have := ih (n - g.sum)
      have ne : verdeelOpbrengst (n - g.sum) (gs ++ [q]) ≠ [] := by cases gs <;> simp [verdeelOpbrengst]
      simp only [List.cons_append, verdeelOpbrengst, List.map_cons, List.sum_cons, List.getLast?_cons_of_ne_nil ne]
      rw [this, Nat.sub_sub]
  rw [art4_224_opbrengst, voeg, Nat.sub_eq_zero_of_le h]
  have := verdeelGroep_nietMeer 0 p
  omega

/-- Art. 4:225 lid 1: moet de vereffenaar erfgenamen opsporen? Als niet allen bekend zijn of dat onzeker is. -/
@[artikel "4:225" 1]
def art4_225_opsporen (alleErfgenamenBekend : Bool) : Bool := !alleErfgenamenBekend

/-- Art. 4:225 lid 1: spoort hij op de goede manier op? Door oproepingen in veel gelezen dagbladen of door andere doelmatige middelen. -/
@[artikel "4:225" 1]
def art4_225_goedOpgespoord (veelGelezenDagbladen anderDoelmatigMiddel : Bool) : Bool := veelGelezenDagbladen || anderDoelmatigMiddel

/-- Art. 4:225 lid 2: eindigt de vereffening voortijdig? Als zij begon omdat niemand beheerde, zodra alle erfgenamen het beheer aanvaarden en de kosten betalen. -/
@[artikel "4:225" 2]
def art4_225_eindigt (wegensOnbeheerd allenAanvaardenBeheer kostenVoldaan : Bool) : Bool := wegensOnbeheerd && allenAanvaardenBeheer && kostenVoldaan

/-- Wie het overschot krijgt (art. 4:226 lid 1 en 2). -/
@[artikel "4:226" 1, artikel "4:226" 2]
inductive Overschotontvanger where
  | erfgenamen
  | echtgenoot
  | staat
  /-- Eerst verdelen; daarna ieder zijn deel, en de Staat dat van wie onbekend is of niet meewerkte (`art4_226_lid2`). -/
  | naVerdeling
  deriving DecidableEq, Repr

/-- Wie de goederen in ontvangst wil nemen (art. 4:226 lid 1 en 2). -/
@[artikel "4:226" 1, artikel "4:226" 2]
inductive Bereidheid where
  | allen
  /-- Wie bereid is, is maar tot een deel van de nalatenschap gerechtigd. -/
  | deel
  /-- Er zijn geen erfgenamen, het is niet bekend of zij er zijn, of niemand van hen is bereid. -/
  | niemand
  deriving DecidableEq, Repr

/-- De stand aan het einde van de vereffening (art. 4:226 lid 1). -/
@[artikel "4:226" 1]
structure Overschotstand where
  /-- De vereffening is voltooid en met een overschot geëindigd; na een opheffing geldt art. 4:226 overeenkomstig (art. 4:209 lid 3). -/
  voltooidMetOverschotOfOpgeheven : Bool := true
  /-- De vereffenaar is door de rechter benoemd. Vereffenen de erfgenamen zelf, dan hebben zij de goederen al en valt er niets af te geven. -/
  doorRechterBenoemd : Bool := true
  erfgenamen : Bereidheid
  /-- Bij een verdeling volgens art. 4:13: of de echtgenoot, aan wie alles al toekomt (art. 4:13 lid 2), de goederen in ontvangst wil nemen. `none`: er is niet zo verdeeld. -/
  echtgenootBereid : Option Bool := none
  deriving DecidableEq, Repr

/-- Art. 4:226 lid 1 en 2: aan wie een benoemde vereffenaar de overgebleven goederen afgeeft. `none`: dit artikel legt geen afgifte op. Leeskeuze: bij een wettelijke verdeling telt alleen of de echtgenoot de goederen wil; weigert hij, dan de Staat. De tweede zin van lid 1 noemt alleen "de erfgenamen", maar de kinderen hebben
geen recht op de goederen, zodat het op hun bereidheid niet aankomt; de echtgenoot is zelf ook erfgenaam. -/
@[artikel "4:226" 1, artikel "4:226" 2, artikel "4:209" 3]
def art4_226_ontvanger (o : Overschotstand) : Option Overschotontvanger :=
  if !o.voltooidMetOverschotOfOpgeheven || !o.doorRechterBenoemd then none
  else some (match o.echtgenootBereid with
    | some b => if b then .echtgenoot else .staat
    | none => match o.erfgenamen with
      | .allen => .erfgenamen
      | .deel => .naVerdeling
      | .niemand => .staat)

/-- Een erfgenaam bij de verdeling van het overschot (art. 4:226 lid 2). -/
@[artikel "4:226" 2]
structure Overschoterfgenaam where
  naam : String
  toegedeeld : Nat
  bekend : Bool := true
  /-- Hij werkte aan de verdeling mee; dat hij daarna niet komt ophalen, is iets anders. -/
  werkteMee : Bool := true
  deriving DecidableEq, Repr

/-- Art. 4:226 lid 2: wie na de verdeling wat krijgt: ieder het zijne, en de Staat wat is toegedeeld aan wie onbekend is of naliet mee te werken. -/
@[artikel "4:226" 2]
def art4_226_lid2 (es : List Overschoterfgenaam) : List (String × Nat) := es.map fun e => (if e.bekend && e.werkteMee then e.naam else "Staat", e.toegedeeld)

/-- **Wil moeder de spullen en willen de kinderen niets, dan krijgt moeder alles**: na een wettelijke verdeling doet hun bereidheid er niet toe. Wil ook zij niet, dan gaat het naar de Staat. -/
theorem art4_226_moeder (b : Bereidheid) : art4_226_ontvanger { erfgenamen := b, echtgenootBereid := some true } = some .echtgenoot ∧ art4_226_ontvanger { erfgenamen := b, echtgenootBereid := some false } = some .staat ∧ art4_226_ontvanger { erfgenamen := b, doorRechterBenoemd := false } = none ∧
    art4_226_ontvanger { erfgenamen := b, voltooidMetOverschotOfOpgeheven := false } = none := ⟨rfl, rfl, rfl, rfl⟩

/-- Art. 4:226 lid 3: mag de Staat de goederen zo verkopen? Registergoederen alleen in het openbaar, tenzij de kantonrechter onderhands toestaat. -/
@[artikel "4:226" 3]
def art4_226_staatVerkoopt (g : Goed) (openbaar machtiging : Bool) : Bool := !g.registergoed || openbaar || machtiging

/-- Art. 4:226 lid 4: is het goed, of wat ervoor in de plaats kwam, op dag `op` aan de Staat vervallen? Als niemand het "binnen twintig jaren" na het openvallen heeft opgeëist; later opeisen helpt niet meer. -/
@[artikel "4:226" 4]
def art4_226_vervalt (opengevallen op : Dag) (opgeeistOp : Option Dag) : Bool := !opgeeistOp.any (· ≤ jarenLater opengevallen 20) && decide (jarenLater opengevallen 20 < op)

/-- **Een onbekende neef heeft twintig jaar om zich te melden.** Intussen mag de Staat de spullen al verkopen, een huis alleen in het openbaar of met machtiging van de kantonrechter; het recht van de neef gaat dan over op de opbrengst. -/
theorem art4_226_neef : let o := Datum.nr ⟨2006, 1, 1⟩
    art4_226_vervalt o (Datum.nr ⟨2026, 1, 1⟩) none = false ∧ art4_226_vervalt o (Datum.nr ⟨2026, 1, 2⟩) none = true ∧ art4_226_vervalt o (Datum.nr ⟨2028, 1, 1⟩) (some (Datum.nr ⟨2027, 1, 1⟩)) = true ∧ art4_226_vervalt o (Datum.nr ⟨2028, 1, 1⟩) (some (Datum.nr ⟨2026, 1, 1⟩)) = false ∧
    art4_226_ontvanger { erfgenamen := .deel } = some .naVerdeling ∧ art4_226_ontvanger { erfgenamen := .niemand } = some .staat ∧ art4_226_ontvanger { erfgenamen := .allen } = some .erfgenamen ∧
    art4_226_lid2 [⟨"Anna", 600, true, true⟩, ⟨"neef", 300, false, true⟩, ⟨"Bram", 300, true, false⟩] = [("Anna", 600), ("Staat", 300), ("Staat", 300)] ∧
    art4_226_staatVerkoopt voorbeeldGrond false false = false ∧ art4_226_staatVerkoopt voorbeeldGrond false true = true ∧ art4_226_staatVerkoopt voorbeeldGrond true false = true ∧ art4_226_staatVerkoopt voorbeeldFiets false false = true ∧
    art4_225_opsporen false = true ∧ art4_225_opsporen true = false ∧ art4_225_eindigt true true false = false ∧ art4_225_eindigt true true true = true ∧ art4_225_eindigt false true true = false := by decide +kernel

/-- **Zonder klaarblijkelijke benadeling, zonder verwerping of zonder verzoek vereffent de rechtbank niet voor de schuldeisers van een erfgenaam.** -/
theorem art4_205_alleDrie (a b : Bool) : art4_205_medeVoorSchuldeisers false a b = false ∧ art4_205_medeVoorSchuldeisers a false b = false ∧ art4_205_medeVoorSchuldeisers a b false = false := by cases a <;> cases b <;> decide

/-- Is er niets anders meer te verkopen, dan gaat ook het vermaakte schilderij weg. -/
theorem art4_215_laatsteGoed : ({ nodigVoorSchulden := true, opeisbaarDoorSchuldeiser := true } : Vereffeningsverkoop).correct = true := by decide

/-- **Tijdens de vereffening gelden van titel 7 precies deze regels**: redelijkheid, zaaksvervanging, gebruik, noodzakelijk beheer en de straf op verzwijgen; geen enkel ander artikel van 3:166 tot en met 3:200, dus niet het gezamenlijke beheer van art. 3:170 lid 2 of de regeling van art. 3:168. -/
theorem art4_222_precies : ((List.range 35).map (· + 166)).filter (fun a => art4_222_geldt a 1) = [166, 167, 169, 170] ∧ ((List.range 35).map (· + 166)).filter (fun a => art4_222_geldt a 2) = [166, 167, 169, 194] := by decide

/-- Een oproep op internet of via een erfgenamenonderzoeker mag ook, als dat maar werkt. -/
theorem art4_225_middelen : art4_225_goedOpgespoord true false = true ∧ art4_225_goedOpgespoord false true = true ∧ art4_225_goedOpgespoord false false = false := by decide

/-- Wat vader alleen had, valt altijd onder de vereffening. -/
theorem art4_204_alleenVanVader (v h : Bool) (p : Afwikkelingsprobleem) : Vereffeningsobject.alleenVanErflater.omvat v p h = true := rfl

/-- Zolang de benoeming niet vaststaat of is meegedeeld, is er geen vereffenaar. -/
theorem art4_206_nogNiet (op : Dag) : art4_206_inFunctie {} none op = false := rfl

/-- **Is er één kind dat zuiver aanvaardde, dan betaalt dat de kosten die de boedel niet dekt**, ook als de anderen beneficiair aanvaardden. -/
theorem art4_209_eenZuiver : art4_209_kosten 3000 500 [{ keuze := some .beneficiair }, { keuze := some .zuiver }] = (500, 2500) := by decide

/-- Een buitenstaander mag de boedelbeschrijving niet inzien. -/
theorem art4_211_buitenstaander (o e : Bool) : Inzagevrager.ander.inzage o e = false := by cases o <;> cases e <;> rfl

/-- Op de dag dat de lijst verbindend wordt, is er al verhaal. -/
theorem art4_220_eersteDag : ({ schuld := 100, soort := .vanErflater, nogInBoedel := 30, legaatUitgekeerd := 100, lijstVerbindend := 10, op := 10 } : LateSchuldeiser).verhaal = ⟨30, 0, 100⟩ := by decide +kernel

/-- Eén onbetaalde schuld is genoeg om de lijst toch te moeten neerleggen. -/
theorem art4_221_eenOnbetaald : art4_221_allesVoldaan 100 [(90, true), (90, false)] = false := by decide

end Wetgeving.BurgerlijkWetboek
