import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Verwantschap
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.UitersteWil

/-!
# Burgerlijk Wetboek Boek 4, titel 4, afdeling 2: wie een testament maakt en wie eruit krijgt (art. 4:55–4:62)

Bron: BWBR0002761, toestand 1 juli 2025.
<https://wetten.overheid.nl/BWBR0002761/2025-07-01>
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Wie kan testeren (art. 4:55) -/

/-- De staat van de erflater toen hij de beschikking maakte (art. 4:55 lid 3). -/
@[artikel "4:55" 1, artikel "4:55" 2, artikel "4:55" 3]
inductive Testeerder where
  | meerderjarig
  | minderjarig (geboren op : Datum)
  /-- Onder curatele; `toestemming`: van de kantonrechter (lid 2). `some b`: hij gaf haar, en aan de voorwaarden die hij eraan verbond is wel of niet voldaan; `some true` ook als hij er geen stelde. -/
  | onderCuratele (grond : Art1_378_Grond) (toestemming : Option Bool)
  deriving DecidableEq, Repr

/-- Art. 4:55: kan hij uiterste wilsbeschikkingen maken? -/
@[artikel "4:55" 1, artikel "4:55" 2]
def Testeerder.kan : Testeerder → Bool
  | .meerderjarig => true
  | .minderjarig g op => g.leeftijdBereikt op 16
  | .onderCuratele .toestand t => t == some true
  | .onderCuratele .drankOfDrugs _ => true

/-- **Een zestienjarige kan een testament maken, maar geen scooter kopen; een verslaafde onder curatele kan testeren zonder iemand te vragen.** Wie door dementie onder curatele staat, heeft de kantonrechter nodig, niet de curator, en moet zich aan diens voorwaarden houden. -/
theorem art4_55_zestien : (Testeerder.minderjarig ⟨2010, 6, 1⟩ ⟨2026, 6, 1⟩).kan = true ∧ (Testeerder.minderjarig ⟨2010, 6, 1⟩ ⟨2026, 5, 31⟩).kan = false ∧
    (Handelende.minderjarig .geen false []).bekwaam .overig = false ∧ (Testeerder.onderCuratele .drankOfDrugs none).kan = true ∧ (Testeerder.onderCuratele .toestand none).kan = false ∧
    (Testeerder.onderCuratele .toestand (some true)).kan = true ∧ (Testeerder.onderCuratele .toestand (some false)).kan = false ∧
    (Handelende.onderCuratele .drankOfDrugs (.gewoon .overig false) .geen).bekwaam .overig = false := by decide +kernel

/-- **Art. 4:55 gaat voor Boek 1** ("voor zover de wet niet anders bepaalt", art. 3:32 lid 1): dezelfde zestienjarige is onbekwaam voor een koop en bekwaam voor een testament, toestemming van de ouders helpt een vijftienjarige niet, en wie door dementie onder curatele staat, wordt met de toestemming van de
curator nog niet bekwaam om te testeren. -/
theorem art4_55_naastArt3_32 : (Handelende.minderjarig .geen false []).bekwaam .overig = false ∧ (Handelende.minderjarig .geen false []).bekwaam .overig (some (Testeerder.minderjarig ⟨2010, 6, 1⟩ ⟨2026, 6, 1⟩).kan) = true ∧
    (Handelende.minderjarig .bepaald false []).bekwaam .overig (some (Testeerder.minderjarig ⟨2010, 6, 1⟩ ⟨2026, 5, 31⟩).kan) = false ∧ (Handelende.minderjarig .bepaald false []).bekwaam .overig = true ∧
    (Handelende.onderCuratele .toestand .gewoon (.handeling true)).bekwaam .overig = true ∧ (Handelende.onderCuratele .toestand .gewoon (.handeling true)).bekwaam .overig (some (Testeerder.onderCuratele .toestand none).kan) = false := by decide +kernel

/-- Art. 4:55 lid 3: de staat bij het maken telt, niet die bij het overlijden: het gebrek van een te vroeg gemaakt testament, met het gevolg van art. 3:32 lid 2. -/
@[artikel "4:55" 3]
def Testeerder.geldigheid (bijMaken _bijOverlijden : Testeerder) : Geldigheid := if bijMaken.kan then .geldig else Gebrek.onbekwaamheid.gevolg .eenzijdigOngericht

/-- **Een testament van een vijftienjarige blijft nietig, ook als hij honderd wordt.** Latere curatele maakt een ouder testament niet ongeldig. -/
theorem art4_55_vijftien (later : Testeerder) : (Testeerder.minderjarig ⟨2010, 6, 1⟩ ⟨2025, 6, 2⟩).geldigheid later = .nietig ∧ Testeerder.meerderjarig.geldigheid (.onderCuratele .toestand none) = .geldig := by
  have h : (Testeerder.minderjarig ⟨2010, 6, 1⟩ ⟨2025, 6, 2⟩).kan = false := by decide +kernel
  exact ⟨by simp [Testeerder.geldigheid, h, Gebrek.gevolg], by decide⟩

/-! ## Wie moet bestaan (art. 4:56) -/

/-- Hoe een rechtspersoon vóór het openvallen ophield te bestaan en in een ander opging (art. 4:56 lid 1). -/
@[artikel "4:56" 1]
inductive Rechtsopvolging where
  | fusie (verkrijger : String)
  /-- `volgensBeschrijving`: wie de beschrijving bij de akte van splitsing aanwijst; `none` als dat er niet uit blijkt. `verkrijgers`: met de waarde van het vermogen dat elk kreeg. -/
  | splitsing (volgensBeschrijving : Option String) (verkrijgers : List (String × Nat))
  deriving DecidableEq, Repr

/-- Art. 4:56 lid 1: aan wie de making dan toekomt. Is bij een splitsing niet te bepalen wie, dan delen de verkrijgers naar de waarde van wat zij kregen (art. 2:334s lid 2; `splitsing_making` in `Samenhang/SplitsingEnOvergang.lean` bewijst dat `Splitsing.aandeelVan` dezelfde bedragen geeft). -/
@[artikel "4:56" 1]
def Rechtsopvolging.verdeling (making : Nat) : Rechtsopvolging → List (String × Nat)
  | .fusie v => [(v, making)]
  | .splitsing (some v) _ => [(v, making)]
  | .splitsing none vs => (vs.map (·.1)).zip (evenredig making (vs.map (·.2)))

/-- **Ging het asiel waaraan oma € 900 naliet op in twee stichtingen, dan beslist de beschrijving bij de splitsing, en anders delen zij** naar wat elk van het asiel kreeg. -/
theorem art4_56_asiel (vs : List (String × Nat)) : (Rechtsopvolging.fusie "Dierenhulp").verdeling 900 = [("Dierenhulp", 900)] ∧ (Rechtsopvolging.splitsing (some "Honden") vs).verdeling 900 = [("Honden", 900)] ∧
    (Rechtsopvolging.splitsing none [("Honden", 20), ("Katten", 10)]).verdeling 900 = [("Honden", 600), ("Katten", 300)] := ⟨rfl, rfl, by decide⟩

/-- Wie bevoordeeld is, en hoe het hem vergaan is (art. 4:56). `naEerste`, `inPlaatsVanTweede` en `verwachterVanOverschot` zijn voor wie bij het overlijden nog niet bestond; wie toen al leefde, valt onder `mens`, ook als hij pas na een ander aan de beurt komt. -/
@[artikel "4:56" 1, artikel "4:56" 2, artikel "4:56" 3, artikel "4:56" 4]
inductive Bevoordeelde where
  /-- Een mens: hij leeft of is verwekt bij het openvallen (art. 1:2 en 4:9). -/
  | mens (bestaan : Bestaan)
  /-- Een rechtspersoon; `opvolging`: ging hij op in een ander door fusie of splitsing, dan krijgt die de rechten. -/
  | rechtspersoon (bestaat : Bool) (opvolging : Option Rechtsopvolging)
  /-- Lid 2: hij krijgt het na de eerste bevoordeelde, als diens afstammeling. `eersteIsNaasteFamilie`: die eerste stamt af van een ouder van de erflater (een kind, broer, zus, nicht); `bestaatAlsdan`: de afstammeling bestaat op het moment van overgang. -/
  | naEerste (eersteIsNaasteFamilie bestaatAlsdan : Bool)
  /-- Lid 3: het testament wees een tweede aan die na de eerste komt, en hij treedt als diens afstammeling in de plaats. `tweedeIsNaasteFamilie`: die tweede stamt af van een ouder van de erflater; `tweedeOverleeftNiet`: die beleeft de overgang niet. -/
  | inPlaatsVanTweede (tweedeIsNaasteFamilie tweedeOverleeftNiet bestaatAlsdan : Bool)
  /-- Lid 4: een bloedverwant van de erflater die krijgt wat de eerste onverteerd laat. -/
  | verwachterVanOverschot (band : Verwantschap) (bestaatAlsdan : Bool)
  /-- Een ander die bij het openvallen nog niet bestond. -/
  | nogNietBestaand
  deriving DecidableEq, Repr

/-- Art. 4:56: kan een recht aan de making worden ontleend? De erfelijke graad van lid 4 is de zesde (art. 4:12 lid 3). -/
@[artikel "4:56" 1, artikel "4:56" 2, artikel "4:56" 3, artikel "4:56" 4]
def Bevoordeelde.kanKrijgen : Bevoordeelde → Bool
  | .mens b => art4_9_bestaat b
  | .rechtspersoon b o => b || o.isSome
  | .naEerste familie bestaat => familie && bestaat
  | .inPlaatsVanTweede familie overleeftNiet bestaat => familie && overleeftNiet && bestaat
  | .verwachterVanOverschot v bestaat => v.totEnMet 6 && bestaat
  | .nogNietBestaand => false

/-- **Een opgeheven stichting krijgt niets, een gefuseerde wel, via haar opvolger.** Een kleinkind dat nog geboren moet worden krijgt rechtstreeks niets, maar wel na zijn vader, als het dan bestaat. -/
theorem art4_56_stichting (o : Rechtsopvolging) : (Bevoordeelde.rechtspersoon false none).kanKrijgen = false ∧ (Bevoordeelde.rechtspersoon false (some o)).kanKrijgen = true ∧
    Bevoordeelde.nogNietBestaand.kanKrijgen = false ∧ (Bevoordeelde.naEerste true true).kanKrijgen = true ∧ (Bevoordeelde.naEerste true false).kanKrijgen = false := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **"Eerst voor mijn vriend, daarna voor zijn nog ongeboren kinderen" kan niet; "eerst voor mijn vriend, daarna voor mijn broer of diens kinderen" wel**, als de broer dan al dood is. Wat iemand onverteerd laat, kan naar een ongeboren bloedverwant tot en met de zesde graad. -/
theorem art4_56_vriend (b o : Bool) : (Bevoordeelde.naEerste false b).kanKrijgen = false ∧ (Bevoordeelde.inPlaatsVanTweede true true true).kanKrijgen = true ∧ (Bevoordeelde.inPlaatsVanTweede true false b).kanKrijgen = false ∧ (Bevoordeelde.inPlaatsVanTweede false o b).kanKrijgen = false ∧
    (Bevoordeelde.verwachterVanOverschot ⟨3, 3⟩ true).kanKrijgen = true ∧ (Bevoordeelde.verwachterVanOverschot ⟨3, 4⟩ true).kanKrijgen = false ∧ (Bevoordeelde.verwachterVanOverschot ⟨0, 2⟩ false).kanKrijgen = false := by
  cases b <;> cases o <;> decide

/-! ## Wie niet mag worden bevoordeeld (art. 4:57–4:61) -/

/-- De akte waarbij een notaris of getuige optrad (art. 4:61). -/
@[artikel "4:61"]
inductive Testamentakte where
  | uitersteWil
  /-- Een akte van bewaargeving van een onderhandse uiterste wil; `gesloten`: die is gesloten aangeboden, zodat hij de inhoud niet kent. -/
  | bewaargeving (gesloten : Bool)
  deriving DecidableEq, Repr

/-- Een beschikking uit dank voor bewezen diensten (art. 4:60 onder a). -/
@[artikel "4:60"]
inductive Dankbeschikking where
  | geen
  /-- Bij wijze van legaat; `passend`: met inachtneming van het vermogen van de erflater en van de diensten. -/
  | legaat (passend : Bool)
  | erfstelling
  deriving DecidableEq, Repr

/-- De positie waarin iemand door een uiterste wilsbeschikking wordt bevoordeeld. -/
@[artikel "4:57" 1, artikel "4:57" 2, artikel "4:58", artikel "4:59" 1, artikel "4:59" 2, artikel "4:61"]
inductive Vertrouwenspositie where
  /-- Art. 4:57 lid 1: voogd toen de beschikking werd gemaakt. -/
  | voogd
  /-- Art. 4:57 lid 2: gewezen voogd; de erflater stierf binnen een jaar na zijn meerderjarigheid en voordat de voogdijrekening was afgelegd en gesloten. -/
  | gewezenVoogd (binnenJaar rekeningGesloten : Bool)
  /-- Art. 4:58: leermeester van een minderjarige met wie hij samenwoont. -/
  | leermeester (erflaterMinderjarig samenwonend : Bool)
  /-- Art. 4:59 lid 1: zorgverlener of geestelijk verzorger bij de ziekte waaraan de erflater overleed; de beschikking is tijdens die behandeling of bijstand gemaakt. -/
  | zorgverlener (laatsteZiekte tijdensBehandeling : Bool)
  /-- Art. 4:59 lid 2: exploitant, leiding of werknemer van een instelling voor ouderen of geestelijk gestoorden, en de beschikking is tijdens het verblijf gemaakt. -/
  | instelling (tijdensVerblijf : Bool)
  /-- Art. 4:61: de notaris of andere persoon die deze akte verleed, of een getuige daarbij. -/
  | notarisOfGetuige (akte : Testamentakte)
  | geen
  deriving DecidableEq, Repr

/-- Zijn familieband met de erflater. -/
@[artikel "4:57" 3, artikel "4:60"]
structure BandMetErflater where
  echtgenoot : Bool := false
  bloedverwant : Option Verwantschap := none
  aanverwant : Option Verwantschap := none
  deriving DecidableEq, Repr

/-- Art. 4:57 lid 3: is hij bloedverwant van de erflater in de opgaande lijn? Gezien vanaf de erflater: alleen omhoog. -/
@[artikel "4:57" 3]
def BandMetErflater.opgaand (b : BandMetErflater) : Bool := b.bloedverwant.any fun v => v.rechteLijn && v.omlaag == 0

/-- Art. 4:60 onder b: echtgenoot, of bloed- of aanverwant tot (en met) de vierde graad. -/
@[artikel "4:60"]
def BandMetErflater.vrijgesteld (b : BandMetErflater) : Bool := b.echtgenoot || b.bloedverwant.any (·.totEnMet 4) || b.aanverwant.any (·.totEnMet 4)

/-- Art. 4:57–4:61: mag hij door deze beschikking niet worden bevoordeeld? `dank`: de uitzondering voor een passend legaat voor bewezen diensten (art. 4:60 onder a). -/
@[artikel "4:57" 1, artikel "4:57" 2, artikel "4:57" 3, artikel "4:58", artikel "4:59" 1, artikel "4:59" 2, artikel "4:60", artikel "4:61"]
def Vertrouwenspositie.uitgesloten (p : Vertrouwenspositie) (b : BandMetErflater) (dank : Dankbeschikking := .geen) : Bool := match p with
  | .voogd => !b.opgaand
  | .gewezenVoogd binnenJaar gesloten => binnenJaar && !gesloten && !b.opgaand
  | .leermeester m s => m && s && dank != .legaat true && !b.vrijgesteld
  | .zorgverlener z t => z && t && dank != .legaat true && !b.vrijgesteld
  | .instelling t => t && dank != .legaat true && !b.vrijgesteld
  | .notarisOfGetuige akte => akte != .bewaargeving true
  | .geen => false

/-- **De huisarts kan geen erfgenaam worden door een testament van tijdens het ziekbed, een bescheiden legaat als dank mag wel.** Is de verzorger een nicht, dan mag alles. -/
theorem art4_59_huisarts : (Vertrouwenspositie.zorgverlener true true).uitgesloten {} .erfstelling = true ∧ (Vertrouwenspositie.zorgverlener true true).uitgesloten {} (.legaat true) = false ∧ (Vertrouwenspositie.zorgverlener true true).uitgesloten {} (.legaat false) = true ∧
    (Vertrouwenspositie.zorgverlener true true).uitgesloten { bloedverwant := some ⟨2, 2⟩ } = false ∧ (Vertrouwenspositie.zorgverlener true false).uitgesloten {} = false := by decide

/-- **Een getuige kan zelfs als echtgenoot niets krijgen uit het testament waar hij bij was**, en voor een voogd geldt de uitzondering alleen als hij (groot)ouder is, niet als hij een oom is: art. 4:60 noemt alleen "de twee voorgaande artikelen". -/
theorem art4_60_bereik (v : Dankbeschikking) : (Vertrouwenspositie.notarisOfGetuige .uitersteWil).uitgesloten { echtgenoot := true } v = true ∧ Vertrouwenspositie.voogd.uitgesloten { bloedverwant := some ⟨2, 1⟩ } v = true ∧
    Vertrouwenspositie.voogd.uitgesloten { bloedverwant := some ⟨2, 0⟩ } v = false := ⟨rfl, rfl, rfl⟩

/-- **De notaris die een dichte envelop in bewaring nam, wist niet wat erin stond en mag er iets uit krijgen**; was de envelop open, dan niet. -/
theorem art4_61_envelop (b : BandMetErflater) (v : Dankbeschikking) : (Vertrouwenspositie.notarisOfGetuige (.bewaargeving true)).uitgesloten b v = false ∧ (Vertrouwenspositie.notarisOfGetuige (.bewaargeving false)).uitgesloten b v = true := ⟨rfl, rfl⟩

/-- Een kleindochter telt niet als opgaande lijn, een grootvader wel. -/
theorem art4_57_opgaand : (BandMetErflater.opgaand { bloedverwant := some ⟨0, 2⟩ }) = false ∧ (BandMetErflater.opgaand { bloedverwant := some ⟨2, 0⟩ }) = true ∧
    (Vertrouwenspositie.gewezenVoogd true false).uitgesloten {} = true ∧ (Vertrouwenspositie.gewezenVoogd true true).uitgesloten {} = false := by decide

/-! ## Vernietigbaar, ook via een ander (art. 4:62) -/

/-- Via wie een uitgesloten persoon wordt bevoordeeld (art. 4:62 lid 2 en 3). -/
@[artikel "4:62" 2, artikel "4:62" 3]
inductive Tussenpersoon where
  /-- De uitgesloten persoon zelf. -/
  | zelf
  /-- Vader, moeder, afstammeling of echtgenoot van de uitgesloten persoon; `bewezen`: ook zonder het vermoeden staat vast dat hij ertussen is gezet. -/
  | naasteVanUitgeslotene (bewezen : Bool := false)
  /-- Een ander; `bewezen`: het is bewezen dat hij ertussen is gezet. -/
  | ander (bewezen : Bool)
  deriving DecidableEq, Repr

/-- Art. 4:62 lid 2 en 3: geldt hij als tussenbeidekomende persoon? Een naaste die zelf in rechte lijn verwant is aan of getrouwd was met de erflater, wordt daar niet voor gehouden. Dat neemt alleen de fictie van lid 3 weg: staat vast dat hij ertussen is gezet, dan geldt lid 2. -/
@[artikel "4:62" 2, artikel "4:62" 3]
def Tussenpersoon.geldtAlsUitgeslotene (eigenBand : BandMetErflater) : Tussenpersoon → Bool
  | .zelf => true
  | .naasteVanUitgeslotene bewezen => bewezen || !(eigenBand.echtgenoot || eigenBand.bloedverwant.any (·.rechteLijn))
  | .ander bewezen => bewezen

/-- Art. 4:62 lid 1–3: de geldigheid van de beschikking. -/
@[artikel "4:62" 1, artikel "4:62" 2]
def art4_62_geldigheid (uitgeslotenPositie : Bool) (t : Tussenpersoon) (eigenBand : BandMetErflater) : Geldigheid := if uitgeslotenPositie && t.geldtAlsUitgeslotene eigenBand then .vernietigbaar else .geldig

/-- **De echtgenote van de notaris mag ook niets krijgen, tenzij zij de dochter van de erflater is.** Maar als stroman voor haar man kan ook de dochter het geld niet aannemen. De beschikking is niet nietig: wie niets doet, laat haar staan. -/
theorem art4_62_echtgenote : let notaris := (Vertrouwenspositie.notarisOfGetuige .uitersteWil).uitgesloten { aanverwant := some ⟨0, 1⟩ }
    art4_62_geldigheid notaris .naasteVanUitgeslotene {} = .vernietigbaar ∧ art4_62_geldigheid notaris .naasteVanUitgeslotene { bloedverwant := some ⟨0, 1⟩ } = .geldig ∧
    art4_62_geldigheid notaris (.naasteVanUitgeslotene true) { bloedverwant := some ⟨0, 1⟩ } = .vernietigbaar ∧ art4_62_geldigheid true (.ander false) {} = .geldig ∧ art4_62_geldigheid true (.ander true) {} = .vernietigbaar := by decide

/-- **Is de vrouw van de huisarts de dochter van de patiënt, dan mag ook de huisarts zelf erven**: hij is als schoonzoon aanverwant in de eerste graad (art. 4:60 onder b). -/
theorem art4_60_schoonzoon : (Vertrouwenspositie.zorgverlener true true).uitgesloten { aanverwant := some ⟨0, 1⟩ } = false := by decide

/-- Art. 4:62 lid 1, tweede zin: hoeveel van de making wordt vernietigd: niet meer dan het nadeel van wie zich erop beroept. -/
@[artikel "4:62" 1]
def art4_62_vernietigd (making nadeel : Nat) : Nat := min making nadeel

/-- **Een zoon die zonder het testament € 50.000 had gekregen, haalt van een making van € 200.000 aan de verzorger er ook niet meer dan € 50.000 af.** -/
theorem art4_62_nadeel (m n : Nat) : art4_62_vernietigd m n ≤ n ∧ art4_62_vernietigd 200000 50000 = 50000 := ⟨Nat.min_le_right .., by decide⟩

/-- Hoe een begunstigde de vernietiging probeert te voorkomen (art. 4:62 lid 4 met art. 3:54). -/
@[artikel "4:62" 4]
structure Afwending where
  /-- Art. 3:54 lid 1: het voorstel van de begunstigde om de gevolgen te wijzigen. -/
  voorstel : Option Nadeelopheffing := none
  /-- Art. 3:54 lid 2: een van de partijen verlangt dat de rechter de gevolgen wijzigt in plaats van te vernietigen, en de rechter doet dat. -/
  wijzigingVerlangd : Bool := false
  rechterWijzigt : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:62 lid 4: kan de vernietiging worden voorkomen als de legataris iets terug moest doen? Net als bij misbruik van omstandigheden: door op tijd het nadeel op te heffen, of doordat de rechter op verlangen van een partij de gevolgen wijzigt (art. 3:54). -/
@[artikel "4:62" 4]
def art4_62_lid4_afwenden (heeftTegenprestatie : Bool) (a : Afwending) : Bool :=
  heeftTegenprestatie && (a.voorstel.any (·.heftOp) || (a.rechterWijzigt && Vernietigingsgevolg.gewijzigd.mogelijk { misbruikVanOmstandigheden := true, wijzigingVerlangd := a.wijzigingVerlangd }))

/-- **Alleen wie iets terugdoet, kan zijn legaat redden**; een gewoon legaat aan een uitgesloten persoon niet. Een voorstel dat te laat komt of het nadeel niet afdoende opheft, helpt niet, en de rechter wijzigt niet uit zichzelf. -/
theorem art4_62_lid4_tegenprestatie (a : Afwending) : art4_62_lid4_afwenden false a = false ∧ art4_62_lid4_afwenden true { voorstel := some ⟨true, true⟩ } = true ∧ art4_62_lid4_afwenden true {} = false ∧
    art4_62_lid4_afwenden true { voorstel := some ⟨false, true⟩ } = false ∧ art4_62_lid4_afwenden true { voorstel := some ⟨true, false⟩ } = false ∧ art4_62_lid4_afwenden true { rechterWijzigt := true } = false ∧ art4_62_lid4_afwenden true { wijzigingVerlangd := true, rechterWijzigt := true } = true := ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **De leraar bij wie een minderjarige inwoont en het verzorgingstehuis krijgen niets**, ook geen erfdeel uit dank; een passend legaat voor bewezen diensten mag, en familie tot en met de vierde graad ook. Een nicht in de vijfde graad telt niet meer als familie. -/
theorem art4_58_59_leraar : let nicht : BandMetErflater := { bloedverwant := some ⟨3, 2⟩ }; let neef : BandMetErflater := { bloedverwant := some ⟨2, 2⟩ }
    (Vertrouwenspositie.leermeester true true).uitgesloten {} = true ∧ (Vertrouwenspositie.leermeester true false).uitgesloten {} = false ∧ (Vertrouwenspositie.leermeester false true).uitgesloten {} = false ∧
    (Vertrouwenspositie.leermeester true true).uitgesloten {} (.legaat true) = false ∧ (Vertrouwenspositie.leermeester true true).uitgesloten {} .erfstelling = true ∧ (Vertrouwenspositie.leermeester true true).uitgesloten {} (.legaat false) = true ∧ (Vertrouwenspositie.leermeester true true).uitgesloten neef = false ∧
    (Vertrouwenspositie.instelling true).uitgesloten {} = true ∧ (Vertrouwenspositie.instelling false).uitgesloten {} = false ∧ (Vertrouwenspositie.instelling true).uitgesloten {} (.legaat true) = false ∧ (Vertrouwenspositie.instelling true).uitgesloten {} (.legaat false) = true ∧
    (Vertrouwenspositie.instelling true).uitgesloten neef = false ∧ (Vertrouwenspositie.instelling true).uitgesloten nicht = true ∧ (Vertrouwenspositie.instelling true).uitgesloten { aanverwant := some ⟨3, 2⟩ } = true ∧ Vertrouwenspositie.geen.uitgesloten {} = false := by decide

end Wetgeving.BurgerlijkWetboek
