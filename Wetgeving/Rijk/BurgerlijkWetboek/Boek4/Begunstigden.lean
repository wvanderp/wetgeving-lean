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
  /-- Onder curatele; `toestemming`: van de kantonrechter, die er voorwaarden aan kan verbinden (lid 2). -/
  | onderCuratele (grond : Art1_378_Grond) (toestemmingKantonrechter : Bool)
  deriving DecidableEq, Repr

/-- Art. 4:55: kan hij uiterste wilsbeschikkingen maken? -/
@[artikel "4:55" 1, artikel "4:55" 2]
def Testeerder.kan : Testeerder → Bool
  | .meerderjarig => true
  | .minderjarig g op => g.leeftijdBereikt op 16
  | .onderCuratele .toestand t => t
  | .onderCuratele .drankOfDrugs _ => true

/-- **Een zestienjarige kan een testament maken, maar geen scooter kopen; een verslaafde onder curatele kan testeren zonder iemand te vragen.** Wie door dementie onder curatele staat, heeft de kantonrechter nodig, niet de curator. -/
theorem art4_55_zestien : (Testeerder.minderjarig ⟨2010, 6, 1⟩ ⟨2026, 6, 1⟩).kan = true ∧ (Testeerder.minderjarig ⟨2010, 6, 1⟩ ⟨2026, 5, 31⟩).kan = false ∧
    (Handelende.minderjarig .geen false []).bekwaam .overig = false ∧ (Testeerder.onderCuratele .drankOfDrugs false).kan = true ∧ (Testeerder.onderCuratele .toestand false).kan = false ∧
    (Handelende.onderCuratele .drankOfDrugs .gewoon .geen).bekwaam .overig = false := by decide +kernel

/-- Art. 4:55 lid 3: de staat bij het maken telt: het gebrek van een te vroeg gemaakt testament, met het gevolg van art. 3:32 lid 2. -/
@[artikel "4:55" 3]
def Testeerder.geldigheid (bijMaken : Testeerder) : Geldigheid := if bijMaken.kan then .geldig else Gebrek.onbekwaamheid.gevolg .eenzijdigOngericht

/-- **Een testament van een vijftienjarige blijft nietig, ook als hij honderd wordt.** Latere curatele maakt een ouder testament niet ongeldig. -/
theorem art4_55_vijftien : (Testeerder.minderjarig ⟨2010, 6, 1⟩ ⟨2025, 6, 2⟩).geldigheid = .nietig ∧ Testeerder.meerderjarig.geldigheid = .geldig := by decide +kernel

/-! ## Wie moet bestaan (art. 4:56) -/

/-- Wie bevoordeeld is, en hoe het hem vergaan is (art. 4:56). -/
@[artikel "4:56" 1, artikel "4:56" 2, artikel "4:56" 3, artikel "4:56" 4]
inductive Bevoordeelde where
  /-- Een mens: geboren of verwekt bij het openvallen (art. 1:2 en 4:9). -/
  | mens (geboren : Bool) (ongeboren : Option Vrucht)
  /-- Een rechtspersoon; `opvolger`: ging hij op in een ander door fusie of splitsing, dan krijgt die de rechten. -/
  | rechtspersoon (bestaat : Bool) (opvolger : Option String)
  /-- Lid 2 en 3: afstammelingen van een ouder van de erflater die staaksgewijs na een eerste bevoordeelde komen. -/
  | latereAfstammeling
  /-- Lid 4: een bloedverwant in de erfelijke graad die krijgt wat onverteerd is. -/
  | verwachterVanOverschot (inErfelijkeGraad : Bool)
  /-- Een ander die bij het openvallen nog niet bestond. -/
  | nogNietBestaand
  deriving DecidableEq, Repr

/-- Art. 4:56: kan een recht aan de making worden ontleend? -/
@[artikel "4:56" 1, artikel "4:56" 2, artikel "4:56" 3, artikel "4:56" 4]
def Bevoordeelde.kanKrijgen : Bevoordeelde → Bool
  | .mens g o => art4_9_bestaat g o
  | .rechtspersoon b o => b || o.isSome
  | .latereAfstammeling => true
  | .verwachterVanOverschot b => b
  | .nogNietBestaand => false

/-- **Een opgeheven stichting krijgt niets, een gefuseerde wel, via haar opvolger.** Aan kleinkinderen die nog geboren moeten worden kan alleen worden nagelaten na een ander die nu al bestaat. -/
theorem art4_56_stichting : (Bevoordeelde.rechtspersoon false none).kanKrijgen = false ∧ (Bevoordeelde.rechtspersoon false (some "opvolger")).kanKrijgen = true ∧
    Bevoordeelde.nogNietBestaand.kanKrijgen = false ∧ Bevoordeelde.latereAfstammeling.kanKrijgen = true ∧ (Bevoordeelde.verwachterVanOverschot false).kanKrijgen = false := by decide

/-! ## Wie niet mag worden bevoordeeld (art. 4:57–4:61) -/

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
  /-- Art. 4:61: de notaris of andere persoon die de akte verleed, of een getuige daarbij. -/
  | notarisOfGetuige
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

/-- Art. 4:57–4:61: mag hij door deze beschikking niet worden bevoordeeld? `passendeVergelding`: een legaat voor bewezen diensten, passend bij het vermogen en die diensten (art. 4:60 onder a). -/
@[artikel "4:57" 1, artikel "4:57" 2, artikel "4:57" 3, artikel "4:58", artikel "4:59" 1, artikel "4:59" 2, artikel "4:60", artikel "4:61"]
def Vertrouwenspositie.uitgesloten (p : Vertrouwenspositie) (b : BandMetErflater) (passendeVergelding : Bool) : Bool := match p with
  | .voogd => !b.opgaand
  | .gewezenVoogd binnenJaar gesloten => binnenJaar && !gesloten && !b.opgaand
  | .leermeester m s => m && s && !passendeVergelding && !b.vrijgesteld
  | .zorgverlener z t => z && t && !passendeVergelding && !b.vrijgesteld
  | .instelling t => t && !passendeVergelding && !b.vrijgesteld
  | .notarisOfGetuige => true
  | .geen => false

/-- **De huisarts kan geen erfgenaam worden door een testament van tijdens het ziekbed, een bescheiden legaat als dank mag wel.** Is de verzorger een nicht, dan mag alles. -/
theorem art4_59_huisarts : (Vertrouwenspositie.zorgverlener true true).uitgesloten {} false = true ∧ (Vertrouwenspositie.zorgverlener true true).uitgesloten {} true = false ∧
    (Vertrouwenspositie.zorgverlener true true).uitgesloten { bloedverwant := some ⟨2, 2⟩ } false = false ∧ (Vertrouwenspositie.zorgverlener true false).uitgesloten {} false = false := by decide

/-- **Een getuige kan zelfs als echtgenoot niets krijgen uit het testament waar hij bij was**, en voor een voogd geldt de uitzondering alleen als hij (groot)ouder is, niet als hij een oom is: art. 4:60 noemt alleen "de twee voorgaande artikelen". -/
theorem art4_60_bereik (v : Bool) : Vertrouwenspositie.notarisOfGetuige.uitgesloten { echtgenoot := true } v = true ∧ Vertrouwenspositie.voogd.uitgesloten { bloedverwant := some ⟨2, 1⟩ } v = true ∧
    Vertrouwenspositie.voogd.uitgesloten { bloedverwant := some ⟨2, 0⟩ } v = false := by cases v <;> decide

/-- Een kleindochter telt niet als opgaande lijn, een grootvader wel. -/
theorem art4_57_opgaand : (BandMetErflater.opgaand { bloedverwant := some ⟨0, 2⟩ }) = false ∧ (BandMetErflater.opgaand { bloedverwant := some ⟨2, 0⟩ }) = true ∧
    (Vertrouwenspositie.gewezenVoogd true false).uitgesloten {} false = true ∧ (Vertrouwenspositie.gewezenVoogd true true).uitgesloten {} false = false := by decide

/-! ## Vernietigbaar, ook via een ander (art. 4:62) -/

/-- Via wie een uitgesloten persoon wordt bevoordeeld (art. 4:62 lid 2 en 3). -/
@[artikel "4:62" 2, artikel "4:62" 3]
inductive Tussenpersoon where
  /-- De uitgesloten persoon zelf. -/
  | zelf
  /-- Vader, moeder, afstammeling of echtgenoot van de uitgesloten persoon. -/
  | naasteVanUitgeslotene
  /-- Een ander; `bewezen`: het is bewezen dat hij ertussen is gezet. -/
  | ander (bewezen : Bool)
  deriving DecidableEq, Repr

/-- Art. 4:62 lid 2 en 3: geldt hij als tussenbeidekomende persoon? Een naaste die zelf in rechte lijn verwant is aan of getrouwd was met de erflater, wordt daar niet voor gehouden. -/
@[artikel "4:62" 2, artikel "4:62" 3]
def Tussenpersoon.geldtAlsUitgeslotene (eigenBand : BandMetErflater) : Tussenpersoon → Bool
  | .zelf => true
  | .naasteVanUitgeslotene => !(eigenBand.echtgenoot || eigenBand.bloedverwant.any (·.rechteLijn))
  | .ander bewezen => bewezen

/-- Art. 4:62 lid 1–3: de geldigheid van de beschikking. -/
@[artikel "4:62" 1, artikel "4:62" 2]
def art4_62_geldigheid (uitgeslotenPositie : Bool) (t : Tussenpersoon) (eigenBand : BandMetErflater) : Geldigheid := if uitgeslotenPositie && t.geldtAlsUitgeslotene eigenBand then .vernietigbaar else .geldig

/-- **De echtgenote van de huisarts mag ook niets krijgen, tenzij zij de dochter van de patiënt is.** De beschikking is niet nietig: wie niets doet, laat haar staan. -/
theorem art4_62_echtgenote : art4_62_geldigheid ((Vertrouwenspositie.zorgverlener true true).uitgesloten {} false) .naasteVanUitgeslotene {} = .vernietigbaar ∧
    art4_62_geldigheid ((Vertrouwenspositie.zorgverlener true true).uitgesloten {} false) .naasteVanUitgeslotene { bloedverwant := some ⟨0, 1⟩ } = .geldig ∧
    art4_62_geldigheid true (.ander false) {} = .geldig := by decide

/-- Art. 4:62 lid 1, tweede zin: hoeveel van de making wordt vernietigd: niet meer dan het nadeel van wie zich erop beroept. -/
@[artikel "4:62" 1]
def art4_62_vernietigd (making nadeel : Nat) : Nat := min making nadeel

/-- **Een zoon die zonder het testament € 50.000 had gekregen, haalt van een making van € 200.000 aan de verzorger er ook niet meer dan € 50.000 af.** -/
theorem art4_62_nadeel (m n : Nat) : art4_62_vernietigd m n ≤ n ∧ art4_62_vernietigd 200000 50000 = 50000 := ⟨Nat.min_le_right .., by decide⟩

/-- Art. 4:62 lid 4: kan de vernietiging worden voorkomen als de legataris iets terug moest doen? Net als bij misbruik van omstandigheden: door het nadeel op te heffen, of doordat de rechter het legaat wijzigt (art. 3:54). -/
@[artikel "4:62" 4]
def art4_62_lid4_afwenden (heeftTegenprestatie nadeelOpgeheven rechterWijzigt : Bool) : Bool := heeftTegenprestatie && (nadeelOpgeheven || rechterWijzigt)

/-- **Alleen wie iets terugdoet, kan zijn legaat redden**; een gewoon legaat aan een uitgesloten persoon niet. -/
theorem art4_62_lid4_tegenprestatie (n r : Bool) : art4_62_lid4_afwenden false n r = false ∧ art4_62_lid4_afwenden true true r = true ∧ art4_62_lid4_afwenden true false false = false := by cases n <;> cases r <;> decide

end Wetgeving.BurgerlijkWetboek
