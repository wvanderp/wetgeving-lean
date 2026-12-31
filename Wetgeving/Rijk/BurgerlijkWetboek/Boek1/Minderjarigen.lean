import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Minderjarigheid
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Verwantschap

/-!
# Burgerlijk Wetboek Boek 1, titel 13: minderjarigen en de raad voor de kinderbescherming (art. 1:234–1:244)

Bron: BWBR0002656, toestand 5 juli 2025 (`BWBR0002656_2025-07-05_0.xml`).
<https://wetten.overheid.nl/BWBR0002656/2025-07-05>

Art. 1:233 staat in `Minderjarigheid.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Handelingsbekwaamheid en handlichting (art. 1:234–1:237) -/

/-- Een handeling waarvan de bekwaamheid ter discussie staat. -/
@[artikel "1:234" 1, artikel "1:235" 3]
inductive Handelingssoort where
  /-- Inkomsten ontvangen en erover beschikken. -/
  | inkomsten
  | verhuurOfVerpachting
  | deelnameVennootschap
  | beroepOfBedrijf
  /-- Erover beschikken, zoals verkopen of bezwaren. Verkrijgen valt hier niet onder. -/
  | registergoedEffectOfHypothecaireVordering
  | overig
  deriving DecidableEq, Repr

/-- Art. 1:235 lid 3: waarvoor handlichting kan worden gegeven. -/
@[artikel "1:235" 3]
def Handelingssoort.handlichtingMogelijk : Handelingssoort → Bool
  | .inkomsten | .verhuurOfVerpachting | .deelnameVennootschap | .beroepOfBedrijf => true
  | .registergoedEffectOfHypothecaireVordering | .overig => false

/-- Lid 3: valt de handeling onder een verkregen handlichting? De rechter kan niet meer geven dan het lid toelaat. -/
@[artikel "1:235" 3]
def Handelingssoort.onderHandlichting (soort : Handelingssoort) (handlichting : List Handelingssoort) : Bool :=
  soort.handlichtingMogelijk && handlichting.contains soort

/-- De toestemming van de wettelijke vertegenwoordiger. -/
@[artikel "1:234" 1, artikel "1:234" 2, artikel "1:234" 3]
inductive Vertegenwoordigerstoestemming where
  | geen
  /-- Voor deze handeling of voor een bepaald doel waar zij onder valt. -/
  | bepaald
  /-- "Doe maar wat je wilt": lid 2 staat dat niet toe. -/
  | algemeen
  /-- Hij heeft haar uitdrukkelijk geweigerd. -/
  | geweigerd
  deriving DecidableEq, Repr

/-- Art. 1:234 en 1:235: is een minderjarige bekwaam voor deze handeling? `gebruikelijk` is lid 3: in het maatschappelijk verkeer doen minderjarigen van zijn leeftijd dit zelfstandig. `wetAnders`: "voor zover de
wet niet anders bepaalt"; `some true` als een andere regel hem bekwaam maakt (zoals art. 7:612 lid 1 voor de arbeidsovereenkomst vanaf zestien jaar), `some false` als die hem onbekwaam maakt. -/
@[artikel "1:234" 1, artikel "1:234" 2, artikel "1:234" 3, artikel "1:235" 3, artikel "1:235" 4]
def art1_234_bekwaam (soort : Handelingssoort) (toestemming : Vertegenwoordigerstoestemming) (gebruikelijk : Bool) (handlichting : List Handelingssoort := []) (wetAnders : Option Bool := none) : Bool :=
  wetAnders.getD (toestemming == .bepaald || gebruikelijk || soort.onderHandlichting handlichting)

/-- **Een algemene toestemming is hetzelfde als geen toestemming.** -/
theorem art1_234_algemeen (s : Handelingssoort) (g : Bool) (h : List Handelingssoort) (w : Option Bool) : art1_234_bekwaam s .algemeen g h w = art1_234_bekwaam s .geen g h w := rfl

/-- **Een andere wet kan een minderjarige bekwaam maken zonder toestemming, en onbekwaam ondanks toestemming.** De wet kan naar twee kanten "anders" bepalen. -/
theorem art1_234_lid1_wetAnders (s : Handelingssoort) (t : Vertegenwoordigerstoestemming) (g b : Bool) (h : List Handelingssoort) : art1_234_bekwaam s t g h (some b) = b := rfl

/-- **Wat kinderen van zijn leeftijd gewoonlijk zelf doen, kan hij ook als zijn ouder het had verboden.** Gekozen lezing van "verondersteld te zijn verleend" (lid 3): de wederpartij hoeft niet te rekenen met een
weigering. Andere lezing: de weigering weerlegt de veronderstelling. -/
theorem art1_234_lid3_weigering (s : Handelingssoort) : art1_234_bekwaam s .geweigerd true = true ∧ art1_234_bekwaam s .geweigerd false = false := by
  cases s <;> decide

/-- **Handlichting maakt nooit bekwaam om een huis of effecten te verkopen**, ook als de rechter dat in zijn beschikking zou zetten. Met toestemming van de ouders kan het wel. -/
theorem art1_235_registergoed (h : List Handelingssoort) :
    art1_234_bekwaam .registergoedEffectOfHypothecaireVordering .geen false h = false ∧
      art1_234_bekwaam .registergoedEffectOfHypothecaireVordering .bepaald false h = true := by simp [art1_234_bekwaam, Handelingssoort.onderHandlichting, Handelingssoort.handlichtingMogelijk]

/-- **Wie handlichting heeft voor een bedrijf, kan daarvoor zelf een pand kopen, maar het niet zelf verkopen.** De slotzin van lid 3 noemt alleen "het beschikken over registergoederen". De koop valt hier onder het
uitoefenen van het bedrijf. -/
theorem art1_235_lid3_kopen : art1_234_bekwaam .beroepOfBedrijf .geen false [.beroepOfBedrijf] = true ∧
    art1_234_bekwaam .registergoedEffectOfHypothecaireVordering .geen false [.beroepOfBedrijf] = false := by decide

/-- Hoe een ouder over de handlichting of de intrekking ervan denkt. -/
@[artikel "1:235" 2, artikel "1:236" 2]
structure Gezagsstandpunt where
  /-- Hij oefent het gezag over de minderjarige uit. Wie het gezag met een ouder deelt zonder ouder te zijn, telt mee (art. 1:245 lid 5). -/
  gezag : Bool
  tegen : Bool
  deriving DecidableEq, Repr

/-- Art. 1:235 lid 2 en 1:236 lid 2, met art. 1:253a lid 1: staat het standpunt van de ouders met gezag eraan in de weg? Een ouder zonder gezag telt niet mee. Alleen als de een voor is en de ander tegen, is er een
geschil dat de rechter kan beslissen; `geschilBeslistVoor`: hij besliste tegen het verzet. -/
@[artikel "1:235" 2, artikel "1:236" 2]
def verzetHoudtTegen (ouders : List Gezagsstandpunt) (geschilBeslistVoor : Bool) : Bool :=
  let metGezag := ouders.filter (·.gezag)
  metGezag.any (·.tegen) && !(metGezag.any (!·.tegen) && geschilBeslistVoor)

/-- Een verzoek om handlichting. -/
@[artikel "1:235" 1, artikel "1:235" 2]
structure Handlichtingsverzoek where
  geboren : Datum
  /-- De dag waarop de minderjarige haar zelf verzoekt. -/
  verzoek : Datum
  ouders : List Gezagsstandpunt := []
  /-- Bij onenigheid tussen de ouders besliste de rechter naar art. 1:253a lid 1 tegen het verzet. -/
  geschilBeslistVoorKind : Bool := false
  /-- Art. 1:253ha. -/
  meerderjarigVerklaard : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:235 lid 1 en 2: kan de kantonrechter op deze dag handlichting verlenen? "Wanneer de minderjarige de leeftijd van zestien jaren heeft bereikt", op zijn verzoek, niet tegen de wil van de ouders met gezag. Een voogd
heeft geen veto: lid 2 noemt alleen ouders. -/
@[artikel "1:235" 1, artikel "1:235" 2]
def Handlichtingsverzoek.magVerlenen (h : Handlichtingsverzoek) (op : Datum) : Bool :=
  decide (h.verzoek.nr ≤ op.nr) && h.geboren.leeftijdBereikt op 16 && art1_233_minderjarig h.geboren op h.meerderjarigVerklaard && !verzetHoudtTegen h.ouders h.geschilBeslistVoorKind

/-- **Handlichting kan van de zestiende tot de achttiende verjaardag, en dan telt de dag van de beslissing.** Wie haar op zijn vijftiende vraagt, kan haar na zijn verjaardag krijgen; wie haar een dag voor zijn achttiende
vraagt, is bij de beslissing al meerderjarig. -/
theorem art1_235_leeftijd :
    let verzoek (d : Datum) : Handlichtingsverzoek := { geboren := ⟨2010, 12, 25⟩, verzoek := d }
    (verzoek ⟨2026, 12, 24⟩).magVerlenen ⟨2026, 12, 24⟩ = false ∧ (verzoek ⟨2026, 12, 24⟩).magVerlenen ⟨2026, 12, 25⟩ = true ∧
    (verzoek ⟨2028, 12, 24⟩).magVerlenen ⟨2028, 12, 24⟩ = true ∧ (verzoek ⟨2028, 12, 24⟩).magVerlenen ⟨2028, 12, 25⟩ = false ∧
    (verzoek ⟨2027, 6, 1⟩).magVerlenen ⟨2027, 5, 31⟩ = false ∧
    { verzoek ⟨2027, 6, 1⟩ with meerderjarigVerklaard := true }.magVerlenen ⟨2027, 7, 1⟩ = false := by decide +kernel

/-- **Zijn alle ouders met gezag tegen, dan kan de rechter hun verzet niet opzijzetten; zijn zij het oneens, dan wel.** Een ouder zonder gezag kan niets tegenhouden. -/
theorem art1_235_lid2_verzet (geschil : Bool) :
    verzetHoudtTegen [⟨true, true⟩] geschil = true ∧ verzetHoudtTegen [⟨true, true⟩, ⟨true, true⟩] geschil = true ∧ verzetHoudtTegen [⟨true, true⟩, ⟨false, false⟩] geschil = true ∧
    verzetHoudtTegen [⟨true, true⟩, ⟨true, false⟩] geschil = !geschil ∧ verzetHoudtTegen [⟨true, false⟩, ⟨false, true⟩] geschil = false := by cases geschil <;> decide

/-- Art. 1:235 lid 4: over de handlichting zelf en over handelingen waartoe hij door haar bekwaam is, kan hij zelf procederen. Zijn woonplaats voor die handelingen: `art1_235_lid4_woonplaats` in
`GezagKoppelingen.lean`. -/
@[artikel "1:235" 4]
def art1_235_lid4_zelfProcederen (overHandlichtingZelf : Bool) (soort : Handelingssoort) (handlichting : List Handelingssoort) : Bool :=
  overHandlichtingZelf || soort.onderHandlichting handlichting

/-- **Over zijn eigen bedrijf procedeert een minderjarige met handlichting zelf, over de rest niet.** Over de handlichting zelf mag hij altijd procederen. -/
theorem art1_235_lid4_alleenHandlichting (s : Handelingssoort) (h : List Handelingssoort) : art1_235_lid4_zelfProcederen true s h = true ∧
    art1_235_lid4_zelfProcederen false .beroepOfBedrijf [.beroepOfBedrijf] = true ∧ art1_235_lid4_zelfProcederen false .overig h = false ∧ art1_235_lid4_zelfProcederen false s [] = false := by
  refine ⟨rfl, by decide, rfl, ?_⟩; cases s <;> decide

/-- Wie om intrekking van de handlichting vraagt. -/
@[artikel "1:236" 2]
inductive Intrekkingsverzoeker where
  /-- `gezag`: de ouder die vraagt, oefent het gezag uit; `andere`: het standpunt van de andere ouder, als die er is. -/
  | ouder (gezag : Bool) (andere : List Gezagsstandpunt) (geschilBeslistVoorIntrekking : Bool)
  | voogd
  | ander
  deriving DecidableEq, Repr

/-- Art. 1:236 lid 2: "op verzoek van een van de ouders", voor zover die het gezag uitoefent en met inachtneming van art. 1:253a lid 1, of van de voogd. Is de andere ouder met gezag tegen, dan is er een geschil dat de rechter
eerst beslist. -/
@[artikel "1:236" 2]
def Intrekkingsverzoeker.kan : Intrekkingsverzoeker → Bool
  | .ouder gezag andere geschil => gezag && !verzetHoudtTegen (⟨gezag, false⟩ :: andere) geschil
  | .voogd => true
  | .ander => false

/-- Art. 1:236: intrekking bij misbruik of gegronde vrees daarvoor, op verzoek van een ouder met gezag of van de voogd. -/
@[artikel "1:236" 1, artikel "1:236" 2]
def art1_236_magIntrekken (misbruik gegrondeVrees : Bool) (door : Intrekkingsverzoeker) : Bool := (misbruik || gegrondeVrees) && door.kan

/-- **Eén ouder met gezag kan de handlichting laten intrekken, maar niet zomaar tegen de wil van de andere.** Een ouder zonder gezag kan het nooit, en zonder (vrees voor) misbruik kan niemand het. -/
theorem art1_236_wie (v : Intrekkingsverzoeker) :
    art1_236_magIntrekken false true (.ouder true [] false) = true ∧ art1_236_magIntrekken true false (.ouder true [⟨true, true⟩] false) = false ∧
    art1_236_magIntrekken true false (.ouder true [⟨true, true⟩] true) = true ∧ art1_236_magIntrekken true false (.ouder true [⟨false, true⟩] false) = true ∧
    art1_236_magIntrekken true true (.ouder false [] true) = false ∧ art1_236_magIntrekken true false .voogd = true ∧ art1_236_magIntrekken true true .ander = false ∧
    art1_236_magIntrekken false false v = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;> decide

/-- De bekendmaking van een verleende of ingetrokken handlichting. -/
@[artikel "1:237" 1, artikel "1:237" 2]
structure Handlichtingsbekendmaking where
  inStaatscourant : Bool := true
  /-- "Hoedanig": welke bevoegdheden zijn verleend. -/
  vermeldtHoedanig : Bool := true
  /-- "Tot welk einde". -/
  vermeldtDoel : Bool := true
  deriving DecidableEq, Repr

/-- Art. 1:237 lid 1 en lid 2, eerste zin: de bekendmaking "moet" in de Staatscourant, met nauwkeurige vermelding "hoedanig, en tot welk einde" de handlichting is verleend. -/
@[artikel "1:237" 1, artikel "1:237" 2]
def Handlichtingsbekendmaking.voldoet (b : Handlichtingsbekendmaking) : Bool := b.inStaatscourant && b.vermeldtHoedanig && b.vermeldtDoel

/-- **Alleen melden dát er handlichting is, is niet genoeg.** Uit de Staatscourant moet blijken welke bevoegdheden het kind heeft en waarvoor. -/
theorem art1_237_volledig (b : Handlichtingsbekendmaking) : b.voldoet = true ↔ b = {} := by
  obtain ⟨x, y, z⟩ := b; cases x <;> cases y <;> cases z <;> decide

/-- Art. 1:237 lid 2, tweede zin: vóór de bekendmaking werken handlichting en intrekking niet tegen een derde die er niet van wist. -/
@[artikel "1:237" 2]
def art1_237_werktTegenDerde (bekendgemaakt derdeWist : Bool) : Bool := bekendgemaakt || derdeWist

/-- **Een winkelier die niet weet dat de handlichting is ingetrokken, heeft daar voor de bekendmaking geen last van**; wie het wel wist, kan zich er niet op beroepen dat zij nog niet bekend was gemaakt. -/
theorem art1_237_onkundig (w : Bool) : art1_237_werktTegenDerde false w = w ∧ art1_237_werktTegenDerde true w = true := by cases w <;> decide

/-! ## De raad voor de kinderbescherming (art. 1:238–1:243) -/

/-- Art. 1:238 lid 2 en 3: de taken van de raad. Lid 1: er is één raad. -/
@[artikel "1:238" 1, artikel "1:238" 2, artikel "1:238" 3]
inductive Raadstaak where
  | ontwikkelingVolgen
  | samenwerkingBevorderen
  /-- Op verzoek of uit eigen beweging. -/
  | adviseren
  /-- Lid 2: opgedragen door een andere bepaling. -/
  | wettelijkOpgedragen
  deriving DecidableEq, Repr

/-- Art. 1:238 lid 2 tot en met 4: mag de raad dit namens de minister doen? "De wet bepaalt de taken en bevoegdheden"; de drie van lid 3 heeft hij "in ieder geval". Lid 4: zijn bemoeiingen laten de godsdienstige of
levensbeschouwelijke grondslag van de instellingen "onverlet". -/
@[artikel "1:238" 2, artikel "1:238" 3, artikel "1:238" 4]
def Raadstaak.magUitvoeren (t : Raadstaak) (wetDraagtOp tastGrondslagInstellingAan : Bool) : Bool :=
  (t != .wettelijkOpgedragen || wetDraagtOp) && !tastGrondslagInstellingAan

/-- **De raad kan zichzelf geen taken geven, en ook met een wettelijke taak de grondslag van een instelling niet aantasten.** Adviseren mag hij altijd uit zichzelf. -/
theorem art1_238_grenzen (t : Raadstaak) (w : Bool) : Raadstaak.wettelijkOpgedragen.magUitvoeren false false = false ∧ t.magUitvoeren w true = false ∧
    Raadstaak.adviseren.magUitvoeren w false = true := by cases t <;> cases w <;> decide

/-- Wat over de inrichting van de raad geregeld kan worden. -/
@[artikel "1:238" 5]
inductive Raadsinrichting where
  | zetel
  | organisatie
  | werkwijze (samenwerkingMetInstelling : Bool)
  deriving DecidableEq, Repr

/-- Art. 1:238 lid 5: wat een algemene maatregel van bestuur regelt: zetel, organisatie, en de werkwijze alleen "voor zover het de samenwerking met de gecertificeerde instelling" betreft. -/
@[artikel "1:238" 5]
def Raadsinrichting.bijAMvB : Raadsinrichting → Bool
  | .zetel | .organisatie => true
  | .werkwijze samenwerking => samenwerking

/-- **Hoe de raad een zaak onderzoekt, hoeft de regering niet te regelen; hoe hij met de instelling samenwerkt wel.** -/
theorem art1_238_lid5_werkwijze : (Raadsinrichting.werkwijze false).bijAMvB = false ∧ (Raadsinrichting.werkwijze true).bijAMvB = true := ⟨rfl, rfl⟩

/-- **Waar de raad zetelt en hoe hij is ingericht, regelt de regering in elk geval bij algemene maatregel van bestuur.** Alleen bij de werkwijze staat er een beperking bij. -/
@[artikel "1:238" 5]
theorem art1_238_lid5_zetelEnOrganisatie : Raadsinrichting.zetel.bijAMvB = true ∧ Raadsinrichting.organisatie.bijAMvB = true := ⟨rfl, rfl⟩

vereist Jeugdwet art "1.1" voor Raadsinrichting.bijAMvB omdat "art. 1:238 lid 5: de gecertificeerde instelling"

/-- Waar een minderjarige is of hoort. -/
@[artikel "1:239" 1, artikel "1:239" 2, artikel "1:239" 3, artikel "1:239" 4]
structure Kindverblijf where
  /-- Arrondissementen van zijn (laatste) woonplaats en werkelijk verblijf in Nederland. -/
  arrondissementen : List String
  nederlander : Bool
  deriving DecidableEq, Repr

/-- Art. 1:239 lid 1: de raad kan optreden voor ieder kind met (laatste) woonplaats of verblijf hier, en voor een Nederlands kind waar ook ter wereld. -/
@[artikel "1:239" 1]
def Kindverblijf.raadBevoegd (k : Kindverblijf) : Bool := !k.arrondissementen.isEmpty || k.nederlander

/-- Art. 1:239 lid 2 en 4: de arrondissementen waarvan de werkeenheden bevoegd zijn. Voor Nederlandse kinderen zonder band met een plaats in Nederland: Amsterdam. -/
@[artikel "1:239" 2, artikel "1:239" 4]
def Kindverblijf.bevoegdeWerkeenheden (k : Kindverblijf) : List String := if k.arrondissementen.isEmpty && k.nederlander then ["Amsterdam"] else k.arrondissementen

/-- Art. 1:239 lid 2–4: de werkeenheid die optreedt. Zijn er meer bevoegd, dan sluit de eerste die optreedt de andere uit. Wat een onbevoegde werkeenheid doet, verandert niets. -/
@[artikel "1:239" 2, artikel "1:239" 3, artikel "1:239" 4]
def Kindverblijf.werkeenheden (k : Kindverblijf) (treedtAlOp : Option String := none) : List String :=
  match treedtAlOp with
  | some a => if k.bevoegdeWerkeenheden.contains a then [a] else k.bevoegdeWerkeenheden
  | none => k.bevoegdeWerkeenheden

/-- **De raad is bevoegd precies als er een werkeenheid voor is**, ook als er al een optreedt. -/
theorem art1_239_sluit (k : Kindverblijf) (t : Option String) : k.raadBevoegd = !(k.werkeenheden t).isEmpty := by
  have h : k.raadBevoegd = !k.bevoegdeWerkeenheden.isEmpty := by
    obtain ⟨a, n⟩ := k
    cases a <;> cases n <;> rfl
  cases t with
  | none => exact h
  | some a =>
    simp only [Kindverblijf.werkeenheden]
    split
    · rename_i hc
      rw [h]
      cases hb : k.bevoegdeWerkeenheden with
      | nil => rw [hb] at hc; simp at hc
      | cons => rfl
    · exact h

/-- **Treedt Amsterdam eenmaal op voor een Nederlands kind in het buitenland, dan blijft Amsterdam bevoegd.** Is een kind aan twee arrondissementen verbonden, dan blijft alleen het eerste over dat optreedt. -/
theorem art1_239_lid3_eerste : ({ arrondissementen := [], nederlander := true } : Kindverblijf).werkeenheden (some "Amsterdam") = ["Amsterdam"] ∧
    ({ arrondissementen := ["Gelderland", "Rotterdam"], nederlander := false } : Kindverblijf).werkeenheden (some "Rotterdam") = ["Rotterdam"] := by decide

/-- Art. 1:239 lid 5: over welke zaken een klacht volgens de algemene maatregel van bestuur wordt behandeld: een aangelegenheid van kinderbescherming die bij de raad "in behandeling zijnde of geweest zijnde" is. -/
@[artikel "1:239" 5]
def art1_239_lid5_klachtOver (kinderbescherming inBehandeling inBehandelingGeweest : Bool) : Bool := kinderbescherming && (inBehandeling || inBehandelingGeweest)

/-- **Ook over een afgesloten zaak kan nog worden geklaagd.** -/
theorem art1_239_lid5_afgesloten : art1_239_lid5_klachtOver true false true = true ∧ art1_239_lid5_klachtOver true false false = false := ⟨rfl, rfl⟩

/-- Art. 1:240: mag iemand de raad inlichten zonder toestemming van wie het betreft? Wie door een wettelijk voorschrift, ambt of beroep moet zwijgen, "kan" dat als het "noodzakelijk kan worden geacht voor de uitoefening van de
taken van de raad". Het is een bevoegdheid, geen plicht. -/
@[artikel "1:240"]
def art1_240_magInlichten (geheimhoudingsplicht noodzakelijkVoorRaad : Bool) : Bool := !geheimhoudingsplicht || noodzakelijkVoorRaad

/-- **Een arts mag de raad inlichten zonder dat de ouders het goedvinden, maar alleen over wat de raad nodig heeft.** -/
theorem art1_240_arts (n : Bool) : art1_240_magInlichten true n = n ∧ art1_240_magInlichten false n = true := by cases n <;> decide

/-- De toestemming van de raad om een kind als pleegkind op te nemen. -/
@[artikel "1:241" 3]
structure Raadstoestemming where
  gegeven : Datum
  schriftelijk : Bool := true
  deriving DecidableEq, Repr

/-- Een kind dat bij anderen woont. -/
@[artikel "1:241" 3]
structure Pleegsituatie where
  geboren : Datum
  opgenomen : Datum
  /-- De verwantschap of aanverwantschap met de verzorger; `none`: geen. -/
  verwantschap : Option Verwantschap := none
  verzorgerIsOuderOfVoogd : Bool := false
  /-- Onder a: krachtens een andere wet houden anderen toezicht op de verzorging. -/
  anderToezicht : Bool := false
  /-- Onder b: een inrichting die krachtens een andere wet onder toezicht staat. -/
  inrichtingOnderToezicht : Bool := false
  voogdijRechtspersoon : Bool := false
  toestemming : Option Raadstoestemming := none
  deriving DecidableEq, Repr

/-- Art. 1:241 lid 3: het begrip pleegkind. Familie tot en met de derde graad valt erbuiten. -/
@[artikel "1:241" 3]
def Pleegsituatie.pleegkind (p : Pleegsituatie) : Bool :=
  !p.verzorgerIsOuderOfVoogd && !p.verwantschap.any (·.totEnMet 3) && !p.anderToezicht && !p.inrichtingOnderToezicht

/-- Art. 1:241 lid 3: is er een "voorafgaande schriftelijke toestemming" van de raad? Een toestemming op de dag van de opname zelf telt mee; uren kent deze regel niet. -/
@[artikel "1:241" 3]
def Pleegsituatie.toestemmingVooraf (p : Pleegsituatie) : Bool := p.toestemming.any fun t => t.schriftelijk && decide (t.gegeven.nr ≤ p.opgenomen.nr)

/-- Art. 1:241 lid 3: de grond voor voorlopige voogdij als een kind onder de zes maanden zonder voorafgaande schriftelijke toestemming van de raad als pleegkind is opgenomen, en niet onder voogdij van een rechtspersoon staat. -/
@[artikel "1:241" 3]
def Pleegsituatie.voorlopigeVoogdijMogelijk (p : Pleegsituatie) (op : Datum) : Bool :=
  p.pleegkind && decide (p.opgenomen.nr ≤ op.nr) && decide (op.nr < (p.geboren.plusMaanden 6).nr) && !p.voogdijRechtspersoon && !p.toestemmingVooraf

/-- **Een oudtante mag een baby zonder toestemming niet opnemen, een tante wel.** Een oudtante is verwant in de vierde graad, een tante in de derde. -/
theorem art1_241_familie :
    let p (v : Verwantschap) : Pleegsituatie := { geboren := ⟨2024, 1, 1⟩, opgenomen := ⟨2024, 1, 5⟩, verwantschap := some v }
    (p ⟨2, 1⟩).voorlopigeVoogdijMogelijk ⟨2024, 2, 9⟩ = false ∧ (p ⟨3, 1⟩).voorlopigeVoogdijMogelijk ⟨2024, 2, 9⟩ = true := by decide +kernel

/-- **Toestemming achteraf of alleen mondeling helpt niet**, en voor de opname valt er nog niets in te grijpen. -/
theorem art1_241_lid3_vooraf :
    let p (t : Option Raadstoestemming) : Pleegsituatie := { geboren := ⟨2024, 1, 1⟩, opgenomen := ⟨2024, 1, 5⟩, toestemming := t }
    (p none).voorlopigeVoogdijMogelijk ⟨2024, 1, 4⟩ = false ∧ (p none).voorlopigeVoogdijMogelijk ⟨2024, 1, 5⟩ = true ∧
    (p (some { gegeven := ⟨2024, 1, 4⟩ })).voorlopigeVoogdijMogelijk ⟨2024, 2, 9⟩ = false ∧ (p (some { gegeven := ⟨2024, 1, 12⟩ })).voorlopigeVoogdijMogelijk ⟨2024, 2, 9⟩ = true ∧
    (p (some { gegeven := ⟨2024, 1, 4⟩, schriftelijk := false })).voorlopigeVoogdijMogelijk ⟨2024, 2, 9⟩ = true := by decide +kernel

/-- **Toestemming op de dag van de opname is op tijd, een dag later niet meer.** -/
@[artikel "1:241" 3]
theorem art1_241_lid3_zelfdeDag :
    let p (d : Datum) : Pleegsituatie := { geboren := ⟨2024, 1, 1⟩, opgenomen := ⟨2024, 1, 5⟩, toestemming := some { gegeven := d } }
    (p ⟨2024, 1, 5⟩).toestemmingVooraf = true ∧ (p ⟨2024, 1, 6⟩).toestemmingVooraf = false := by decide +kernel

/-- Art. 1:241 lid 1: ontbreekt het gezag of wordt het niet uitgeoefend, dan verzoekt de raad de rechter erin te voorzien; dat is een plicht. -/
@[artikel "1:241" 1]
def art1_241_raadMoetVerzoeken (ondergezag gezagUitgeoefend : Bool) : Bool := !(ondergezag && gezagUitgeoefend)

/-- Lid 2 en 6: aan wie de voorlopige voogdij kan worden opgedragen: een gecertificeerde instelling of een aanvaarde rechtspersoon (art. 1:302 lid 2). -/
@[artikel "1:241" 2, artikel "1:241" 6]
inductive VoorlopigeVoogd where
  | gecertificeerdeInstelling
  | aanvaardeRechtspersoon
  deriving DecidableEq, Repr

/-- Lid 2: wie om de maatregel vraagt. -/
@[artikel "1:241" 2]
inductive VoorlopigeVoogdijverzoeker where
  | raad
  | openbaarMinisterie
  | ander
  deriving DecidableEq, Repr

/-- Lid 6: het kind waarvoor een aanvaarde rechtspersoon kan worden belast. -/
@[artikel "1:241" 6]
structure Asielkind where
  /-- Er is een aanvraag als bedoeld in art. 28 van de Vreemdelingenwet 2000 door of voor het kind ingediend. -/
  aanvraag : Bool := false
  /-- "En in verband daarmee in Nederland verblijft". -/
  verblijftDaarom : Bool := false
  /-- Het kind hoort tot een door de minister aangewezen categorie "andere minderjarigen". -/
  aangewezen : Bool := false
  deriving DecidableEq, Repr

/-- Lid 6: valt het kind onder dit lid? -/
@[artikel "1:241" 6]
def Asielkind.onderLid6 (k : Asielkind) : Bool := (k.aanvraag && k.verblijftDaarom) || k.aangewezen

/-- Lid 2, 3 en 6: wie de kinderrechter met de voorlopige voogdij kan belasten; een lege lijst betekent dat de maatregel niet kan. Nodig is een verzoek van de raad of het openbaar ministerie, en een van twee gronden: het is
"dringend en onverwijld noodzakelijk" om in de gezagsuitoefening te voorzien (lid 2), of het kind is zonder toestemming als pleegkind opgenomen (lid 3, `Pleegsituatie.voorlopigeVoogdijMogelijk`). Bij een kind van lid 6
"kan" hij ook de aanvaarde rechtspersoon belasten. -/
@[artikel "1:241" 2, artikel "1:241" 3, artikel "1:241" 6]
def art1_241_voorlopigeVoogd (verzoeker : VoorlopigeVoogdijverzoeker) (dringend pleegkindZonderToestemming : Bool) (kind : Asielkind := {}) : List VoorlopigeVoogd :=
  if verzoeker != .ander && (dringend || pleegkindZonderToestemming) then .gecertificeerdeInstelling :: (if kind.onderLid6 then [.aanvaardeRechtspersoon] else []) else []

/-- **Zonder verzoek van de raad of het openbaar ministerie komt er geen voorlopige voogd, hoe dringend het ook is; is een baby zonder toestemming opgenomen, dan hoeft het niet dringend te zijn.** -/
theorem art1_241_verzoekEnGrond (d p : Bool) (k : Asielkind) :
    art1_241_voorlopigeVoogd .ander d p k = [] ∧ art1_241_voorlopigeVoogd .raad false false k = [] ∧
    art1_241_voorlopigeVoogd .raad false true = [.gecertificeerdeInstelling] ∧ art1_241_voorlopigeVoogd .openbaarMinisterie true false = [.gecertificeerdeInstelling] := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- **Bij een asielkind heeft de kinderrechter de keus**: gekozen lezing van "in afwijking van het tweede lid kan", zodat een gecertificeerde instelling mogelijk blijft (art. 1:302 lid 2 zegt "uitsluitend"). Andere lezing: de aanvaarde
rechtspersoon komt in de plaats van de instelling. Voor een aanvraag zonder verblijf hier in verband daarmee geldt lid 6 niet. -/
theorem art1_241_lid6_keuze : art1_241_voorlopigeVoogd .raad true false { aanvraag := true, verblijftDaarom := true } = [.gecertificeerdeInstelling, .aanvaardeRechtspersoon] ∧
    art1_241_voorlopigeVoogd .raad true false { aangewezen := true } = [.gecertificeerdeInstelling, .aanvaardeRechtspersoon] ∧
    art1_241_voorlopigeVoogd .raad true false { aanvraag := true } = [.gecertificeerdeInstelling] := by decide

/-- Lid 4 (en art. 1:268 lid 5): de maatregel vervalt drie maanden na de dag van de beschikking, tenzij voor het einde daarvan om een voorziening in het gezag is verzocht. Daarna noemt lid 4 geen einde meer; `geeindigdOp`: de
eerste dag dat zij niet meer geldt doordat zij is ingetrokken (lid 5) of de verzochte voorziening ervoor in de plaats kwam. -/
@[artikel "1:241" 4, artikel "1:241" 5, artikel "1:268" 5]
def art1_241_lid4_geldt (beschikking op : Dag) (verzoekOp : Option Dag) (geeindigdOp : Option Dag := none) : Bool :=
  decide (beschikking ≤ op) && geeindigdOp.all (fun e => decide (op < e)) &&
    (decide (op ≤ Kalender.maandenLater beschikking 3) || verzoekOp.any fun v => decide (v ≤ Kalender.maandenLater beschikking 3))

/-- **De maatregel werkt vanaf de dag van de beschikking zelf**, en niet eerder. -/
@[artikel "1:241" 4]
theorem art1_241_lid4_eersteDag (b op : Dag) (v : Option Dag) (h : op < b) :
    art1_241_lid4_geldt (Datum.nr ⟨2024, 1, 9⟩) (Datum.nr ⟨2024, 1, 9⟩) none = true ∧ art1_241_lid4_geldt b op v = false :=
  ⟨by decide +kernel, by simp [art1_241_lid4_geldt, Nat.not_le.mpr h]⟩

/-- **Een ingetrokken maatregel geldt niet meer, ook niet binnen de drie maanden of na een tijdig verzoek.** -/
theorem art1_241_lid5_ingetrokken (b op e : Dag) (v : Option Dag) (h : e ≤ op) : art1_241_lid4_geldt b op v (some e) = false := by
  simp [art1_241_lid4_geldt, Nat.not_lt.mpr h]

/-- **Vanaf zes maanden kan de rechter niet meer ingrijpen alleen omdat toestemming voor de opname ontbrak.** Lid 3 kijkt naar de leeftijd op de dag van de maatregel. Is zij eerder getroffen, dan loopt zij gewoon door (lid 4), en is
het dringend nodig, dan kan het altijd nog volgens lid 2. -/
theorem art1_241_uitgezeten :
    let p : Pleegsituatie := { geboren := ⟨2023, 8, 9⟩, opgenomen := ⟨2023, 8, 10⟩ }
    p.voorlopigeVoogdijMogelijk ⟨2024, 2, 8⟩ = true ∧ p.voorlopigeVoogdijMogelijk ⟨2024, 2, 9⟩ = false ∧
      art1_241_lid4_geldt (Datum.nr ⟨2024, 1, 9⟩) (Datum.nr ⟨2024, 4, 9⟩) none = true ∧ art1_241_lid4_geldt (Datum.nr ⟨2024, 1, 9⟩) (Datum.nr ⟨2024, 4, 10⟩) none = false ∧
      art1_241_voorlopigeVoogd .raad true (p.voorlopigeVoogdijMogelijk ⟨2024, 2, 9⟩) = [.gecertificeerdeInstelling] := by decide +kernel

/-- Lid 5: wie de maatregel intrekt of wijzigt. -/
@[artikel "1:241" 5]
inductive Intrekkingsrechter where
  | kinderrechterDieHaarGaf
  | rechterVanHetVerzoek
  deriving DecidableEq, Repr

@[artikel "1:241" 5]
def art1_241_lid5_rechter (verzoekIngediend : Bool) : Intrekkingsrechter := if verzoekIngediend then .rechterVanHetVerzoek else .kinderrechterDieHaarGaf

/-- **Zodra om een definitieve voorziening is verzocht, gaat de kinderrechter die de maatregel gaf er niet meer over**, maar de rechter bij wie dat verzoek aanhangig is. -/
theorem art1_241_lid5_wie : art1_241_lid5_rechter false = .kinderrechterDieHaarGaf ∧ art1_241_lid5_rechter true = .rechterVanHetVerzoek := ⟨rfl, rfl⟩

/-- Lid 7: de raad kan onderzoek doen naar een kind dat duurzaam wordt verzorgd "bij anderen dan degenen die het ouderlijke gezag of de voogdij over hem uitoefenen", bij een redelijk vermoeden dat het in strijd met een wettelijk
voorschrift in dat gezin is opgenomen. Een ouder zonder gezag is ook zo'n ander. -/
@[artikel "1:241" 7]
def art1_241_lid7_onderzoek (duurzaamBijAnderenDanGezagsdragers redelijkVermoedenStrijd : Bool) : Bool := duurzaamBijAnderenDanGezagsdragers && redelijkVermoedenStrijd

/-- **De raad kan niet zomaar een pleeggezin onderzoeken**: er moet een redelijk vermoeden zijn dat het kind er in strijd met een wettelijk voorschrift is. Voor een logeerpartij geldt lid 7 niet. -/
theorem art1_241_lid7_vermoeden (d v : Bool) : art1_241_lid7_onderzoek d false = false ∧ art1_241_lid7_onderzoek false v = false ∧ art1_241_lid7_onderzoek true true = true := by cases d <;> cases v <;> decide

/-- Art. 1:242: de raad stelt zich op de hoogte van "alle gevallen, waarin maatregelen met betrekking tot het gezag over minderjarigen overwogen dienen te worden". Daartoe hoort elk geval waarin hij zelf een voorziening moet
verzoeken (art. 1:241 lid 1). -/
@[artikel "1:242"]
def art1_242_moetVolgen (onderGezag gezagUitgeoefend andereMaatregelTeOverwegen : Bool) : Bool := art1_241_raadMoetVerzoeken onderGezag gezagUitgeoefend || andereMaatregelTeOverwegen

/-- **De raad moet meer zaken volgen dan hij voor de rechter brengt.** Een kind onder gezag dat gewoon wordt uitgeoefend, volgt hij als een maatregel denkbaar is, maar art. 1:241 lid 1 verplicht hem dan tot niets. -/
theorem art1_242_ruimer (o u a : Bool) (h : art1_241_raadMoetVerzoeken o u = true) : art1_242_moetVolgen o u a = true ∧
    art1_242_moetVolgen true true true = true ∧ art1_241_raadMoetVerzoeken true true = false := by simp [art1_242_moetVolgen, h]; decide

/-- Een ouder die van het doden van de andere ouder wordt verdacht of daarvoor is veroordeeld. -/
@[artikel "1:242a"]
structure Dodingszaak where
  verdacht : Bool := false
  veroordeeld : Bool := false
  /-- De dag waarop de raad van de verdenking of veroordeling in kennis is gesteld. -/
  raadInKennis : Option Dag := none
  /-- De dag waarop het onderzoek naar contact of omgang klaar is. -/
  onderzoekKlaar : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 1:242a, eerste zin: de raad "stelt een onderzoek in" naar de wenselijkheid van contact of omgang, "zodra hij van de verdenking of veroordeling in kennis is gesteld". De dag waarop die plicht begint. -/
@[artikel "1:242a"]
def Dodingszaak.onderzoekVanaf (z : Dodingszaak) : Option Dag := if z.verdacht || z.veroordeeld then z.raadInKennis else none

/-- Art. 1:242a, tweede zin: wat de raad de kinderrechter vraagt. -/
@[artikel "1:242a"]
inductive Omgangsverzoek where
  | regeling
  /-- De duur van de verzochte ontzegging moet in het verzoek staan. -/
  | ontzegging (dagen : Option Nat)
  deriving DecidableEq, Repr

/-- Art. 1:242a, derde zin: een verzoek om ontzegging "vermeldt tevens de duur". -/
@[artikel "1:242a"]
def Omgangsverzoek.volledig : Omgangsverzoek → Bool
  | .regeling => true
  | .ontzegging d => d.isSome

/-- Art. 1:242a: heeft de raad aan zijn plicht voldaan? Na het onderzoek moet hij een regeling of een ontzegging verzoeken; niets doen kan niet. Zolang er niets te onderzoeken is of het onderzoek nog loopt, is er nog geen verzoek nodig. -/
@[artikel "1:242a"]
def Dodingszaak.verzoekVoldoet (z : Dodingszaak) (v : Option Omgangsverzoek) : Bool :=
  !(z.onderzoekVanaf.isSome && z.onderzoekKlaar.isSome) || v.any (·.volledig)

/-- **Een verdenking is al genoeg voor het onderzoek, en daarna moet de raad altijd naar de rechter**, ook als hij vindt dat er geen contact moet komen; dan noemt hij de duur. -/
theorem art1_242a_altijdNaarRechter (k o : Dag) :
    let z : Dodingszaak := { verdacht := true, raadInKennis := some k, onderzoekKlaar := some o }
    z.onderzoekVanaf = some k ∧ z.verzoekVoldoet none = false ∧ z.verzoekVoldoet (some (.ontzegging none)) = false ∧ z.verzoekVoldoet (some (.ontzegging (some 365))) = true ∧
      z.verzoekVoldoet (some .regeling) = true ∧ ({ z with onderzoekKlaar := none } : Dodingszaak).verzoekVoldoet none = true ∧ ({ z with verdacht := false } : Dodingszaak).onderzoekVanaf = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Voor wie art. 1:243 is geschreven. -/
@[artikel "1:241a", artikel "1:243" 1]
inductive Kinderbeschermer where
  | raad
  /-- Een gecertificeerde instelling; `voorlopigeVoogdij`: zij oefent voorlopige voogdij uit. -/
  | instelling (voorlopigeVoogdij : Bool)
  deriving DecidableEq, Repr

/-- Art. 1:241a: art. 1:243, met al zijn leden, geldt overeenkomstig "op de uitoefening van de voorlopige voogdij door een gecertificeerde instelling". -/
@[artikel "1:241a", artikel "1:243" 1, artikel "1:243" 2, artikel "1:243" 3, artikel "1:243" 4]
def Kinderbeschermer.onder243 : Kinderbeschermer → Bool
  | .raad => true
  | .instelling voorlopig => voorlopig

/-- Art. 1:241a en 1:243 lid 1: wie de raad (en de voorlopige voogd) kosteloos inlichtingen moet geven. -/
@[artikel "1:241a", artikel "1:243" 1]
inductive Informatieplichtige where
  | collegeOfStandAmbtenaar
  | aangewezenBijAMvB
  | ander
  deriving DecidableEq, Repr

/-- Waarvoor de raad inlichtingen wil. -/
@[artikel "1:243" 1]
structure Inlichtingenvraag where
  voor : Kinderbeschermer := .raad
  /-- De titel van Boek 1 op grond waarvan hij een taak vervult of een bevoegdheid uitoefent, of waarmee de bepaling van het Wetboek van Burgerlijke Rechtsvordering "verband houdt" waarop hij handelt. -/
  titel : Nat
  /-- Hij vraagt de inlichtingen "ter uitvoering van zijn taak". -/
  gevraagdVoorTaak : Bool := true
  /-- Zij zijn "voor een goede uitoefening van hun taak noodzakelijk". -/
  noodzakelijk : Bool := true
  deriving DecidableEq, Repr

/-- Art. 1:243 lid 1: colleges en ambtenaren van de burgerlijke stand geven alles wat de raad voor zijn taak vraagt. Bij algemene maatregel van bestuur aangewezen instanties en personen geven wat noodzakelijk is, als hij handelt op
grond van titel 9, 10, 13, 14, 15 of 17. -/
@[artikel "1:241a", artikel "1:243" 1]
def Informatieplichtige.moet (i : Informatieplichtige) (v : Inlichtingenvraag) : Bool := v.voor.onder243 && match i with
  | .collegeOfStandAmbtenaar => v.gevraagdVoorTaak
  | .aangewezenBijAMvB => [9, 10, 13, 14, 15, 17].contains v.titel && v.noodzakelijk
  | .ander => false

/-- **Een aangewezen instantie hoeft niet meer te geven dan nodig is; de gemeente geeft alles waar de raad voor zijn taak om vraagt, maar niet ongevraagd.** -/
theorem art1_243_lid1_grenzen (t : Nat) (n : Bool) :
    Informatieplichtige.aangewezenBijAMvB.moet { titel := t, noodzakelijk := false } = false ∧ Informatieplichtige.aangewezenBijAMvB.moet { titel := 14, gevraagdVoorTaak := n } = true ∧
    Informatieplichtige.collegeOfStandAmbtenaar.moet { titel := t, noodzakelijk := n } = true ∧ Informatieplichtige.collegeOfStandAmbtenaar.moet { titel := t, gevraagdVoorTaak := false } = false := by
  simp [Informatieplichtige.moet, Kinderbeschermer.onder243]

/-- **Een gecertificeerde instelling krijgt deze inlichtingen alleen als voorlopige voogd**, niet als gewone voogd of bij een ondertoezichtstelling. -/
theorem art1_241a_instelling (i : Informatieplichtige) (v : Inlichtingenvraag) : i.moet { v with voor := .instelling false } = false ∧ i.moet { v with voor := .instelling true } = i.moet { v with voor := .raad } := ⟨rfl, rfl⟩

/-- Kosten die de raad maakt. -/
@[artikel "1:243" 2, artikel "1:243" 3]
inductive Raadskosten where
  /-- De behandeling van zijn verzoek door de rechter. -/
  | behandelingVerzoek
  /-- Grossen, afschriften en uittreksels van de griffier voor dat verzoek. -/
  | griffierstukken
  | exploot
  | advocaat
  deriving DecidableEq, Repr

/-- Art. 1:243 lid 2 en 3: is het voor de raad kosteloos? De rechter en de griffier rekenen niets voor verzoeken die hij "ter uitvoering van zijn taak" doet. Deurwaarders krijgen "het gewone tarief" en advocaten "kunnen" salaris rekenen. -/
@[artikel "1:241a", artikel "1:243" 2, artikel "1:243" 3]
def Raadskosten.kosteloos (k : Raadskosten) (voor : Kinderbeschermer) (terUitvoeringVanTaak : Bool) : Bool := voor.onder243 && terUitvoeringVanTaak && match k with
  | .behandelingVerzoek | .griffierstukken => true
  | .exploot | .advocaat => false

/-- **De raad procedeert gratis bij de rechter, maar betaalt zijn deurwaarder en advocaat.** -/
theorem art1_243_deurwaarder (w : Kinderbeschermer) (t : Bool) : Raadskosten.behandelingVerzoek.kosteloos .raad true = true ∧ Raadskosten.griffierstukken.kosteloos (.instelling true) true = true ∧
    Raadskosten.exploot.kosteloos w t = false ∧ Raadskosten.advocaat.kosteloos w t = false ∧ Raadskosten.behandelingVerzoek.kosteloos .raad false = false := by simp [Raadskosten.kosteloos, Kinderbeschermer.onder243]

/-- Art. 1:241a en 1:243 lid 4: de raad (en de voorlopige voogd) procedeert zonder advocaat op grond van de titels 9, 10, 12, 13, 14, 15 en 17, behalve in zaken waarin een vordering wordt ingesteld. -/
@[artikel "1:241a", artikel "1:243" 4]
def art1_243_zonderAdvocaat (titel : Nat) (vordering : Bool) (voor : Kinderbeschermer := .raad) : Bool := voor.onder243 && [9, 10, 12, 13, 14, 15, 17].contains titel && !vordering

/-- **Bij adoptie (titel 12) procedeert de raad zonder advocaat, maar hoeven aangewezen instanties hem niets te vertellen**: de rij van lid 4 noemt die titel, die van lid 1 niet. Bij afstamming (titel 11) geldt geen van beide. -/
theorem art1_243_adoptie : art1_243_zonderAdvocaat 12 false = true ∧ Informatieplichtige.aangewezenBijAMvB.moet { titel := 12 } = false ∧
    art1_243_zonderAdvocaat 11 false = false ∧ Informatieplichtige.aangewezenBijAMvB.moet { titel := 11 } = false := by decide

/-- **De raad heeft bij twee rijen titels een voorrecht, en adoptie is het enige verschil**: aangewezen instanties lichten hem in bij de titels 9, 10, 13, 14, 15 en 17, en zonder advocaat procedeert hij ook bij titel 12. Wie niet is aangewezen, hoeft niets te
vertellen. -/
@[artikel "1:243" 1, artikel "1:243" 4]
theorem art1_243_titels (v : Inlichtingenvraag) : (List.range 21).filter (fun t => Informatieplichtige.aangewezenBijAMvB.moet { titel := t }) = [9, 10, 13, 14, 15, 17] ∧
    (List.range 21).filter (fun t => art1_243_zonderAdvocaat t false) = [9, 10, 12, 13, 14, 15, 17] ∧ Informatieplichtige.ander.moet v = false := ⟨by decide, by decide, by simp [Informatieplichtige.moet]⟩

/-- **Als voorlopige voogd procedeert een gecertificeerde instelling zonder advocaat, net als de raad; in een andere rol geeft dit artikel haar dat recht niet.** -/
@[artikel "1:241a", artikel "1:243" 4]
theorem art1_241a_zonderAdvocaat (t : Nat) (v : Bool) : art1_243_zonderAdvocaat t v (.instelling true) = art1_243_zonderAdvocaat t v ∧ art1_243_zonderAdvocaat t v (.instelling false) = false ∧
    art1_243_zonderAdvocaat 13 false (.instelling true) = true := ⟨rfl, rfl, by decide⟩

/-! ## Het gezagsregister (art. 1:244) -/

/-- Aantekeningen in het gezagsregister die Boek 1 zelf noemt. -/
@[artikel "1:244"]
inductive Gezagsaantekening where
  /-- Art. 1:251b lid 2. -/
  | moederAlleen
  /-- Art. 1:252 lid 1. -/
  | gezamenlijkGezag
  /-- Art. 1:292 lid 1. -/
  | aanwijzingVoogd
  /-- Een ander rechtsfeit; `overGezag`: het heeft betrekking op het gezag over minderjarigen, `aangewezen`: de algemene maatregel van bestuur wijst het aan. -/
  | anderFeit (overGezag aangewezen : Bool)
  deriving DecidableEq, Repr

/-- Art. 1:244: komt dit in het register? Het houdt aantekening van "rechtsfeiten die op het over minderjarigen uitgeoefende gezag betrekking hebben"; een algemene maatregel van bestuur bepaalt welke. -/
@[artikel "1:244"]
def Gezagsaantekening.inRegister : Gezagsaantekening → Bool
  | .moederAlleen | .gezamenlijkGezag | .aanwijzingVoogd => true
  | .anderFeit overGezag aangewezen => overGezag && aangewezen

/-- Art. 1:244: waar de openbare registers berusten: "bij de rechtbanken, dan wel op een andere bij algemene maatregel van bestuur aan te wijzen plaats of plaatsen". -/
@[artikel "1:244"]
def art1_244_plaatsen (aangewezen : List String) : List String := if aangewezen.isEmpty then ["rechtbanken"] else aangewezen

/-- **Wie het gezag heeft, staat niet altijd in het register**: een feit dat niet is aangewezen, komt er niet in. Zonder aanwijzing van een andere plaats liggen de registers bij de rechtbanken. -/
theorem art1_244_nietAangewezen (g : Bool) : (Gezagsaantekening.anderFeit g false).inRegister = false ∧ Gezagsaantekening.gezamenlijkGezag.inRegister = true ∧ art1_244_plaatsen [] = ["rechtbanken"] := by
  cases g <;> decide

vereist Jeugdwet art "1.1" voor art1_241_voorlopigeVoogd omdat "art. 1:241 lid 2: de gecertificeerde instelling"
vereist Vreemdelingenwet2000 art "28" voor art1_241_voorlopigeVoogd omdat "art. 1:241 lid 6: de aanvraag van een asielvergunning voor bepaalde tijd"

end Wetgeving.BurgerlijkWetboek
