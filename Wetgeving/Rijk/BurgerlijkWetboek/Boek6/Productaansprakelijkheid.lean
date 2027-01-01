import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.AansprakelijkheidVoorZaken
import Wetgeving.Rijk.OvergangswetNieuwBurgerlijkWetboek.Titel7.Producten
import Wetgeving.Rijk.WetboekVanBurgerlijkeRechtsvordering.Boek1.Inzage

/-!
# Burgerlijk Wetboek Boek 6: productaansprakelijkheid (art. 6:184a–6:193)

Bron: BWBR0005289, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005289/2026-12-09>

Dit is het recht dat Richtlijn (EU) 2024/2853 omzet. Het geldt voor producten die op of na 9 december 2026 in de handel zijn gebracht of in gebruik zijn gesteld (Overgangswet 189aa). Voor oudere producten geldt afdeling 3 zoals die toen luidde; dat recht is
niet uitgewerkt.

`Productgeval.aansprakelijk` telt alles op: het product, de rol van de aangesprokene, het gebrek en zijn verweer. `Productschade.vergoed` zegt voor welke schade.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater)
open WetboekVanBurgerlijkeRechtsvordering (Inzageverzoek)

/-! ## Begrippen en reikwijdte (art. 6:184a) -/

/-- Waar het om gaat (art. 6:184a lid 1 onder a, b en c en lid 3 onder a). -/
@[artikel "6:184a" 1, artikel "6:184a" 3]
inductive Productvorm where
  /-- Een roerende zaak, ook als zij in een andere zaak is geïntegreerd, zoals een raam in een huis. -/
  | roerendeZaak
  | elektriciteit
  /-- Een digitale versie of template waarmee een machine een voorwerp maakt, zoals een bestand voor een 3D-printer. -/
  | digitaalFabricagedossier
  | grondstof
  /-- `gratisOpenBuitenHandel`: gratis en opensourcesoftware, buiten het kader van een handelsactiviteit ontwikkeld of geleverd. -/
  | software (gratisOpenBuitenHandel : Bool)
  | onroerendeZaak
  /-- Een dienst. Een bijbehorende digitale dienst is geen product, maar wel een component. -/
  | dienst
  deriving DecidableEq, Repr

/-- Art. 6:184a lid 1 onder b en lid 3 onder a: is het een product waarop de afdeling van toepassing is? -/
@[artikel "6:184a" 1, artikel "6:184a" 3]
def Productvorm.product : Productvorm → Bool
  | .roerendeZaak | .elektriciteit | .digitaalFabricagedossier | .grondstof => true
  | .software vrij => !vrij
  | .onroerendeZaak | .dienst => false

/-- **Een app is een product, een hobbyproject op internet niet.** Een huis ook niet, maar het raam dat eruit valt wel. -/
theorem art6_184a_app : (Productvorm.software false).product = true ∧ (Productvorm.software true).product = false ∧ Productvorm.onroerendeZaak.product = false ∧ Productvorm.roerendeZaak.product = true := by decide

/-- Een digitale dienst bij een product (art. 6:184a lid 1 onder c en d). -/
@[artikel "6:184a" 1]
structure DigitaleDienstBijProduct where
  geintegreerdOfVerbonden : Bool
  /-- Zonder de dienst zou het product een of meer functies niet kunnen vervullen. -/
  nodigVoorFunctie : Bool
  deriving DecidableEq, Repr

/-- Art. 6:184a lid 1 onder c en d: is het een bijbehorende dienst, en daarmee een component? -/
@[artikel "6:184a" 1]
def DigitaleDienstBijProduct.bijbehorend (d : DigitaleDienstBijProduct) : Bool := d.geintegreerdOfVerbonden && d.nodigVoorFunctie

/-- Wat in een product zit of ermee is verbonden (art. 6:184a lid 1 onder d). -/
@[artikel "6:184a" 1]
inductive Componentsoort where
  /-- Een materieel of immaterieel voorwerp, zoals een accu of software, of een grondstof. -/
  | voorwerpOfGrondstof (geintegreerdOfVerbonden : Bool)
  | digitaleDienst (d : DigitaleDienstBijProduct)
  deriving DecidableEq, Repr

/-- Art. 6:184a lid 1 onder d: is het een component? Een digitale dienst alleen als bijbehorende dienst (onder c). -/
@[artikel "6:184a" 1]
def Componentsoort.component : Componentsoort → Bool
  | .voorwerpOfGrondstof g => g
  | .digitaleDienst d => d.bijbehorend

/-- Een wijziging nadat het product in de handel kwam of in gebruik werd gesteld (art. 6:184a lid 1 onder q). -/
@[artikel "6:184a" 1]
inductive Productwijziging where
  /-- 1°: de regels over productveiligheid zeggen of zij ingrijpend is. -/
  | volgensVeiligheidsregels (ingrijpend : Bool)
  /-- 2°: die regels geven geen drempel. `onvoorzien`: zij wijzigt prestaties, doel of type en stond niet in de risicobeoordeling van de fabrikant; `anderOfGroterGevaar`. -/
  | zonderDrempel (onvoorzien anderOfGroterGevaar : Bool)
  deriving DecidableEq, Repr

/-- Art. 6:184a lid 1 onder q. -/
@[artikel "6:184a" 1]
def Productwijziging.ingrijpend : Productwijziging → Bool
  | .volgensVeiligheidsregels i => i
  | .zonderDrempel o g => o && g

/-- Art. 6:184a lid 2: heeft de fabrikant nog zeggenschap over het product? Hij verricht de integratie, levering of wijziging zelf of stemt ermee in (onder a), of hij kan zelf of via een derde updates leveren (onder b). -/
@[artikel "6:184a" 2]
def zeggenschapFabrikant (verrichtOfStemtIn kanUpdatesLeveren : Bool) : Bool := verrichtOfStemtIn || kanUpdatesLeveren

/-- Hoe iemand een product op de markt of in gebruik bracht (art. 6:184a lid 1 onder l tot en met o). Of er voor betaald werd, maakt niet uit. Na een ingrijpende wijziging gaan alle velden over het gewijzigde product: dat het oude al was verkocht, telt dan niet. -/
@[artikel "6:184a" 1]
structure Marktgang where
  /-- "in het kader van een handelsactiviteit" -/
  handelsactiviteit : Bool := false
  /-- Hij verstrekte het product "met het oog op distributie, consumptie of gebruik op de markt van de Unie". -/
  opUniemarktVerstrekt : Bool := false
  /-- Dat was de eerste keer dat het in de Unie op de markt werd aangeboden. -/
  eersteKeer : Bool := false
  uitDerdeLand : Bool := false
  /-- Hij gebruikte het als eerste in de Unie. -/
  eerstGebruikt : Bool := false
  /-- Vóór dat eerste gebruik was het al in de handel gebracht. -/
  toenAlInHandel : Bool := false
  deriving DecidableEq, Repr

/-- Onder l: op de markt aanbieden. -/
@[artikel "6:184a" 1]
def Marktgang.opDeMarkt (g : Marktgang) : Bool := g.handelsactiviteit && g.opUniemarktVerstrekt

/-- Onder m: in de handel brengen. -/
@[artikel "6:184a" 1]
def Marktgang.inHandel (g : Marktgang) : Bool := g.opDeMarkt && g.eersteKeer

/-- Onder n: in gebruik stellen. -/
@[artikel "6:184a" 1]
def Marktgang.inGebruik (g : Marktgang) : Bool := g.handelsactiviteit && g.eerstGebruikt && !g.toenAlInHandel

/-- Onder o: importeur. -/
@[artikel "6:184a" 1]
def Marktgang.importeur (g : Marktgang) : Bool := g.inHandel && g.uitDerdeLand

/-- Iemand wijzigt een product van een ander (art. 6:187 lid 2). -/
@[artikel "6:187" 2]
structure Aanpassing where
  wijziging : Productwijziging
  /-- Art. 6:184a lid 2 onder a: de fabrikant voerde de wijziging zelf uit, gaf toestemming of stemde ermee in. -/
  fabrikantStemdeIn : Bool := false
  /-- De wijziging bestaat uit een update of upgrade van de software. -/
  isUpdate : Bool := false
  /-- Art. 6:184a lid 2 onder b: de fabrikant kan zelf of via een derde updates of upgrades van de software leveren. -/
  fabrikantKanUpdatesLeveren : Bool := false
  /-- Hoe wie wijzigde het gewijzigde product "vervolgens" op de markt of in gebruik bracht. -/
  daarna : Marktgang
  deriving DecidableEq, Repr

/-- Heeft de fabrikant zeggenschap over deze wijziging (art. 6:187 lid 2 met 6:184a lid 2)? Leeskeuze: "daarover" slaat op de wijziging, dus dat hij updates kan leveren, telt alleen als de wijziging zelf een update is. Overweging 39 van Richtlijn (EU) 2024/2853 zegt het ook zo: "de wijziging … zonder
dat de oorspronkelijke fabrikant daarover zeggenschap heeft". Andere lezing, naar de letter van art. 6:184a lid 2 onder b: wie updates kan leveren, heeft over elke wijziging zeggenschap; dan valt elk product met updates buiten art. 6:187 lid 2. -/
@[artikel "6:187" 2, artikel "6:184a" 2]
def Aanpassing.fabrikantHeeftZeggenschap (a : Aanpassing) : Bool := zeggenschapFabrikant a.fabrikantStemdeIn (a.isUpdate && a.fabrikantKanUpdatesLeveren)

/-- Art. 6:187 lid 2: geldt wie het product wijzigde als fabrikant? -/
@[artikel "6:187" 2, artikel "6:184a" 2]
def Aanpassing.alsFabrikant (a : Aanpassing) : Bool := a.wijziging.ingrijpend && !a.fabrikantHeeftZeggenschap && (a.daarna.inHandel || a.daarna.inGebruik)

/-- Wat iemand met het product deed (art. 6:184a lid 1 onder e en 6:187 lid 2). -/
@[artikel "6:184a" 1, artikel "6:187" 2]
structure Makersrol where
  /-- Onder 1° en 3°: ontwikkelt, vervaardigt of produceert het, ook voor eigen gebruik. -/
  maakt : Bool := false
  /-- Onder 2°: ontwierp het, of presenteert zich met zijn naam, merk of een ander kenmerk op het product als de fabrikant. -/
  ontwierpOfZetteNaamErop : Bool := false
  /-- Art. 6:187 lid 2: wijzigde een product van een ander. -/
  aanpassing : Option Aanpassing := none
  deriving DecidableEq, Repr

/-- Art. 6:184a lid 1 onder e en 6:187 lid 2: hij geldt als fabrikant. -/
@[artikel "6:184a" 1, artikel "6:187" 2]
def Makersrol.fabrikant (m : Makersrol) : Bool := m.maakt || m.ontwierpOfZetteNaamErop || m.aanpassing.any (·.alsFabrikant)

/-- **De supermarkt met een huismerk is zelf fabrikant**, ook al maakt een ander het. Wie een fiets ombouwt tot snelle e-bike en doorverkoopt ook, zelfs als de fabrikant nog updates voor de fiets kan sturen. Deed hij het met toestemming van de fabrikant, is de wijziging een update en levert de
fabrikant die ook, brengt hij de fiets niet op de markt of is de wijziging niet ingrijpend, dan niet. -/
theorem art6_184a_huismerk : let ombouw : Aanpassing := { wijziging := .zonderDrempel true true, daarna := { handelsactiviteit := true, opUniemarktVerstrekt := true, eersteKeer := true } }
    let fabrikant (a : Aanpassing) := ({ aanpassing := some a } : Makersrol).fabrikant
    ({ ontwierpOfZetteNaamErop := true } : Makersrol).fabrikant = true ∧ ({ maakt := true } : Makersrol).fabrikant = true ∧ ({} : Makersrol).fabrikant = false ∧ fabrikant ombouw = true ∧ fabrikant { ombouw with fabrikantKanUpdatesLeveren := true } = true ∧
    fabrikant { ombouw with isUpdate := true } = true ∧ fabrikant { ombouw with isUpdate := true, fabrikantKanUpdatesLeveren := true } = false ∧ fabrikant { ombouw with fabrikantStemdeIn := true } = false ∧ fabrikant { ombouw with daarna := {} } = false ∧
    fabrikant { ombouw with daarna := { handelsactiviteit := true, eerstGebruikt := true } } = true ∧ fabrikant { ombouw with wijziging := .volgensVeiligheidsregels false } = false := by decide

/-- De vier diensten van art. 6:184a lid 1 onder h. -/
@[artikel "6:184a" 1]
inductive Logistiekedienst where
  | opslag | verpakking | adressering | verzending
  deriving DecidableEq, Repr

/-- Wat een logistiek bedrijf voor een product aanbiedt (art. 6:184a lid 1 onder h). -/
@[artikel "6:184a" 1]
structure Logistiek where
  /-- "in het kader van een handelsactiviteit" -/
  handelsactiviteit : Bool
  diensten : List Logistiekedienst
  /-- Welke daarvan hij aanbiedt als postdienst, pakketbezorgdienst of vrachtvervoersdienst. -/
  alsPostOfVervoer : List Logistiekedienst := []
  eigenaar : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:184a lid 1 onder h: een fulfilmentdienstverlener biedt er in het kader van een handelsactiviteit ten minste twee aan, zonder eigenaar te zijn. Leeskeuze: uitgezonderd zijn "postdiensten" en andere diensten, niet de bedrijven die ze aanbieden; de overige diensten van een
pakketbedrijf tellen dus mee. Andere lezing: een pakketbedrijf valt er helemaal buiten. -/
@[artikel "6:184a" 1]
def Logistiek.fulfilment (l : Logistiek) : Bool :=
  l.handelsactiviteit && !l.eigenaar && decide (2 ≤ ([Logistiekedienst.opslag, .verpakking, .adressering, .verzending].filter fun d => l.diensten.contains d && !l.alsPostOfVervoer.contains d).length)

/-- **Wie alleen pakketten bezorgt, valt er niet onder, het magazijn dat ook inpakt wel**, en een pakketbedrijf dat voor webwinkels voorraad opslaat en inpakt dus ook. Wie gratis een doos voor een vriend bewaart en inpakt, handelt niet in het kader van een handelsactiviteit. -/
theorem art6_184a_magazijn : let magazijn : Logistiek := { handelsactiviteit := true, diensten := [.opslag, .verpakking] }; let bezorger : Logistiek := { handelsactiviteit := true, diensten := [.adressering, .verzending], alsPostOfVervoer := [.adressering, .verzending] }
    magazijn.fulfilment = true ∧ ({ magazijn with handelsactiviteit := false } : Logistiek).fulfilment = false ∧ ({ magazijn with eigenaar := true } : Logistiek).fulfilment = false ∧ ({ magazijn with diensten := [.opslag, .opslag] } : Logistiek).fulfilment = false ∧
    bezorger.fulfilment = false ∧ ({ bezorger with diensten := [.opslag, .verpakking, .adressering, .verzending] } : Logistiek).fulfilment = true ∧ ({ bezorger with alsPostOfVervoer := [] } : Logistiek).fulfilment = true := by decide

/-- Art. 6:184a lid 3 onder b: schade door een nucleair ongeval valt erbuiten, voor zover een van de drie genoemde verdragen (Parijs 1960, Brussel 1963, Brussel 1962) recht op vergoeding van die schade geeft. Geeft het verdrag maar voor een deel van de schade recht, beoordeel dat deel dan apart. -/
@[artikel "6:184a" 3]
def art6_184a_lid3_nucleair (nucleairOngeval verdragGeeftRecht : Bool) : Bool := nucleairOngeval && verdragGeeftRecht

/-! ## Gebrekkig (art. 6:186) -/

/-- Omstandigheden bij het oordeel of een product veilig genoeg is (art. 6:186 lid 1 en 2). -/
@[artikel "6:186" 1, artikel "6:186" 2]
inductive Productomstandigheid where
  /-- a: presentatie en kenmerken, ook etiket en gebruiksaanwijzing. -/
  | presentatie
  /-- b -/ | teVerwachtenGebruik
  /-- c: het tijdstip waarop het in de handel kwam, of waarop de fabrikant zijn zeggenschap verloor. -/
  | tijdstip
  /-- d -/ | samengaanMetAndereProducten
  /-- e -/ | zelflerend
  /-- f: veiligheidsvoorschriften, ook over cyberbeveiliging. -/
  | veiligheidsvoorschriften
  /-- g -/ | terugroeping
  /-- h -/ | behoeftenVanGebruikersgroep
  /-- i: een product dat schade moet voorkomen, faalt daarin. -/
  | faaltAlsBeveiliging
  /-- Lid 1 zegt "alle omstandigheden, waaronder"; de lijst is dus niet gesloten. -/
  | andere
  /-- Lid 2: er is, toen of later, een beter product of een update. -/
  | beterProductBestaat
  deriving DecidableEq, Repr

/-- Art. 6:186 lid 2: steunt het oordeel op "de enkele reden" dat er een beter product is? -/
@[artikel "6:186" 2]
def art6_186_lid2_alleenBeter (redenen : List Productomstandigheid) : Bool := !redenen.isEmpty && redenen.all (· == .beterProductBestaat)

/-- Art. 6:186: gebrekkig is een product dat niet de veiligheid biedt die een persoon mag verwachten, of niet die welke het recht eist (oordelen, gezien alle omstandigheden). `redenen`: waarop het oordeel over de verwachte veiligheid steunt; is dat alleen dat er iets beters is, dan
telt het niet (lid 2). Ontbreekt de vereiste veiligheid, dan is dat zelf al een andere reden. -/
@[artikel "6:186" 1, artikel "6:186" 2]
def art6_186_gebrekkig (redenen : List Productomstandigheid) (biedtVerwachteVeiligheid biedtVereisteVeiligheid : Bool) : Bool := !biedtVereisteVeiligheid || (!biedtVerwachteVeiligheid && !art6_186_lid2_alleenBeter redenen)

/-- **"De nieuwe versie is veiliger" is geen bewijs dat de oude gebrekkig was**, tenzij er nog iets anders mis is. Haalt het product de wettelijke veiligheid niet, dan is het gebrekkig, ook als er toevallig een betere versie bestaat. -/
theorem art6_186_lid2_nieuweVersie (v : Bool) (r : List Productomstandigheid) : art6_186_gebrekkig [.beterProductBestaat] v true = false ∧ art6_186_gebrekkig [.beterProductBestaat, .veiligheidsvoorschriften] false true = true ∧ art6_186_gebrekkig r v false = true := by
  cases v <;> simp [art6_186_gebrekkig, art6_186_lid2_alleenBeter]

/-- **De lijst van omstandigheden is niet gesloten.** Biedt het product de verwachte veiligheid niet, dan is het gebrekkig, ook als de reden niet in de lijst staat of niet is genoemd. -/
theorem art6_186_openLijst : art6_186_gebrekkig [] false true = true ∧ art6_186_gebrekkig [.andere] false true = true := by decide

/-! ## Wie (art. 6:187) -/

/-- Achter welke fabrikant staat de importeur, gemachtigde of fulfilmentdienstverlener (art. 6:187 lid 1 onder c)? Die van het product, die van een component, of wie het product wijzigde en daardoor als fabrikant geldt (lid 2). -/
@[artikel "6:187" 1]
inductive Ketendeel where
  | product | component | gewijzigdProduct
  deriving DecidableEq, Repr

/-- De rol van wie wordt aangesproken (art. 6:184a lid 1 onder r en 6:187). -/
@[artikel "6:184a" 1, artikel "6:187" 1, artikel "6:187" 3, artikel "6:187" 4]
inductive Marktdeelnemer where
  /-- Art. 6:187 lid 1 onder a. -/
  | fabrikant
  /-- Lid 2: wie een product van een ander wijzigde. -/
  | wijziger
  /-- Lid 1 onder b, ook de aanbieder van een bijbehorende dienst. -/
  | fabrikantComponent
  /-- Lid 1 onder c: van "het gebrekkige product of de gebrekkige component". -/
  | importeur (van : Ketendeel) | gemachtigde (van : Ketendeel) | fulfilmentdienstverlener (van : Ketendeel)
  /-- Lid 3. -/
  | distributeur
  /-- Lid 4: een onlineplatform waarop consumenten op afstand van handelaren kopen; geen marktdeelnemer, maar soms wel aansprakelijk. -/
  | onlineplatform
  deriving DecidableEq, Repr

/-- Art. 6:184a lid 1 onder e, o en p en 6:187 lid 2: welke rol heeft iemand die iets met het product deed? `van`: waar `g` en `logistiek` over gaan: het oorspronkelijke product, een component of het product na een ingrijpende wijziging. Een distributeur is een "andere" persoon in de keten dan de fabrikant of de importeur. `logistiek`: de diensten die hij voor het product aanbiedt (onder h). `none`: geen van deze vijf. Een component die los wordt verhandeld of ingrijpend is gereviseerd, is zelf het product: gebruik dan een eigen keten. -/
@[artikel "6:184a" 1]
def Makersrol.alsMarktdeelnemer (m : Makersrol) (van : Ketendeel) (g : Marktgang) (logistiek : Option Logistiek := none) : Option Marktdeelnemer :=
  if m.maakt || m.ontwierpOfZetteNaamErop then some (if van == .component then .fabrikantComponent else .fabrikant) else if m.fabrikant then some .wijziger else if g.importeur then some (.importeur van) else if g.opDeMarkt then some .distributeur else
    if logistiek.any (·.fulfilment) then some (.fulfilmentdienstverlener van) else none

/-- **De winkel die zelf uit China invoert, is geen distributeur maar importeur**, en met zijn eigen merk erop fabrikant. Wie buiten een handelsactiviteit iets weggeeft, is geen van beide. Een magazijn dat voor een ander opslaat en inpakt, is fulfilmentdienstverlener. -/
theorem art6_184a_rol : let winkel : Marktgang := { handelsactiviteit := true, opUniemarktVerstrekt := true }; let invoer : Marktgang := { winkel with eersteKeer := true, uitDerdeLand := true }
    let ombouw : Aanpassing := { wijziging := .zonderDrempel true true, daarna := { handelsactiviteit := true, opUniemarktVerstrekt := true, eersteKeer := true } }
    ({} : Makersrol).alsMarktdeelnemer .product winkel = some .distributeur ∧ ({} : Makersrol).alsMarktdeelnemer .product invoer = some (.importeur .product) ∧ ({} : Makersrol).alsMarktdeelnemer .product { invoer with uitDerdeLand := false } = some .distributeur ∧
    ({} : Makersrol).alsMarktdeelnemer .product { invoer with eersteKeer := false } = some .distributeur ∧ ({} : Makersrol).alsMarktdeelnemer .product { invoer with handelsactiviteit := false } = none ∧ ({} : Makersrol).alsMarktdeelnemer .product { invoer with opUniemarktVerstrekt := false } = none ∧
    ({ ontwierpOfZetteNaamErop := true } : Makersrol).alsMarktdeelnemer .product invoer = some .fabrikant ∧ ({ maakt := true } : Makersrol).alsMarktdeelnemer .product invoer = some .fabrikant ∧ ({ aanpassing := some ombouw } : Makersrol).alsMarktdeelnemer .product winkel = some .wijziger ∧
    ({} : Makersrol).alsMarktdeelnemer .product {} (some { handelsactiviteit := true, diensten := [.opslag, .verpakking] }) = some (.fulfilmentdienstverlener .product) ∧ ({} : Makersrol).alsMarktdeelnemer .product {} (some { handelsactiviteit := true, diensten := [.opslag] }) = none := by decide

/-- Een machtiging door de fabrikant (art. 6:184a lid 1 onder k). -/
@[artikel "6:184a" 1]
structure Machtiging where
  /-- De gemachtigde is in de Unie gevestigd. -/
  inUnie : Bool
  schriftelijk : Bool
  /-- "om namens die fabrikant specifieke taken te vervullen" -/
  voorSpecifiekeTaken : Bool
  deriving DecidableEq, Repr

/-- Onder k: is hij gemachtigde? -/
@[artikel "6:184a" 1]
def Machtiging.gemachtigde (m : Machtiging) : Bool := m.inUnie && m.schriftelijk && m.voorSpecifiekeTaken

/-- Wie er rond een fabrikant in de Unie is (art. 6:187 lid 1 onder c). -/
@[artikel "6:187" 1]
structure Schakel where
  /-- De fabrikant is in de Unie gevestigd. -/
  fabrikantInUnie : Bool
  /-- Er is een in de Unie gevestigde importeur. -/
  importeurInUnie : Bool := false
  machtiging : Option Machtiging := none
  deriving DecidableEq, Repr

/-- Art. 6:187 lid 1 onder c, 1°–3°: is deze persoon rond een fabrikant van buiten de Unie aan te spreken? -/
@[artikel "6:187" 1]
def Schakel.importeur (s : Schakel) : Bool := !s.fabrikantInUnie

@[artikel "6:187" 1, inherit_doc Schakel.importeur]
def Schakel.gemachtigde (s : Schakel) : Bool := !s.fabrikantInUnie && s.machtiging.any (·.gemachtigde)

@[artikel "6:187" 1, inherit_doc Schakel.importeur]
def Schakel.fulfilment (s : Schakel) : Bool := !s.fabrikantInUnie && !s.importeurInUnie && !s.machtiging.any (·.gemachtigde)

/-- Een component met de keten daarachter (art. 6:187 lid 1 onder b en c). De velden van `Schakel` gaan over de fabrikant van de component. -/
@[artikel "6:187" 1]
structure Componentketen extends Schakel where
  soort : Componentsoort := .voorwerpOfGrondstof true
  gebrekkig : Bool := true
  /-- De component "heeft ertoe geleid dat dat product gebrekkig werd". -/
  maakteProductGebrekkig : Bool
  /-- Art. 6:184a lid 2 onder a: de fabrikant van het product bouwde de component in, verbond of leverde haar, of stemde daarmee in. -/
  fabrikantStemdeIn : Bool
  /-- Art. 6:184a lid 2 onder b: de fabrikant van het product kan updates of upgrades leveren. -/
  fabrikantKanUpdatesLeveren : Bool := false
  /-- Dezelfde twee feiten voor wie het product wijzigde: hij bouwde de component in, verbond of leverde haar of stemde daarmee in, of hij kan updates leveren. Zij tellen als hij volgens lid 2 als fabrikant geldt. -/
  wijzigerStemdeIn : Bool := false
  wijzigerKanUpdatesLeveren : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:184a lid 1 onder d en 6:187 lid 1: is het een gebrekkige component? -/
@[artikel "6:184a" 1, artikel "6:187" 1]
def Componentketen.gebrekkigeComponent (c : Componentketen) : Bool := c.soort.component && c.gebrekkig

/-- Art. 6:187 lid 1, slotzin: de fabrikant van het product is ook aansprakelijk voor "alle schade" door een gebrekkige component in een product waarover hij zeggenschap heeft. Leeskeuze: hier gaat het om zeggenschap over het product, dus volgens art. 6:184a lid 2 onder b is genoeg dat hij updates kan leveren, ook als een ander de component inbouwde. Andere lezing: hij
moet zelf iets over die component te zeggen hebben. Bij art. 6:187 lid 2 gaat het om de wijziging; zie `Aanpassing.fabrikantHeeftZeggenschap`. -/
@[artikel "6:187" 1, artikel "6:184a" 2]
def Componentketen.voorFabrikantProduct (c : Componentketen) : Bool := c.gebrekkigeComponent && zeggenschapFabrikant c.fabrikantStemdeIn c.fabrikantKanUpdatesLeveren

/-- Art. 6:187 lid 1, slotzin, met lid 2: hetzelfde voor wie door zijn wijziging als fabrikant geldt. Dan telt zijn eigen zeggenschap. -/
@[artikel "6:187" 1, artikel "6:187" 2, artikel "6:184a" 2]
def Componentketen.voorWijziger (c : Componentketen) : Bool := c.gebrekkigeComponent && zeggenschapFabrikant c.wijzigerStemdeIn c.wijzigerKanUpdatesLeveren

/-- Wie een product wijzigde, met de keten daarachter (art. 6:187 lid 2). Lid 2 geldt "voor de toepassing van lid 1", dus ook voor onder c: is de wijziger buiten de Unie gevestigd, dan zijn ook zijn importeur en gemachtigde aan te spreken, en als die er in de Unie niet zijn de fulfilmentdienstverlener. De velden van `Schakel` gaan over wie wijzigde. -/
@[artikel "6:187" 1, artikel "6:187" 2]
structure Wijzigersketen extends Schakel where
  aanpassing : Aanpassing
  deriving DecidableEq, Repr

/-- De keten achter een product (art. 6:187). De velden van `Schakel` gaan over de fabrikant van het product. -/
@[artikel "6:187" 1, artikel "6:187" 3, artikel "6:187" 4]
structure Productketen extends Schakel where
  /-- Het product is gebrekkig, los van de component hieronder, bijvoorbeeld door de wijziging zelf. -/
  productGebrekkig : Bool := true
  /-- De component die wordt aangewezen. -/
  component : Option Componentketen := none
  /-- Lid 2: wie het product wijzigde. -/
  wijziger : Option Wijzigersketen := none
  /-- Lid 3: de identiteit van een aansprakelijke in de Unie is niet vast te stellen. -/
  identiteitOnbekend : Bool := false
  /-- Lid 3: de dag waarop de distributeur of het platform het verzoek van de benadeelde ontving, en de dag waarop hij een naam noemde. -/
  verzoekOp : Option Dag := none
  naamGenoemdOp : Option Dag := none
  /-- Lid 4: aan de voorwaarden van art. 6 lid 3 van de digitaledienstenverordening is voldaan. Die verordening is niet uitgewerkt. -/
  platformLijktVerkoper : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:187 lid 1 onder a en slotzin: is er iets waarvoor de fabrikant van het product instaat? Leeskeuze: voor een component staat hij alleen in als hij zeggenschap over het product heeft, zoals de slotzin zegt, ook als zij het product gebrekkig maakte. Andere lezing: dan is hij al "de fabrikant van een
gebrekkig product" (onder a), en rest hem het verweer van art. 6:185 lid 1 onder c. -/
@[artikel "6:187" 1]
def Productketen.voorFabrikant (k : Productketen) : Bool := k.productGebrekkig || k.component.any (·.voorFabrikantProduct)

/-- Art. 6:187 lid 2: geldt wie het product wijzigde, "voor de toepassing van lid 1" als fabrikant? -/
@[artikel "6:187" 2]
def Productketen.wijzigerIsFabrikant (k : Productketen) : Bool := k.wijziger.any (·.aanpassing.alsFabrikant)

/-- Art. 6:187 lid 1 onder b: de component waarvan de fabrikant aansprakelijk is: zij maakte een product gebrekkig waarover "de fabrikant" zeggenschap heeft. Leeskeuze: dat is de fabrikant van het product, of wie volgens lid 2 als zodanig geldt; art. 6:184a lid 2 omschrijft zeggenschap ook als die van "de
fabrikant van een product". Andere lezing: de fabrikant van de component. Een component is zelf ook een product ("elke roerende zaak, ook nadat zij is geïntegreerd", art. 6:184a). Leeskeuze: voor schade door het geheel geldt hier onder b en niet onder a; schade door de losse component zelf voer je in als een eigen `Productketen`. -/
@[artikel "6:187" 1, artikel "6:187" 2]
def Productketen.aansprakelijkeComponent (k : Productketen) : Option Componentketen := k.component.filter fun c => c.maakteProductGebrekkig && (c.voorFabrikantProduct || (k.wijzigerIsFabrikant && c.voorWijziger))

/-- Is er een "gebrekkig product", zoals art. 6:187 lid 1 onder c en lid 3 vragen? Ook als een component het gebrekkig maakte; zeggenschap van de fabrikant vraagt de tekst hier niet. Of het gebrek er al was toen iemand het product verkocht, is een verweer (art. 6:185 lid 1 onder c). Leeskeuze: de slotzin
van lid 1 breidt alleen de aansprakelijkheid van de fabrikant uit (`Productketen.voorFabrikant`), niet die van de importeur of de distributeur. "Gebrekkig product" is onder a dus enger gelezen dan onder c en in lid 3: daar kan de importeur aansprakelijk zijn terwijl de fabrikant het niet is. Andere lezing: overal hetzelfde begrip. -/
@[artikel "6:187" 1, artikel "6:187" 3]
def Productketen.gebrekkigProduct (k : Productketen) : Bool := k.productGebrekkig || k.component.any fun c => c.gebrekkigeComponent && c.maakteProductGebrekkig

/-- Art. 6:187 lid 1 onder c en lid 2: de fabrikant naast wie een ander wordt aangesproken, als er een gebrekkig product of een gebrekkige component is. -/
@[artikel "6:187" 1, artikel "6:187" 2]
def Productketen.schakel (k : Productketen) : Ketendeel → Option Schakel
  | .product => if k.gebrekkigProduct then some k.toSchakel else none
  | .gewijzigdProduct => if k.gebrekkigProduct && k.wijzigerIsFabrikant then k.wijziger.map (·.toSchakel) else none
  | .component => k.aansprakelijkeComponent.map (·.toSchakel)

/-- Art. 6:187 lid 3: noemde de distributeur binnen een maand na ontvangst van het verzoek een aansprakelijke in de Unie of zijn eigen leverancier? Leeskeuze: de Algemene termijnenwet geldt voor deze termijn. -/
@[artikel "6:187" 3]
def Productketen.opTijdGenoemd (k : Productketen) : Bool := k.verzoekOp.any fun v => k.naamGenoemdOp.any fun n => (AlgemeneTermijnenwet.einddag v (.maanden 1)).any (n ≤ ·)

/-- Heeft de distributeur of het platform zijn kans voorbij laten gaan op dag `op`? Leeskeuze: zolang niemand iets vroeg of de maand nog loopt, is hij niet aansprakelijk. Andere lezing: hij is het meteen, en ontkomt alleen door na een verzoek op tijd een naam te noemen ("tenzij"). Art. 8 lid 3 van Richtlijn (EU) 2024/2853 noemt het verzoek en het verstrijken van de maand als voorwaarden. -/
@[artikel "6:187" 3]
def Productketen.maandVoorbij (k : Productketen) (op : Dag) : Bool := k.verzoekOp.any fun v => (AlgemeneTermijnenwet.einddag v (.maanden 1)).any (· < op)

/-- Art. 6:187: kan deze deelnemer op dag `op` worden aangesproken? Is de fabrikant van het product of de component buiten de Unie gevestigd, dan ook diens importeur en gemachtigde, en als die er in de Unie niet zijn de fulfilmentdienstverlener. De fabrikant zelf blijft daarnaast aansprakelijk. Wie het product wijzigde, telt als fabrikant (lid 2). -/
@[artikel "6:187" 1, artikel "6:187" 2, artikel "6:187" 3, artikel "6:187" 4]
def Marktdeelnemer.aanTeSpreken (m : Marktdeelnemer) (k : Productketen) (op : Dag) : Bool := match m with
  | .fabrikant => k.voorFabrikant
  | .wijziger => k.wijzigerIsFabrikant && (k.productGebrekkig || k.component.any (·.voorWijziger))
  | .fabrikantComponent => k.aansprakelijkeComponent.isSome
  | .importeur d => (k.schakel d).any (·.importeur)
  | .gemachtigde d => (k.schakel d).any (·.gemachtigde)
  | .fulfilmentdienstverlener d => (k.schakel d).any (·.fulfilment)
  | .distributeur => k.gebrekkigProduct && k.identiteitOnbekend && k.maandVoorbij op && !k.opTijdGenoemd
  | .onlineplatform => k.gebrekkigProduct && k.identiteitOnbekend && k.platformLijktVerkoper && k.maandVoorbij op && !k.opTijdGenoemd

/-- **Bij een speelgoedje uit China is ook in Europa iemand aan te spreken**: de importeur en de gemachtigde, en als die er niet zijn het magazijn dat het opsloeg en verstuurde. Is de fabrikant Europees, dan zijn die vrij. Een mondelinge machtiging telt niet, en ook niet die van een gemachtigde buiten de Unie. -/
theorem art6_187_china (d : Dag) : let k : Productketen := { fabrikantInUnie := false }; let m : Machtiging := { inUnie := true, schriftelijk := true, voorSpecifiekeTaken := true }; let metGemachtigde (m : Machtiging) : Productketen := { k with machtiging := some m }
    let importeur := Marktdeelnemer.importeur .product; let gemachtigde := Marktdeelnemer.gemachtigde .product; let magazijn := Marktdeelnemer.fulfilmentdienstverlener .product
    Marktdeelnemer.fabrikant.aanTeSpreken k d = true ∧ importeur.aanTeSpreken k d = true ∧ gemachtigde.aanTeSpreken k d = false ∧ magazijn.aanTeSpreken k d = true ∧ magazijn.aanTeSpreken { k with importeurInUnie := true } d = false ∧
    gemachtigde.aanTeSpreken (metGemachtigde m) d = true ∧ magazijn.aanTeSpreken (metGemachtigde m) d = false ∧ gemachtigde.aanTeSpreken (metGemachtigde { m with schriftelijk := false }) d = false ∧ magazijn.aanTeSpreken (metGemachtigde { m with schriftelijk := false }) d = true ∧
    gemachtigde.aanTeSpreken (metGemachtigde { m with inUnie := false }) d = false ∧ gemachtigde.aanTeSpreken (metGemachtigde { m with voorSpecifiekeTaken := false }) d = false ∧
    importeur.aanTeSpreken { k with fabrikantInUnie := true } d = false ∧ gemachtigde.aanTeSpreken { metGemachtigde m with fabrikantInUnie := true } d = false ∧ magazijn.aanTeSpreken { k with fabrikantInUnie := true } d = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Een Duits apparaat met een Chinese accu**: de importeur van de accu is aan te spreken en die van het apparaat niet, want of de fabrikant in de Unie is gevestigd, wordt per fabrikant bekeken. De Duitse fabrikant staat zelf ook voor de accu in, ook als aan zijn apparaat verder niets
mankeert (lid 1, slotzin). Bouwde de koper buiten hem om een andere accu in, dan vallen de fabrikanten van apparaat en accu hier allebei af. -/
theorem art6_187_accu (d : Dag) : let accu : Componentketen := { fabrikantInUnie := false, maakteProductGebrekkig := true, fabrikantStemdeIn := true }; let apparaat (a : Componentketen) : Productketen := { fabrikantInUnie := true, productGebrekkig := false, component := some a }
    let wie (m : Marktdeelnemer) (a : Componentketen) := m.aanTeSpreken (apparaat a) d
    wie (.importeur .component) accu = true ∧ wie (.importeur .product) accu = false ∧ wie .fabrikantComponent accu = true ∧ wie .fabrikant accu = true ∧ wie (.importeur .component) { accu with fabrikantInUnie := true } = false ∧
    wie .fabrikant { accu with fabrikantStemdeIn := false } = false ∧ wie .fabrikantComponent { accu with fabrikantStemdeIn := false } = false ∧ wie (.importeur .component) { accu with fabrikantStemdeIn := false } = false ∧
    wie .fabrikant { accu with fabrikantStemdeIn := false, fabrikantKanUpdatesLeveren := true } = true ∧ wie .fabrikant { accu with gebrekkig := false } = false ∧ wie .fabrikant { accu with soort := .voorwerpOfGrondstof false } = false ∧
    wie .fabrikant { accu with maakteProductGebrekkig := false } = true ∧ wie .fabrikantComponent { accu with maakteProductGebrekkig := false } = false ∧
    Marktdeelnemer.fabrikant.aanTeSpreken { fabrikantInUnie := true, productGebrekkig := false } d = false ∧ (Marktdeelnemer.importeur .product).aanTeSpreken { fabrikantInUnie := false, productGebrekkig := false } d = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Is er geen component in het spel, dan is er ook niemand uit de keten van de component aan te spreken**, waar de fabrikant ook is gevestigd. -/
theorem art6_187_geenComponent (k : Productketen) (d : Dag) (h : k.component = none) :
    [Marktdeelnemer.fabrikantComponent, .importeur .component, .gemachtigde .component, .fulfilmentdienstverlener .component].all (fun m => !m.aanTeSpreken k d) = true := by
  simp [Marktdeelnemer.aanTeSpreken, Productketen.schakel, Productketen.aansprakelijkeComponent, h]

/-- **Is het product niet gebrekkig en is er geen component in het spel, dan is niemand aan te spreken**, ook niet wie het product ombouwde, de winkel of het platform. -/
theorem art6_187_zonderGebrek (k : Productketen) (d : Dag) (hp : k.productGebrekkig = false) (hc : k.component = none) (m : Marktdeelnemer) : m.aanTeSpreken k d = false := by
  cases m with
  | importeur v | gemachtigde v | fulfilmentdienstverlener v => cases v <;> simp [Marktdeelnemer.aanTeSpreken, Productketen.schakel, Productketen.aansprakelijkeComponent, Productketen.gebrekkigProduct, hp, hc]
  | _ => simp [Marktdeelnemer.aanTeSpreken, Productketen.voorFabrikant, Productketen.aansprakelijkeComponent, Productketen.gebrekkigProduct, hp, hc]

/-- **De slotzin van lid 1 treft alleen de fabrikant.** Veroorzaakt een Chinese accu schade zonder dat het apparaat zelf gebrekkig is, dan staat de fabrikant van het apparaat daarvoor in, maar zijn importeur en de winkel niet. Maakte de accu het apparaat gebrekkig, dan zij ook. -/
theorem art6_187_slotzin (maakte : Bool) : let k : Productketen := { fabrikantInUnie := false, productGebrekkig := false, component := some { fabrikantInUnie := false, maakteProductGebrekkig := maakte, fabrikantStemdeIn := true }, identiteitOnbekend := true, verzoekOp := some (Datum.nr ⟨2026, 12, 15⟩), platformLijktVerkoper := true }
    let op := Datum.nr ⟨2027, 2, 1⟩
    Marktdeelnemer.fabrikant.aanTeSpreken k op = true ∧ (Marktdeelnemer.importeur .product).aanTeSpreken k op = maakte ∧ Marktdeelnemer.distributeur.aanTeSpreken k op = maakte ∧ Marktdeelnemer.onlineplatform.aanTeSpreken k op = maakte := by
  cases maakte <;> decide +kernel

/-- **De werkplaats die met toestemming van de fabrikant ombouwt, geldt niet als fabrikant** (lid 2); zonder die toestemming wel, als zij het product daarna in de handel brengt. -/
theorem art6_187_lid2_werkplaats (d : Dag) (stemdeIn : Bool) : Marktdeelnemer.wijziger.aanTeSpreken { fabrikantInUnie := true, wijziger := some { fabrikantInUnie := true, aanpassing := { wijziging := .zonderDrempel true true, fabrikantStemdeIn := stemdeIn, daarna := { handelsactiviteit := true, opUniemarktVerstrekt := true, eersteKeer := true } } } } d = !stemdeIn ∧
    Marktdeelnemer.wijziger.aanTeSpreken { fabrikantInUnie := true } d = false := by cases stemdeIn <;> exact ⟨rfl, rfl⟩

/-- **Een Duitse fiets, in China omgebouwd tot snelle e-bike en hier ingevoerd**: de importeur van de omgebouwde fiets is aan te spreken, want de Chinese ombouwer geldt als fabrikant. Een importeur van de oorspronkelijke fiets is dat niet. Bouwt een bedrijf in de Unie om, of stemde de fabrikant in, dan valt
ook de importeur van de omgebouwde fiets af. -/
theorem art6_187_lid2_importeur (d : Dag) (inUnie stemdeIn : Bool) : let k : Productketen := { fabrikantInUnie := true, wijziger := some { fabrikantInUnie := inUnie, aanpassing := { wijziging := .zonderDrempel true true, fabrikantStemdeIn := stemdeIn, daarna := { handelsactiviteit := true, opUniemarktVerstrekt := true, eersteKeer := true } } } }
    (Marktdeelnemer.importeur .gewijzigdProduct).aanTeSpreken k d = (!inUnie && !stemdeIn) ∧ (Marktdeelnemer.fulfilmentdienstverlener .gewijzigdProduct).aanTeSpreken k d = (!inUnie && !stemdeIn) ∧ (Marktdeelnemer.importeur .product).aanTeSpreken k d = false ∧
    (Marktdeelnemer.importeur .gewijzigdProduct).aanTeSpreken { fabrikantInUnie := false } d = false := by cases inUnie <;> cases stemdeIn <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- **De webwinkel die buiten de fabrikant om een slechte accu inbouwt, staat zelf voor het apparaat in** als de maand voorbij is (lid 3). De fabrikanten van het apparaat en van de accu niet, want de fabrikant van het apparaat had er geen zeggenschap over. Is de accu niet gebrekkig of maakte zij het apparaat
niet gebrekkig, dan de winkel ook niet. -/
theorem art6_187_lid3_inbouw : let accu : Componentketen := { fabrikantInUnie := false, maakteProductGebrekkig := true, fabrikantStemdeIn := false }; let k (a : Componentketen) : Productketen := { fabrikantInUnie := true, productGebrekkig := false, component := some a, identiteitOnbekend := true, verzoekOp := some (Datum.nr ⟨2026, 12, 15⟩) }
    let wie (m : Marktdeelnemer) (a : Componentketen) := m.aanTeSpreken (k a) (Datum.nr ⟨2027, 2, 1⟩)
    wie .distributeur accu = true ∧ wie .fabrikant accu = false ∧ wie .fabrikantComponent accu = false ∧ wie .distributeur { accu with gebrekkig := false } = false ∧ wie .distributeur { accu with maakteProductGebrekkig := false } = false ∧
    wie .distributeur { accu with soort := .voorwerpOfGrondstof false } = false := by decide +kernel

/-- **Een werkplaats bouwt zonder de fabrikant een slechte Chinese accu in een fiets en verkoopt die als snelle e-bike**: zij geldt als fabrikant (lid 2), dus zijn de werkplaats, de fabrikant van de accu en de importeur van de accu aan te spreken. De fabrikant van de fiets niet. Geldt de werkplaats niet als
fabrikant, omdat de wijziging niet ingrijpend is, of heeft zij niets over de fiets met die accu te zeggen, dan valt ook de keten van de accu af. -/
theorem art6_187_lid2_accu (d : Dag) (ingrijpend stemdeIn updates maakte : Bool) :
    let accu : Componentketen := { fabrikantInUnie := false, maakteProductGebrekkig := maakte, fabrikantStemdeIn := false, wijzigerStemdeIn := stemdeIn, wijzigerKanUpdatesLeveren := updates }
    let ombouw : Aanpassing := { wijziging := .volgensVeiligheidsregels ingrijpend, daarna := { handelsactiviteit := true, opUniemarktVerstrekt := true, eersteKeer := true } }
    let k : Productketen := { fabrikantInUnie := true, productGebrekkig := false, component := some accu, wijziger := some { fabrikantInUnie := true, aanpassing := ombouw } }
    Marktdeelnemer.wijziger.aanTeSpreken k d = (ingrijpend && (stemdeIn || updates)) ∧ Marktdeelnemer.fabrikantComponent.aanTeSpreken k d = (ingrijpend && (stemdeIn || updates) && maakte) ∧ (Marktdeelnemer.importeur .component).aanTeSpreken k d = (ingrijpend && (stemdeIn || updates) && maakte) ∧
    Marktdeelnemer.fabrikant.aanTeSpreken k d = false := by cases ingrijpend <;> cases stemdeIn <;> cases updates <;> cases maakte <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- **Wie de in China omgebouwde Duitse fiets invoert, is importeur van het gewijzigde product en als zodanig aan te spreken** (art. 6:184a lid 1 onder o met 6:187 lid 2); wie de oorspronkelijke fiets invoerde, niet. Is er geen importeur of gemachtigde in de Unie, dan geldt voor een magazijn hetzelfde. Wie een component maakt, is daarvan de fabrikant. Ombouwer en importeur bieden de fiets hier allebei "voor het eerst" op de markt aan; die spanning lost de tekst niet op. -/
theorem art6_187_rolEnKeten (d : Dag) : let handel : Marktgang := { handelsactiviteit := true, opUniemarktVerstrekt := true, eersteKeer := true }; let k : Productketen := { fabrikantInUnie := true, wijziger := some { fabrikantInUnie := false, aanpassing := { wijziging := .zonderDrempel true true, daarna := handel } } }
    let importeur (van : Ketendeel) := (({} : Makersrol).alsMarktdeelnemer van { handel with uitDerdeLand := true }).any (·.aanTeSpreken k d); let magazijn (van : Ketendeel) := (({} : Makersrol).alsMarktdeelnemer van {} (some { handelsactiviteit := true, diensten := [.opslag, .verpakking] })).any (·.aanTeSpreken k d)
    importeur .gewijzigdProduct = true ∧ importeur .product = false ∧ magazijn .gewijzigdProduct = true ∧ magazijn .product = false ∧ ({ maakt := true } : Makersrol).alsMarktdeelnemer .component handel = some .fabrikantComponent := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **De winkel ontkomt door binnen een maand een naam te noemen.** Verzoek op 15 december 2026: antwoord op 15 januari 2027 is op tijd, een maandag later niet meer. Vroeg niemand hem iets, dan is hij in deze lezing niet aansprakelijk. -/
theorem art6_187_lid3_winkel : let k (n : Dag) : Productketen := { fabrikantInUnie := false, identiteitOnbekend := true, verzoekOp := some (Datum.nr ⟨2026, 12, 15⟩), naamGenoemdOp := some n }
    Marktdeelnemer.distributeur.aanTeSpreken (k (Datum.nr ⟨2027, 1, 15⟩)) (Datum.nr ⟨2027, 2, 1⟩) = false ∧ Marktdeelnemer.distributeur.aanTeSpreken (k (Datum.nr ⟨2027, 1, 18⟩)) (Datum.nr ⟨2027, 2, 1⟩) = true ∧
    Marktdeelnemer.onlineplatform.aanTeSpreken (k (Datum.nr ⟨2027, 1, 18⟩)) (Datum.nr ⟨2027, 2, 1⟩) = false ∧
    Marktdeelnemer.distributeur.aanTeSpreken { fabrikantInUnie := false, identiteitOnbekend := true } (Datum.nr ⟨2027, 2, 1⟩) = false ∧
    ({ fabrikantInUnie := false, naamGenoemdOp := some (Datum.nr ⟨2027, 1, 15⟩) } : Productketen).opTijdGenoemd = false := by decide +kernel

/-! ## Verweren (art. 6:185) -/

/-- Een factor waarbij een later gebrek toch voor rekening van de marktdeelnemer blijft als de fabrikant daarover zeggenschap heeft (art. 6:185 lid 2). -/
@[artikel "6:185" 2]
inductive Zeggenschapsfactor where
  | bijbehorendeDienst
  /-- Software, ook updates en upgrades. -/
  | software
  /-- Er ontbrak een update die nodig was om de veiligheid te handhaven. -/
  | ontbrekendeUpdate
  | ingrijpendeWijziging
  deriving DecidableEq, Repr

/-- De verweren van art. 6:185 lid 1. -/
@[artikel "6:185" 1, artikel "6:185" 2]
inductive Productverweer where
  /-- a: niet in de handel gebracht of in gebruik gesteld. `g`: wat hij wel met het product deed. -/
  | nietInHandel (g : Marktgang)
  /-- b: niet op de markt aangeboden. -/
  | nietAangeboden (g : Marktgang)
  /-- c: aannemelijk is dat het gebrek er toen niet was of later ontstond. `door`: het gebrek is te wijten aan deze factor; `zeggenschap`: de fabrikant heeft daarover zeggenschap (art. 6:184a lid 2); bij een ingrijpende wijziging is dat `Aanpassing.fabrikantHeeftZeggenschap`. -/
  | gebrekLaterOntstaan (door : Option Zeggenschapsfactor) (zeggenschap : Bool)
  /-- d: het gebrek volgt uit de overeenstemming met wettelijke voorschriften. -/
  | wettelijkVoorschrift
  /-- e: volgens de objectieve stand van wetenschap en techniek was het gebrek niet te ontdekken, toen het in de handel kwam of zolang de fabrikant zeggenschap had. -/
  | nietTeOntdekken
  /-- f: het gebrek is toe te schrijven aan het ontwerp van het eindproduct of aan instructies van de fabrikant daarvan. -/
  | ontwerpEindproduct
  /-- g: het gebrek houdt verband met een onderdeel waarop zijn wijziging geen betrekking heeft. -/
  | anderOnderdeelDanGewijzigd
  deriving DecidableEq, Repr

/-- Art. 6:185 lid 1 en 2: bevrijdt dit verweer deze deelnemer? -/
@[artikel "6:185" 1, artikel "6:185" 2]
def Productverweer.slaagt (v : Productverweer) (m : Marktdeelnemer) : Bool := match v with
  | .nietInHandel g => !g.inHandel && !g.inGebruik && match m with
    | .fabrikant | .wijziger | .fabrikantComponent | .importeur _ => true
    | _ => false
  | .nietAangeboden g => m == .distributeur && !g.opDeMarkt
  | .gebrekLaterOntstaan door z => !(door.isSome && z)
  | .wettelijkVoorschrift | .nietTeOntdekken => true
  | .ontwerpEindproduct => m == .fabrikantComponent
  | .anderOnderdeelDanGewijzigd => m == .wijziger

/-- **"Het lek kwam pas door een latere update" helpt een fabrikant niet die de updates zelf kan uitbrengen**, ook niet als hij juist naliet er een uit te brengen. Bij roest door slecht onderhoud slaagt het verweer wel. -/
theorem art6_185_lid2_update (v : Bool) (m : Marktdeelnemer) (f : Zeggenschapsfactor) : [Zeggenschapsfactor.bijbehorendeDienst, .software, .ontbrekendeUpdate].all (fun f => !(Productverweer.gebrekLaterOntstaan (some f) (zeggenschapFabrikant v true)).slaagt m) = true ∧
    (Productverweer.gebrekLaterOntstaan none (zeggenschapFabrikant v true)).slaagt m = true ∧ (Productverweer.gebrekLaterOntstaan (some f) (zeggenschapFabrikant false false)).slaagt m = true := by
  simp [Productverweer.slaagt, zeggenschapFabrikant]

/-- **Na een ingrijpende wijziging is er altijd één die ervoor instaat.** Wie wijzigde en het product op de markt bracht, geldt als fabrikant precies als de oorspronkelijke fabrikant zich erop kan beroepen dat het gebrek pas door die wijziging ontstond. -/
theorem art6_185_lid2_wijziging (a : Aanpassing) (hw : a.wijziging.ingrijpend = true) (hd : a.daarna.inHandel = true) : a.alsFabrikant = (Productverweer.gebrekLaterOntstaan (some .ingrijpendeWijziging) a.fabrikantHeeftZeggenschap).slaagt .fabrikant := by
  cases hz : a.fabrikantHeeftZeggenschap <;> simp [Aanpassing.alsFabrikant, Productverweer.slaagt, hw, hd, hz]

/-- **Wie een omgebouwd product verkoopt, kan niet zeggen dat hij het niet in de handel bracht**, ook al was het oude product al eerder verkocht: wie als fabrikant geldt, heeft dat verweer per definitie niet (onder a). -/
theorem art6_185_a_wijziger (a : Aanpassing) (h : a.alsFabrikant = true) : (Productverweer.nietInHandel a.daarna).slaagt .wijziger = false := by
  cases hi : a.daarna.inHandel <;> cases hg : a.daarna.inGebruik <;> simp_all [Aanpassing.alsFabrikant, Productverweer.slaagt]

/-- **Dezelfde grens loopt door naar de bezitter.** Houdt de fabrikant zeggenschap, dan is hij aansprakelijk en de bezitter niet (art. 6:173 lid 2); ontstond het gebrek later buiten hem om, dan is het andersom. -/
theorem art6_185_en_173 (f : Zeggenschapsfactor) (z : Bool) : (Risicobron.roerendeZaak false true true true (some ⟨true, z⟩)).vestigt true = (Productverweer.gebrekLaterOntstaan (some f) z).slaagt .fabrikant := by cases z <;> rfl

/-! ## Het bewijs (art. 6:188) -/

/-- Het tekort aan veiligheid dat de eiser bewijst (art. 6:186 en 6:188 lid 1). -/
@[artikel "6:186" 1, artikel "6:188" 1]
structure Veiligheidstekort where
  /-- Waarop het oordeel over de verwachte veiligheid steunt. -/
  redenen : List Productomstandigheid := []
  biedtVerwachteVeiligheid : Bool := false
  biedtVereisteVeiligheid : Bool := true
  deriving DecidableEq, Repr

/-- Is het product door dit tekort gebrekkig (art. 6:186)? -/
@[artikel "6:186" 1, artikel "6:186" 2]
def Veiligheidstekort.gebrekkig (t : Veiligheidstekort) : Bool := art6_186_gebrekkig t.redenen t.biedtVerwachteVeiligheid t.biedtVereisteVeiligheid

/-- Wat de eiser aantoont, en wat de gedaagde achterhield (art. 6:188). -/
@[artikel "6:188" 1, artikel "6:188" 2, artikel "6:188" 3, artikel "6:188" 4]
structure Productbewijs where
  /-- Lid 1: het gebrek dat hij bewijst. -/
  bewezenTekort : Option Veiligheidstekort := none
  verbandBewezen : Bool := false
  schadeBewezen : Bool := true
  /-- Lid 2 onder a: het verzoek om bewijsmateriaal (art. 194 en 195 Rv), en of de gedaagde het gaf. -/
  inzage : Option (Inzageverzoek × Bool) := none
  /-- Lid 2 onder b: het product voldoet niet aan dwingende veiligheidsvoorschriften die tegen dit risico beschermen. -/
  inStrijdMetVeiligheidsvoorschrift : Bool := false
  /-- Lid 2 onder c: de schade is veroorzaakt door een kennelijk disfunctioneren bij te verwachten gebruik of onder normale omstandigheden. -/
  kennelijkDisfunctioneren : Bool := false
  /-- Lid 3: de soort schade strookt doorgaans met het gebrek. -/
  schadePastBijGebrek : Bool := false
  /-- Lid 4 onder a: buitensporige moeilijkheden, vooral door technische of wetenschappelijke complexiteit, ondanks toegang tot bewijs. -/
  buitensporigMoeilijk : Bool := false
  /-- Lid 4 onder b: het is waarschijnlijk dat het product gebrekkig is, of dat het verband bestaat. -/
  gebrekWaarschijnlijk : Bool := false
  verbandWaarschijnlijk : Bool := false
  /-- Een vermoeden dat de gedaagde weerlegt. -/
  gebrekWeerlegd : Bool := false
  verbandWeerlegd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:188 lid 2 onder a: de gedaagde moest inzage geven en deed dat niet. Leeskeuze: de plicht volgt al uit art. 194 lid 2 Rv, zodra erom is gevraagd. Andere lezing, omdat het lid ook art. 195 noemt: pas als de rechter het heeft bevolen. -/
@[artikel "6:188" 2]
def Productbewijs.inzageGeweigerd (b : Productbewijs) : Bool := b.inzage.any fun (v, gegeven) => v.moetGeven && !gegeven

/-- Staat het gebrek vast (art. 6:188 lid 1, 2 en 4)? -/
@[artikel "6:188" 1, artikel "6:188" 2, artikel "6:188" 4]
def Productbewijs.gebrekVast (b : Productbewijs) : Bool := b.bewezenTekort.any (·.gebrekkig) ||
  ((b.inzageGeweigerd || b.inStrijdMetVeiligheidsvoorschrift || b.kennelijkDisfunctioneren || (b.buitensporigMoeilijk && b.gebrekWaarschijnlijk)) && !b.gebrekWeerlegd)

/-- Staat het verband tussen gebrek en schade vast (art. 6:188 lid 1, 3 en 4)? Leeskeuze: "vastgesteld" in lid 3 is ook een gebrek dat volgens lid 2 of 4 wordt vermoed en niet is weerlegd. Andere lezing: alleen een bewezen gebrek. -/
@[artikel "6:188" 1, artikel "6:188" 3, artikel "6:188" 4]
def Productbewijs.verbandVast (b : Productbewijs) : Bool := b.verbandBewezen || (((b.gebrekVast && b.schadePastBijGebrek) || (b.buitensporigMoeilijk && b.verbandWaarschijnlijk)) && !b.verbandWeerlegd)

/-- Alle drie moeten vaststaan: het gebrek, de schade en het verband. -/
@[artikel "6:188" 1]
def Productbewijs.geleverd (b : Productbewijs) : Bool := b.gebrekVast && b.schadeBewezen && b.verbandVast

/-- **Een oven die spontaan ontploft, hoeft niemand technisch te doorgronden.** Kennelijk disfunctioneren en schade die daarbij past, zijn samen genoeg, tot de fabrikant het weerlegt. De schade zelf moet de eiser altijd bewijzen. -/
theorem art6_188_oven : let b : Productbewijs := { kennelijkDisfunctioneren := true, schadePastBijGebrek := true }
    b.geleverd = true ∧ ({ b with gebrekWeerlegd := true } : Productbewijs).geleverd = false ∧ ({ b with schadeBewezen := false } : Productbewijs).geleverd = false ∧ ({} : Productbewijs).geleverd = false := by decide

/-- **Wie alleen bewijst dat er een betere versie bestaat, bewijst geen gebrek** (art. 6:186 lid 2), en krijgt dus ook met schade die erbij past niets. -/
theorem art6_188_nieuweVersie : ({ bewezenTekort := some { redenen := [.beterProductBestaat] }, schadePastBijGebrek := true } : Productbewijs).geleverd = false ∧ ({ bewezenTekort := some { redenen := [.beterProductBestaat, .terugroeping] }, schadePastBijGebrek := true } : Productbewijs).geleverd = true := by decide

/-- **Wie de broncode achterhoudt die hij moest laten zien, krijgt het vermoeden tegen zich.** Mocht hij weigeren, bijvoorbeeld om een gewichtige reden, dan niet. -/
theorem art6_188_broncode (v : Inzageverzoek) (hs : v.moetGeven = true) : ({ inzage := some (v, false) } : Productbewijs).gebrekVast = true ∧ ({ inzage := some (v, true) } : Productbewijs).gebrekVast = false ∧
    ({ inzage := some ({ v with gewichtigeRedenen := true }, false) } : Productbewijs).gebrekVast = false := by
  refine ⟨by simp [Productbewijs.gebrekVast, Productbewijs.inzageGeweigerd, hs], by simp [Productbewijs.gebrekVast, Productbewijs.inzageGeweigerd], by simp [Productbewijs.gebrekVast, Productbewijs.inzageGeweigerd, Inzageverzoek.moetGeven]⟩

/-- **Het vermoeden geldt waar de rechter ook een bevel had kunnen geven** (art. 195 lid 1 Rv): is de gedaagde partij bij de rechtsbetrekking en geeft hij niets, dan wordt het gebrek vermoed als zo'n bevel mogelijk was, en anders niet. -/
theorem art6_188_bevel (v : Inzageverzoek) (o : Bool) (h : v.houderIsPartij = true) : ({ inzage := some (v, false) } : Productbewijs).gebrekVast = (v.beslissing o == .bevelWederpartij) := by
  cases hm : v.moetGeven <;> simp [Productbewijs.gebrekVast, Productbewijs.inzageGeweigerd, Inzageverzoek.beslissing, h, hm]

/-! ## Welke schade (art. 6:190) -/

/-- De schade van de benadeelde (art. 6:190). -/
@[artikel "6:190"]
inductive Productschade where
  /-- a: overlijden, lichamelijk of geestelijk letsel. -/
  | persoon
  /-- b: een zaak. `hetProductZelf`; `doorOnderdeelErin`: het is het product waarin de fabrikant de gebrekkige component had verwerkt; `alleenBeroep`: uitsluitend voor beroepsdoeleinden gebruikt. -/
  | zaak (hetProductZelf doorOnderdeelErin alleenBeroep : Bool)
  /-- c: gegevens. `voorBeroep`: voor beroepsdoeleinden gebruikt. -/
  | gegevens (voorBeroep : Bool)
  /-- Andere schade, zoals gederfde winst zonder zaakschade. -/
  | ander
  deriving DecidableEq, Repr

/-- Art. 6:185 lid 1 en 6:190: valt deze schade onder de afdeling? Alleen schade van een natuurlijke persoon. -/
@[artikel "6:185" 1, artikel "6:190"]
def Productschade.vergoed (s : Productschade) (vanNatuurlijkePersoon : Bool) : Bool := vanNatuurlijkePersoon && match s with
  | .persoon => true
  | .zaak zelf onderdeel beroep => !zelf && !onderdeel && !beroep
  | .gegevens b => !b
  | .ander => false

/-- **Een auto die ook privé rijdt telt mee, gegevens die ook voor het werk dienen niet.** Zaken vallen pas weg als zij "uitsluitend" voor het beroep worden gebruikt; bij gegevens staat dat woord er niet. -/
theorem art6_190_gemengdGebruik : (Productschade.zaak false false false).vergoed true = true ∧ (Productschade.gegevens true).vergoed true = false ∧ (Productschade.zaak false false true).vergoed true = false ∧ (Productschade.zaak true false false).vergoed true = false ∧
    ∀ s : Productschade, s.vergoed false = false := by refine ⟨rfl, rfl, rfl, rfl, fun s => rfl⟩

/-- **Gemiste winst zonder letsel, kapotte zaak of verloren gegevens valt buiten de afdeling**; letsel valt er altijd onder. -/
theorem art6_190_andereSchade : Productschade.ander.vergoed true = false ∧ Productschade.persoon.vergoed true = true := ⟨rfl, rfl⟩

/-! ## Termijnen (art. 6:191 en 6:191a) -/

/-- De dagen die voor de termijnen tellen. -/
@[artikel "6:191", artikel "6:191a" 1, artikel "6:191a" 2]
structure Producttermijnen where
  /-- De dag waarop het product waarvoor de aangesprokene instaat, in de handel kwam of in gebruik werd gesteld: voor de oorspronkelijke fabrikant zijn eigen product, voor wie het ingrijpend wijzigde het gewijzigde. -/
  ingang : Dag
  /-- Art. 6:191a lid 1 onder b: is het product ingrijpend gewijzigd, de dag waarop het daarna op de markt werd aangeboden of in gebruik werd gesteld. -/
  naWijziging : Option Dag := none
  /-- De dag waarop de benadeelde de schade, het gebrek en de aansprakelijke kende of had moeten kennen. -/
  bekend : Option Dag := none
  /-- Art. 6:191a lid 2: door de latentietijd van lichamelijk letsel kon hij niet binnen tien jaar een vordering instellen. -/
  latentLetsel : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:191: de laatste dag van de verjaring, drie jaar vanaf de dag van de bekendheid zelf. -/
@[artikel "6:191"]
def Producttermijnen.verjaartNa (t : Producttermijnen) : Option Dag := t.bekend.map fun b => ({ feit := b, jaren := 3, dagZelfTeltMee := true } : Verjaringstermijn).laatsteDag

/-- Art. 6:191a: de laatste dag van het recht: tien jaar, of vijfentwintig bij latent letsel. Dit is een vervaltermijn; stuiten kan niet. Bij een ingrijpend gewijzigd product telt de dag daarna (lid 1 onder b); de tekst maakt daarbij geen verschil tussen de fabrikant en wie het wijzigde. -/
@[artikel "6:191a" 1, artikel "6:191a" 2]
def Producttermijnen.vervaltNa (t : Producttermijnen) : Dag := ({ feit := t.naWijziging.getD t.ingang, jaren := if t.latentLetsel then 25 else 10, dagZelfTeltMee := true } : Verjaringstermijn).laatsteDag

/-- Is de vordering op dag `op` nog op tijd? `stuitingen` verlengen alleen de verjaring. -/
@[artikel "6:191", artikel "6:191a" 1]
def Producttermijnen.opTijd (t : Producttermijnen) (op : Dag) (stuitingen : List Stuiting := []) : Bool := decide (op ≤ t.vervaltNa) && !(t.verjaartNa.any fun v => isVerjaard (verjaringMet v 3 stuitingen) op)

/-- **Tien jaar na de verkoop is het voorbij, ook als het gebrek pas dan blijkt.** Alleen bij letsel dat zich laat openbaart, zoals door asbest, is er vijfentwintig jaar. Verkocht op 10 december 2026. -/
theorem art6_191a_tienJaar : let t : Producttermijnen := { ingang := Datum.nr ⟨2026, 12, 10⟩ }
    t.opTijd (Datum.nr ⟨2036, 12, 9⟩) = true ∧ t.opTijd (Datum.nr ⟨2036, 12, 10⟩) = false ∧ ({ t with latentLetsel := true } : Producttermijnen).opTijd (Datum.nr ⟨2051, 12, 9⟩) = true := by decide +kernel

/-- **Weten kost tijd**: wie op 1 februari 2027 alles weet, heeft tot en met 31 januari 2030. Bij een gewone schadevordering is dat vijf jaar (art. 3:310 lid 1). -/
theorem art6_191_drieJaar : ({ ingang := Datum.nr ⟨2026, 12, 10⟩, bekend := some (Datum.nr ⟨2027, 2, 1⟩) } : Producttermijnen).verjaartNa = some (Datum.nr ⟨2030, 1, 31⟩) ∧
    (Vordering.schade (some (Datum.nr ⟨2027, 2, 1⟩)) (Datum.nr ⟨2027, 2, 1⟩)).laatsteDag = some (Datum.nr ⟨2032, 2, 1⟩) := by decide +kernel

/-! ## Alles bij elkaar (art. 6:185, 6:189, 6:192 en 6:193) -/

/-- Een vordering wegens een gebrekkig product. -/
@[artikel "6:185" 1, artikel "6:185" 3, artikel "6:185" 4]
structure Productgeval where
  vorm : Productvorm := .roerendeZaak
  wie : Marktdeelnemer
  keten : Productketen
  bewijs : Productbewijs
  schade : Productschade
  natuurlijkePersoon : Bool := true
  termijnen : Producttermijnen
  verweren : List Productverweer := []
  /-- Wat de verjaring stuitte (art. 3:316–3:319). -/
  stuitingen : List Stuiting := []
  /-- Lid 3: schuld van de benadeelde zelf. De `houder` van art. 6:101 lid 2 telt hier niet: is de benadeelde niet voor hem aansprakelijk, dan is hij een derde als in lid 4. -/
  eigenSchuld : EigenSchuld := {}
  /-- Lid 3: schuld van "een persoon voor wie de benadeelde aansprakelijk is", met hetzelfde gewicht als in `eigenSchuld`. -/
  schuldVanWieHijInstaat : Nat := 0
  /-- Lid 4: ook de gedraging van een derde droeg bij. -/
  medeDoorDerde : Bool := false
  /-- Art. 6:192 lid 1: de aansprakelijkheid is jegens de benadeelde uitgesloten of beperkt. -/
  uitgesloten : Bool := false
  /-- Art. 6:184a lid 3 onder b: de schade komt door een nucleair ongeval, en een van de verdragen geeft recht op vergoeding van deze schade. -/
  nucleairOngeval : Bool := false
  verdragGeeftRecht : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:192 lid 1: heeft een beding dat de aansprakelijkheid jegens de benadeelde uitsluit of beperkt, werking? -/
@[artikel "6:192" 1]
def art6_192_lid1_bedingWerkt (jegensBenadeelde : Bool) : Bool := !jegensBenadeelde

/-- Is de aangesprokene op dag `op` aansprakelijk volgens de nieuwe afdeling 3? -/
@[artikel "6:185" 1, artikel "6:185" 2, artikel "6:192" 1]
def Productgeval.aansprakelijk (p : Productgeval) (op : Dag) : Bool :=
  OvergangswetNieuwBurgerlijkWetboek.art189aa_nieuwRecht p.termijnen.ingang && p.vorm.product && !art6_184a_lid3_nucleair p.nucleairOngeval p.verdragGeeftRecht && p.wie.aanTeSpreken p.keten op && p.bewijs.geleverd && p.schade.vergoed p.natuurlijkePersoon &&
    p.termijnen.opTijd op p.stuitingen && !p.verweren.any (·.slaagt p.wie) && !(p.uitgesloten && art6_192_lid1_bedingWerkt true)

/-- Art. 6:185 lid 3 en 4: het bedrag, verminderd wegens schuld van de benadeelde of van iemand voor wie hij aansprakelijk is, nooit wegens het gedrag van een derde. -/
@[artikel "6:185" 3, artikel "6:185" 4]
def Productgeval.vergoeding (p : Productgeval) (op : Dag) (schade : Nat) : Nat := if p.aansprakelijk op then ({ p.eigenSchuld with benadeelde := p.eigenSchuld.benadeelde + p.schuldVanWieHijInstaat } : EigenSchuld).vergoeding schade else 0

/-- **"Geen aansprakelijkheid voor schade" op de doos betekent niets.** -/
theorem art6_192_opDeDoos (p : Productgeval) (d : Dag) : ({ p with uitgesloten := true } : Productgeval).aansprakelijk d = ({ p with uitgesloten := false } : Productgeval).aansprakelijk d := by
  simp [Productgeval.aansprakelijk, art6_192_lid1_bedingWerkt]

/-- **Dat ook een ander fout zat, kost het slachtoffer niets**, ook niet als die ander de zaak voor hem in handen had. -/
theorem art6_185_lid4_derde (p : Productgeval) (d : Dag) (s h : Nat) : ({ p with medeDoorDerde := true } : Productgeval).vergoeding d s = ({ p with medeDoorDerde := false } : Productgeval).vergoeding d s ∧
    ({ p with eigenSchuld := { p.eigenSchuld with houder := h } } : Productgeval).vergoeding d s = p.vergoeding d s ∧ p.vergoeding d s ≤ s := by
  refine ⟨rfl, rfl, ?_⟩
  unfold Productgeval.vergoeding
  split
  · exact EigenSchuld.vergoeding_hoogstens _ _ _
  · exact Nat.zero_le _

/-- **De eigen fout van het slachtoffer kost hem wel geld, en die van zijn kind of werknemer voor wie hij aansprakelijk is net zo goed** (lid 3). Bij gelijke schuld blijft van € 1.000 de helft over; eist de billijkheid dat, dan niets. -/
theorem art6_185_lid3_eigenSchuld (p : Productgeval) (d : Dag) (h : p.aansprakelijk d = true) : let met (e : EigenSchuld) (n : Nat) := ({ p with eigenSchuld := e, schuldVanWieHijInstaat := n } : Productgeval).vergoeding d 100000
    met {} 0 = 100000 ∧ met { benadeelde := 1 } 0 = 50000 ∧ met {} 1 = 50000 ∧ met { benadeelde := 1 } 1 = 33333 ∧ met { billijkheid := some 0 } 1 = 0 := by
  have ha (e : EigenSchuld) (n : Nat) : ({ p with eigenSchuld := e, schuldVanWieHijInstaat := n } : Productgeval).aansprakelijk d = true := h
  simp only [Productgeval.vergoeding, ha, ite_true]
  decide

/-- **Een oud product valt buiten deze regels**, hoe gebrekkig het ook is: wat voor 9 december 2026 in de handel kwam, volgt het oude recht. -/
theorem art6_185_oudProduct (p : Productgeval) (d : Dag) (h : p.termijnen.ingang < OvergangswetNieuwBurgerlijkWetboek.productrechtVanaf) : p.aansprakelijk d = false := by
  simp [Productgeval.aansprakelijk, OvergangswetNieuwBurgerlijkWetboek.art189aa_nieuwRecht, Nat.not_le.2 h]

/-- **Een geval van begin tot eind.** Een oplader uit januari 2027 ontploft; de Europese fabrikant is aansprakelijk, een distributeur die niemand iets vroeg niet, en de schade aan de oplader zelf telt niet. -/
theorem art6_185_oplader : let p : Productgeval := { wie := .fabrikant, keten := { fabrikantInUnie := true }, bewijs := { kennelijkDisfunctioneren := true, schadePastBijGebrek := true }, schade := .zaak false false false,
                                                     termijnen := { ingang := Datum.nr ⟨2027, 1, 4⟩, bekend := some (Datum.nr ⟨2027, 6, 1⟩) } }
    let op := Datum.nr ⟨2027, 9, 1⟩
    p.aansprakelijk op = true ∧ ({ p with wie := .distributeur } : Productgeval).aansprakelijk op = false ∧ ({ p with schade := .zaak true false false } : Productgeval).aansprakelijk op = false ∧
    ({ p with verweren := [.nietTeOntdekken] } : Productgeval).aansprakelijk op = false := by decide +kernel

/-- **Ombouwen geeft de oude fabrikant het nieuwe recht niet.** Zijn product uit 2020 valt onder het oude recht, ook al wijzigde een ander het in 2027 ingrijpend; wie het ombouwde en doorverkocht, valt onder het nieuwe. De tien jaar tellen dan vanaf 2027. -/
theorem art6_191a_ombouw : let ombouwOp := Datum.nr ⟨2027, 3, 1⟩; let op := Datum.nr ⟨2027, 9, 1⟩
    let p : Productgeval := { wie := .fabrikant, keten := { fabrikantInUnie := true, wijziger := some { fabrikantInUnie := true, aanpassing := { wijziging := .zonderDrempel true true, daarna := { handelsactiviteit := true, opUniemarktVerstrekt := true, eersteKeer := true } } } }, bewijs := { bewezenTekort := some {}, verbandBewezen := true }, schade := .persoon, termijnen := { ingang := Datum.nr ⟨2020, 3, 1⟩, naWijziging := some ombouwOp } }
    p.aansprakelijk op = false ∧ ({ p with wie := .wijziger, termijnen := { ingang := ombouwOp, naWijziging := some ombouwOp } } : Productgeval).aansprakelijk op = true ∧
    ({ ingang := Datum.nr ⟨2026, 12, 10⟩, naWijziging := some ombouwOp } : Producttermijnen).vervaltNa = Datum.nr ⟨2037, 2, 28⟩ := by decide +kernel

/-- **Een aanmaning houdt de vordering in leven, en een kernongeval sluit haar alleen uit als een verdrag recht geeft.** Bekend op 1 februari 2027, aangemaand op 1 juni 2028, gevorderd op 1 maart 2030. -/
theorem art6_185_aanmaningEnKernongeval : let p : Productgeval := { wie := .fabrikant, keten := { fabrikantInUnie := true }, bewijs := { bewezenTekort := some {}, verbandBewezen := true }, schade := .persoon, termijnen := { ingang := Datum.nr ⟨2027, 1, 4⟩, bekend := some (Datum.nr ⟨2027, 2, 1⟩) } }
    let aanmaning : Stuiting := ⟨Datum.nr ⟨2028, 6, 1⟩, .nieuweTermijn (Datum.nr ⟨2028, 6, 1⟩)⟩; let laat := Datum.nr ⟨2030, 3, 1⟩; let vroeg := Datum.nr ⟨2027, 9, 1⟩
    p.aansprakelijk laat = false ∧ ({ p with stuitingen := [aanmaning] } : Productgeval).aansprakelijk laat = true ∧
    ({ p with nucleairOngeval := true } : Productgeval).aansprakelijk vroeg = true ∧ ({ p with nucleairOngeval := true, verdragGeeftRecht := true } : Productgeval).aansprakelijk vroeg = false := by decide +kernel

/-- Art. 6:189: zijn verschillende personen volgens art. 6:185 lid 1 voor dezelfde schade aansprakelijk, dan is ieder dat voor het geheel. -/
@[artikel "6:189"]
def art6_189_verdeling (aansprakelijken : Nat) : Option VerdelingAansprakelijkheid := art6_102_verdeling aansprakelijken true

/-- Art. 6:192 lid 2: is ook een derde aansprakelijk die het product niet in beroep of bedrijf gebruikt, dan kan niet te zijnen nadele van de regels over regres worden afgeweken. Uitkomst: het deel van die derde. -/
@[artikel "6:192" 2]
def art6_192_lid2_deelDerde (volgensWet volgensBeding : Nat) (derdeGebruiktInBedrijf : Bool) : Nat := if derdeGebruiktInBedrijf then volgensBeding else min volgensWet volgensBeding

/-- **De particulier die een gebrekkige ladder uitleende, betaalt onderling nooit meer dan de wet zegt**, wat de fabrikant ook in de voorwaarden zette. -/
theorem art6_192_lid2_ladder (s w b : Nat) : art6_192_lid2_deelDerde w b false ≤ w ∧ art6_192_lid2_deelDerde w b true = b ∧ (art6_189_verdeling 2).map (·.teVorderen s 2) = some (s, 1) := by
  refine ⟨Nat.min_le_left _ _, rfl, by simp [art6_189_verdeling, art6_102_verdeling, VerdelingAansprakelijkheid.teVorderen]⟩

/-- Art. 6:193: de benadeelde houdt daarnaast al zijn andere rechten, op een andere grond dan het gebrek volgens deze afdeling. -/
@[artikel "6:193"]
def art6_193_kanVorderen (volgensAfdeling3 andereGrond : Bool) : Bool := volgensAfdeling3 || andereGrond

/-- **Na tien jaar blijft de gewone onrechtmatige daad over.** Daarvoor moet het slachtoffer wel schuld van de fabrikant aantonen. -/
theorem art6_193_naTienJaar (p : Productgeval) (o : OnrechtmatigeDaad) (d : Dag) (h : p.termijnen.opTijd d p.stuitingen = false) : art6_193_kanVorderen (p.aansprakelijk d) o.vergoedingsplicht = o.vergoedingsplicht := by
  simp [art6_193_kanVorderen, Productgeval.aansprakelijk, h]

/-- **Een nucleair ongeval, een ingrijpende wijziging en een digitale dienst: drie grenzen van de afdeling.** Geeft geen verdrag recht op vergoeding, dan geldt de afdeling ook na een kernongeval. Een wijziging zonder drempel in de regels is pas
ingrijpend als zij onvoorzien is én het gevaar vergroot. Een handige app die niet nodig is, hoort niet bij het product. -/
theorem art6_184a_grenzen : art6_184a_lid3_nucleair true false = false ∧ art6_184a_lid3_nucleair true true = true ∧ (Productwijziging.zonderDrempel true false).ingrijpend = false ∧ (Productwijziging.zonderDrempel true true).ingrijpend = true ∧
    (Productwijziging.volgensVeiligheidsregels true).ingrijpend = true ∧ (DigitaleDienstBijProduct.mk true false).bijbehorend = false ∧
    (Componentsoort.digitaleDienst ⟨true, false⟩).component = false ∧ (Componentsoort.digitaleDienst ⟨true, true⟩).component = true := by decide

/-! ## Grenzen -/

/-- **Een product dat aan alle verwachtingen en regels voldoet, is niet gebrekkig**, welke omstandigheden de eiser ook noemt; het tegendeel van één van beide is genoeg, als de reden niet alleen een beter product is. -/
theorem art6_186_beide (r : List Productomstandigheid) (h : art6_186_lid2_alleenBeter r = false) (a b : Bool) : art6_186_gebrekkig r a b = false ↔ a = true ∧ b = true := by cases a <;> cases b <;> simp [art6_186_gebrekkig, h]

/-- **Alleen makers en importeurs brengen iets in de handel**; een gemachtigde, magazijn of winkel kan zich daar niet op beroepen. De winkel heeft een eigen verweer. -/
theorem art6_185_a_wie : ([Marktdeelnemer.fabrikant, .wijziger, .fabrikantComponent, .importeur .product, .gemachtigde .product, .fulfilmentdienstverlener .product, .distributeur].map (Productverweer.nietInHandel {}).slaagt) = [true, true, true, true, false, false, false] ∧
    ([Marktdeelnemer.fabrikant, .distributeur].map (Productverweer.nietAangeboden {}).slaagt) = [false, true] := by decide

/-- **"Het lag aan het ontwerp van het apparaat" kan alleen de maker van het onderdeel zeggen, en "dat deel heb ik niet gewijzigd" alleen wie het product ombouwde** (onder f en g). -/
theorem art6_185_f_en_g_wie : let allen : List Marktdeelnemer := [.fabrikant, .wijziger, .fabrikantComponent, .importeur .product, .gemachtigde .product, .fulfilmentdienstverlener .product, .distributeur]
    allen.map Productverweer.ontwerpEindproduct.slaagt = [false, false, true, false, false, false, false] ∧ allen.map Productverweer.anderOnderdeelDanGewijzigd.slaagt = [false, true, false, false, false, false, false] := by decide

/-- **Een gratis proefexemplaar is ook in de handel gebracht, een zelfgebouwde drone voor de buurman niet**: betaling maakt niet uit, een handelsactiviteit wel. Een bedrijf dat zijn eigen machine als eerste gebruikt, stelt haar in gebruik, tenzij zij al in de handel was. -/
theorem art6_185_a_marktgang : let proef : Marktgang := { handelsactiviteit := true, opUniemarktVerstrekt := true, eersteKeer := true }; let machine : Marktgang := { handelsactiviteit := true, eerstGebruikt := true }
    let vrij (g : Marktgang) := (Productverweer.nietInHandel g).slaagt .fabrikant
    vrij proef = false ∧ vrij { proef with handelsactiviteit := false } = true ∧ vrij { proef with eersteKeer := false } = true ∧ vrij machine = false ∧ vrij { machine with toenAlInHandel := true } = true ∧ vrij { machine with handelsactiviteit := false } = true ∧
    (Productverweer.nietAangeboden proef).slaagt .distributeur = false ∧ (Productverweer.nietAangeboden { proef with handelsactiviteit := false }).slaagt .distributeur = true := by decide

/-- **Op de laatste dag van de maand is de winkel nog niet te laat, en een platform dat een verkoper leek, wordt behandeld als de winkel.** Verzoek op 15 december 2026. -/
theorem art6_187_laatsteDag : let k : Productketen := { fabrikantInUnie := false, identiteitOnbekend := true, verzoekOp := some (Datum.nr ⟨2026, 12, 15⟩), platformLijktVerkoper := true }
    Marktdeelnemer.distributeur.aanTeSpreken k (Datum.nr ⟨2027, 1, 15⟩) = false ∧ Marktdeelnemer.distributeur.aanTeSpreken k (Datum.nr ⟨2027, 1, 16⟩) = true ∧ Marktdeelnemer.onlineplatform.aanTeSpreken k (Datum.nr ⟨2027, 1, 16⟩) = true := by decide +kernel

/-- **Bij een ingewikkeld product is waarschijnlijk genoeg, maar alleen dan** (art. 6:188 lid 4). Past de schade niet bij het gebrek, of staat het gebrek niet vast, dan is er geen vermoeden van oorzaak (lid 3). -/
theorem art6_188_lid4_beide (m w : Bool) : (({ buitensporigMoeilijk := m, gebrekWaarschijnlijk := w } : Productbewijs).gebrekVast = true ↔ m = true ∧ w = true) ∧ (({ buitensporigMoeilijk := m, verbandWaarschijnlijk := w } : Productbewijs).verbandVast = true ↔ m = true ∧ w = true) ∧
    (({ bewezenTekort := some { biedtVerwachteVeiligheid := !m }, schadePastBijGebrek := w } : Productbewijs).verbandVast = true ↔ m = true ∧ w = true) ∧ ({ bewezenTekort := some {}, schadePastBijGebrek := true, verbandWeerlegd := true } : Productbewijs).verbandVast = false := by cases m <;> cases w <;> decide

/-- **Ook latent letsel houdt een keer op, en stuiten geeft drie nieuwe jaren.** Verkocht op 10 december 2026: tot en met 9 december 2051. Bekend op 1 februari 2027 en aangemaand op 1 juni 2028: tot en met 1 juni 2031. -/
theorem art6_191_stuitenEnEinde : ({ ingang := Datum.nr ⟨2026, 12, 10⟩, latentLetsel := true } : Producttermijnen).opTijd (Datum.nr ⟨2051, 12, 10⟩) = false ∧
    (let t : Producttermijnen := { ingang := Datum.nr ⟨2026, 12, 10⟩, bekend := some (Datum.nr ⟨2027, 2, 1⟩) }
     let s : List Stuiting := [⟨Datum.nr ⟨2028, 6, 1⟩, .nieuweTermijn (Datum.nr ⟨2028, 6, 1⟩)⟩]
     t.opTijd (Datum.nr ⟨2031, 6, 1⟩) s = true ∧ t.opTijd (Datum.nr ⟨2031, 6, 2⟩) s = false) := by decide +kernel

end Wetgeving.BurgerlijkWetboek
