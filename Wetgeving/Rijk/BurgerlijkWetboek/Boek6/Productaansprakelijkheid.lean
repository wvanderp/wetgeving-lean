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

/-- Wat iemand met het product deed (art. 6:184a lid 1 onder e en 6:187 lid 2). -/
@[artikel "6:184a" 1, artikel "6:187" 2]
structure Makersrol where
  /-- Onder 1° en 3°: ontwikkelt, vervaardigt of produceert het, ook voor eigen gebruik. -/
  maakt : Bool := false
  /-- Onder 2°: ontwierp het, of presenteert zich met zijn naam, merk of een ander kenmerk op het product als de fabrikant. -/
  ontwierpOfZetteNaamErop : Bool := false
  /-- Art. 6:187 lid 2: wijzigde het ingrijpend zonder zeggenschap van de fabrikant, en bracht het daarna in de handel of stelde het in gebruik. -/
  ingrijpendGewijzigdBuitenFabrikant : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:184a lid 1 onder e en 6:187 lid 2: hij geldt als fabrikant. -/
@[artikel "6:184a" 1, artikel "6:187" 2]
def Makersrol.fabrikant (m : Makersrol) : Bool := m.maakt || m.ontwierpOfZetteNaamErop || m.ingrijpendGewijzigdBuitenFabrikant

/-- **De supermarkt met een huismerk is zelf fabrikant**, ook al maakt een ander het. Wie een fiets ombouwt tot snelle e-bike en doorverkoopt ook. -/
theorem art6_184a_huismerk : ({ ontwierpOfZetteNaamErop := true } : Makersrol).fabrikant = true ∧ ({ ingrijpendGewijzigdBuitenFabrikant := true } : Makersrol).fabrikant = true ∧ ({} : Makersrol).fabrikant = false := by decide

/-- De diensten van een logistiek bedrijf (art. 6:184a lid 1 onder h). -/
@[artikel "6:184a" 1]
structure Logistiek where
  opslag : Bool
  verpakking : Bool
  adressering : Bool
  verzending : Bool
  eigenaar : Bool := false
  /-- Een postdienst, pakketbezorgdienst of vrachtvervoer. -/
  postOfVervoer : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:184a lid 1 onder h: een fulfilmentdienstverlener biedt er ten minste twee aan, zonder eigenaar te zijn. -/
@[artikel "6:184a" 1]
def Logistiek.fulfilment (l : Logistiek) : Bool := decide (2 ≤ [l.opslag, l.verpakking, l.adressering, l.verzending].count true) && !l.eigenaar && !l.postOfVervoer

/-- **De pakketbezorger valt er nooit onder, het magazijn dat ook inpakt wel.** -/
theorem art6_184a_magazijn : (Logistiek.mk true true false false false false).fulfilment = true ∧ (Logistiek.mk true false false false false false).fulfilment = false ∧ (Logistiek.mk true true true true false true).fulfilment = false := by decide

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

/-- Art. 6:184a lid 3 onder b: schade door een nucleair ongeval valt erbuiten, voor zover een van de drie genoemde verdragen (Parijs 1960, Brussel 1963, Brussel 1962) recht op vergoeding geeft. -/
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
  /-- Lid 2: er is, toen of later, een beter product of een update. -/
  | beterProductBestaat
  deriving DecidableEq, Repr

/-- Art. 6:186: draagt de omstandigheid op zichzelf bij aan het oordeel dat het product gebrekkig is? Alleen het bestaan van een beter product doet dat niet. -/
@[artikel "6:186" 1, artikel "6:186" 2]
def Productomstandigheid.teltAlsGrond : Productomstandigheid → Bool
  | .beterProductBestaat => false
  | _ => true

/-- Art. 6:186 lid 1: gebrekkig is een product dat niet de veiligheid biedt die een persoon mag verwachten, of die het recht eist (oordelen, gezien de aangevoerde omstandigheden). Is het enige argument dat er iets beters is, dan is het niet gebrekkig. -/
@[artikel "6:186" 1, artikel "6:186" 2]
def art6_186_gebrekkig (aangevoerd : List Productomstandigheid) (biedtVerwachteVeiligheid biedtVereisteVeiligheid : Bool) : Bool := (!biedtVerwachteVeiligheid || !biedtVereisteVeiligheid) && aangevoerd.any (·.teltAlsGrond)

/-- **"De nieuwe versie is veiliger" is geen bewijs dat de oude gebrekkig was**; dat het product de wet niet haalt wel, ook als niemand meer van het product verwachtte. -/
theorem art6_186_lid2_nieuweVersie (a b : Bool) : art6_186_gebrekkig [.beterProductBestaat] a b = false ∧ art6_186_gebrekkig [.beterProductBestaat, .veiligheidsvoorschriften] true false = true := by simp [art6_186_gebrekkig, Productomstandigheid.teltAlsGrond]

/-! ## Wie (art. 6:187) -/

/-- De rol van wie wordt aangesproken (art. 6:184a lid 1 onder r en 6:187). -/
@[artikel "6:184a" 1, artikel "6:187" 1, artikel "6:187" 3, artikel "6:187" 4]
inductive Marktdeelnemer where
  /-- Art. 6:187 lid 1 onder a. -/
  | fabrikant
  /-- Lid 2: wie als fabrikant geldt door een ingrijpende wijziging. -/
  | wijziger
  /-- Lid 1 onder b, ook de aanbieder van een bijbehorende dienst. -/
  | fabrikantComponent
  /-- Lid 1 onder c. -/
  | importeur | gemachtigde | fulfilmentdienstverlener
  /-- Lid 3. -/
  | distributeur
  /-- Lid 4: een onlineplatform waarop consumenten op afstand van handelaren kopen; geen marktdeelnemer, maar soms wel aansprakelijk. -/
  | onlineplatform
  deriving DecidableEq, Repr

/-- De keten achter een product (art. 6:187). -/
@[artikel "6:187" 1, artikel "6:187" 3, artikel "6:187" 4]
structure Productketen where
  /-- De fabrikant van het product of de component is in de Unie gevestigd. -/
  fabrikantInUnie : Bool
  /-- Er is een in de Unie gevestigde importeur of gemachtigde. -/
  importeurOfGemachtigdeInUnie : Bool := false
  /-- Lid 1 onder b: de component zit in een product waarover de fabrikant van de component of het product zeggenschap heeft, en maakte dat product gebrekkig. -/
  componentMaakteGebrekkig : Bool := false
  /-- Lid 3: de identiteit van een aansprakelijke in de Unie is niet vast te stellen. -/
  identiteitOnbekend : Bool := false
  /-- Lid 3: de dag waarop de distributeur of het platform het verzoek van de benadeelde ontving, en de dag waarop hij een naam noemde. -/
  verzoekOp : Option Dag := none
  naamGenoemdOp : Option Dag := none
  /-- Lid 4: aan art. 6 lid 3 van de digitaledienstenverordening is voldaan: het platform wekte de indruk dat het zelf of een ondergeschikte de verkoper was. -/
  platformLijktVerkoper : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:187 lid 3: noemde de distributeur binnen een maand na ontvangst van het verzoek een aansprakelijke in de Unie of zijn eigen leverancier? Leeskeuze: de Algemene termijnenwet geldt voor deze termijn. -/
@[artikel "6:187" 3]
def Productketen.opTijdGenoemd (k : Productketen) : Bool := k.verzoekOp.any fun v => k.naamGenoemdOp.any fun n => (AlgemeneTermijnenwet.einddag v (.maanden 1)).any (n ≤ ·)

/-- Heeft de distributeur of het platform zijn kans voorbij laten gaan op dag `op`? -/
@[artikel "6:187" 3]
def Productketen.maandVoorbij (k : Productketen) (op : Dag) : Bool := k.verzoekOp.any fun v => (AlgemeneTermijnenwet.einddag v (.maanden 1)).any (· < op)

/-- Art. 6:187: kan deze deelnemer op dag `op` worden aangesproken? Is de fabrikant buiten de Unie gevestigd, dan ook de importeur en de gemachtigde, en als die er niet zijn de fulfilmentdienstverlener. De fabrikant zelf blijft altijd aansprakelijk. -/
@[artikel "6:187" 1, artikel "6:187" 2, artikel "6:187" 3, artikel "6:187" 4]
def Marktdeelnemer.aanTeSpreken (m : Marktdeelnemer) (k : Productketen) (op : Dag) : Bool := match m with
  | .fabrikant | .wijziger => true
  | .fabrikantComponent => k.componentMaakteGebrekkig
  | .importeur | .gemachtigde => !k.fabrikantInUnie
  | .fulfilmentdienstverlener => !k.fabrikantInUnie && !k.importeurOfGemachtigdeInUnie
  | .distributeur => k.identiteitOnbekend && k.maandVoorbij op && !k.opTijdGenoemd
  | .onlineplatform => k.identiteitOnbekend && k.platformLijktVerkoper && k.maandVoorbij op && !k.opTijdGenoemd

/-- **Voor een speelgoedje uit China is er altijd iemand in Europa**: eerst de importeur of gemachtigde, anders het magazijn dat het verstuurde. Is de fabrikant Europees, dan zijn die vrij. -/
theorem art6_187_china (k : Productketen) (d : Dag) (h : k.fabrikantInUnie = false) : (Marktdeelnemer.importeur.aanTeSpreken k d = true ∧ Marktdeelnemer.fulfilmentdienstverlener.aanTeSpreken k d = !k.importeurOfGemachtigdeInUnie) ∧
    Marktdeelnemer.importeur.aanTeSpreken { k with fabrikantInUnie := true } d = false ∧ Marktdeelnemer.fabrikant.aanTeSpreken k d = true := by simp [Marktdeelnemer.aanTeSpreken, h]

/-- **De winkel ontkomt door binnen een maand een naam te noemen.** Verzoek op 15 december 2026: antwoord op 15 januari 2027 is op tijd, een maandag later niet meer. -/
theorem art6_187_lid3_winkel : let k (n : Dag) : Productketen := { fabrikantInUnie := false, identiteitOnbekend := true, verzoekOp := some (Datum.nr ⟨2026, 12, 15⟩), naamGenoemdOp := some n }
    Marktdeelnemer.distributeur.aanTeSpreken (k (Datum.nr ⟨2027, 1, 15⟩)) (Datum.nr ⟨2027, 2, 1⟩) = false ∧ Marktdeelnemer.distributeur.aanTeSpreken (k (Datum.nr ⟨2027, 1, 18⟩)) (Datum.nr ⟨2027, 2, 1⟩) = true ∧
    Marktdeelnemer.onlineplatform.aanTeSpreken (k (Datum.nr ⟨2027, 1, 18⟩)) (Datum.nr ⟨2027, 2, 1⟩) = false := by decide +kernel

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
  /-- a: niet in de handel gebracht of in gebruik gesteld. -/
  | nietInHandel
  /-- b: niet op de markt aangeboden. -/
  | nietAangeboden
  /-- c: aannemelijk is dat het gebrek er toen niet was of later ontstond. `door`: het gebrek is te wijten aan deze factor; `zeggenschap`: de fabrikant heeft daarover zeggenschap (art. 6:184a lid 2). -/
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
  | .nietInHandel => m == .fabrikant || m == .wijziger || m == .fabrikantComponent || m == .importeur
  | .nietAangeboden => m == .distributeur
  | .gebrekLaterOntstaan door z => !(door.isSome && z)
  | .wettelijkVoorschrift | .nietTeOntdekken => true
  | .ontwerpEindproduct => m == .fabrikantComponent
  | .anderOnderdeelDanGewijzigd => m == .wijziger

/-- **"Het lek kwam pas door een latere update" helpt een fabrikant niet die de updates zelf kan uitbrengen**, ook niet als hij juist naliet er een uit te brengen. Bij roest door slecht onderhoud slaagt het verweer wel. -/
theorem art6_185_lid2_update (v : Bool) (m : Marktdeelnemer) (f : Zeggenschapsfactor) : (Productverweer.gebrekLaterOntstaan (some f) (zeggenschapFabrikant v true)).slaagt m = false ∧
    (Productverweer.gebrekLaterOntstaan none (zeggenschapFabrikant v true)).slaagt m = true ∧ (Productverweer.gebrekLaterOntstaan (some f) (zeggenschapFabrikant false false)).slaagt m = true := by
  simp [Productverweer.slaagt, zeggenschapFabrikant]

/-- **Dezelfde grens loopt door naar de bezitter.** Houdt de fabrikant zeggenschap, dan is hij aansprakelijk en de bezitter niet (art. 6:173 lid 2); ontstond het gebrek later buiten hem om, dan is het andersom. -/
theorem art6_185_en_173 (f : Zeggenschapsfactor) (z : Bool) : (Risicobron.roerendeZaak false true true true (some ⟨true, z⟩)).vestigt true = (Productverweer.gebrekLaterOntstaan (some f) z).slaagt .fabrikant := by cases z <;> rfl

/-! ## Het bewijs (art. 6:188) -/

/-- Wat de eiser aantoont, en wat de gedaagde achterhield (art. 6:188). -/
@[artikel "6:188" 1, artikel "6:188" 2, artikel "6:188" 3, artikel "6:188" 4]
structure Productbewijs where
  gebrekBewezen : Bool := false
  verbandBewezen : Bool := false
  schadeBewezen : Bool := true
  /-- Lid 2 onder a: het verzoek om bewijsmateriaal (art. 194 en 195 Rv), en of de gedaagde het gaf. -/
  inzage : Option (Inzageverzoek × Bool) := none
  /-- Lid 2 onder b: het product voldoet niet aan dwingende veiligheidsvoorschriften die tegen dit risico beschermen. -/
  inStrijdMetVeiligheidsvoorschrift : Bool := false
  /-- Lid 2 onder c: een kennelijk disfunctioneren bij te verwachten gebruik of onder normale omstandigheden. -/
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

/-- Art. 6:188 lid 2 onder a: de gedaagde moest inzage geven en deed dat niet. -/
@[artikel "6:188" 2]
def Productbewijs.inzageGeweigerd (b : Productbewijs) : Bool := b.inzage.any fun (v, gegeven) => v.moetGeven && !gegeven

/-- Staat het gebrek vast (art. 6:188 lid 1, 2 en 4)? -/
@[artikel "6:188" 1, artikel "6:188" 2, artikel "6:188" 4]
def Productbewijs.gebrekVast (b : Productbewijs) : Bool := b.gebrekBewezen ||
  ((b.inzageGeweigerd || b.inStrijdMetVeiligheidsvoorschrift || b.kennelijkDisfunctioneren || (b.buitensporigMoeilijk && b.gebrekWaarschijnlijk)) && !b.gebrekWeerlegd)

/-- Staat het verband tussen gebrek en schade vast (art. 6:188 lid 1, 3 en 4)? -/
@[artikel "6:188" 1, artikel "6:188" 3, artikel "6:188" 4]
def Productbewijs.verbandVast (b : Productbewijs) : Bool := b.verbandBewezen || (((b.gebrekVast && b.schadePastBijGebrek) || (b.buitensporigMoeilijk && b.verbandWaarschijnlijk)) && !b.verbandWeerlegd)

/-- Alle drie moeten vaststaan: het gebrek, de schade en het verband. -/
@[artikel "6:188" 1]
def Productbewijs.geleverd (b : Productbewijs) : Bool := b.gebrekVast && b.schadeBewezen && b.verbandVast

/-- **Een oven die spontaan ontploft, hoeft niemand technisch te doorgronden.** Kennelijk disfunctioneren en schade die daarbij past, zijn samen genoeg, tot de fabrikant het weerlegt. De schade zelf moet de eiser altijd bewijzen. -/
theorem art6_188_oven : let b : Productbewijs := { kennelijkDisfunctioneren := true, schadePastBijGebrek := true }
    b.geleverd = true ∧ ({ b with gebrekWeerlegd := true } : Productbewijs).geleverd = false ∧ ({ b with schadeBewezen := false } : Productbewijs).geleverd = false ∧ ({} : Productbewijs).geleverd = false := by decide

/-- **Wie de broncode achterhoudt die hij moest laten zien, krijgt het vermoeden tegen zich.** Mocht hij weigeren, bijvoorbeeld om een gewichtige reden, dan niet. -/
theorem art6_188_broncode (v : Inzageverzoek) (hs : v.moetGeven = true) : ({ inzage := some (v, false) } : Productbewijs).gebrekVast = true ∧ ({ inzage := some (v, true) } : Productbewijs).gebrekVast = false ∧
    ({ inzage := some ({ v with gewichtigeRedenen := true }, false) } : Productbewijs).gebrekVast = false := by
  refine ⟨by simp [Productbewijs.gebrekVast, Productbewijs.inzageGeweigerd, hs], by simp [Productbewijs.gebrekVast, Productbewijs.inzageGeweigerd], by simp [Productbewijs.gebrekVast, Productbewijs.inzageGeweigerd, Inzageverzoek.moetGeven]⟩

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

/-! ## Termijnen (art. 6:191 en 6:191a) -/

/-- De dagen die voor de termijnen tellen. -/
@[artikel "6:191", artikel "6:191a" 1, artikel "6:191a" 2]
structure Producttermijnen where
  /-- De dag waarop het product in de handel kwam of in gebruik werd gesteld; bij een ingrijpend gewijzigd product de dag waarop het daarna op de markt werd aangeboden of in gebruik werd gesteld. -/
  ingang : Dag
  /-- De dag waarop de benadeelde de schade, het gebrek en de aansprakelijke kende of had moeten kennen. -/
  bekend : Option Dag := none
  /-- Art. 6:191a lid 2: door de latentietijd van lichamelijk letsel kon hij niet binnen tien jaar een vordering instellen. -/
  latentLetsel : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:191: de laatste dag van de verjaring, drie jaar vanaf de dag van de bekendheid zelf. -/
@[artikel "6:191"]
def Producttermijnen.verjaartNa (t : Producttermijnen) : Option Dag := t.bekend.map fun b => ({ feit := b, jaren := 3, dagZelfTeltMee := true } : Verjaringstermijn).laatsteDag

/-- Art. 6:191a: de laatste dag van het recht: tien jaar, of vijfentwintig bij latent letsel. Dit is een vervaltermijn; stuiten kan niet. -/
@[artikel "6:191a" 1, artikel "6:191a" 2]
def Producttermijnen.vervaltNa (t : Producttermijnen) : Dag := ({ feit := t.ingang, jaren := if t.latentLetsel then 25 else 10, dagZelfTeltMee := true } : Verjaringstermijn).laatsteDag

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
  /-- Lid 3: schuld van de benadeelde of van iemand voor wie hij aansprakelijk is. -/
  eigenSchuld : EigenSchuld := {}
  /-- Lid 4: ook de gedraging van een derde droeg bij. -/
  medeDoorDerde : Bool := false
  /-- Art. 6:192 lid 1: de aansprakelijkheid is jegens de benadeelde uitgesloten of beperkt. -/
  uitgesloten : Bool := false
  nucleair : Bool := false
  deriving DecidableEq, Repr

/-- Art. 6:192 lid 1: heeft een beding dat de aansprakelijkheid jegens de benadeelde uitsluit of beperkt, werking? -/
@[artikel "6:192" 1]
def art6_192_lid1_bedingWerkt (jegensBenadeelde : Bool) : Bool := !jegensBenadeelde

/-- Is de aangesprokene op dag `op` aansprakelijk volgens de nieuwe afdeling 3? -/
@[artikel "6:185" 1, artikel "6:185" 2, artikel "6:192" 1]
def Productgeval.aansprakelijk (p : Productgeval) (op : Dag) : Bool :=
  OvergangswetNieuwBurgerlijkWetboek.art189aa_nieuwRecht p.termijnen.ingang && p.vorm.product && !p.nucleair && p.wie.aanTeSpreken p.keten op && p.bewijs.geleverd && p.schade.vergoed p.natuurlijkePersoon &&
    p.termijnen.opTijd op && !p.verweren.any (·.slaagt p.wie) && !(p.uitgesloten && art6_192_lid1_bedingWerkt true)

/-- Art. 6:185 lid 3 en 4: het bedrag, verminderd wegens schuld van de benadeelde, nooit wegens het gedrag van een derde. -/
@[artikel "6:185" 3, artikel "6:185" 4]
def Productgeval.vergoeding (p : Productgeval) (op : Dag) (schade : Nat) : Nat := if p.aansprakelijk op then p.eigenSchuld.vergoeding schade else 0

/-- **"Geen aansprakelijkheid voor schade" op de doos betekent niets.** -/
theorem art6_192_opDeDoos (p : Productgeval) (d : Dag) : ({ p with uitgesloten := true } : Productgeval).aansprakelijk d = ({ p with uitgesloten := false } : Productgeval).aansprakelijk d := by
  simp [Productgeval.aansprakelijk, art6_192_lid1_bedingWerkt]

/-- **Dat ook een ander fout zat, kost het slachtoffer niets**; dat hij zelf fout zat wel. -/
theorem art6_185_lid4_derde (p : Productgeval) (d : Dag) (s : Nat) : ({ p with medeDoorDerde := true } : Productgeval).vergoeding d s = ({ p with medeDoorDerde := false } : Productgeval).vergoeding d s ∧ p.vergoeding d s ≤ s := by
  refine ⟨rfl, ?_⟩
  unfold Productgeval.vergoeding
  split
  · exact EigenSchuld.vergoeding_hoogstens _ _ _
  · exact Nat.zero_le _

/-- **Een oud product valt buiten deze regels**, hoe gebrekkig het ook is: wat voor 9 december 2026 in de handel kwam, volgt het oude recht. -/
theorem art6_185_oudProduct (p : Productgeval) (d : Dag) (h : p.termijnen.ingang < OvergangswetNieuwBurgerlijkWetboek.productrechtVanaf) : p.aansprakelijk d = false := by
  simp [Productgeval.aansprakelijk, OvergangswetNieuwBurgerlijkWetboek.art189aa_nieuwRecht, Nat.not_le.2 h]

/-- **Een geval van begin tot eind.** Een oplader uit januari 2027 ontploft; de Europese fabrikant is aansprakelijk, een distributeur die niemand iets vroeg niet, en de schade aan de oplader zelf telt niet. -/
theorem art6_185_oplader : let p : Productgeval := { wie := .fabrikant, keten := { fabrikantInUnie := true }, bewijs := { kennelijkDisfunctioneren := true, schadePastBijGebrek := true }, schade := .zaak false false false,
                                                     termijnen := { ingang := Datum.nr ⟨2027, 1, 4⟩, bekend := some (Datum.nr ⟨2027, 6, 1⟩) } }
    let op := Datum.nr ⟨2027, 9, 1⟩
    p.aansprakelijk op = true ∧ ({ p with wie := .distributeur } : Productgeval).aansprakelijk op = false ∧ ({ p with schade := .zaak true false false } : Productgeval).aansprakelijk op = false ∧
    ({ p with verweren := [.nietTeOntdekken] } : Productgeval).aansprakelijk op = false := by decide +kernel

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
theorem art6_193_naTienJaar (p : Productgeval) (o : OnrechtmatigeDaad) (d : Dag) (h : p.termijnen.opTijd d = false) : art6_193_kanVorderen (p.aansprakelijk d) o.vergoedingsplicht = o.vergoedingsplicht := by
  simp [art6_193_kanVorderen, Productgeval.aansprakelijk, h]

/-- **Een nucleair ongeval, een ingrijpende wijziging en een digitale dienst: drie grenzen van de afdeling.** Geeft geen verdrag recht op vergoeding, dan geldt de afdeling ook na een kernongeval. Een wijziging zonder drempel in de regels is pas
ingrijpend als zij onvoorzien is én het gevaar vergroot. Een handige app die niet nodig is, hoort niet bij het product. -/
theorem art6_184a_grenzen : art6_184a_lid3_nucleair true false = false ∧ art6_184a_lid3_nucleair true true = true ∧ (Productwijziging.zonderDrempel true false).ingrijpend = false ∧ (Productwijziging.zonderDrempel true true).ingrijpend = true ∧
    (Productwijziging.volgensVeiligheidsregels true).ingrijpend = true ∧ (DigitaleDienstBijProduct.mk true false).bijbehorend = false := by decide

/-! ## Grenzen -/

/-- **Een product dat aan alle verwachtingen en regels voldoet, is niet gebrekkig**, welke omstandigheid de eiser ook noemt; het tegendeel van één van beide is genoeg. -/
theorem art6_186_beide (o : Productomstandigheid) (h : o.teltAlsGrond = true) (a b : Bool) : art6_186_gebrekkig [o] a b = false ↔ a = true ∧ b = true := by cases a <;> cases b <;> simp [art6_186_gebrekkig, h]

/-- **Alleen makers en importeurs brengen iets in de handel**; een gemachtigde, magazijn of winkel kan zich daar niet op beroepen. De winkel heeft een eigen verweer. -/
theorem art6_185_a_wie : ([Marktdeelnemer.fabrikant, .wijziger, .fabrikantComponent, .importeur, .gemachtigde, .fulfilmentdienstverlener, .distributeur].map Productverweer.nietInHandel.slaagt) = [true, true, true, true, false, false, false] ∧
    ([Marktdeelnemer.fabrikant, .distributeur].map Productverweer.nietAangeboden.slaagt) = [false, true] := by decide

/-- **Op de laatste dag van de maand is de winkel nog niet te laat, en een platform dat een verkoper leek, wordt behandeld als de winkel.** Verzoek op 15 december 2026. -/
theorem art6_187_laatsteDag : let k : Productketen := { fabrikantInUnie := false, identiteitOnbekend := true, verzoekOp := some (Datum.nr ⟨2026, 12, 15⟩), platformLijktVerkoper := true }
    Marktdeelnemer.distributeur.aanTeSpreken k (Datum.nr ⟨2027, 1, 15⟩) = false ∧ Marktdeelnemer.distributeur.aanTeSpreken k (Datum.nr ⟨2027, 1, 16⟩) = true ∧ Marktdeelnemer.onlineplatform.aanTeSpreken k (Datum.nr ⟨2027, 1, 16⟩) = true := by decide +kernel

/-- **Bij een ingewikkeld product is waarschijnlijk genoeg, maar alleen dan** (art. 6:188 lid 4). Past de schade niet bij het gebrek, of staat het gebrek niet vast, dan is er geen vermoeden van oorzaak (lid 3). -/
theorem art6_188_lid4_beide (m w : Bool) : (({ buitensporigMoeilijk := m, gebrekWaarschijnlijk := w } : Productbewijs).gebrekVast = true ↔ m = true ∧ w = true) ∧ (({ buitensporigMoeilijk := m, verbandWaarschijnlijk := w } : Productbewijs).verbandVast = true ↔ m = true ∧ w = true) ∧
    (({ gebrekBewezen := m, schadePastBijGebrek := w } : Productbewijs).verbandVast = true ↔ m = true ∧ w = true) ∧ ({ gebrekBewezen := true, schadePastBijGebrek := true, verbandWeerlegd := true } : Productbewijs).verbandVast = false := by cases m <;> cases w <;> decide

/-- **Ook latent letsel houdt een keer op, en stuiten geeft drie nieuwe jaren.** Verkocht op 10 december 2026: tot en met 9 december 2051. Bekend op 1 februari 2027 en aangemaand op 1 juni 2028: tot en met 1 juni 2031. -/
theorem art6_191_stuitenEnEinde : ({ ingang := Datum.nr ⟨2026, 12, 10⟩, latentLetsel := true } : Producttermijnen).opTijd (Datum.nr ⟨2051, 12, 10⟩) = false ∧
    (let t : Producttermijnen := { ingang := Datum.nr ⟨2026, 12, 10⟩, bekend := some (Datum.nr ⟨2027, 2, 1⟩) }
     let s : List Stuiting := [⟨Datum.nr ⟨2028, 6, 1⟩, .nieuweTermijn (Datum.nr ⟨2028, 6, 1⟩)⟩]
     t.opTijd (Datum.nr ⟨2031, 6, 1⟩) s = true ∧ t.opTijd (Datum.nr ⟨2031, 6, 2⟩) s = false) := by decide +kernel

end Wetgeving.BurgerlijkWetboek
