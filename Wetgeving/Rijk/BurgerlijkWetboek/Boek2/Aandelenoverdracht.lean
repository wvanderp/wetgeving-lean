import Basis.VerkeerdeVerwijzing
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Aandelen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Groep
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Vruchtgebruik
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.Wilsrechten
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.WettelijkeRente

/-!
# Burgerlijk Wetboek Boek 2, titel 4 afdeling 2: overdracht beperken, vruchtgebruik, pand en uitkoop (art. 2:87–2:89a en 2:92a)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Blokkeringsregeling (art. 2:87–2:87b) -/

/-- Een verzoek om aandelen te mogen overdragen, als de statuten daarvoor goedkeuring vragen. -/
@[artikel "2:87" 1, artikel "2:87" 2]
structure Goedkeuringsverzoek where
  ingediend : Dag
  /-- De termijn uit de statuten in maanden; langer dan drie kan niet. -/
  maanden : Nat := 3
  /-- De dag van het antwoord en of het "ja" was. -/
  beslist : Option (Dag × Bool) := none
  /-- Tegelijk met de weigering zijn gegadigden genoemd die alle aangeboden aandelen willen kopen. -/
  gegadigdenGenoemd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:87 lid 2: de overdracht is op deze dag goedgekeurd, of geldt als goedgekeurd: er is niet op tijd beslist, of geweigerd zonder een koper te noemen. -/
@[artikel "2:87" 2]
def Goedkeuringsverzoek.goedgekeurd (g : Goedkeuringsverzoek) (op : Dag) : Bool :=
  let termijn := AlgemeneTermijnenwet.einddag g.ingediend (.maanden (min 3 g.maanden))
  match g.beslist with
  | some (d, ja) => if d ≤ op && termijn.any (d ≤ ·) then ja || !g.gegadigdenGenoemd else termijn.any (· < op)
  | none => termijn.any (· < op)

/-- **Nee zeggen zonder een koper te noemen is ja zeggen**, en zwijgen ook. Zo kan een aandeelhouder nooit voorgoed vastzitten. -/
theorem art2_87_zwijgen : let d := Datum.nr ⟨2026, 9, 1⟩
    let g : Goedkeuringsverzoek := { ingediend := d }
    g.goedgekeurd (Datum.nr ⟨2026, 12, 1⟩) = false ∧ g.goedgekeurd (Datum.nr ⟨2026, 12, 2⟩) = true ∧ ({ g with beslist := some (d + 10, false) } : Goedkeuringsverzoek).goedgekeurd (d + 10) = true ∧
    ({ g with beslist := some (d + 10, false), gegadigdenGenoemd := true } : Goedkeuringsverzoek).goedgekeurd (d + 200) = false ∧
    ({ g with beslist := some (d + 10, true), gegadigdenGenoemd := true } : Goedkeuringsverzoek).goedgekeurd (d + 10) = true ∧
    ({ g with maanden := 12 } : Goedkeuringsverzoek).goedgekeurd (Datum.nr ⟨2026, 12, 2⟩) = true ∧ ({ g with maanden := 1 } : Goedkeuringsverzoek).goedgekeurd (Datum.nr ⟨2026, 10, 2⟩) = true ∧
    ({ g with beslist := some (d + 100, false), gegadigdenGenoemd := true } : Goedkeuringsverzoek).goedgekeurd (d + 100) = true := by decide +kernel

/-- Een regeling in de statuten die de overdracht beperkt. -/
@[artikel "2:87" 1, artikel "2:87" 2, artikel "2:87" 3, artikel "2:87a" 3, artikel "2:87b" 3]
structure Blokkeringsregeling where
  aandelenOpNaam : Bool := true
  /-- Zij maakt de overdracht "onmogelijk of uiterst bezwaarlijk" (oordeel). -/
  uiterstBezwaarlijk : Bool := false
  /-- Wie wil, krijgt een prijs gelijk aan de waarde, vastgesteld door onafhankelijke deskundigen. -/
  deskundigenprijs : Bool := true
  /-- De goedkeuring van lid 2 hoort bij een orgaan van de vennootschap of een derde; `none`: geen goedkeuringsregeling. -/
  goedkeuringDoor : Option Vennootschapsorgaan := none
  deriving DecidableEq, Repr

/-- Art. 2:87 lid 1–3, 2:87a lid 3 en 2:87b lid 3: de regeling is toelaatbaar. Aandelen aan toonder zijn altijd vrij overdraagbaar. -/
@[artikel "2:87" 1, artikel "2:87" 2, artikel "2:87" 3, artikel "2:87a" 3, artikel "2:87b" 3]
def Blokkeringsregeling.toelaatbaar (b : Blokkeringsregeling) : Bool := b.aandelenOpNaam && !b.uiterstBezwaarlijk && b.deskundigenprijs

/-- Art. 2:87 lid 1 en 5: de overdracht of toedeling is geldig. Een overdracht in strijd met een geldige beperking is ongeldig; de regeling geldt niet voor wie door de wet verplicht is het aandeel aan
een eerdere houder terug te geven. -/
@[artikel "2:87" 1, artikel "2:87" 5]
def Blokkeringsregeling.overdrachtGeldig (b : Blokkeringsregeling) (inStrijd wettelijkeTeruggave : Bool) : Bool := !(b.toelaatbaar && inStrijd && !wettelijkeTeruggave)

/-- **Een regel die verkopen feitelijk onmogelijk maakt, telt niet**, en dan is de verkoop dus geldig. Is de regel redelijk, dan levert een verkoop buiten de regeling om niets op, behalve als de wet zelf
teruggave eist. -/
theorem art2_87_strijd : Blokkeringsregeling.overdrachtGeldig {} true false = false ∧ Blokkeringsregeling.overdrachtGeldig {} true true = true ∧ Blokkeringsregeling.overdrachtGeldig {} false false = true ∧
    Blokkeringsregeling.overdrachtGeldig { uiterstBezwaarlijk := true } true false = true ∧ Blokkeringsregeling.overdrachtGeldig { aandelenOpNaam := false } true false = true ∧
    Blokkeringsregeling.overdrachtGeldig { deskundigenprijs := false } true false = true := by decide

/-- Een aandeelhouder biedt zijn aandelen aan de andere aandeelhouders of een aangewezen derde aan (art. 2:87 lid 3). -/
@[artikel "2:87" 3]
structure Aandelenaanbod where
  /-- De dag waarop hij wist aan wie hij alle aandelen kan verkopen en voor welke prijs. -/
  gegadigdenEnPrijsBekend : Option Dag := none
  /-- De dag waarop vaststond dat niet alle aandelen worden gekocht. -/
  nietAllesVerkocht : Option Dag := none
  /-- De vrije periode uit de statuten, in maanden; ten minste drie. -/
  vrijeMaanden : Nat := 3
  deriving DecidableEq, Repr

/-- Art. 2:87 lid 3: hij kan zijn aanbod op deze dag nog intrekken: tot een maand nadat hij kopers en prijs kent. -/
@[artikel "2:87" 3]
def Aandelenaanbod.magIntrekken (a : Aandelenaanbod) (op : Dag) : Bool := a.gegadigdenEnPrijsBekend.all fun d => binnenTermijn d (.maanden 1) (some op)

/-- Art. 2:87 lid 3, laatste zin: hij mag de aandelen op deze dag vrij overdragen, omdat niet alles is gekocht. De statutaire periode duurt ten minste drie maanden. -/
@[artikel "2:87" 3]
def Aandelenaanbod.vrij (a : Aandelenaanbod) (op : Dag) : Bool := a.nietAllesVerkocht.any fun d => decide (d ≤ op ∧ op ≤ Kalender.maandenLater d (max 3 a.vrijeMaanden))

/-- Art. 2:87 lid 4: de vennootschap kan zelf koper zijn. -/
@[artikel "2:87" 4]
def art2_87_lid4_vennootschapKoper (aandeelhouderStemtIn : Bool) : Bool := aandeelhouderStemtIn

/-- **Valt de prijs tegen, dan heeft de verkoper een maand om van gedachten te veranderen.** Willen de anderen maar een deel, dan mag hij alles aan een buitenstaander verkopen, ten minste drie maanden
lang. De nv zelf hoeft hij niet als koper te accepteren. -/
theorem art2_87_bedenktijd : let d := Datum.nr ⟨2026, 9, 1⟩
    let a : Aandelenaanbod := { gegadigdenEnPrijsBekend := some d }
    a.magIntrekken (Datum.nr ⟨2026, 10, 1⟩) = true ∧ a.magIntrekken (Datum.nr ⟨2026, 10, 2⟩) = false ∧ ({} : Aandelenaanbod).magIntrekken (d + 999) = true ∧ a.vrij d = false ∧
    ({ nietAllesVerkocht := some d, vrijeMaanden := 1 } : Aandelenaanbod).vrij (Datum.nr ⟨2026, 12, 1⟩) = true ∧ ({ nietAllesVerkocht := some d } : Aandelenaanbod).vrij (Datum.nr ⟨2026, 12, 2⟩) = false ∧
    ({ nietAllesVerkocht := some d, vrijeMaanden := 6 } : Aandelenaanbod).vrij (Datum.nr ⟨2027, 3, 1⟩) = true ∧ ({ nietAllesVerkocht := some d } : Aandelenaanbod).vrij (d - 1) = false ∧
    art2_87_lid4_vennootschapKoper false = false := by decide +kernel

/-- Een aandeelhouder die volgens de statuten zijn aandelen moet aanbieden (art. 2:87a), of niet aan een eis uit de statuten voldoet (art. 2:87b). -/
@[artikel "2:87a" 1, artikel "2:87a" 2, artikel "2:87b" 1, artikel "2:87b" 2]
structure Uitsluitingsstand where
  /-- De statuten omschrijven het geval waarin hij moet aanbieden, en dat doet zich voor. -/
  moetAanbieden : Bool := false
  /-- Hij voldoet niet (langer) aan een eis uit de statuten. -/
  voldoetNietAanEis : Bool := false
  /-- De statuten schorten in dat geval stem, vergadering en uitkering op. -/
  statutenSchortenOp : Bool := true
  aangebodenEnOvergedragen : Bool := false
  /-- De redelijke termijn uit de statuten is voorbij, en zij geven de vennootschap dan een volmacht. -/
  termijnVoorbijMetVolmacht : Bool := false
  /-- Er zijn kopers voor al zijn aandelen. -/
  gegadigdenVoorAlles : Bool := true
  /-- Art. 2:87b lid 2: drie maanden na zijn verzoek zijn nog geen gegadigden aangewezen. -/
  drieMaandenZonderGegadigden : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:87a lid 2 en 2:87b lid 2: hij is onherroepelijk ontheven: van de aanbiedingsplicht als niemand alles wil kopen, van de eis als er drie maanden na zijn verzoek geen koper is. -/
@[artikel "2:87a" 2, artikel "2:87b" 2]
def Uitsluitingsstand.ontheven (u : Uitsluitingsstand) : Bool := if u.moetAanbieden then !u.gegadigdenVoorAlles else u.voldoetNietAanEis && u.drieMaandenZonderGegadigden

/-- Art. 2:87a lid 1 en 2:87b lid 1: zijn stemrecht, zijn recht op deelname aan de vergadering en zijn recht op uitkeringen zijn opgeschort. -/
@[artikel "2:87a" 1, artikel "2:87b" 1]
def Uitsluitingsstand.rechtenOpgeschort (u : Uitsluitingsstand) : Bool :=
  u.statutenSchortenOp && !u.ontheven && ((u.moetAanbieden && !u.aangebodenEnOvergedragen) || u.voldoetNietAanEis)

/-- Art. 2:87a lid 2: de vennootschap kan de aandelen namens hem aanbieden en overdragen. -/
@[artikel "2:87a" 2]
def Uitsluitingsstand.vennootschapGevolmachtigd (u : Uitsluitingsstand) : Bool := u.moetAanbieden && !u.aangebodenEnOvergedragen && u.termijnVoorbijMetVolmacht && u.gegadigdenVoorAlles

/-- **Wie van zijn aandelen af moet, kan niet eindeloos op slot blijven.** Vindt de nv geen koper, dan krijgt hij zijn stem en dividend terug, en voorgoed. Is er wel een koper, dan kan de nv na afloop van
de termijn namens hem leveren. -/
theorem art2_87a_opSlot : Uitsluitingsstand.rechtenOpgeschort { moetAanbieden := true } = true ∧ Uitsluitingsstand.rechtenOpgeschort { moetAanbieden := true, gegadigdenVoorAlles := false } = false ∧
    Uitsluitingsstand.vennootschapGevolmachtigd { moetAanbieden := true, termijnVoorbijMetVolmacht := true } = true ∧
    Uitsluitingsstand.vennootschapGevolmachtigd { moetAanbieden := true, termijnVoorbijMetVolmacht := true, gegadigdenVoorAlles := false } = false ∧ Uitsluitingsstand.vennootschapGevolmachtigd { moetAanbieden := true } = false ∧
    Uitsluitingsstand.vennootschapGevolmachtigd { moetAanbieden := true, aangebodenEnOvergedragen := true, termijnVoorbijMetVolmacht := true } = false ∧
    Uitsluitingsstand.vennootschapGevolmachtigd { voldoetNietAanEis := true, termijnVoorbijMetVolmacht := true } = false ∧ Uitsluitingsstand.rechtenOpgeschort { moetAanbieden := true, aangebodenEnOvergedragen := true } = false ∧
    Uitsluitingsstand.rechtenOpgeschort { voldoetNietAanEis := true } = true ∧ Uitsluitingsstand.rechtenOpgeschort { voldoetNietAanEis := true, drieMaandenZonderGegadigden := true } = false ∧
    Uitsluitingsstand.rechtenOpgeschort { voldoetNietAanEis := true, statutenSchortenOp := false } = false ∧ Uitsluitingsstand.ontheven {} = false := by decide

/-! ## Wie stemt bij vruchtgebruik en pand (art. 2:88 en 2:89) -/

/-- Wat er over het stemrecht is afgesproken bij de vestiging van vruchtgebruik of pand op een aandeel. -/
@[artikel "2:88" 3, artikel "2:89" 3]
structure Stemrechtafspraak where
  /-- Bij de vestiging is bepaald dat het stemrecht overgaat. -/
  bepaald : Bool := false
  /-- Aan deze vruchtgebruiker of pandhouder kunnen de aandelen vrij worden overgedragen. -/
  vrijOverdraagbaar : Bool := false
  /-- Het orgaan dat over overdrachten gaat, of anders de algemene vergadering, keurde de bepaling goed. -/
  goedgekeurd : Bool := false
  /-- Het vruchtgebruik of pand is op een ander overgegaan; `some b`: dat orgaan keurde de overgang van het stemrecht wel of niet goed. -/
  overgegaan : Option Bool := none
  /-- De statuten regelen het anders; dit is dan de uitkomst voor wie niet vrij kan verkrijgen. -/
  statutenAnders : Option Bool := none
  deriving DecidableEq, Repr

/-- Art. 2:88 lid 2 en 3 en 2:89 lid 2 en 3: het stemrecht ligt bij de vruchtgebruiker of pandhouder. Anders heeft de aandeelhouder het. -/
@[artikel "2:88" 2, artikel "2:88" 3, artikel "2:89" 2, artikel "2:89" 3]
def Stemrechtafspraak.naarAnder (s : Stemrechtafspraak) : Bool :=
  (s.bepaald && s.vrijOverdraagbaar) || (!s.vrijOverdraagbaar && s.statutenAnders.getD (s.bepaald && s.goedgekeurd && s.overgegaan.getD true))

/-- Art. 2:88 lid 3, laatste zin: bij het vruchtgebruik van art. 4:19 of 4:21 stemt de vruchtgebruiker, tenzij partijen of de kantonrechter anders bepalen. -/
@[artikel "2:88" 3]
def art2_88_stemtVruchtgebruiker (s : Stemrechtafspraak) (erfrechtelijk andersBepaald : Bool) : Bool := (erfrechtelijk && !andersBepaald) || s.naarAnder

/-- Art. 2:88 lid 1 en 2:89 lid 1: het beperkte recht kan op dit aandeel worden gevestigd, gelet op de statuten. Vruchtgebruik en pand op toonder kunnen zij niet verbieden, pand op naam wel. -/
@[artikel "2:88" 1, artikel "2:89" 1]
def beperktRechtOpAandeel (vruchtgebruik aanToonder statutenVerbieden : Bool) : Bool := vruchtgebruik || aanToonder || !statutenVerbieden

/-- Art. 2:88 lid 4 en 2:89 lid 4: heeft hij de rechten van een certificaathouder, zoals komen en meepraten in de vergadering? `houderVanBeperktRecht`: vruchtgebruiker of pandhouder, anders de aandeelhouder.
De aandeelhouder zonder stem en de vruchtgebruiker of pandhouder met stem hebben ze altijd; zonder stem heeft de laatste ze ook, tenzij ze hem zijn onthouden. -/
@[artikel "2:88" 4, artikel "2:89" 4]
def certificaatrechten (houderVanBeperktRecht heeftStem onthouden : Bool) : Bool := if houderVanBeperktRecht then heeftStem || !onthouden else !heeftStem

/-- **De bank die aandelen in pand neemt, stemt pas mee als dat is afgesproken, en in een besloten kring alleen met goedkeuring.** Neemt een andere bank het pand over, dan moet dat opnieuw worden
goedgekeurd. -/
theorem art2_89_bank : Stemrechtafspraak.naarAnder {} = false ∧ Stemrechtafspraak.naarAnder { bepaald := true } = false ∧ Stemrechtafspraak.naarAnder { bepaald := true, vrijOverdraagbaar := true } = true ∧
    Stemrechtafspraak.naarAnder { bepaald := true, goedgekeurd := true } = true ∧ Stemrechtafspraak.naarAnder { bepaald := true, goedgekeurd := true, overgegaan := some false } = false ∧
    Stemrechtafspraak.naarAnder { bepaald := true, goedgekeurd := true, overgegaan := some true } = true ∧ Stemrechtafspraak.naarAnder { goedgekeurd := true } = false ∧
    Stemrechtafspraak.naarAnder { bepaald := true, statutenAnders := some true } = true ∧ Stemrechtafspraak.naarAnder { vrijOverdraagbaar := true, statutenAnders := some true } = false := by decide

/-- **De weduwe met aandelen in vruchtgebruik stemt, als het vruchtgebruik uit de wilsrechten komt**: art. 2:88 lid 3 volgt daarin art. 3:219, en beide wijzen het geval van art. 4:19 en 4:21 aan, waarin de
ouder of stiefouder nog leeft. Partijen kunnen het anders afspreken. -/
theorem art2_88_weduwe (v : Verdelingsschuldenaar) (p : Overdrachtsplichtige) (houdt : Bool) (_h : v.overdracht = some (p, houdt)) :
    art2_88_stemtVruchtgebruiker {} houdt false = (Vruchtgebruikhandeling.stemmen houdt).bevoegd ∧ art2_88_stemtVruchtgebruiker {} houdt true = false ∧
    (Verdelingsschuldenaar.stiefouderLeeft.overdracht.map fun (_, h) => art2_88_stemtVruchtgebruiker {} h false) = some true := by
  cases houdt <;> decide

/-- **Bij pand op aandelen zegt Boek 2 wat bedingen waard is**: volgens art. 3:247 is een beding genoeg, volgens art. 2:89 is bij een besloten kring ook goedkeuring nodig. -/
theorem art2_89_beding : art3_247_stemrechtPandhouder true = true ∧ Stemrechtafspraak.naarAnder { bepaald := true } = false ∧ art3_247_stemrechtPandhouder false = false := by decide

/-- **Wie niet mag stemmen, mag meestal wel komen.** Een aandeelhouder die zijn stem kwijt is, kan niet ook uit de vergadering worden geweerd; een pandhouder zonder stem wel, als dat is afgesproken. -/
theorem art2_88_komen (o : Bool) : certificaatrechten false false o = true ∧ certificaatrechten true true o = true ∧ certificaatrechten true false true = false ∧ certificaatrechten true false false = true ∧
    certificaatrechten false true o = false ∧ beperktRechtOpAandeel true false true = true ∧ beperktRechtOpAandeel false false true = false ∧ beperktRechtOpAandeel false true true = true := by cases o <;> decide

/-- Art. 2:88 lid 5: wie het recht op nieuwe aandelen heeft (`true`: de aandeelhouder), en wat hij de vruchtgebruiker moet vergoeden voor zover diens recht dat ook omvat. -/
@[artikel "2:88" 5]
def art2_88_lid5_claim (statutenAnders : Bool) (waardeClaim deelVruchtgebruiker : Nat) : Bool × Nat := if statutenAnders then (false, 0) else (true, min waardeClaim deelVruchtgebruiker)

/-- Art. 2:89 lid 5 en 6: de pandhouder die gaat verkopen: de blokkeringsregeling geldt en hij oefent daarin de rechten van de aandeelhouder uit. Bij stil pand op beursaandelen (art. 2:86c lid 4) heeft hij de
rechten van dit artikel pas na erkenning of betekening. Uitkomst: (heeft de rechten van art. 2:89, de overdracht is geldig). -/
@[artikel "2:89" 5, artikel "2:89" 6]
def art2_89_executie (stil erkendOfBetekend : Bool) (b : Blokkeringsregeling) (inStrijd : Bool) : Bool × Bool := (!stil || erkendOfBetekend, b.overdrachtGeldig inStrijd false)

/-- **Ook bij een executie blijft het gezelschap besloten**: de bank kan de aandelen niet aan een buitenstaander verkopen buiten de statuten om. -/
theorem art2_89_executieveiling : art2_89_executie true false {} true = (false, false) ∧ art2_89_executie true true {} false = (true, true) ∧ art2_89_executie false false {} false = (true, true) ∧
    art2_88_lid5_claim false 100 30 = (true, 30) ∧ art2_88_lid5_claim false 100 200 = (true, 100) ∧ art2_88_lid5_claim true 100 30 = (false, 0) := by decide

/-! ## Eigen aandelen in pand (art. 2:89a) -/

/-- Art. 2:89a lid 1 en 2: de vennootschap kan eigen aandelen of certificaten in pand nemen: volgestort, samen met wat zij al houdt of in pand houdt niet meer dan een tiende van het geplaatste kapitaal, en
met goedkeuring van de algemene vergadering. Een bank die dat in de gewone uitoefening van haar bedrijf doet, is vrij. -/
@[artikel "2:89a" 1, artikel "2:89a" 2]
def art2_89a_magInPand (bankGewoonBedrijf volgestort goedgekeurd : Bool) (inPandTeNemen alGehouden geplaatst : Nat) : Bool :=
  bankGewoonBedrijf || (volgestort && goedgekeurd && decide (10 * (inPandTeNemen + alGehouden) ≤ geplaatst))

vereist WetOpHetFinancieelToezicht voor art2_89a_magInPand omdat "art. 2:89a lid 2: een financiële onderneming die het bedrijf van bank mag uitoefenen"

/-- **Een nv kan niet via een pandrecht langzaam haar eigen aandeelhouder worden.** Bij een tiende houdt het op; een bank mag meer.

Art. 2:89a lid 2 verwijst naar "artikelen 98 lid 2 onder b": art. 2:98 lid 2 heeft geen onderdelen meer. Bedoeld is de grens van de helft in de tweede zin van dat lid. -/
@[verkeerdeVerwijzing in "2:89a" lid 2, staat "2:98" lid 2 onder "b", bedoeld "2:98" lid 2]
theorem art2_89a_tiende (k : Nat) : art2_89a_magInPand false true true k 0 (10 * k) = true ∧ art2_89a_magInPand false true true (k + 1) 0 (10 * k) = false ∧ art2_89a_magInPand false true true 0 (k + 1) (10 * k) = false ∧
    art2_89a_magInPand false false true 0 0 k = false ∧ art2_89a_magInPand false true false 0 0 k = false ∧ art2_89a_magInPand true false false (k + 1) k k = true := by
  simp [art2_89a_magInPand]

/-! ## Uitkoop van de kleine minderheid (art. 2:92a) -/

/-- Een vordering tegen de andere aandeelhouders tot overdracht van hun aandelen. -/
@[artikel "2:92a" 1, artikel "2:92a" 4]
structure Uitkoop where
  /-- Het kapitaal dat de eisers voor eigen rekening verschaffen; meer eisers alleen als zij groepsmaatschappijen zijn. -/
  kapitaalEisers : List Nat
  groepsmaatschappijen : Bool := false
  geplaatst : Nat
  /-- De vordering is gericht tegen alle andere aandeelhouders samen. -/
  tegenAllen : Bool := true
  /-- Lid 4: een verweerder zou ondanks de vergoeding "ernstige stoffelijke schade" lijden. -/
  ernstigeSchade : Bool := false
  /-- Lid 4: een verweerder heeft een aandeel met een bijzonder statutair recht op zeggenschap. -/
  prioriteitsaandeel : Bool := false
  /-- Lid 4: een eiser deed tegenover een verweerder afstand van deze bevoegdheid. -/
  afstandGedaan : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:92a lid 1: de eisers hebben samen ten minste 95 procent. -/
@[artikel "2:92a" 1]
def Uitkoop.genoeg (u : Uitkoop) : Bool := (decide (u.kapitaalEisers.length = 1) || u.groepsmaatschappijen) && decide (95 * u.geplaatst ≤ 100 * u.kapitaalEisers.sum)

/-- Art. 2:92a lid 1 en 4: de rechter kan de vordering toewijzen. -/
@[artikel "2:92a" 1, artikel "2:92a" 4]
def Uitkoop.toewijsbaar (u : Uitkoop) : Bool := u.genoeg && u.tegenAllen && !u.ernstigeSchade && !u.prioriteitsaandeel && !u.afstandGedaan

/-- Wie over de uitkoop oordeelt, en wat daarna openstaat. -/
@[artikel "2:92a" 2]
inductive Uitkooprechter where
  | ondernemingskamer | hogeRaad | rechtbank
  deriving DecidableEq, Repr

/-- Art. 2:92a lid 2: eerst de ondernemingskamer van het gerechtshof Amsterdam, daarna alleen cassatie. `ronde`: 0 voor de eerste aanleg. -/
@[artikel "2:92a" 2]
def art2_92a_rechter : Nat → Option Uitkooprechter
  | 0 => some .ondernemingskamer
  | 1 => some .hogeRaad
  | _ => none

/-- Art. 2:92a lid 3: komt een verweerder niet opdagen, dan kijkt de rechter zelf of de eisers de 95 procent halen. Een gewoon verstek wijst toe wat niet onrechtmatig of ongegrond lijkt. -/
@[artikel "2:92a" 3]
def art2_92a_bijVerstek (u : Uitkoop) (verstek : Bool) : Bool := if verstek then u.genoeg else u.toewijsbaar

/-- **Met 95 procent kun je de rest uitkopen, met één aandeel minder niet, en één gouden aandeel houdt alles tegen.** Twee beleggers die samen 95 procent hebben, tellen alleen als zij één groep zijn. Wie niet
komt, verliest niet vanzelf. -/
theorem art2_92a_drempel : let u : Uitkoop := { kapitaalEisers := [95], geplaatst := 100 }
    u.toewijsbaar = true ∧ ({ u with kapitaalEisers := [94] } : Uitkoop).toewijsbaar = false ∧ ({ u with kapitaalEisers := [50, 45] } : Uitkoop).toewijsbaar = false ∧
    ({ u with kapitaalEisers := [50, 45], groepsmaatschappijen := true } : Uitkoop).toewijsbaar = true ∧ ({ u with prioriteitsaandeel := true } : Uitkoop).toewijsbaar = false ∧
    ({ u with ernstigeSchade := true } : Uitkoop).toewijsbaar = false ∧ ({ u with afstandGedaan := true } : Uitkoop).toewijsbaar = false ∧ ({ u with tegenAllen := false } : Uitkoop).toewijsbaar = false ∧
    art2_92a_bijVerstek { u with kapitaalEisers := [94] } true = false ∧ art2_92a_bijVerstek u true = true ∧ art2_92a_bijVerstek { u with prioriteitsaandeel := true } false = false ∧
    art2_92a_rechter 0 = some .ondernemingskamer ∧ art2_92a_rechter 1 = some .hogeRaad ∧ art2_92a_rechter 2 = none := by decide

/-- Art. 2:92a lid 5: wat er per aandeel nog moet worden betaald op de dag van overdracht: de prijs op de peildag, met wettelijke rente vanaf die dag, min de uitkeringen die intussen betaalbaar werden. Er is maar
één uitkering meegenomen: zij gaat op haar dag van de prijs met rente af. -/
@[artikel "2:92a" 5]
def art2_92a_prijs (voet : Dag → Nat) (prijs : Nat) (peildag overdracht : Dag) (uitkering : Option (Dag × Nat)) : Nat :=
  match uitkering with
  | some (d, b) => let rest := prijs + art6_119_rente voet prijs peildag d - b
      rest + art6_119_rente voet rest d overdracht
  | none => prijs + art6_119_rente voet prijs peildag overdracht

/-- Art. 2:92a lid 5: hoeveel deskundigen de rechter over de waarde kan laten berichten. -/
@[artikel "2:92a" 5]
def art2_92a_deskundigen (aantal : Nat) : Bool := aantal == 1 || aantal == 3

/-- **Dividend dat je tussentijds kreeg, gaat van de prijs af, en wachten levert rente op.** Bij een prijs van € 100, een rentevoet van 6 procent en een dividend van € 10 op de peildag is na een jaar nog € 95,40
verschuldigd. -/
theorem art2_92a_dividend : let d := Datum.nr ⟨2025, 1, 1⟩
    art2_92a_prijs (fun _ => 600) 10000 d (Datum.nr ⟨2026, 1, 1⟩) none = 10600 ∧ art2_92a_prijs (fun _ => 600) 10000 d (Datum.nr ⟨2026, 1, 1⟩) (some (d, 1000)) = 9540 ∧
    art2_92a_prijs (fun _ => 600) 10000 d d none = 10000 ∧ art2_92a_deskundigen 2 = false ∧ art2_92a_deskundigen 1 = true ∧ art2_92a_deskundigen 3 = true := by decide +kernel

/-- Art. 2:92a lid 6: de veroordeling: betalen tegen levering van het onbezwaarde aandeel, en geen kosten voor wie geen verweer voerde. Uitkomst: (de overnemer moet nu betalen, deze verweerder kan in de kosten
worden veroordeeld). -/
@[artikel "2:92a" 6]
def art2_92a_lid6_veroordeling (levertOnbezwaard voerdeVerweer : Bool) : Bool × Bool := (levertOnbezwaard, voerdeVerweer)

/-- Art. 2:92a lid 7: de overnemer deelt dag, plaats en prijs schriftelijk mee aan wie hij kent, en kondigt het aan in een landelijk dagblad, tenzij hij van allen het adres kent. -/
@[artikel "2:92a" 7]
def art2_92a_lid7_bekendgemaakt (alleAdressenBekend brievenGestuurd inDagblad : Bool) : Bool := brievenGestuurd && (alleAdressenBekend || inDagblad)

/-- Wat er na consignatie met de aandelen is gebeurd (art. 2:92a lid 8). -/
@[artikel "2:92a" 8]
structure NaConsignatie where
  /-- De aandelen zijn onbezwaard van de overnemer. -/
  aandelenOver : Bool
  /-- Pand, vruchtgebruik en beslag rusten nu op het recht op de geconsigneerde uitkering. -/
  lastenOpUitkering : Bool
  /-- De oude houder kan aan zijn stukken nog recht op nieuw dividend ontlenen. -/
  oudeStukkenGevenRecht : Bool
  deriving DecidableEq, Repr

/-- Art. 2:92a lid 8: consigneren bevrijdt de overnemer, als hij de prijs met rente voor alle nog niet overgenomen aandelen stort, de bekende lasten meldt en het bekendmaakt als in lid 7. -/
@[artikel "2:92a" 8]
def art2_92a_lid8_consignatie (voorAlleAandelen metRente lastenGemeld : Bool) : NaConsignatie :=
  let ok := voorAlleAandelen && metRente && lastenGemeld
  ⟨ok, ok, !ok⟩

/-- **Een onvindbare aandeelhouder houdt de uitkoop niet tegen.** De overnemer stort het geld in consignatie en is meteen eigenaar; het pandrecht van de bank verhuist mee naar het geld. -/
theorem art2_92a_onvindbaar : art2_92a_lid8_consignatie true true true = ⟨true, true, false⟩ ∧ (art2_92a_lid8_consignatie true false true).aandelenOver = false ∧
    (art2_92a_lid8_consignatie false true true).aandelenOver = false ∧ (art2_92a_lid8_consignatie true true false).aandelenOver = false ∧ art2_92a_lid7_bekendgemaakt false true false = false ∧
    art2_92a_lid7_bekendgemaakt true true false = true ∧ art2_92a_lid7_bekendgemaakt false true true = true ∧ art2_92a_lid7_bekendgemaakt true false true = false ∧
    art2_92a_lid6_veroordeling false false = (false, false) ∧ art2_92a_lid6_veroordeling true true = (true, true) := by decide

/-! ## Grenzen -/

/-- **Op de laatste dag weigeren is op tijd, een dag later niet meer**, en zolang de termijn loopt is er nog niets goedgekeurd. De vrije periode begint op de dag zelf, en bij de uitkoop telt elke tiende van een procent. -/
theorem art2_87_en_92a_grens : let d := Datum.nr ⟨2026, 9, 1⟩; let l := Datum.nr ⟨2026, 12, 1⟩
    ({ ingediend := d, beslist := some (l, false), gegadigdenGenoemd := true } : Goedkeuringsverzoek).goedgekeurd (l + 50) = false ∧ ({ ingediend := d, beslist := some (l + 1, false), gegadigdenGenoemd := true } : Goedkeuringsverzoek).goedgekeurd l = false ∧
    ({ nietAllesVerkocht := some d } : Aandelenaanbod).vrij d = true ∧ Uitkoop.genoeg { kapitaalEisers := [949], geplaatst := 1000 } = false ∧ Uitkoop.genoeg { kapitaalEisers := [950], geplaatst := 1000 } = true := by decide +kernel

end Wetgeving.BurgerlijkWetboek
