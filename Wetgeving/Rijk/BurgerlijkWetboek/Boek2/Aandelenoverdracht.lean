import Basis.VerkeerdeVerwijzing
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Aandelen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Groep
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Vruchtgebruik
import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.Wilsrechten
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Nakoming
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.WettelijkeRente

/-!
# Burgerlijk Wetboek Boek 2, titel 4 afdeling 2: overdracht beperken, vruchtgebruik, pand en uitkoop (art. 2:87–2:89a en 2:92a)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Blokkeringsregeling (art. 2:87–2:87b) -/

/-- Art. 2:87 lid 4: de gegadigden tellen mee. De vennootschap zelf "kan slechts met instemming van de aandeelhouder …
gegadigde zijn". `vennootschapNodig`: zonder haar zijn er niet genoeg kopers voor alle aandelen. -/
@[artikel "2:87" 4]
def art2_87_lid4_gegadigdenTellen (vennootschapNodig aandeelhouderStemtIn : Bool) : Bool :=
  !vennootschapNodig || aandeelhouderStemtIn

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
  /-- Een van hen is de vennootschap zelf, en zonder haar zijn er niet genoeg kopers. -/
  vennootschapNodig : Bool := false
  /-- De aandeelhouder stemt ermee in dat de vennootschap koopt. -/
  aandeelhouderStemtIn : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:87 lid 2: de overdracht is op deze dag goedgekeurd, of geldt als goedgekeurd: er is niet op tijd beslist, of
geweigerd zonder een koper te noemen die telt. De termijn is "in de statuten gesteld" en duurt "ten hoogste drie maanden".
De Algemene termijnenwet geldt alleen voor een termijn in een wet of algemene maatregel van bestuur, en verlengt haar dus niet. -/
@[artikel "2:87" 2]
def Goedkeuringsverzoek.goedgekeurd (g : Goedkeuringsverzoek) (op : Dag) : Bool :=
  let laatste := Kalender.maandenLater g.ingediend (min 3 g.maanden)
  let gegadigden := g.gegadigdenGenoemd && art2_87_lid4_gegadigdenTellen g.vennootschapNodig g.aandeelhouderStemtIn
  match g.beslist with
  | some (d, ja) => if d ≤ op && d ≤ laatste then ja || !gegadigden else decide (laatste < op)
  | none => decide (laatste < op)

/-- **Nee zeggen zonder een koper te noemen is ja zeggen**, en zwijgen ook. Zo kan een aandeelhouder nooit voorgoed vastzitten. -/
theorem art2_87_zwijgen : let d := Datum.nr ⟨2026, 9, 1⟩
    let g : Goedkeuringsverzoek := { ingediend := d }
    let nee : Goedkeuringsverzoek := { g with beslist := some (d + 10, false) }
    g.goedgekeurd (Datum.nr ⟨2026, 12, 1⟩) = false ∧ g.goedgekeurd (Datum.nr ⟨2026, 12, 2⟩) = true ∧
    nee.goedgekeurd (d + 10) = true ∧
    ({ nee with gegadigdenGenoemd := true } : Goedkeuringsverzoek).goedgekeurd (d + 200) = false ∧
    ({ g with beslist := some (d + 10, true), gegadigdenGenoemd := true } : Goedkeuringsverzoek).goedgekeurd (d + 10) = true ∧
    ({ g with maanden := 12 } : Goedkeuringsverzoek).goedgekeurd (Datum.nr ⟨2026, 12, 2⟩) = true ∧
    ({ g with maanden := 1 } : Goedkeuringsverzoek).goedgekeurd (Datum.nr ⟨2026, 10, 2⟩) = true ∧
    ({ g with beslist := some (d + 100, false), gegadigdenGenoemd := true } : Goedkeuringsverzoek).goedgekeurd (d + 100) = true := by
  decide +kernel

/-- **De nv kan zichzelf niet als enige koper opdringen**: noemt zij bij de weigering alleen zichzelf, dan is dat zonder
instemming van de aandeelhouder een goedkeuring (art. 2:87 lid 4). -/
theorem art2_87_nvAlsKoper : let g : Goedkeuringsverzoek :=
      { ingediend := 1000, beslist := some (1010, false), gegadigdenGenoemd := true, vennootschapNodig := true }
    g.goedgekeurd 1010 = true ∧ ({ g with aandeelhouderStemtIn := true } : Goedkeuringsverzoek).goedgekeurd 1010 = false ∧
    ({ g with vennootschapNodig := false } : Goedkeuringsverzoek).goedgekeurd 1010 = false := by decide +kernel

/-- **Een statutaire termijn schuift niet op voor het weekend.** Drie maanden na 2 februari 2026 is zaterdag 2 mei: weigeren
kan die dag nog, op maandag 4 mei niet meer. -/
theorem art2_87_weekend : let g : Goedkeuringsverzoek := { ingediend := Datum.nr ⟨2026, 2, 2⟩, gegadigdenGenoemd := true }
    let zaterdag := Datum.nr ⟨2026, 5, 2⟩
    ({ g with beslist := some (zaterdag, false) } : Goedkeuringsverzoek).goedgekeurd (zaterdag + 2) = false ∧
    ({ g with beslist := some (zaterdag + 2, false) } : Goedkeuringsverzoek).goedgekeurd (zaterdag + 2) = true := by
  decide +kernel

/-- Wat voor beperking van de overdracht de statuten stellen (art. 2:87 lid 1–3). -/
@[artikel "2:87" 1, artikel "2:87" 2, artikel "2:87" 3]
inductive Beperkingssoort where
  /-- Lid 2: goedkeuring van een orgaan van de vennootschap of van derden. -/
  | goedkeuring
  /-- Lid 3: eerst aanbieden aan mede-aandeelhouders of aan een aangewezen derde. -/
  | aanbieding
  /-- Alleen lid 1, bijvoorbeeld: niet aan een concurrent. -/
  | anders
  deriving DecidableEq, Repr

/-- Een regeling in de statuten die de overdracht beperkt. -/
@[artikel "2:87" 1, artikel "2:87" 2, artikel "2:87" 3]
structure Blokkeringsregeling where
  soort : Beperkingssoort := .goedkeuring
  aandelenOpNaam : Bool := true
  /-- Zij maakt de overdracht "onmogelijk of uiterst bezwaarlijk" (oordeel). -/
  uiterstBezwaarlijk : Bool := false
  /-- Wie wil, krijgt een prijs gelijk aan de waarde, vastgesteld door onafhankelijke deskundigen. -/
  deskundigenprijs : Bool := true
  deriving DecidableEq, Repr

/-- Art. 2:87 lid 1–3: de regeling is toelaatbaar. Aandelen aan toonder zijn altijd vrij overdraagbaar. De prijs door
deskundigen eisen alleen lid 2 (goedkeuring) en lid 3 (aanbieding). -/
@[artikel "2:87" 1, artikel "2:87" 2, artikel "2:87" 3]
def Blokkeringsregeling.toelaatbaar (b : Blokkeringsregeling) : Bool :=
  b.aandelenOpNaam && !b.uiterstBezwaarlijk && (b.soort == .anders || b.deskundigenprijs)

/-- Art. 2:87 lid 1 en 5: de overdracht of toedeling is geldig. Een overdracht in strijd met een geldige beperking is ongeldig; de regeling geldt niet voor wie door de wet verplicht is het aandeel aan
een eerdere houder terug te geven. -/
@[artikel "2:87" 1, artikel "2:87" 5]
def Blokkeringsregeling.overdrachtGeldig (b : Blokkeringsregeling) (inStrijd wettelijkeTeruggave : Bool) : Bool := !(b.toelaatbaar && inStrijd && !wettelijkeTeruggave)

/-- **Een regel die verkopen feitelijk onmogelijk maakt, telt niet**, en dan is de verkoop dus geldig. Is de regel redelijk, dan levert een verkoop buiten de regeling om niets op, behalve als de wet zelf
teruggave eist. Een verbod om aan een concurrent te verkopen heeft geen prijsregeling nodig, een goedkeurings- of aanbiedingsregeling wel. -/
theorem art2_87_strijd : Blokkeringsregeling.overdrachtGeldig {} true false = false ∧ Blokkeringsregeling.overdrachtGeldig {} true true = true ∧ Blokkeringsregeling.overdrachtGeldig {} false false = true ∧
    Blokkeringsregeling.overdrachtGeldig { uiterstBezwaarlijk := true } true false = true ∧ Blokkeringsregeling.overdrachtGeldig { aandelenOpNaam := false } true false = true ∧
    Blokkeringsregeling.overdrachtGeldig { deskundigenprijs := false } true false = true ∧
    Blokkeringsregeling.overdrachtGeldig { soort := .aanbieding, deskundigenprijs := false } true false = true ∧
    Blokkeringsregeling.overdrachtGeldig { soort := .anders, deskundigenprijs := false } true false = false ∧
    Blokkeringsregeling.overdrachtGeldig { soort := .anders, uiterstBezwaarlijk := true } true false = true := by decide

/-- Een aandeelhouder biedt zijn aandelen aan de andere aandeelhouders of een aangewezen derde aan (art. 2:87 lid 3). -/
@[artikel "2:87" 3]
structure Aandelenaanbod where
  /-- De dag waarop hij wist aan wie hij alle aandelen kan verkopen en voor welke prijs. -/
  gegadigdenEnPrijsBekend : Option Dag := none
  /-- De dag waarop vaststond dat niet alle aandelen worden gekocht. -/
  nietAllesVerkocht : Option Dag := none
  /-- De vrije periode uit de statuten, in maanden; ten minste drie. -/
  vrijeMaanden : Nat := 3
  /-- Een van de gegadigden is de vennootschap zelf, en zonder haar zijn er niet genoeg kopers. -/
  vennootschapNodig : Bool := false
  /-- De aandeelhouder stemt ermee in dat de vennootschap koopt. -/
  aandeelhouderStemtIn : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:87 lid 3 en 4: hij kan zijn aanbod op deze dag nog intrekken: altijd voordat hij kopers voor alle aandelen en de
prijs kent, en daarna een maand lang. De vennootschap telt als koper alleen mee als hij daarmee instemt. -/
@[artikel "2:87" 3, artikel "2:87" 4]
def Aandelenaanbod.magIntrekken (a : Aandelenaanbod) (op : Dag) : Bool :=
  !art2_87_lid4_gegadigdenTellen a.vennootschapNodig a.aandeelhouderStemtIn ||
    a.gegadigdenEnPrijsBekend.all fun d => decide (op < d) || binnenTermijn d (.maanden 1) (some op)

/-- Art. 2:87 lid 3, laatste zin: hij mag de aandelen op deze dag vrij overdragen, omdat niet alles is gekocht. De statutaire periode duurt ten minste drie maanden. -/
@[artikel "2:87" 3]
def Aandelenaanbod.vrij (a : Aandelenaanbod) (op : Dag) : Bool := a.nietAllesVerkocht.any fun d => decide (d ≤ op ∧ op ≤ Kalender.maandenLater d (max 3 a.vrijeMaanden))

/-- **Valt de prijs tegen, dan heeft de verkoper een maand om van gedachten te veranderen.** Willen de anderen maar een deel, dan mag hij alles aan een buitenstaander verkopen, ten minste drie maanden
lang. De nv zelf hoeft hij niet als koper te accepteren. -/
theorem art2_87_bedenktijd : let d := Datum.nr ⟨2026, 9, 1⟩
    let a : Aandelenaanbod := { gegadigdenEnPrijsBekend := some d }
    a.magIntrekken (Datum.nr ⟨2026, 10, 1⟩) = true ∧ a.magIntrekken (Datum.nr ⟨2026, 10, 2⟩) = false ∧ ({} : Aandelenaanbod).magIntrekken (d + 999) = true ∧ a.vrij d = false ∧
    ({ nietAllesVerkocht := some d, vrijeMaanden := 1 } : Aandelenaanbod).vrij (Datum.nr ⟨2026, 12, 1⟩) = true ∧ ({ nietAllesVerkocht := some d } : Aandelenaanbod).vrij (Datum.nr ⟨2026, 12, 2⟩) = false ∧
    ({ nietAllesVerkocht := some d, vrijeMaanden := 6 } : Aandelenaanbod).vrij (Datum.nr ⟨2027, 3, 1⟩) = true ∧ ({ nietAllesVerkocht := some d } : Aandelenaanbod).vrij (d - 1) = false ∧
    a.magIntrekken (d - 12) = true ∧
    ({ a with vennootschapNodig := true } : Aandelenaanbod).magIntrekken (d + 60) = true ∧
    ({ a with vennootschapNodig := true, aandeelhouderStemtIn := true } : Aandelenaanbod).magIntrekken (d + 60) = false := by
  decide +kernel

/-- Een aandeelhouder die volgens de statuten zijn aandelen moet aanbieden (art. 2:87a), of niet aan een eis uit de statuten voldoet (art. 2:87b). -/
@[artikel "2:87a" 1, artikel "2:87a" 2, artikel "2:87a" 3, artikel "2:87b" 1, artikel "2:87b" 2, artikel "2:87b" 3]
structure Uitsluitingsstand where
  /-- De statuten omschrijven het geval waarin hij moet aanbieden, en dat doet zich voor. -/
  moetAanbieden : Bool := false
  /-- Art. 2:87a lid 1: de statuten schorten stem, vergadering en uitkering op zolang hij niet aanbiedt en overdraagt. -/
  aanbiedplichtSchortOp : Bool := true
  aangebodenEnOvergedragen : Bool := false
  /-- De redelijke termijn uit de statuten is voorbij, en zij geven de vennootschap dan een volmacht. -/
  termijnVoorbijMetVolmacht : Bool := false
  /-- Art. 2:87a lid 2: de dag waarop bleek dat er geen gegadigden zijn voor al zijn aandelen. -/
  geenGegadigdenOp : Option Dag := none
  /-- Hij voldoet niet (langer) aan een eis uit de statuten. -/
  voldoetNietAanEis : Bool := false
  /-- Art. 2:87b lid 1: de statuten schorten de rechten op van wie niet aan de eis voldoet. -/
  eisSchortOp : Bool := true
  /-- Art. 2:87b lid 2: de dag waarop hij de vennootschap vroeg gegadigden aan te wijzen. -/
  verzoekOp : Option Dag := none
  /-- De dag waarop de vennootschap gegadigden voor al zijn aandelen aanwees. -/
  aangewezenOp : Option Dag := none
  /-- Art. 2:87a en 2:87b lid 3: wie dat wil, krijgt volgens de regeling een prijs gelijk aan de waarde, vastgesteld door
  onafhankelijke deskundigen. -/
  regelingGeeftPrijs : Bool := true
  deriving DecidableEq, Repr

/-- Art. 2:87a lid 2 en 3: hij is "onherroepelijk van het bepaalde in lid 1 ontheven", de plicht om aan te bieden, want er zijn
geen gegadigden "aan wie de aandeelhouder al zijn aandelen zal kunnen overdragen volgens een regeling in de statuten".
Gekozen lezing: een regeling zonder de prijs van lid 3 telt niet als zo'n regeling. Andere lezing: de opschorting vervalt dan niet. -/
@[artikel "2:87a" 2, artikel "2:87a" 3]
def Uitsluitingsstand.vanPlichtOntheven (u : Uitsluitingsstand) (op : Dag) : Bool :=
  u.moetAanbieden && (!u.regelingGeeftPrijs || u.geenGegadigdenOp.any (· ≤ op))

/-- Art. 2:87b lid 2 en 3: hij is onherroepelijk van de eis ontheven: hij kan door die eis een recht niet uitoefenen, hoeft zijn
aandelen niet (meer) aan te bieden, en de vennootschap wees niet binnen drie maanden na zijn verzoek gegadigden aan. Ook hier
telt een regeling zonder de prijs van lid 3 niet. -/
@[artikel "2:87b" 2, artikel "2:87b" 3]
def Uitsluitingsstand.vanEisOntheven (u : Uitsluitingsstand) (op : Dag) : Bool :=
  u.voldoetNietAanEis && u.eisSchortOp && (!u.moetAanbieden || u.vanPlichtOntheven op) &&
    u.verzoekOp.any fun v => (AlgemeneTermijnenwet.einddag v (.maanden 3)).any (· < op) &&
      !(u.regelingGeeftPrijs && binnenTermijn v (.maanden 3) u.aangewezenOp)

/-- Art. 2:87a lid 1 en 2:87b lid 1: zijn stemrecht, zijn recht op deelname aan de vergadering en zijn recht op uitkeringen zijn
op deze dag opgeschort. Beide gronden staan los van elkaar. -/
@[artikel "2:87a" 1, artikel "2:87b" 1]
def Uitsluitingsstand.rechtenOpgeschort (u : Uitsluitingsstand) (op : Dag) : Bool :=
  (u.moetAanbieden && u.aanbiedplichtSchortOp && !u.aangebodenEnOvergedragen && !u.vanPlichtOntheven op) ||
    (u.voldoetNietAanEis && u.eisSchortOp && !u.vanEisOntheven op)

/-- Art. 2:87a lid 2: de vennootschap kan de aandelen namens hem aanbieden en overdragen. Zonder gegadigden "ontbreekt de volmacht". -/
@[artikel "2:87a" 2]
def Uitsluitingsstand.vennootschapGevolmachtigd (u : Uitsluitingsstand) (op : Dag) : Bool :=
  u.moetAanbieden && !u.aangebodenEnOvergedragen && u.termijnVoorbijMetVolmacht && !u.vanPlichtOntheven op

/-- **Wie van zijn aandelen af moet, kan niet eindeloos op slot blijven.** Vindt de nv geen koper, dan krijgt hij zijn stem en dividend terug. Is er wel een koper, dan kan de nv na afloop van
de termijn namens hem leveren. -/
theorem art2_87a_opSlot : let u : Uitsluitingsstand := { moetAanbieden := true, termijnVoorbijMetVolmacht := true }
    u.rechtenOpgeschort 10 = true ∧ u.vennootschapGevolmachtigd 10 = true ∧
    ({ u with aanbiedplichtSchortOp := false } : Uitsluitingsstand).rechtenOpgeschort 10 = false ∧
    ({ u with geenGegadigdenOp := some 10 } : Uitsluitingsstand).rechtenOpgeschort 9 = true ∧
    ({ u with geenGegadigdenOp := some 10 } : Uitsluitingsstand).rechtenOpgeschort 10 = false ∧
    ({ u with geenGegadigdenOp := some 10 } : Uitsluitingsstand).vennootschapGevolmachtigd 10 = false ∧
    ({ u with regelingGeeftPrijs := false } : Uitsluitingsstand).rechtenOpgeschort 10 = false ∧
    ({ u with regelingGeeftPrijs := false } : Uitsluitingsstand).vennootschapGevolmachtigd 10 = false ∧
    ({ u with termijnVoorbijMetVolmacht := false } : Uitsluitingsstand).vennootschapGevolmachtigd 10 = false ∧
    ({ u with aangebodenEnOvergedragen := true } : Uitsluitingsstand).vennootschapGevolmachtigd 10 = false ∧
    ({ u with aangebodenEnOvergedragen := true } : Uitsluitingsstand).rechtenOpgeschort 10 = false ∧
    ({ u with moetAanbieden := false } : Uitsluitingsstand).vennootschapGevolmachtigd 10 = false := by decide +kernel

/-- **Wie niet aan een eis uit de statuten voldoet, krijgt zijn rechten pas terug als de nv drie maanden na zijn verzoek geen
koper heeft.** Zonder verzoek, of als de eis niets opschort, is er geen ontheffing. Vervalt de plicht om aan te bieden, dan blijft
de opschorting om de eis bestaan. -/
theorem art2_87b_eis : let v := Datum.nr ⟨2026, 9, 1⟩; let na := Datum.nr ⟨2026, 12, 2⟩
    let u : Uitsluitingsstand := { voldoetNietAanEis := true, verzoekOp := some v }
    u.rechtenOpgeschort (na - 1) = true ∧ u.rechtenOpgeschort na = false ∧ u.vanEisOntheven na = true ∧
    ({ u with verzoekOp := none } : Uitsluitingsstand).rechtenOpgeschort na = true ∧
    ({ u with aangewezenOp := some (na - 1) } : Uitsluitingsstand).rechtenOpgeschort na = true ∧
    ({ u with aangewezenOp := some na } : Uitsluitingsstand).rechtenOpgeschort na = false ∧
    ({ u with aangewezenOp := some v, regelingGeeftPrijs := false } : Uitsluitingsstand).rechtenOpgeschort na = false ∧
    ({ u with eisSchortOp := false } : Uitsluitingsstand).vanEisOntheven na = false ∧
    ({ u with eisSchortOp := false, verzoekOp := none } : Uitsluitingsstand).rechtenOpgeschort na = false ∧
    ({ u with moetAanbieden := true } : Uitsluitingsstand).vanEisOntheven na = false ∧
    ({ u with moetAanbieden := true, geenGegadigdenOp := some v, verzoekOp := none } : Uitsluitingsstand).rechtenOpgeschort na = true ∧
    ({} : Uitsluitingsstand).vanEisOntheven na = false := by decide +kernel

/-- **Ontheven is voorgoed ontheven** (art. 2:87a lid 2 en 2:87b lid 2: "onherroepelijk"): een koper die zich later meldt, verandert dat niet. -/
theorem art2_87a_onherroepelijk (u : Uitsluitingsstand) (op later : Dag) (h : op ≤ later) :
    (u.vanPlichtOntheven op = true → u.vanPlichtOntheven later = true) ∧
    (u.vanEisOntheven op = true → u.vanEisOntheven later = true) := by
  have plicht : u.vanPlichtOntheven op = true → u.vanPlichtOntheven later = true := by
    simp only [Uitsluitingsstand.vanPlichtOntheven, Bool.and_eq_true, Bool.or_eq_true]
    rintro ⟨hm, hp | hg⟩
    · exact ⟨hm, .inl hp⟩
    · refine ⟨hm, .inr ?_⟩
      cases hd : u.geenGegadigdenOp with
      | none => simp [hd] at hg
      | some d => simp [hd] at hg ⊢; exact Nat.le_trans hg h
  refine ⟨plicht, ?_⟩
  simp only [Uitsluitingsstand.vanEisOntheven, Bool.and_eq_true, Bool.or_eq_true]
  rintro ⟨⟨he, hm⟩, hv⟩
  refine ⟨⟨he, hm.imp id plicht⟩, ?_⟩
  cases hd : u.verzoekOp with
  | none => simp [hd] at hv
  | some v =>
    simp only [hd, Option.any_some, Bool.and_eq_true] at hv ⊢
    refine ⟨?_, hv.2⟩
    have h1 := hv.1
    cases ht : AlgemeneTermijnenwet.einddag v (.maanden 3) with
    | none => simp [ht] at h1
    | some t => simp [ht] at h1 ⊢; exact Nat.lt_of_lt_of_le h1 h

/-! ## Wie stemt bij vruchtgebruik en pand (art. 2:88 en 2:89) -/

/-- Wat er over het stemrecht is afgesproken bij de vestiging van vruchtgebruik of pand op een aandeel. -/
@[artikel "2:88" 3, artikel "2:89" 3]
structure Stemrechtafspraak where
  /-- Bij de vestiging is bepaald dat het stemrecht overgaat. Bij de bv kan dat ook later (`LatereStemafspraak`). -/
  bepaald : Bool := false
  /-- Aan deze vruchtgebruiker of pandhouder kunnen de aandelen vrij worden overgedragen. -/
  vrijOverdraagbaar : Bool := false
  /-- Het orgaan dat over overdrachten gaat (bij de bv: een in de statuten hiervoor aangewezen orgaan), of anders de algemene vergadering, keurde de bepaling goed. -/
  goedgekeurd : Bool := false
  /-- Het vruchtgebruik of pand is op een ander overgegaan; `some b`: dat orgaan keurde de overgang van het stemrecht wel of niet goed. -/
  overgegaan : Option Bool := none
  /-- De statuten regelen het anders; dit is dan de uitkomst. Bij vruchtgebruik kan dat alleen voor wie niet vrij kan
  verkrijgen ("de vorige zin", art. 2:88 lid 3), bij pand altijd ("de voorgaande drie zinnen", art. 2:89 lid 3). -/
  statutenAnders : Option Bool := none
  deriving DecidableEq, Repr

/-- Art. 2:88 lid 2 en 3: het stemrecht ligt bij de vruchtgebruiker. Anders heeft de aandeelhouder het. Voor de pandhouder geldt `art2_89_pandhouderStemt`. -/
@[artikel "2:88" 2, artikel "2:88" 3]
def Stemrechtafspraak.naarAnder (s : Stemrechtafspraak) : Bool :=
  (s.bepaald && s.vrijOverdraagbaar) || (!s.vrijOverdraagbaar && s.statutenAnders.getD (s.bepaald && s.goedgekeurd && s.overgegaan.getD true))

/-- Art. 2:88 lid 3, laatste zin: bij het vruchtgebruik van art. 4:19 of 4:21 stemt de vruchtgebruiker, tenzij partijen of de kantonrechter anders bepalen. -/
@[artikel "2:88" 3]
def art2_88_stemtVruchtgebruiker (s : Stemrechtafspraak) (erfrechtelijk andersBepaald : Bool) : Bool := (erfrechtelijk && !andersBepaald) || s.naarAnder

/-- Art. 2:89 lid 6: de pandhouder heeft "de rechten volgens dit artikel". Is het pand volgens art. 2:86c lid 4 in stilte gevestigd
(`stil`), dan pas nadat de vennootschap het heeft erkend of het aan haar is betekend. -/
@[artikel "2:89" 6]
def art2_89_lid6_heeftRechten (stil erkendOfBetekend : Bool) : Bool := !stil || erkendOfBetekend

/-- Art. 2:89 lid 2, 3 en 6: de pandhouder stemt. Anders dan bij vruchtgebruik heeft elke nieuwe pandhouder goedkeuring van de
overgang nodig ("Treedt een ander in de rechten van de pandhouder"), ook als hij de aandelen vrij kan verkrijgen, en kunnen de
statuten van alle drie de zinnen afwijken. -/
@[artikel "2:89" 2, artikel "2:89" 3, artikel "2:89" 6]
def art2_89_pandhouderStemt (s : Stemrechtafspraak) (stil erkendOfBetekend : Bool) : Bool :=
  art2_89_lid6_heeftRechten stil erkendOfBetekend &&
    s.statutenAnders.getD (s.bepaald && (s.vrijOverdraagbaar || s.goedgekeurd) && s.overgegaan.getD true)

/-- Art. 2:88 lid 1 en 2:89 lid 1: het beperkte recht kan op dit aandeel worden gevestigd, gelet op de statuten. Vruchtgebruik en pand op toonder kunnen zij niet verbieden, pand op naam wel. -/
@[artikel "2:88" 1, artikel "2:89" 1]
def beperktRechtOpAandeel (vruchtgebruik aanToonder statutenVerbieden : Bool) : Bool := vruchtgebruik || aanToonder || !statutenVerbieden

/-- Art. 2:88 lid 4 en 2:89 lid 4: heeft hij de rechten van een certificaathouder, zoals komen en meepraten in de vergadering? `houderVanBeperktRecht`: vruchtgebruiker of pandhouder, anders de aandeelhouder.
De aandeelhouder zonder stem en de vruchtgebruiker of pandhouder met stem hebben ze altijd; zonder stem heeft de laatste ze ook, tenzij ze hem zijn onthouden. -/
@[artikel "2:88" 4, artikel "2:89" 4]
def certificaatrechten (houderVanBeperktRecht heeftStem onthouden : Bool) : Bool := if houderVanBeperktRecht then heeftStem || !onthouden else !heeftStem

/-- Art. 2:89 lid 4 en 6: de pandhouder heeft de rechten van een certificaathouder. -/
@[artikel "2:89" 4, artikel "2:89" 6]
def art2_89_certificaatrechten (stil erkendOfBetekend heeftStem onthouden : Bool) : Bool :=
  art2_89_lid6_heeftRechten stil erkendOfBetekend && certificaatrechten true heeftStem onthouden

/-- **De bank die aandelen in pand neemt, stemt pas mee als dat is afgesproken, en in een besloten kring alleen met goedkeuring.** Neemt een andere bank het pand over, dan moet dat opnieuw worden
goedgekeurd, ook als zij de aandelen zelf vrij zou kunnen kopen. De statuten kunnen het in alle gevallen anders regelen. -/
theorem art2_89_bank : let stemt := fun s => art2_89_pandhouderStemt s false false
    stemt {} = false ∧ stemt { bepaald := true } = false ∧ stemt { bepaald := true, vrijOverdraagbaar := true } = true ∧
    stemt { bepaald := true, goedgekeurd := true } = true ∧
    stemt { bepaald := true, goedgekeurd := true, overgegaan := some false } = false ∧
    stemt { bepaald := true, goedgekeurd := true, overgegaan := some true } = true ∧ stemt { goedgekeurd := true } = false ∧
    stemt { vrijOverdraagbaar := true } = false ∧
    stemt { bepaald := true, vrijOverdraagbaar := true, overgegaan := some false } = false ∧
    stemt { bepaald := true, vrijOverdraagbaar := true, overgegaan := some true } = true ∧
    stemt { bepaald := true, statutenAnders := some true } = true ∧
    stemt { vrijOverdraagbaar := true, statutenAnders := some true } = true ∧
    stemt { bepaald := true, vrijOverdraagbaar := true, statutenAnders := some false } = false := by decide

/-- **Bij stil pand op beursaandelen heeft de bank nog niets te zeggen**: geen stem en geen plaats in de vergadering, tot de
vennootschap het pand erkent of het aan haar is betekend. -/
theorem art2_89_stilPand : let s : Stemrechtafspraak := { bepaald := true, vrijOverdraagbaar := true }
    art2_89_pandhouderStemt s true false = false ∧ art2_89_pandhouderStemt s true true = true ∧
    art2_89_pandhouderStemt { statutenAnders := some true } true false = false ∧
    art2_89_certificaatrechten true false false false = false ∧ art2_89_certificaatrechten true true false false = true ∧
    art2_89_certificaatrechten false false true true = true := by decide

/-- **Bij vruchtgebruik kunnen de statuten alleen afwijken voor wie de aandelen niet vrij kan verkrijgen** (art. 2:88 lid 3: "de vorige
zin"), bij pand voor iedereen (art. 2:89 lid 3: "de voorgaande drie zinnen"). -/
theorem art2_88_en_89_afwijken : let s : Stemrechtafspraak := { bepaald := true, vrijOverdraagbaar := true, statutenAnders := some false }
    s.naarAnder = true ∧ art2_89_pandhouderStemt s false false = false ∧
    ({ s with vrijOverdraagbaar := false } : Stemrechtafspraak).naarAnder = false ∧
    Stemrechtafspraak.naarAnder { bepaald := true, goedgekeurd := true } = true ∧
    Stemrechtafspraak.naarAnder { bepaald := true } = false ∧
    Stemrechtafspraak.naarAnder { bepaald := true, goedgekeurd := true, overgegaan := some false } = false := by decide

/-- **De weduwe met aandelen in vruchtgebruik stemt, als het vruchtgebruik uit de wilsrechten komt**: art. 2:88 lid 3 volgt daarin art. 3:219, en beide wijzen het geval van art. 4:19 en 4:21 aan, waarin de
ouder of stiefouder nog leeft. Partijen kunnen het anders afspreken. -/
theorem art2_88_weduwe (v : Verdelingsschuldenaar) :
    (v.overdracht.map fun (_, houdt) => art2_88_stemtVruchtgebruiker {} houdt false) =
      v.overdracht.map (fun (_, houdt) => (Vruchtgebruikhandeling.stemmen houdt).bevoegd) ∧
    ((v = .ouderLeeft true ∨ v = .stiefouderLeeft) →
      (v.overdracht.map fun (_, houdt) => art2_88_stemtVruchtgebruiker {} houdt false) = some true ∧
      (v.overdracht.map fun (_, houdt) => art2_88_stemtVruchtgebruiker {} houdt true) = some false) := by
  cases v with
  | ouderLeeft a => cases a <;> decide
  | ouderOverleden g n => cases g <;> cases n <;> decide
  | stiefouderLeeft => decide
  | stiefouderOverleden => decide

/-- **Bij aandelen beslist art. 2:88 en niet de hoofdregel van art. 3:219**: is bij de vestiging bepaald dat de vruchtgebruiker stemt, maar kan hij de aandelen niet vrij verkrijgen, dan stemt zonder goedkeuring toch de aandeelhouder. Bij een ander goed
was de afspraak genoeg geweest. -/
theorem art2_88_en_3_219 : let stemt (s : Stemrechtafspraak) := art3_219_stemgerechtigde false (some (art2_88_stemtVruchtgebruiker s false false)) (some true)
    stemt { bepaald := true } = .hoofdgerechtigde ∧ stemt { bepaald := true, vrijOverdraagbaar := true } = .vruchtgebruiker ∧ art3_219_stemgerechtigde false none (some true) = .vruchtgebruiker := by decide

/-- **Bij pand op aandelen is een beding niet altijd genoeg.** Art. 3:247 (een beding volstaat) geldt "Buiten de gevallen, geregeld in
de artikelen 89 en 198 van Boek 2"; bij een nv vraagt art. 2:89 lid 3 in een besloten kring ook goedkeuring. -/
theorem art2_89_beding : art3_247_stemrechtPandhouder true = true ∧ art2_89_pandhouderStemt { bepaald := true } false false = false ∧
    art2_89_pandhouderStemt { bepaald := true, goedgekeurd := true } false false = true ∧ art3_247_stemrechtPandhouder false = false := by decide

/-- **Wie niet mag stemmen, mag meestal wel komen.** Een aandeelhouder die zijn stem kwijt is, kan niet ook uit de vergadering worden geweerd; een pandhouder zonder stem wel, als dat is afgesproken. -/
theorem art2_88_komen (o : Bool) : certificaatrechten false false o = true ∧ certificaatrechten true true o = true ∧ certificaatrechten true false true = false ∧ certificaatrechten true false false = true ∧
    certificaatrechten false true o = false ∧ beperktRechtOpAandeel true false true = true ∧ beperktRechtOpAandeel false false true = false ∧ beperktRechtOpAandeel false true true = true := by cases o <;> decide

/-- Art. 2:88 lid 5: wie het recht op nieuwe aandelen heeft (`true`: de aandeelhouder), en wat hij de vruchtgebruiker moet vergoeden voor zover diens recht dat ook omvat. -/
@[artikel "2:88" 5]
def art2_88_lid5_claim (statutenAnders : Bool) (waardeClaim deelVruchtgebruiker : Nat) : Bool × Nat := if statutenAnders then (false, 0) else (true, min waardeClaim deelVruchtgebruiker)

/-- Art. 2:89 lid 5 en 6: de overdracht door de pandhouder, of "de verblijving van de aandelen aan de pandhouder", is geldig. De
bepalingen van de statuten gelden ook dan; hij "alle … aan de aandeelhouder toekomende rechten uitoefent en diens verplichtingen
ter zake nakomt". Bij stil pand heeft hij die rechten pas na erkenning of betekening. `regelingGeldt`: de regeling
van de statuten ziet op deze overdracht of verblijving; `nagekomen`: hij heeft haar gevolgd. -/
@[artikel "2:89" 5, artikel "2:89" 6]
def art2_89_lid5_executieGeldig (b : Blokkeringsregeling) (stil erkendOfBetekend regelingGeldt nagekomen : Bool) : Bool :=
  b.overdrachtGeldig (regelingGeldt && !(nagekomen && art2_89_lid6_heeftRechten stil erkendOfBetekend)) false

/-- **Ook bij een executie blijft het gezelschap besloten**: de bank kan de aandelen niet aan een buitenstaander verkopen buiten de
statuten om, en met een stil pand kan zij de regeling nog niet zelf volgen. -/
theorem art2_89_executieveiling : art2_89_lid5_executieGeldig {} false false true false = false ∧
    art2_89_lid5_executieGeldig {} false false true true = true ∧ art2_89_lid5_executieGeldig {} true false true true = false ∧
    art2_89_lid5_executieGeldig {} true true true true = true ∧ art2_89_lid5_executieGeldig {} true false false false = true ∧
    art2_89_lid5_executieGeldig { uiterstBezwaarlijk := true } false false true false = true ∧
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

/-- Art. 2:92a lid 1, 2:201a lid 1 en 2:359c lid 1: "twee of meer groepsmaatschappijen": allemaal in dezelfde groep (art. 2:24b).
Per persoon het nummer van zijn groep; `none`: hij zit in geen groep. -/
@[artikel "2:92a" 1, artikel "2:201a" 1, artikel "2:24b"]
def allenInEenGroep : List (Option Nat) → Bool
  | a :: b :: rest => (b :: rest).all fun x => art2_24b_groepsmaatschappijen a x
  | _ => false

/-- Art. 2:24d lid 1: wat van een pakket meetelt bij "in hoeverre het aandelenkapitaal verschaft wordt". Aandelen waarvoor de wet geen stem toelaat, zoals die
van de vennootschap zelf of van een dochtermaatschappij (art. 2:118 lid 7), tellen niet mee, ook niet bij wie de drempel moet halen. -/
@[artikel "2:24d" 1, artikel "2:92a" 1, artikel "2:201a" 1]
def tellendDeel (artikelnummer : String) (kapitaal wettelijkStemloos : Nat) : Nat :=
  kapitaal - if StemrechtVoorTelling.wettelijkStemloos.teltMee artikelnummer then 0 else wettelijkStemloos

/-- Een aandeelhouder die de uitkoop vordert. -/
@[artikel "2:92a" 1]
structure Uitkoopeiser where
  /-- Het kapitaal dat hij "als aandeelhouder voor eigen rekening" verschaft. Wat hij voor een ander houdt, telt niet. -/
  kapitaal : Nat
  /-- Het deel van `kapitaal` waarvoor volgens de wet geen stem kan worden uitgebracht, omdat hij een dochtermaatschappij van de
  vennootschap is (art. 2:118 lid 7). -/
  wettelijkStemloos : Nat := 0
  /-- De groep van art. 2:24b waarin hij zit, als nummer. -/
  groep : Option Nat := none
  deriving DecidableEq, Repr

/-- Een vordering tegen de andere aandeelhouders tot overdracht van hun aandelen. -/
@[artikel "2:92a" 1, artikel "2:92a" 4]
structure Uitkoop where
  eisers : List Uitkoopeiser
  geplaatst : Nat
  /-- Wat anderen dan de eisers houden aan aandelen waarvoor volgens de wet geen stem kan worden uitgebracht, zoals die van de
  vennootschap zelf. Wat de eisers zo houden, staat bij henzelf. -/
  stemloosBijAnderen : Nat := 0
  /-- De vordering is gericht tegen alle andere aandeelhouders samen. -/
  tegenAllen : Bool := true
  /-- Gevorderd wordt overdracht "aan de eiser", of bij groepsmaatschappijen "aan een hunner". -/
  aanEiser : Bool := true
  /-- Lid 4: een verweerder zou ondanks de vergoeding "ernstige stoffelijke schade" lijden. -/
  ernstigeSchade : Bool := false
  /-- Lid 4: een verweerder heeft een aandeel met een bijzonder statutair recht op zeggenschap. -/
  prioriteitsaandeel : Bool := false
  /-- Lid 4: een eiser deed tegenover een verweerder afstand van deze bevoegdheid. -/
  afstandGedaan : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:92a lid 1: het kapitaal waarvan 95 procent nodig is: het geplaatste, zonder de aandelen die volgens art. 2:24d lid 1 niet meetellen, bij wie dan ook. -/
@[artikel "2:92a" 1, artikel "2:24d" 1]
def Uitkoop.tellendKapitaal (u : Uitkoop) : Nat :=
  tellendDeel "92a" u.geplaatst (u.stemloosBijAnderen + (u.eisers.map (·.wettelijkStemloos)).sum)

/-- Art. 2:92a lid 1: één eiser, of groepsmaatschappijen samen, met ten minste 95 procent van wat meetelt. -/
@[artikel "2:92a" 1, artikel "2:24d" 1]
def Uitkoop.genoeg (u : Uitkoop) : Bool :=
  (u.eisers.length == 1 || allenInEenGroep (u.eisers.map (·.groep))) &&
    decide (95 * u.tellendKapitaal ≤ 100 * (u.eisers.map fun e => tellendDeel "92a" e.kapitaal e.wettelijkStemloos).sum)

/-- Art. 2:92a lid 1 en 4: de rechter kan de vordering toewijzen. -/
@[artikel "2:92a" 1, artikel "2:92a" 4]
def Uitkoop.toewijsbaar (u : Uitkoop) : Bool :=
  u.genoeg && u.tegenAllen && u.aanEiser && !u.ernstigeSchade && !u.prioriteitsaandeel && !u.afstandGedaan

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

/-- Art. 2:92a lid 3, 2:201a lid 3 en 2:359c lid 5: is tegen een of meer verweerders verstek verleend, dan "moet de rechter
ambtshalve onderzoeken" of de eisers aan lid 1 voldoen. Uitkomst: aan die plicht is voldaan. -/
@[artikel "2:92a" 3, artikel "2:201a" 3]
def art2_92a_lid3_ambtshalve (verstek ambtshalveOnderzocht : Bool) : Bool := !verstek || ambtshalveOnderzocht

/-- Art. 2:92a lid 1, 3 en 4: de rechter mag toewijzen. Verstek voegt het onderzoek van lid 3 toe; de afwijzingsgronden van lid 4 blijven gelden. -/
@[artikel "2:92a" 3, artikel "2:92a" 4]
def Uitkoop.magToewijzen (u : Uitkoop) (verstek ambtshalveOnderzocht : Bool) : Bool :=
  u.toewijsbaar && art2_92a_lid3_ambtshalve verstek ambtshalveOnderzocht

/-- **Met 95 procent kun je de rest uitkopen, met één aandeel minder niet, en één gouden aandeel houdt alles tegen.** Twee beleggers die samen 95 procent hebben, tellen alleen als zij in één groep zitten, en
zij kunnen de aandelen niet aan een buitenstaander laten geven. -/
theorem art2_92a_drempel : let u : Uitkoop := { eisers := [{ kapitaal := 95 }], geplaatst := 100 }
    let groep := fun a b => ({ u with eisers := [{ kapitaal := 50, groep := a }, { kapitaal := 45, groep := b }] } : Uitkoop).toewijsbaar
    u.toewijsbaar = true ∧ ({ u with eisers := [{ kapitaal := 94 }] } : Uitkoop).toewijsbaar = false ∧
    groep none none = false ∧ groep (some 1) (some 1) = true ∧ groep (some 1) (some 2) = false ∧ groep (some 1) none = false ∧
    ({ u with eisers := [], geplaatst := 0 } : Uitkoop).toewijsbaar = false ∧
    ({ u with prioriteitsaandeel := true } : Uitkoop).toewijsbaar = false ∧
    ({ u with ernstigeSchade := true } : Uitkoop).toewijsbaar = false ∧ ({ u with afstandGedaan := true } : Uitkoop).toewijsbaar = false ∧
    ({ u with tegenAllen := false } : Uitkoop).toewijsbaar = false ∧ ({ u with aanEiser := false } : Uitkoop).toewijsbaar = false ∧
    art2_92a_rechter 0 = some .ondernemingskamer ∧ art2_92a_rechter 1 = some .hogeRaad ∧ art2_92a_rechter 2 = none := by decide

/-- **Wie niet komt, verliest niet vanzelf.** Bij verstek moet de rechter zelf nagaan of de eisers 95 procent hebben, en een gouden
aandeel, ernstige schade of een afstand houdt de uitkoop ook dan tegen. -/
theorem art2_92a_verstek : let u : Uitkoop := { eisers := [{ kapitaal := 95 }], geplaatst := 100 }
    u.magToewijzen true true = true ∧ u.magToewijzen true false = false ∧ u.magToewijzen false false = true ∧
    ({ u with eisers := [{ kapitaal := 94 }] } : Uitkoop).magToewijzen true true = false ∧
    ({ u with prioriteitsaandeel := true } : Uitkoop).magToewijzen true true = false ∧
    ({ u with ernstigeSchade := true } : Uitkoop).magToewijzen true true = false ∧
    ({ u with afstandGedaan := true } : Uitkoop).magToewijzen true true = false := by decide

/-- **Aandelen die de nv zelf of haar dochter houdt, tellen aan geen van beide kanten mee** (art. 2:24d lid 1). Met 86 van de 100 aandelen, waarvan de nv er 10 zelf heeft, is de drempel gehaald.
Maar een moeder met 80 aandelen haalt hem niet met de 10 stemloze aandelen van een dochter die mee eist: 80 van 90 is te weinig. -/
theorem art2_92a_eigenAandelen : let u : Uitkoop := { eisers := [{ kapitaal := 86 }], geplaatst := 100, stemloosBijAnderen := 10 }
    let metDochter := fun a => Uitkoop.genoeg { eisers := [{ kapitaal := a, groep := some 1 }, { kapitaal := 10, wettelijkStemloos := 10, groep := some 1 }], geplaatst := 100 }
    u.genoeg = true ∧ ({ u with stemloosBijAnderen := 0 } : Uitkoop).genoeg = false ∧
    ({ u with eisers := [{ kapitaal := 85 }] } : Uitkoop).genoeg = false ∧
    metDochter 80 = false ∧ metDochter 85 = false ∧ metDochter 86 = true := by decide

/-- Zet een bedrag op zijn dag tussen de andere (op volgorde van dag). -/
def voegAfboekingIn {α : Type} (a : Dag × α) : List (Dag × α) → List (Dag × α)
  | [] => [a]
  | b :: rest => if a.1 ≤ b.1 then a :: b :: rest else b :: voegAfboekingIn a rest

/-- Art. 2:92a lid 5: de bedragen die van de schuld afgaan, op volgorde van dag. Van de uitkeringen alleen die "in dit tijdvak betaalbaar worden
gesteld": vanaf de peildag en voor de dag van overdracht. Een betaling voor de peildag telt vanaf de peildag, een na de overdracht niet. -/
@[artikel "2:92a" 5]
def dagAfboekingen {α : Type} (peildag overdracht : Dag) (uitkeringen betalingen : List (Dag × α)) : List (Dag × α) :=
  ((uitkeringen.filter fun u => decide (peildag ≤ u.1 ∧ u.1 < overdracht)) ++
    (betalingen.filter fun b => decide (b.1 ≤ overdracht)).map fun b => (max peildag b.1, b.2)).foldr voegAfboekingIn []

/-- Wat er op `tot` openstaat, binnen één rentejaar. `bedrag`: waarover de rente loopt; `teller`: de rente die sinds het begin van dat jaar liep, in delen
van een cent (gedeeld door `noemer`). De gelopen rente blijft apart: over haar loopt binnen het jaar geen rente (art. 6:119 lid 2). Een afboeking gaat naar
art. 6:44 lid 1 eerst van de gelopen rente af en dan van het bedrag; een deel van een cent rente vervalt als het bedrag wordt geraakt. -/
@[artikel "2:92a" 5, artikel "6:44" 1, artikel "6:119" 2]
def jaarMetAfboekingen (voet : Dag → Nat) (noemer : Nat) (tot : Dag) (bedrag teller : Nat) (van : Dag) : List (Dag × Nat) → Nat
  | [] => bedrag + (teller + bedrag * voetsom voet van (tot - van)) / noemer
  | (d, b) :: rest =>
    let gelopen := teller + bedrag * voetsom voet van (d - van)
    jaarMetAfboekingen voet noemer tot (art6_44_rest b 0 (gelopen / noemer) bedrag).2.2 (gelopen - b * noemer) d rest

/-- Wat er na een aantal hele jaren openstaat: pas dan komt de rente van dat jaar bij het bedrag waarover rente loopt (art. 6:119 lid 2). Elk jaar begint waar het vorige eindigde, ook na een
peildag op 29 februari. -/
@[artikel "2:92a" 5, artikel "6:119" 2]
def prijsNaJaren (voet : Dag → Nat) (prijs : Nat) (peildag : Dag) (af : List (Dag × Nat)) : Nat → Nat
  | 0 => prijs
  | n + 1 =>
    let begin_ := Kalender.jarenLater peildag n
    let eind := Kalender.jarenLater peildag (n + 1)
    jaarMetAfboekingen voet (10000 * (eind - begin_)) eind (prijsNaJaren voet prijs peildag af n) 0 begin_
      (af.filter fun a => decide (begin_ ≤ a.1 ∧ a.1 < eind))

/-- Art. 2:92a lid 5: wat op `overdracht` openstaat van de prijs die vanaf `peildag` rente draagt, na de afboekingen (op volgorde van dag). -/
@[artikel "2:92a" 5]
def prijsMetAfboekingen (voet : Dag → Nat) (prijs : Nat) (peildag overdracht : Dag) (af : List (Dag × Nat)) : Nat :=
  let jaren := (Kalender.datumVan peildag).volleJaren (Kalender.datumVan overdracht)
  let begin_ := Kalender.jarenLater peildag jaren
  jaarMetAfboekingen voet (10000 * (Kalender.jarenLater peildag (jaren + 1) - begin_)) overdracht (prijsNaJaren voet prijs peildag af jaren) 0 begin_
    (af.filter fun a => decide (begin_ ≤ a.1))

/-- Art. 2:92a lid 5, 2:201a lid 5 en 2:359c lid 6: wat er per aandeel op de dag van overdracht nog moet worden betaald: de prijs op de
peildag, "zo lang en voor zover de prijs niet is betaald" met wettelijke rente "van die dag af tot de overdracht". `betalingen`: wat
de overnemer al betaalde, met de dag. `uitkeringen`: op de aandelen, met de dag waarop zij betaalbaar werden gesteld.
Gekozen lezing: de prijs "wordt … verhoogd met rente", en een uitkering of betaling gaat zoals bij art. 6:44 lid 1 eerst van de gelopen rente af (als
verschenen rente) en dan van de prijs. Andere lezing: eerst van de prijs, omdat zij strekt "tot gedeeltelijke betaling van de prijs". -/
@[artikel "2:92a" 5]
def art2_92a_prijs (voet : Dag → Nat) (prijs : Nat) (peildag overdracht : Dag) (uitkeringen betalingen : List (Dag × Nat)) : Nat :=
  prijsMetAfboekingen voet prijs peildag overdracht (dagAfboekingen peildag overdracht uitkeringen betalingen)

/-- **Zonder uitkering of betaling is het gewoon de prijs met de wettelijke rente van art. 6:119.** -/
theorem art2_92a_zonderAfboeking (voet : Dag → Nat) (prijs : Nat) (peildag overdracht : Dag) :
    art2_92a_prijs voet prijs peildag overdracht [] [] = prijs + art6_119_rente voet prijs peildag overdracht := by
  have h : ∀ n, prijsNaJaren voet prijs peildag [] n = renteGrondslag voet prijs peildag n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [prijsNaJaren, renteGrondslag, jaarMetAfboekingen, renteInJaar, ih]
  have m := renteGrondslag_minstens voet prijs peildag ((Kalender.datumVan peildag).volleJaren (Kalender.datumVan overdracht))
  simp only [art2_92a_prijs, dagAfboekingen, prijsMetAfboekingen, jaarMetAfboekingen, art6_119_rente, renteInJaar, h, List.filter_nil,
    List.map_nil, List.append_nil, List.foldr_nil, Nat.zero_add]
  exact (Nat.add_sub_of_le (Nat.le_trans m (Nat.le_add_right _ _))).symm

/-- Binnen een jaar: wie met minder begint en meer afboekt, houdt niet meer over. Elke afboeking is `(dag, bedrag, extra)`. -/
theorem jaarMetAfboekingen_daalt (voet : Dag → Nat) (noemer : Nat) (tot : Dag) (l : List (Dag × Nat × Nat)) :
    ∀ (b₁ b₂ t₁ t₂ : Nat) (van : Dag), b₁ ≤ b₂ → t₁ ≤ t₂ →
      jaarMetAfboekingen voet noemer tot b₁ t₁ van (l.map fun a => (a.1, a.2.1 + a.2.2)) ≤
        jaarMetAfboekingen voet noemer tot b₂ t₂ van (l.map fun a => (a.1, a.2.1)) := by
  induction l with
  | nil =>
    intro b₁ b₂ t₁ t₂ van hb ht
    exact Nat.add_le_add hb (Nat.div_le_div_right (Nat.add_le_add ht (Nat.mul_le_mul_right _ hb)))
  | cons a l ih =>
    intro b₁ b₂ t₁ t₂ van hb ht
    have hg : t₁ + b₁ * voetsom voet van (a.1 - van) ≤ t₂ + b₂ * voetsom voet van (a.1 - van) :=
      Nat.add_le_add ht (Nat.mul_le_mul_right _ hb)
    have hd := Nat.div_le_div_right (c := noemer) hg
    have hm : a.2.1 * noemer ≤ (a.2.1 + a.2.2) * noemer := Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
    simp only [List.map_cons, jaarMetAfboekingen, art6_44_rest]
    exact ih _ _ _ _ _ (by omega) (by omega)

theorem voegAfboekingIn_map {α β : Type} (f : α → β) (a : Dag × α) (l : List (Dag × α)) :
    voegAfboekingIn (a.1, f a.2) (l.map fun x => (x.1, f x.2)) = (voegAfboekingIn a l).map fun x => (x.1, f x.2) := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [List.map_cons, voegAfboekingIn]; split <;> simp [ih]

theorem dagAfboekingen_map {α β : Type} (f : α → β) (p o : Dag) (u b : List (Dag × α)) :
    dagAfboekingen p o (u.map fun x => (x.1, f x.2)) (b.map fun x => (x.1, f x.2)) = (dagAfboekingen p o u b).map fun x => (x.1, f x.2) := by
  have h : ∀ l : List (Dag × α), (l.map fun x => (x.1, f x.2)).foldr voegAfboekingIn [] = (l.foldr voegAfboekingIn []).map fun x => (x.1, f x.2) := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.map_cons, List.foldr_cons, ih, voegAfboekingIn_map]
  simp only [dagAfboekingen, ← h, List.map_append, List.filter_map, List.map_map]
  rfl

/-- **Meer dividend of een hogere betaling maakt de schuld nooit groter** (art. 2:92a lid 5). Elke uitkering en betaling is hier `(dag, bedrag, extra)`: met het extra
erbij is er niet meer verschuldigd dan zonder. -/
theorem art2_92a_meerAfboeken (voet : Dag → Nat) (prijs : Nat) (peildag overdracht : Dag) (u b : List (Dag × Nat × Nat)) :
    art2_92a_prijs voet prijs peildag overdracht (u.map fun a => (a.1, a.2.1 + a.2.2)) (b.map fun a => (a.1, a.2.1 + a.2.2)) ≤
      art2_92a_prijs voet prijs peildag overdracht (u.map fun a => (a.1, a.2.1)) (b.map fun a => (a.1, a.2.1)) := by
  simp only [art2_92a_prijs]
  rw [dagAfboekingen_map (fun x : Nat × Nat => x.1 + x.2), dagAfboekingen_map (fun x : Nat × Nat => x.1)]
  generalize dagAfboekingen peildag overdracht u b = l
  have jaren : ∀ n, prijsNaJaren voet prijs peildag (l.map fun a => (a.1, a.2.1 + a.2.2)) n ≤
      prijsNaJaren voet prijs peildag (l.map fun a => (a.1, a.2.1)) n := by
    intro n
    induction n with
    | zero => exact Nat.le_refl _
    | succ n ih =>
      simp only [prijsNaJaren, List.filter_map]
      exact jaarMetAfboekingen_daalt _ _ _ _ _ _ _ _ _ ih (Nat.le_refl _)
  simp only [prijsMetAfboekingen, List.filter_map]
  exact jaarMetAfboekingen_daalt _ _ _ _ _ _ _ _ _ (jaren _) (Nat.le_refl _)

/-- **Een dividend van een cent maakt de schuld niet hoger**, en rente op rente loopt pas na een jaar. Een bedrag dat kleiner is dan de gelopen rente, laat de prijs
waarover rente loopt ongemoeid: 100 dagen na de peildag is er € 1,64 gelopen, en € 1 dan betaald scheelt aan het eind precies € 1. -/
theorem art2_92a_renteApart : let d := Datum.nr ⟨2025, 1, 1⟩; let o := Datum.nr ⟨2026, 1, 1⟩; let later := Datum.nr ⟨2027, 1, 1⟩
    let na := fun o u => art2_92a_prijs (fun _ => 600) 10000 d o u []
    na o [(d + 100, 1)] = 10599 ∧ na o [(d + 100, 100)] = 10500 ∧ na o [(d + 100, 1), (d + 200, 1), (d + 300, 1)] = 10597 ∧
    na (d + 200) [(d + 100, 1)] = na (d + 200) [] - 1 ∧ na o [(d + 100, 1000)] = 9563 ∧
    na later [] = 11236 ∧ na later [(o, 600)] = 10600 ∧ na later [(o - 1, 1)] = 11234 ∧ na later [(o + 100, 100)] = 11136 := by decide +kernel

/-- **Ook na een peildag op 29 februari valt er geen dag uit de rente**, en een dividend op 28 februari van het volgende schrikkeljaar telt mee. -/
theorem art2_92a_schrikkeldag : let na := fun o u => art2_92a_prijs (fun _ => 600) 100000000 (Datum.nr ⟨2024, 2, 29⟩) (Datum.nr o) u []
    na ⟨2028, 2, 28⟩ [] = 126228171 ∧ na ⟨2028, 2, 29⟩ [] = 126247696 ∧ na ⟨2028, 2, 29⟩ [(Datum.nr ⟨2028, 2, 28⟩, 100)] = 126247596 := by decide +kernel

/-- Art. 2:92a lid 5: hoeveel deskundigen de rechter over de waarde kan laten berichten. -/
@[artikel "2:92a" 5]
def art2_92a_deskundigen (aantal : Nat) : Bool := aantal == 1 || aantal == 3

/-- **Dividend dat je tussentijds kreeg, gaat van de prijs af, en wachten levert rente op.** Bij een prijs van € 100, een rentevoet van 6 procent en een dividend van € 10 op de peildag is na een jaar nog € 95,40
verschuldigd. Elke uitkering in het tijdvak telt, maar een dividend van ervoor, van de dag van overdracht of van erna niet. -/
theorem art2_92a_dividend : let d := Datum.nr ⟨2025, 1, 1⟩; let o := Datum.nr ⟨2026, 1, 1⟩
    let na := fun u => art2_92a_prijs (fun _ => 600) 10000 d o u []
    na [] = 10600 ∧ na [(d, 1000)] = 9540 ∧ na [(d, 1000), (d, 1000)] = 8480 ∧ na [(d - 1, 1000)] = 10600 ∧
    na [(o, 1000)] = 10600 ∧ na [(o + 1, 1000)] = 10600 ∧ na [(d + 100, 500), (d, 1000)] = na [(d, 1000), (d + 100, 500)] ∧
    art2_92a_prijs (fun _ => 600) 10000 d d [] [] = 10000 ∧
    art2_92a_deskundigen 2 = false ∧ art2_92a_deskundigen 1 = true ∧ art2_92a_deskundigen 3 = true := by decide +kernel

/-- **Wie eerder betaalt, betaalt over dat deel geen rente meer** (art. 2:92a lid 5: "Zo lang en voor zover de prijs niet is betaald"). Is de
helft op de peildag betaald, dan loopt een jaar rente over de andere helft; is op de peildag alles betaald, dan is er niets verschuldigd. -/
theorem art2_92a_betaald : let d := Datum.nr ⟨2025, 1, 1⟩; let o := Datum.nr ⟨2026, 1, 1⟩
    let na := fun b => art2_92a_prijs (fun _ => 600) 10000 d o [] b
    na [(d, 5000)] = 5300 ∧ na [(d, 10000)] = 0 ∧ na [(o, 5000)] = 5600 ∧ na [(o + 1, 5000)] = 10600 ∧ na [(d - 5, 5000)] = 5300 ∧
    art2_92a_prijs (fun _ => 600) 10000 d o [(d, 1000)] [(d, 5000)] = 4240 := by decide +kernel

/-- Art. 2:92a lid 6, eerste zin: "De rechter die de vordering toewijst", veroordeelt de overnemer de prijs met rente te betalen "tegen
levering van het onbezwaarde recht op de aandelen". Uitkomst: wat de overnemer nu aan deze houder moet betalen. -/
@[artikel "2:92a" 6]
def art2_92a_lid6_veroordeling (toegewezen levertOnbezwaard : Bool) (prijsMetRente : Nat) : Nat :=
  if toegewezen && levertOnbezwaard then prijsMetRente else 0

/-- Art. 2:92a lid 6: over de kosten beslist de rechter zoals "hij meent dat behoort", maar een verweerder die geen verweer heeft
gevoerd, wordt niet in de kosten verwezen. Uitkomst: deze verweerder kan in de kosten worden veroordeeld. -/
@[artikel "2:92a" 6]
def art2_92a_lid6_kosten (voerdeVerweer : Bool) : Bool := voerdeVerweer

/-- Hoe de overnemer een bericht doet (art. 2:92a lid 7 en 8 en 2:359c lid 8 en 9). -/
@[artikel "2:92a" 7]
structure Overnamebericht where
  /-- Aan hoeveel houders hij schriftelijk mededeling doet. -/
  schriftelijkAan : Nat
  /-- Hij kondigt het ook aan in een landelijk verspreid dagblad. -/
  dagblad : Bool
  deriving DecidableEq, Repr

/-- Art. 2:92a lid 7: het bericht noemt "de dag en plaats van betaalbaarstelling en de prijs". -/
@[artikel "2:92a" 7]
def art2_92a_lid7_inhoud (dag plaats prijs : Bool) : Bool := dag && plaats && prijs

/-- Art. 2:92a lid 7: staat het bevel tot overdracht bij gewijsde vast, dan deelt de overnemer de dag en plaats van betaalbaarstelling en
de prijs schriftelijk mee aan de houders "van wie hij het adres kent", en kondigt hij ze aan in een landelijk verspreid dagblad,
"tenzij hij van allen het adres kent". `none`: er hoeft nog niets. `houders`: het aantal houders van de over te nemen aandelen;
`adresBekend`: van hoeveel hij het adres kent. -/
@[artikel "2:92a" 7]
def art2_92a_lid7_kennisgeving (gewijsde : Bool) (houders adresBekend : Nat) : Option Overnamebericht :=
  if gewijsde then some ⟨adresBekend, decide (adresBekend < houders)⟩ else none

/-- **Er gaat pas bericht uit als het bevel vaststaat**: een brief aan wie de overnemer kent, en een aankondiging in de krant zodra er één
adres ontbreekt. Betaald wordt alleen na toewijzing en tegen onbezwaarde levering. -/
theorem art2_92a_bericht : art2_92a_lid7_kennisgeving true 10 10 = some ⟨10, false⟩ ∧ art2_92a_lid7_kennisgeving true 10 9 = some ⟨9, true⟩ ∧
    art2_92a_lid7_kennisgeving true 10 0 = some ⟨0, true⟩ ∧ art2_92a_lid7_kennisgeving false 10 9 = none ∧
    art2_92a_lid6_veroordeling true true 10600 = 10600 ∧ art2_92a_lid6_veroordeling true false 10600 = 0 ∧
    art2_92a_lid6_veroordeling false true 10600 = 0 ∧ art2_92a_lid6_kosten false = false ∧ art2_92a_lid6_kosten true = true := by decide

/-- Art. 2:92a lid 7: de overnemer deed wat hij moest: niets zolang het bevel niet vaststaat, en daarna een volledig bericht aan elke houder van wie hij het adres kent, zo nodig ook in het dagblad. Bevrijdde hij zich al door te consigneren
(`art2_92a_lid8_bevrijd`), dan hoeft dit niet meer. -/
@[artikel "2:92a" 7]
def art2_92a_lid7_voldaan (gewijsde : Bool) (houders adresBekend : Nat) (gedaan : Option Overnamebericht) (dag plaats prijs : Bool) : Bool :=
  (art2_92a_lid7_kennisgeving gewijsde houders adresBekend).all fun nodig => gedaan.any fun g =>
    art2_92a_lid7_inhoud dag plaats prijs && decide (nodig.schriftelijkAan ≤ g.schriftelijkAan) && (!nodig.dagblad || g.dagblad)

/-- **Een brief "u wordt uitgekocht, bedrag volgt" is niet genoeg.** En wie één houder niet kan vinden, moet ook in de krant. -/
theorem art2_92a_lid7_brief : let f := art2_92a_lid7_voldaan true 10
    f 10 (some ⟨10, false⟩) true true true = true ∧ f 10 (some ⟨10, false⟩) true true false = false ∧ f 10 (some ⟨10, false⟩) true false true = false ∧ f 10 (some ⟨10, false⟩) false true true = false ∧ f 10 (some ⟨9, false⟩) true true true = false ∧
    f 9 (some ⟨9, false⟩) true true true = false ∧ f 9 (some ⟨9, true⟩) true true true = true ∧ f 10 none true true true = false ∧ art2_92a_lid7_voldaan false 10 10 none false false false = true := by decide

/-- Art. 2:92a lid 8, eerste zin: de overnemer heeft zich "van zijn verplichtingen ingevolge de leden 6 en 7" bevrijd. Die ontstaan pas door de toewijzing (lid 6), en hij
consigneert "de vastgestelde prijs met rente voor alle nog niet overgenomen aandelen", met melding van de bekende lasten. `prijsMetRente`: per aandeel; `none`: de rechter
stelde nog geen prijs vast. "Altijd" ziet op het moment daarna; het bevel hoeft niet in gewijsde te zijn gegaan. -/
@[artikel "2:92a" 8]
def art2_92a_lid8_bevrijd (toegewezen : Bool) (prijsMetRente : Option Nat) (nietOvergenomen gestort : Nat) (lastenGemeld : Bool) : Bool :=
  toegewezen && lastenGemeld && prijsMetRente.any fun p => decide (nietOvergenomen * p ≤ gestort)

/-- **Geld storten voordat de rechter heeft beslist, levert geen aandelen op.** Na de toewijzing moet de hele prijs met rente voor alle aandelen er liggen; een cent te weinig bevrijdt niet. -/
theorem art2_92a_consigneren : art2_92a_lid8_bevrijd true (some 10600) 5 53000 true = true ∧ art2_92a_lid8_bevrijd false (some 10600) 5 53000 true = false ∧
    art2_92a_lid8_bevrijd true none 5 53000 true = false ∧ art2_92a_lid8_bevrijd true (some 10600) 5 52999 true = false ∧
    art2_92a_lid8_bevrijd true (some 10600) 6 53000 true = false ∧ art2_92a_lid8_bevrijd true (some 10600) 5 53000 false = false := by decide

/-- Wat er na consignatie met de aandelen is gebeurd (art. 2:92a lid 8). -/
@[artikel "2:92a" 8]
structure NaConsignatie where
  /-- De aandelen zijn onbezwaard van de overnemer. -/
  aandelenOver : Bool
  /-- Het pandrecht of vruchtgebruik rust nu op het recht op uitkering, "door het consigneren". -/
  pandOpUitkering : Bool
  /-- Het beslag rust nu op het recht op uitkering, "door deze mededeling". -/
  beslagOpUitkering : Bool
  /-- De oude houder kan aan zijn stukken nog recht op nieuw dividend ontlenen. -/
  oudeStukkenGevenRecht : Bool
  deriving DecidableEq, Repr

/-- Art. 2:92a lid 8, 2:201a lid 8 en 2:359c lid 9, tweede zin: "Door deze mededeling gaat beslag over van de aandelen op het recht op uitkering." Dat geldt dus alleen voor een beslag
dat de overnemer bekend was en dat hij meldde. `mededeling`: hij consigneerde met die mededeling. Aan wie zij gaat, zegt de tekst niet. -/
@[artikel "2:92a" 8]
def art2_92a_lid8_beslag (mededeling beslagBekend : Bool) : Bool := mededeling && beslagBekend

/-- Art. 2:92a lid 8: wat het consigneren met de aandelen doet. `bevrijd`: hij consigneerde volgens de eerste zin (`art2_92a_lid8_bevrijd`). Het bekendmaken van de laatste zin komt
daarna (`art2_92a_lid8_bekendmaking`) en is volgens de tekst geen voorwaarde voor de bevrijding. `pandOfVruchtgebruik`: dat rustte op de aandelen, en het
gaat over door het consigneren, ook als de overnemer het niet kende; `beslagBekend`: hij kende een beslag. -/
@[artikel "2:92a" 8]
def art2_92a_lid8_consignatie (bevrijd pandOfVruchtgebruik beslagBekend : Bool) : NaConsignatie :=
  ⟨bevrijd, bevrijd && pandOfVruchtgebruik, art2_92a_lid8_beslag bevrijd beslagBekend, !bevrijd⟩

/-- Art. 2:92a lid 8, laatste zin: "De overnemer maakt het consigneren en de prijs per aandeel op dat tijdstip bekend op de wijze van lid 7."
Dat het bevel in gewijsde is gegaan, is daarvoor niet nodig: hij kan zich "altijd" bevrijden. `none`: er hoeft niets. -/
@[artikel "2:92a" 8]
def art2_92a_lid8_bekendmaking (n : NaConsignatie) (houders adresBekend : Nat) : Option Overnamebericht :=
  art2_92a_lid7_kennisgeving n.aandelenOver houders adresBekend

/-- **Een onvindbare aandeelhouder houdt de uitkoop niet tegen.** De overnemer stort het geld in consignatie en is meteen eigenaar; het pandrecht van de bank verhuist mee naar het geld. Een beslag verhuist alleen mee als hij het kende en meldde. Hij moet het consigneren
wel bekendmaken, en in de krant als hij niet elk adres kent. -/
theorem art2_92a_onvindbaar : let na := art2_92a_lid8_consignatie (art2_92a_lid8_bevrijd true (some 10600) 5 53000 true) true true
    let te_vroeg := art2_92a_lid8_consignatie (art2_92a_lid8_bevrijd false none 5 53000 true) true true
    na = ⟨true, true, true, false⟩ ∧ art2_92a_lid8_consignatie true false true = ⟨true, false, true, false⟩ ∧
    art2_92a_lid8_consignatie true true false = ⟨true, true, false, false⟩ ∧ art2_92a_lid8_beslag false true = false ∧ te_vroeg = ⟨false, false, false, true⟩ ∧
    art2_92a_lid8_bekendmaking na 10 9 = some ⟨9, true⟩ ∧ art2_92a_lid8_bekendmaking na 10 10 = some ⟨10, false⟩ ∧
    art2_92a_lid8_bekendmaking te_vroeg 10 9 = none := by decide

/-! ## Grenzen -/

/-- **Op de laatste dag weigeren is op tijd, een dag later niet meer**, en zolang de termijn loopt is er nog niets goedgekeurd. De vrije periode begint op de dag zelf, en bij de uitkoop telt elke tiende van een procent. -/
theorem art2_87_en_92a_grens : let d := Datum.nr ⟨2026, 9, 1⟩; let l := Datum.nr ⟨2026, 12, 1⟩
    ({ ingediend := d, beslist := some (l, false), gegadigdenGenoemd := true } : Goedkeuringsverzoek).goedgekeurd (l + 50) = false ∧ ({ ingediend := d, beslist := some (l + 1, false), gegadigdenGenoemd := true } : Goedkeuringsverzoek).goedgekeurd l = false ∧
    ({ nietAllesVerkocht := some d } : Aandelenaanbod).vrij d = true ∧ Uitkoop.genoeg { eisers := [{ kapitaal := 949 }], geplaatst := 1000 } = false ∧ Uitkoop.genoeg { eisers := [{ kapitaal := 950 }], geplaatst := 1000 } = true := by decide +kernel

end Wetgeving.BurgerlijkWetboek
