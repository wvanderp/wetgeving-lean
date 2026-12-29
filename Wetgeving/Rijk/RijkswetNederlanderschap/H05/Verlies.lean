import Wetgeving.Rijk.RijkswetNederlanderschap.H02.VanRechtswege
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.LevenEnLichaam
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.OpenbaarGezag
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.Staat
import Wetgeving.Rijk.WetOpDeIdentificatieplicht.H01.Documenten

/-!
# Rijkswet op het Nederlanderschap, hoofdstuk 5: verlies

Bron: zie `H01/Begrippen.lean`; daar staat ook `Verliesgrond`, de volledige lijst (art. 14 lid 7).

Interpretatiekeuze bij de dertien jaar van art. 15 lid 1 onder c: een dienstverband met het Koninkrijk begint de periode
opnieuw, hoe kort het ook duurt. Art. 15 lid 3 noemt alleen een kort hoofdverblijf in het Koninkrijk of de Unie. Vóór
1 april 2022 was de periode tien jaar; dat overgangsrecht staat hier niet in.

Op 1 oktober 2026 verhuisde de identiteitskaart naar een eigen wet (Stb. 2026, 181). Art. 15 lid 4 noemt haar nu apart. De wijzigingswet zegt
niets over kaarten van vóór die dag; dit bestand laat ze meetellen, omdat zij de periode al hadden gestuit toen zij werden verstrekt.
-/

namespace Wetgeving.RijkswetNederlanderschap

/-! ## Art. 14: intrekking -/

/-- Art. 14 lid 1: intrekking wegens een valse verklaring, bedrog of verzwijging. Dat kan niet meer als er twaalf jaar zijn
verstreken, behalve na een veroordeling voor een misdrijf uit art. 6–8 bis van het Statuut van Rome. -/
@[artikel "14" 1]
def art14_lid1_intrekking (bedrogOfVerzwijging : Bool) (verkregen besluit : Dag) (statuutVanRome : Bool) : Bool :=
  bedrogOfVerzwijging && (!jarenVol (some verkregen) 12 besluit || statuutVanRome)

vereist StatuutVanRome voor art14_lid1_intrekking omdat "art. 6, 7, 8 en 8 bis: internationale misdrijven"

/-- Een onherroepelijke veroordeling. Bij a en c hoort de gevangenisstraf in jaren die op het misdrijf staat. -/
@[artikel "14" 2]
inductive Veroordeling where
  /-- a: titel I–IV van het Tweede Boek Sr. -/
  | titelIToEnMetIV (strafmaximum : Nat)
  /-- b: art. 83, 134a of 205 Sr. -/
  | terroristischMisdrijf
  /-- c: soortgelijk aan a, volgens de strafwet van een land van het Koninkrijk. -/
  | soortgelijkAanA (strafmaximum : Nat)
  /-- c: soortgelijk aan b. -/
  | soortgelijkAanB
  /-- d: art. 6, 7, 8 of 8 bis Statuut van Rome. -/
  | statuutVanRome
  | ander
  deriving DecidableEq, Repr

/-- Art. 14 lid 2: na welke veroordeling de Minister kan intrekken. -/
@[artikel "14" 2]
def art14_lid2_intrekking : Veroordeling → Bool
  | .titelIToEnMetIV n | .soortgelijkAanA n => decide (8 ≤ n)
  | .terroristischMisdrijf | .soortgelijkAanB | .statuutVanRome => true
  | .ander => false

/-- **Bedrog blijft twaalf jaar gevaarlijk, en na een internationaal misdrijf altijd.** Wie op 1 mei 2010 door bedrog Nederlander werd, kan dat
op 30 april 2022 nog kwijtraken en een dag later niet meer, tenzij hij voor zo'n misdrijf is veroordeeld. -/
theorem art14_lid1_twaalfJaar :
    let verkregen := Datum.nr ⟨2010, 5, 1⟩
    art14_lid1_intrekking true verkregen (Datum.nr ⟨2022, 4, 30⟩) false = true ∧
      art14_lid1_intrekking true verkregen (Datum.nr ⟨2022, 5, 1⟩) false = false ∧
      art14_lid1_intrekking true verkregen (Datum.nr ⟨2022, 5, 1⟩) true = true := by decide +kernel

/-- Onder a en b: waaronder valt een veroordeling wegens deze strafbepaling van het Wetboek van Strafrecht? Onder b vraagt geen
strafmaximum en gaat hier voor. Een deel van een jaar telt niet mee. -/
@[artikel "14" 2]
def Veroordeling.volgensStrafrecht (b : WetboekVanStrafrecht.Strafbepaling) (o : WetboekVanStrafrecht.Oogmerk) : Veroordeling :=
  if WetboekVanStrafrecht.terroristischMisdrijf b.plaats o || srs!"134a, 205".bevat b.plaats.artikel then .terroristischMisdrijf
  else if [WetboekVanStrafrecht.TitelBoek2.I, .II, .III, .IV].any (·.artikelen.bevat b.plaats.artikel) then
    .titelIToEnMetIV (b.gevangenis / WetboekVanStrafrecht.jaar 1)
  else .ander

/-- **Werven kan het Nederlanderschap kosten, moord niet.** Art. 205 Sr (ten hoogste vier jaar) staat onder b,
zonder drempel. Moord zonder terroristisch oogmerk (levenslang) valt onder geen van de gronden van art. 14 lid 2. -/
theorem art14_lid2_zonderDrempel :
    art14_lid2_intrekking (.volgensStrafrecht WetboekVanStrafrecht.art205_lid1 {}) = true ∧
    art14_lid2_intrekking (.volgensStrafrecht WetboekVanStrafrecht.art289 {}) = false ∧
    art14_lid2_intrekking (.volgensStrafrecht WetboekVanStrafrecht.art289 { vreesAanjagen := true }) = true := by decide

/-- **Een staatsgeheim lekken kan sinds 15 mei 2025 het Nederlanderschap kosten.** Art. 98 Sr ging toen van zes naar acht jaar en haalt zo de drempel
van onderdeel a, zonder dat deze rijkswet veranderde. Hetzelfde geldt voor een geheim onbevoegd in huis hebben (art. 98c) en voor spionage (art. 98d).
Voorbereiden het aan het buitenland te geven (art. 98a lid 3) blijft op zes jaar en telt niet. -/
theorem art14_lid2_staatsgeheim :
    ([WetboekVanStrafrecht.art98_lid1, WetboekVanStrafrecht.art98c, WetboekVanStrafrecht.art98d_lid1].all fun b =>
      art14_lid2_intrekking (.volgensStrafrecht b {})) = true ∧
    art14_lid2_intrekking (.volgensStrafrecht WetboekVanStrafrecht.art98a_lid3 {}) = false ∧
    art14_lid2_intrekking (.volgensStrafrecht WetboekVanStrafrecht.art98a_lid1 {}) = true := by decide

/-- Art. 14 lid 3: vrijwillig in dienst bij een krijgsmacht die tegen het Koninkrijk of een bondgenootschap vecht. -/
@[artikel "14" 3]
def art14_lid3_intrekking (geboren : Datum) (op : Dag) (vrijwilligInVijandelijkeKrijgsdienst : Bool) : Bool :=
  oud geboren 16 op && vrijwilligInVijandelijkeKrijgsdienst

/-- Art. 14 lid 4: aansluiting bij een organisatie op de lijst, door iemand van minstens achttien buiten het Koninkrijk. -/
@[artikel "14" 4]
def art14_lid4_intrekking (geboren : Datum) (op : Dag) (buitenKoninkrijk aangesloten organisatieOpLijst
    belangNationaleVeiligheid : Bool) : Bool :=
  oud geboren 18 op && buitenKoninkrijk && aangesloten && organisatieOpLijst && belangNationaleVeiligheid

/-- **Een zeventienjarige kan het Nederlanderschap verliezen door dienst te nemen, niet door zich aan te sluiten.** Voor vreemde krijgsdienst
geldt zestien jaar, voor een organisatie op de lijst achttien. -/
theorem art14_lid3_lid4_leeftijd :
    let geboren : Datum := ⟨2009, 6, 1⟩
    let op := Datum.nr ⟨2026, 12, 1⟩
    art14_lid3_intrekking geboren op true = true ∧ art14_lid4_intrekking geboren op true true true true = false := by decide +kernel

vereist BesluitVerkrijgingEnVerliesNederlanderschap art "68c" voor art14_lid4_intrekking
  omdat "art. 14 lid 10: de belangenafweging bij intrekking"

/-- Art. 14 lid 5, tweede zin: herkrijging in een bijzonder geval kan pas vijf jaar na het verlies. -/
@[artikel "14" 5]
def art14_lid5_herkrijging (verloren besluit : Dag) (bijzonderGeval raadVanStateGehoord : Bool) : Bool :=
  jarenVol (some verloren) 5 besluit && bijzonderGeval && raadVanStateGehoord

/-- Art. 14 lid 6: een minderjarige verliest het Nederlanderschap als de familieband vervalt waaraan hij het ontleent,
tenzij de andere ouder Nederlander is (of bij overlijden was) of het ook op art. 3 lid 3 (of art. 2 onder a van de wet van
1892) steunt. -/
@[artikel "14" 6]
def art14_lid6_verlies (minderjarig betrekkingVervallen : Bool) (vervallenOp : Dag) (andereOuder : Option Ouder)
    (ookViaDerdeGeneratie : Bool) : Bool :=
  minderjarig && betrekkingVervallen && !andereOuder.any (·.nederlander vervallenOp) && !ookViaDerdeGeneratie

/-- Art. 14 lid 8: geen verlies als iemand daardoor staatloos wordt, behalve bij bedrog (lid 1). -/
@[artikel "14" 8]
def art14_lid8_verliesMogelijk (g : Verliesgrond) (wordtStaatloos : Bool) : Bool := g == .art14_lid1 || !wordtStaatloos

/-- Alleen intrekking wegens bedrog kan iemand staatloos maken. -/
theorem art14_lid8_alleenBedrog (g : Verliesgrond) (h : art14_lid8_verliesMogelijk g true = true) : g = .art14_lid1 := by
  simpa [art14_lid8_verliesMogelijk] using h

/-- De terugwerkende kracht van lid 1 raakt ook het kind. Een moeder krijgt in 2015 door bedrog het Nederlanderschap, haar kind
wordt in 2018 geboren. Na intrekking was zij die dag geen Nederlander, dus steunt het kind niet meer op art. 3 lid 1.
Verliest zij het in 2020 zonder terugwerkende kracht, dan wel. -/
theorem art14_lid1_kind :
    let verkregen := Datum.nr ⟨2015, 5, 1⟩
    let bezit : Bezit := [{ vanaf := verkregen }]
    let geboren := Datum.nr ⟨2018, 3, 1⟩
    art3_lid1_nederlander geboren [{ bezit }] = true ∧
      art3_lid1_nederlander geboren [{ bezit := bezit.vervalt verkregen }] = false ∧
      art3_lid1_nederlander geboren [{ bezit := bezit.verlies (Datum.nr ⟨2020, 1, 1⟩) }] = true := by decide +kernel

/-! ## Art. 15: meerderjarigen -/

/-- Art. 15 lid 2: de band met het land van de andere nationaliteit. -/
@[artikel "15" 2]
structure BandMetLand where
  /-- a: daar geboren, en daar hoofdverblijf bij de verkrijging. -/
  geborenEnWoonachtig : Bool := false
  /-- b: daar als minderjarige vijf jaar onafgebroken hoofdverblijf. -/
  vijfJaarAlsMinderjarige : Bool := false
  /-- c: gehuwd met iemand van die nationaliteit. -/
  gehuwdMetOnderdaan : Option Verbintenis := none
  deriving DecidableEq, Repr

/-- Art. 15 lid 2: de uitzondering. Bij art. 15A onder a telt een geregistreerd partnerschap niet (art. 1 lid 2). -/
@[artikel "15" 2]
def art15_lid2_uitgezonderd (b : BandMetLand) (voorArt15Aa : Bool := false) : Bool :=
  b.geborenEnWoonachtig || b.vijfJaarAlsMinderjarige || b.gehuwdMetOnderdaan.any (art1_lid2_huwelijk · voorArt15Aa)

/-- Art. 15 lid 1 onder a: verlies door vrijwillig een andere nationaliteit te verkrijgen. -/
@[artikel "15" 1]
def art15_lid1_a_verlies (vrijwilligVerkregen : Bool) (b : BandMetLand) : Bool :=
  vrijwilligVerkregen && !art15_lid2_uitgezonderd b

/-- De eerste dag waarop de identiteitskaart in de Wet op de Nederlandse identiteitskaart staat, en niet meer in de Paspoortwet. -/
def identiteitskaartApart : Datum := ⟨2026, 10, 1⟩

/-- Een document dat aan een Nederlander kan zijn verstrekt. -/
@[artikel "15" 4]
inductive VerstrektDocument where
  /-- Een verklaring omtrent het bezit van het Nederlanderschap. -/
  | verklaringNederlanderschap
  /-- Een reisdocument in de zin van de Paspoortwet. -/
  | reisdocument (soort : WetOpDeIdentificatieplicht.Reisdocument)
  /-- Een Nederlandse of vervangende Nederlandse identiteitskaart. -/
  | identiteitskaart
  /-- Iets anders, zoals een rijbewijs. -/
  | ander
  deriving DecidableEq, Repr

/-- Art. 15 lid 4: de verstrekking op dag `op` stuit de periode van dertien jaar. `naarDeLetter`: een identiteitskaart telt alleen als zij is
verstrekt op grond van de Wet op de Nederlandse identiteitskaart, dus vanaf 1 oktober 2026. -/
@[artikel "15" 4]
def art15_lid4_stuit (d : VerstrektDocument) (op : Dag) (naarDeLetter : Bool := false) : Bool :=
  match d with
  | .verklaringNederlanderschap | .reisdocument _ => true
  | .identiteitskaart => !naarDeLetter || decide (identiteitskaartApart.nr ≤ op)
  | .ander => false

vereist Paspoortwet art "2" lid 1 voor art15_lid4_stuit omdat "de reisdocumenten"
vereist WetOpDeNederlandseIdentiteitskaart art "2" lid 1 voor art15_lid4_stuit omdat "de Nederlandse en de vervangende identiteitskaart"

/-- **Een noodpaspoort redt het Nederlanderschap, al kun je je er niet mee identificeren.** Elk reisdocument stuit de periode; art. 1 van de Wet op de
identificatieplicht sluit juist het nooddocument uit. -/
theorem art15_lid4_nooddocument (op : Dag) :
    art15_lid4_stuit (.reisdocument .nooddocument) op = true ∧
      WetOpDeIdentificatieplicht.art1_identiteitsbewijs (.reisdocument .nooddocument true) = false := ⟨rfl, rfl⟩

/-- Wat de periode van dertien jaar raakt. -/
@[artikel "15" 3, artikel "15" 4]
inductive Gebeurtenis where
  /-- Lid 4: verstrekking van een document dat de periode stuit (`art15_lid4_stuit`). -/
  | document (op : Dag)
  /-- Lid 3: hoofdverblijf in het Koninkrijk of de Unie, van `van` tot `tot`. -/
  | terugkeer (van tot : Dag)
  /-- Lid 1 onder c: dienstverband met het Koninkrijk of een internationaal orgaan, ook van de partner. -/
  | dienstverband (van tot : Dag)
  deriving DecidableEq, Repr

/-- Wanneer een gebeurtenis ingaat, en wanneer daarna een nieuwe periode begint; `none` als de oude doorloopt. -/
def Gebeurtenis.nieuweStart : Gebeurtenis → Dag × Option Dag
  | .document op => (op, some op)
  | .terugkeer van tot => (van, if Kalender.jarenLater van 1 ≤ tot then some tot else none)
  | .dienstverband van tot => (van, some tot)

/-- Art. 15 lid 1 onder c, 3 en 4: de dag waarop het Nederlanderschap verloren gaat als er niets meer gebeurt. `start` is
de eerste dag waarop iemand meerderjarig is, twee nationaliteiten heeft en buiten het Koninkrijk en de Unie woont; na
herkrijging onder p is het de dag van de bevestiging. De gebeurtenissen staan op volgorde. Wat na het verlies komt, telt niet. -/
@[artikel "15" 1, artikel "15" 3, artikel "15" 4]
def art15_lid1_c_verliesdag (start : Dag) : List Gebeurtenis → Dag
  | [] => Kalender.jarenLater start 13
  | g :: gs =>
    if g.nieuweStart.1 < Kalender.jarenLater start 13 then
      art15_lid1_c_verliesdag (g.nieuweStart.2.getD start) gs
    else Kalender.jarenLater start 13

/-- De gebeurtenis die een verstrekt document oplevert, als het de periode stuit. -/
@[artikel "15" 4]
def VerstrektDocument.gebeurtenis (d : VerstrektDocument) (op : Dag) (naarDeLetter : Bool := false) : List Gebeurtenis :=
  if art15_lid4_stuit d op naarDeLetter then [.document op] else []

/-- **Zonder overgangsrecht maakt de letter van lid 4 alle oude identiteitskaarten waardeloos.** Iemand emigreerde op 1 juli 2010 en kreeg op 1 maart 2020
alleen een identiteitskaart. Telt die mee, dan raakt hij het Nederlanderschap pas in 2033 kwijt. Naar de letter was hij het al in 2023 kwijt. -/
theorem art15_lid4_oudeIdentiteitskaart :
    let start := Datum.nr ⟨2010, 7, 1⟩
    let kaart (letter : Bool) := VerstrektDocument.identiteitskaart.gebeurtenis (Datum.nr ⟨2020, 3, 1⟩) letter
    art15_lid1_c_verliesdag start (kaart false) = Datum.nr ⟨2033, 3, 1⟩ ∧
      art15_lid1_c_verliesdag start (kaart true) = Datum.nr ⟨2023, 7, 1⟩ := by decide +kernel

/-- Voor een kaart van na de splitsing maken beide lezingen niets uit. -/
theorem art15_lid4_nieuweIdentiteitskaart (op : Dag) (h : identiteitskaartApart.nr ≤ op) (letter : Bool) :
    art15_lid4_stuit .identiteitskaart op letter = true := by simp [art15_lid4_stuit, h]

/-- Een paspoort op tijd begint een nieuwe periode. -/
theorem art15_lid4_opTijd (s d : Dag) (gs : List Gebeurtenis) (h : d < Kalender.jarenLater s 13) :
    art15_lid1_c_verliesdag s (.document d :: gs) = art15_lid1_c_verliesdag d gs := by
  simp [art15_lid1_c_verliesdag, Gebeurtenis.nieuweStart, h]

/-- Een paspoort dat te laat komt, herstelt niets. -/
theorem art15_lid4_teLaat (s d : Dag) (gs : List Gebeurtenis) (h : Kalender.jarenLater s 13 ≤ d) :
    art15_lid1_c_verliesdag s (.document d :: gs) = Kalender.jarenLater s 13 := by
  simp [art15_lid1_c_verliesdag, Gebeurtenis.nieuweStart, Nat.not_lt.2 h]

/-- Een terugkeer van minder dan een jaar helpt niet. -/
theorem art15_lid3_korteTerugkeer (s v t : Dag) (gs : List Gebeurtenis) (h : t < Kalender.jarenLater v 1)
    (hv : v < Kalender.jarenLater s 13) :
    art15_lid1_c_verliesdag s (.terugkeer v t :: gs) = art15_lid1_c_verliesdag s gs := by
  simp [art15_lid1_c_verliesdag, Gebeurtenis.nieuweStart, Nat.not_le.2 h, hv]

/-- Geëmigreerd op 1 juli 2010, paspoort op 1 maart 2015: verlies op 1 maart 2028. Zonder dat paspoort op 1 juli 2023. -/
example : let start := Datum.nr ⟨2010, 7, 1⟩
    art15_lid1_c_verliesdag start [.document (Datum.nr ⟨2015, 3, 1⟩)] = Datum.nr ⟨2028, 3, 1⟩ ∧
      art15_lid1_c_verliesdag start [] = Datum.nr ⟨2023, 7, 1⟩ := by decide +kernel

/-- Art. 15 lid 1 onder d en e: intrekking omdat iemand na naturalisatie, of na optie onder e, zijn oude nationaliteit niet
opgeeft. -/
@[artikel "15" 1]
def art15_lid1_d_e_grond (doorNaturalisatie doorOptieOnderE nagelaten : Bool) : Option Verliesgrond :=
  if !nagelaten then none
  else if doorNaturalisatie then some .art15_lid1_d
  else if doorOptieOnderE then some .art15_lid1_e
  else none

/-! ## Art. 15A en 16A: verdragen -/

/-- Art. 15A onder a en 16A: vrijwillig de nationaliteit van een staat bij het Verdrag van Straatsburg van 1963. -/
@[artikel "15A", artikel "16A"]
structure Verdragsverkrijging where
  partijVerdrag1963 : Bool
  /-- Het verdrag brengt dat verlies mee. -/
  verdragBrengtVerliesMee : Bool
  partijTweedeProtocol : Bool
  deriving DecidableEq, Repr

/-- Art. 15A onder a en 16A: verlies, tenzij die staat ook partij is bij het Tweede Protocol en iemand is uitgezonderd. -/
@[artikel "15A", artikel "16A"]
def art15A_16A_verlies (v : Verdragsverkrijging) (uitgezonderd : Bool) : Bool :=
  v.partijVerdrag1963 && v.verdragBrengtVerliesMee && !(v.partijTweedeProtocol && uitgezonderd)

vereist VerdragMeervoudigeNationaliteit art "1" voor art15A_16A_verlies omdat "wanneer het verdrag verlies meebrengt"

/-- Een geregistreerd partner van iemand met die andere nationaliteit houdt het Nederlanderschap bij art. 15, maar verliest
het bij een staat van het Verdrag van 1963. Een echtgenoot houdt het in beide gevallen. -/
theorem art15A_partnerschap :
    let v : Verdragsverkrijging := ⟨true, true, true⟩
    let band (partnerschap : Bool) : BandMetLand := { gehuwdMetOnderdaan := some { sinds := 0, partnerschap } }
    art15_lid1_a_verlies true (band true) = false ∧
      art15A_16A_verlies v (art15_lid2_uitgezonderd (band true) true) = true ∧
      art15A_16A_verlies v (art15_lid2_uitgezonderd (band false) true) = false := by decide

/-! ## Art. 16: minderjarigen -/

/-- De gronden van art. 16 lid 1, a tot en met e. -/
@[artikel "16" 1]
inductive Art16Grond where
  /-- Een vreemdeling wordt ouder en het kind krijgt of heeft diens nationaliteit. -/
  | a
  /-- Verklaring van afstand; het kind heeft de nationaliteit van een ouder. -/
  | b
  /-- Een ouder verkrijgt vrijwillig een andere nationaliteit die het kind ook krijgt of heeft. -/
  | c
  /-- Een ouder verliest het Nederlanderschap. -/
  | d
  /-- Het kind verkrijgt zelfstandig de nationaliteit van een ouder. -/
  | e
  deriving DecidableEq, Repr

/-- Art. 16 lid 1 onder d: het verlies van de ouder dat het kind meeneemt. -/
@[artikel "16" 1]
def art16_lid1_d_meegenomen : Verliesgrond → Bool
  | .art15_lid1_b | .art15_lid1_c | .art15_lid1_d | .art15A_a | .art15A_b => true
  | _ => false

/-- Verliest de ouder na naturalisatie omdat hij geen afstand deed (d), dan gaat het kind mee; na optie (e) niet. -/
theorem art16_lid1_d_nietNaOptie :
    art16_lid1_d_meegenomen .art15_lid1_d = true ∧ art16_lid1_d_meegenomen .art15_lid1_e = false := ⟨rfl, rfl⟩

/-- Hetzelfde verzuim van de ouder heeft dus een ander gevolg voor het kind, naar de manier waarop de ouder Nederlander werd. -/
theorem art15_lid1_d_e_kind (doorNaturalisatie doorOptieOnderE : Bool) :
    (art15_lid1_d_e_grond doorNaturalisatie doorOptieOnderE true).any art16_lid1_d_meegenomen = doorNaturalisatie := by
  cases doorNaturalisatie <;> cases doorOptieOnderE <;> rfl

/-- De uitzonderingen van art. 16 lid 2. Een adoptiefouder of mede-gezagsdrager telt bij a, b, c en g als ouder. -/
@[artikel "16" 2]
structure Art16Uitzonderingen where
  /-- a: een ouder is Nederlander. -/
  ouderIsNederlander : Bool := false
  /-- b: een ouder overleed na de dag waarop het verlies zou intreden. -/
  ouderNadienOverleden : Bool := false
  /-- c: een ouder is daarvoor als Nederlander overleden. -/
  ouderAlsNederlanderOverleden : Bool := false
  /-- d: derde generatie (art. 3 lid 3, of art. 2 onder a van de wet van 1892). -/
  derdeGeneratie : Bool := false
  /-- e: geboren en woonachtig in het land van de verkregen nationaliteit. -/
  daarGeborenEnWoonachtig : Bool := false
  /-- f: daar vijf jaar onafgebroken hoofdverblijf. -/
  vijfJaarDaar : Bool := false
  /-- g: een ouder was Nederlander toen het kind de nationaliteit verkreeg. -/
  ouderNederlanderBijVerkrijging : Bool := false
  deriving DecidableEq, Repr

/-- Art. 16 lid 2: het verlies treedt niet in. Bij afstand (b) gelden d, e en f niet; g geldt alleen bij e. -/
@[artikel "16" 2]
def art16_lid2_geenVerlies (g : Art16Grond) (u : Art16Uitzonderingen) : Bool :=
  u.ouderIsNederlander || u.ouderNadienOverleden || u.ouderAlsNederlanderOverleden ||
    (g != .b && (u.derdeGeneratie || u.daarGeborenEnWoonachtig || u.vijfJaarDaar)) ||
    (g == .e && u.ouderNederlanderBijVerkrijging)

/-- Zolang een ouder Nederlander is, verliest een kind niets, ook niet door zelf afstand te doen. -/
theorem art16_ouderNederlander (g : Art16Grond) (u : Art16Uitzonderingen) (h : u.ouderIsNederlander = true) :
    art16_lid2_geenVerlies g u = true := by simp [art16_lid2_geenVerlies, h]

/-- Art. 16 lid 1, slot: de afstandsverklaring van een minderjarige werkt pas als hij vanaf twaalf jaar is gehoord, en niet
als hij en de ouder die geen vertegenwoordiger is allebei bedenkingen hebben. -/
@[artikel "16" 1]
def art16_lid1_b_afstandWerkt (geboren : Datum) (op : Dag) (gehoord bedenkingKind bedenkingOuder : Bool) : Bool :=
  (!oud geboren 12 op || gehoord) && !(bedenkingKind && bedenkingOuder)

/-- Art. 16 lid 1, laatste zin: vanaf zestien jaar legt de minderjarige de verklaring van afstand zelf af, en kan niemand hem daarbij vertegenwoordigen. Dit wijkt af van art. 2 lid 3. -/
@[artikel "16" 1]
def art16_lid1_b_doorKindZelf (geboren : Datum) (verbintenis : Option Verbintenis) (op : Dag) : Bool := art2_zelfstandig geboren verbintenis op false || oud geboren 16 op

/-- **Afstand doen kan een zestienjarige alleen zelf, Nederlander worden niet.** Voor een gewoon verzoek heeft hij nog een vertegenwoordiger nodig; voor afstand mag die het juist niet voor hem doen. -/
theorem art16_zestienZelf : let d := Datum.nr ⟨2026, 6, 1⟩
    art16_lid1_b_doorKindZelf ⟨2010, 6, 1⟩ none d = true ∧ art2_zelfstandig ⟨2010, 6, 1⟩ none d false = false ∧ art16_lid1_b_doorKindZelf ⟨2010, 6, 2⟩ none d = false := by decide +kernel

/-! ## Elke eis telt

Verander één getal of voorwaarde, en een stelling hieronder klopt niet meer. -/

/-- **Vijf jaar is het minste, en dan nog alleen als uitzondering.** Wie het Nederlanderschap door een misdrijf of een terreurorganisatie verloor, is van elke verkrijging uitgesloten. Afwijken kan na vijf jaar, in een
bijzonder geval, en na advies van de Raad van State van het Koninkrijk. -/
theorem art14_lid5_vijfJaar (b r : Bool) : [Verliesgrond.art14_lid2, .art14_lid3, .art14_lid4].all (art14_lid5_uitgesloten <| some ·) = true ∧ art14_lid5_uitgesloten (some .art14_lid1) = false ∧
    art14_lid5_herkrijging (Datum.nr ⟨2021, 9, 8⟩) (Datum.nr ⟨2026, 9, 8⟩) b r = (b && r) ∧ art14_lid5_herkrijging (Datum.nr ⟨2021, 9, 9⟩) (Datum.nr ⟨2026, 9, 8⟩) b r = false := by
  cases b <;> cases r <;> decide +kernel

/-- **Eén Nederlandse ouder is genoeg om het te blijven**, ook als die ouder al is overleden. Vervalt de band met de enige Nederlandse ouder, dan is het kind het kwijt, tenzij het de derde generatie hier is. -/
theorem art14_lid6_andereOuder (g : Bool) : let d := Datum.nr ⟨2026, 9, 8⟩
    let nl : Bezit := [{ vanaf := Datum.nr ⟨1990, 1, 1⟩ }]
    art14_lid6_verlies true true d none g = !g ∧ art14_lid6_verlies true true d (some {}) g = !g ∧ art14_lid6_verlies true true d (some { bezit := nl }) g = false ∧
      art14_lid6_verlies true true d (some { bezit := nl, overleden := some (Datum.nr ⟨2020, 1, 1⟩) }) g = false ∧ art14_lid6_verlies false true d none g = false ∧
      art14_lid6_verlies true false d none g = false := by cases g <;> decide +kernel

/-- **Een kind van twaalf moet zijn gehoord voordat afstand werkt.** Bezwaar van het kind alleen houdt niets tegen, en van de andere ouder alleen ook niet; samen wel. -/
theorem art16_afstand_gehoord (h k o : Bool) : let d := Datum.nr ⟨2026, 6, 1⟩
    art16_lid1_b_afstandWerkt ⟨2014, 6, 1⟩ d h k o = (h && !(k && o)) ∧ art16_lid1_b_afstandWerkt ⟨2014, 6, 2⟩ d h k o = !(k && o) := by cases h <;> cases k <;> cases o <;> decide +kernel

/-- **Wat een kind tegen verlies beschermt.** Een Nederlandse ouder altijd; de derde generatie en een eigen band met het andere land niet bij afstand; en een ouder die Nederlander was toen het kind zelf een nationaliteit verkreeg,
alleen in dat geval (e). -/
theorem art16_lid2_perGrond (g : Art16Grond) : (art16_lid2_geenVerlies g { ouderNederlanderBijVerkrijging := true } = true ↔ g = .e) ∧ (art16_lid2_geenVerlies g { derdeGeneratie := true } = false ↔ g = .b) ∧
    (art16_lid2_geenVerlies g { daarGeborenEnWoonachtig := true } = false ↔ g = .b) ∧ (art16_lid2_geenVerlies g { vijfJaarDaar := true } = false ↔ g = .b) ∧ art16_lid2_geenVerlies g {} = false ∧
    art16_lid2_geenVerlies g { ouderNadienOverleden := true } = true ∧ art16_lid2_geenVerlies g { ouderAlsNederlanderOverleden := true } = true := by cases g <;> decide

/-- Vreemde krijgsdienst telt vanaf de zestiende verjaardag, en alleen als zij vrijwillig is. -/
theorem art14_lid3_elkeEis (v : Bool) : art14_lid3_intrekking ⟨2010, 6, 1⟩ (Datum.nr ⟨2026, 6, 1⟩) v = v ∧ art14_lid3_intrekking ⟨2010, 6, 2⟩ (Datum.nr ⟨2026, 6, 1⟩) v = false := by cases v <;> decide +kernel

/-- **Wie nog een andere nationaliteit heeft, wordt door lid 8 niet beschermd**; wie staatloos zou worden wel, behalve na bedrog. -/
theorem art14_lid8_perGrond (g : Verliesgrond) : art14_lid8_verliesMogelijk g false = true ∧ (art14_lid8_verliesMogelijk g true = true ↔ g = .art14_lid1) := by cases g <;> decide

/-- Zonder andere keuze telt een oude identiteitskaart mee: de ruime lezing is het uitgangspunt van dit model. -/
theorem art15_lid4_uitgangspunt : VerstrektDocument.identiteitskaart.gebeurtenis (Datum.nr ⟨2020, 3, 1⟩) = [.document (Datum.nr ⟨2020, 3, 1⟩)] := by decide +kernel

end Wetgeving.RijkswetNederlanderschap
