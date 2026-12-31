import Basis.Looptijd
import Basis.VerkeerdeVerwijzing
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.NvOprichting
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Goederen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Pand
import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.WettelijkeRente

/-!
# Burgerlijk Wetboek Boek 2, titel 4 afdeling 2: aandelen, storting, register en levering (art. 2:79–2:86c, 2:90–2:92 en 2:92b)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

Overdrachtsbeperkingen, vruchtgebruik, pand en uitkoop staan in `Boek2/Aandelenoverdracht.lean`. Bedragen zijn hele eurocenten.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Aandelen en onderaandelen (art. 2:79) -/

/-- Hoe het kapitaal in de statuten is verdeeld: een aantal aandelen, elk in zoveel onderaandelen te splitsen (1: niet gesplitst). -/
@[artikel "2:79" 1, artikel "2:79" 2]
structure Aandelenverdeling where
  aandelen : Nat
  perAandeel : Nat
  onderaandelenPerAandeel : Nat := 1
  deriving DecidableEq, Repr

/-- Art. 2:79 lid 1: aandelen zijn de gedeelten van het maatschappelijk kapitaal; samen vormen zij het. -/
@[artikel "2:79" 1]
def Aandelenverdeling.kapitaal (v : Aandelenverdeling) : Nat := v.aandelen * v.perAandeel

/-- Art. 2:79 lid 2 en 2:118 lid 6: hoeveel hele aandelen iemand met onderaandelen kan laten gelden. -/
@[artikel "2:79" 2, artikel "2:118" 6]
def Aandelenverdeling.heleAandelen (v : Aandelenverdeling) (onderaandelen : Nat) : Nat := onderaandelen / v.onderaandelenPerAandeel

/-- Art. 2:79 lid 3: een regel over aandelen geldt ook voor onderaandelen, tenzij uit de regel iets anders blijkt. -/
@[artikel "2:79" 3]
def art2_79_lid3_ookOnderaandelen (regelGeldtVoorAandelen blijktAnders : Bool) : Bool := regelGeldtVoorAandelen && !blijktAnders

/-- **Tien houders met elk een tiende aandeel hebben samen één aandeel, negen hebben er geen.** Een tiende aandeel heeft wel gewoon recht op een deel van de winst. -/
theorem art2_79_tiende : let v : Aandelenverdeling := ⟨4500, 1000, 10⟩
    v.heleAandelen 10 = 1 ∧ v.heleAandelen 9 = 0 ∧ v.kapitaal = art2_67_minimum ∧ art2_79_lid3_ookOnderaandelen true false = true ∧ art2_79_lid3_ookOnderaandelen true true = false := by decide

/-! ## Storten (art. 2:80–2:81, 2:83 en 2:84) -/

/-- Iemand neemt een aandeel. -/
@[artikel "2:80" 1, artikel "2:80" 2]
structure Aandeelneming where
  nominaal : Nat
  /-- De prijs waarvoor het aandeel wordt genomen. -/
  koers : Nat
  /-- Het deel van het nominale bedrag dat pas na opvraging hoeft te worden gestort. -/
  bedongenUitstel : Nat := 0
  /-- Lid 2: hij belast zich in zijn beroep met het voor eigen rekening plaatsen van aandelen, zoals een bank bij een emissie. -/
  beroepsmatigPlaatser : Bool := false
  /-- Lid 2: hem is "bij overeenkomst" toegestaan minder dan het nominale bedrag te storten. -/
  minderOvereengekomen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:80 lid 2: hij neemt het aandeel met toestemming onder het nominale bedrag. -/
@[artikel "2:80" 2]
def Aandeelneming.onderPari (a : Aandeelneming) : Bool :=
  a.beroepsmatigPlaatser && a.minderOvereengekomen && decide (a.koers < a.nominaal)

/-- Art. 2:80 lid 2: "ten minste vier en negentig ten honderd van dit bedrag", het nominale bedrag. -/
@[artikel "2:80" 2]
def Aandeelneming.minimumInGeld (a : Aandeelneming) : Nat := (94 * a.nominaal + 99) / 100

/-- Art. 2:80 lid 1 en 2: wat bij het nemen moet worden gestort: het nominale bedrag, min een uitstel van hooguit drie vierde daarvan, en alles wat boven het nominale bedrag is afgesproken.
Neemt een beroepsmatige plaatser onder pari, dan de hele prijs, min het afgesproken uitstel, maar ten minste `minimumInGeld`. -/
@[artikel "2:80" 1, artikel "2:80" 2]
def Aandeelneming.direct (a : Aandeelneming) : Nat :=
  if a.onderPari then max a.minimumInGeld (a.koers - a.bedongenUitstel)
  else (a.nominaal - min a.bedongenUitstel (3 * a.nominaal / 4)) + (a.koers - a.nominaal)

/-- Art. 2:80 lid 1 en 2: het aandeel kan voor deze prijs worden genomen: niet onder het nominale bedrag, behalve onder pari door een beroepsmatige plaatser die uiterlijk bij het nemen
ten minste 94 procent van het nominale bedrag "in geld" stort (`directInGeld`). De rest van zijn prijs mag ook inbreng anders dan in geld zijn. -/
@[artikel "2:80" 1, artikel "2:80" 2]
def Aandeelneming.koersToegestaan (a : Aandeelneming) (directInGeld : Nat) : Bool :=
  decide (a.nominaal ≤ a.koers) || (a.onderPari && decide (a.minimumInGeld ≤ directInGeld ∧ a.minimumInGeld ≤ a.koers))

/-- **Een kwart van het nominale bedrag en het hele agio moeten er meteen zijn**, wat er ook is afgesproken. -/
theorem art2_80_kwart (n agio u : Nat) : let a : Aandeelneming := { nominaal := 4 * n, koers := 4 * n + agio, bedongenUitstel := u }
    n + agio ≤ a.direct ∧ (3 * n ≤ u → a.direct = n + agio) ∧ (u ≤ 3 * n → a.direct = 4 * n - u + agio) := by
  simp [Aandeelneming.direct, Aandeelneming.onderPari]; omega

/-- **Onder pari uitgeven kan niet, behalve aan wie er zijn beroep van maakt aandelen voor eigen rekening te plaatsen.** Dat moet zijn afgesproken, en hij betaalt meteen de hele prijs, of met uitstel ten minste 94 procent. Alleen die 94 procent moet geld zijn: van een prijs van 98 mag hij er 4 met spullen betalen. -/
theorem art2_80_onderPari : let a : Aandeelneming := { nominaal := 100, koers := 95 }
    let p : Aandeelneming := { a with beroepsmatigPlaatser := true, minderOvereengekomen := true }
    let later : Aandeelneming := { p with bedongenUitstel := 60 }
    a.koersToegestaan 95 = false ∧ p.direct = 95 ∧ p.koersToegestaan 94 = true ∧ p.koersToegestaan 93 = false ∧
    later.direct = 94 ∧ later.koersToegestaan 94 = true ∧ later.koersToegestaan 93 = false ∧
    ({ p with koers := 98, bedongenUitstel := 1 } : Aandeelneming).direct = 97 ∧ ({ p with koers := 98 } : Aandeelneming).koersToegestaan 94 = true ∧
    ({ p with minderOvereengekomen := false } : Aandeelneming).koersToegestaan 95 = false ∧
    ({ p with beroepsmatigPlaatser := false } : Aandeelneming).koersToegestaan 95 = false ∧
    ({ p with koers := 93 } : Aandeelneming).koersToegestaan 94 = false ∧ ({ p with koers := 94 } : Aandeelneming).koersToegestaan 94 = true ∧ ({ a with koers := 100 } : Aandeelneming).koersToegestaan 0 = true := by decide

/-- Art. 2:80 lid 3 en 4: wat een aandeelhouder of voormalig aandeelhouder tegen zijn stortingsplicht inbrengt, helpt. Kwijtschelden kan alleen via een kapitaalvermindering (art. 2:99), en
verrekenen niet. -/
@[artikel "2:80" 3, artikel "2:80" 4]
inductive Stortingsverweer where
  | kwijtgescholden (viaKapitaalvermindering : Bool)
  | verrekening (t : Tegenvordering)
  deriving DecidableEq, Repr

/-- Art. 2:80 lid 3 en 4: het verweer slaagt. -/
@[artikel "2:80" 3, artikel "2:80" 4]
def Stortingsverweer.slaagt : Stortingsverweer → Bool
  | .kwijtgescholden via => via
  | .verrekening _ => false

/-- **Heeft de nv nog een rekening bij je openstaan, dan moet je je aandelen toch vol betalen**, ook als art. 6:127 verrekening verder toelaat. -/
theorem art2_80_verrekenen (t : Tegenvordering) : (Stortingsverweer.verrekening t).slaagt = false ∧
    (Tegenvordering.mk true true true true false).magVerrekenen = true ∧ (Stortingsverweer.kwijtgescholden false).slaagt = false ∧ (Stortingsverweer.kwijtgescholden true).slaagt = true := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Waarmee een aandeel wordt volgestort. -/
@[artikel "2:80a" 1, artikel "2:80a" 2, artikel "2:80b" 1]
inductive Storting where
  /-- Euro, of een oude munteenheid daarvan. -/
  | euro
  /-- `inAkte`: de akte van oprichting vermeldt dat het mag; `toestemming`: die van de vennootschap. -/
  | vreemdGeld (naOprichting inAkte toestemming : Bool)
  /-- Een andere inbreng die is overeengekomen. `waardeerbaar`: naar economische maatstaven. -/
  | inNatura (overeengekomen waardeerbaar : Bool)
  /-- "Een recht op het verrichten van werk of diensten." -/
  | werkOfDiensten
  deriving DecidableEq, Repr

/-- Art. 2:80a lid 1 en 2 en 2:80b lid 1: deze storting kan. Vreemd geld "voor of bij de oprichting" alleen als de akte het
vermeldt, "na de oprichting" alleen met toestemming van de vennootschap. -/
@[artikel "2:80a" 1, artikel "2:80a" 2, artikel "2:80b" 1]
def Storting.toegestaan : Storting → Bool
  | .euro => true
  | .vreemdGeld na akte toestemming => if na then toestemming else akte
  | .inNatura o w => o && w
  | .werkOfDiensten => false

/-- **Wie belooft een jaar voor de zaak te werken, heeft daarmee zijn aandelen niet betaald.** Dollars en een vrachtwagen kunnen wel, als dat is afgesproken. Bij de oprichting helpt een los
akkoord van het bestuur niet: het moet in de akte staan. Daarna helpt de akte niet en is toestemming nodig. -/
theorem art2_80b_werk (b o w : Bool) : Storting.euro.toegestaan = true ∧ Storting.werkOfDiensten.toegestaan = false ∧
    (Storting.inNatura o w).toegestaan = (o && w) ∧ (Storting.vreemdGeld false false b).toegestaan = false ∧
    (Storting.vreemdGeld false true b).toegestaan = true ∧ (Storting.vreemdGeld true b false).toegestaan = false ∧
    (Storting.vreemdGeld true b true).toegestaan = true := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Een storting in vreemd geld. -/
@[artikel "2:80a" 3]
structure VreemdeStorting where
  gestortOp : Dag
  /-- De dag van oprichting; `none`: gestort na de oprichting. -/
  oprichting : Option Dag
  /-- De dag waarvan de nv de koers verlangt. -/
  gekozenDag : Option Dag := none
  /-- De laatste dag waarop moet worden gestort. -/
  uiterlijk : Dag
  /-- Waar de aandelen of certificaten zullen worden toegelaten. -/
  notering : Notering := .geen
  /-- Dat gebeurt "onverwijld na de uitgifte". -/
  onverwijldToegelaten : Bool := false
  /-- De handelsfaciliteit heeft een vergunning uit een andere lidstaat. -/
  vergunningLidstaat : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:80a lid 3: de dag waarvan de wisselkoers telt: de dag van storting, of die van de oprichting als meer dan een maand daarvoor is gestort. De nv kan bij een beursgang een dag kiezen
binnen twee maanden voor de laatste stortingsdag. De ruime kring van `Notering` geldt, maar een multilaterale handelsfaciliteit alleen met een vergunning uit een andere lidstaat. -/
@[artikel "2:80a" 3]
def VreemdeStorting.koersdag (v : VreemdeStorting) : Dag :=
  let gewoon := v.oprichting.elim v.gestortOp fun o => if Kalender.maandenLater v.gestortOp 1 < o then o else v.gestortOp
  let magKiezen := v.onverwijldToegelaten && v.notering.ruim && (v.notering != .multilateraleHandelsfaciliteit || v.vergunningLidstaat)
  match v.gekozenDag with
  | some g => if magKiezen && decide (g ≤ v.uiterlijk ∧ v.uiterlijk ≤ Kalender.maandenLater g 2) then g else gewoon
  | none => gewoon

/-- Art. 2:80a lid 3: het bedrag in eurocent waarvoor aan de stortingsplicht is voldaan. `koers`: eurocenten voor honderd eenheden, per dag. -/
@[artikel "2:80a" 3]
def VreemdeStorting.voldaan (v : VreemdeStorting) (bedrag : Nat) (koers : Dag → Nat) : Nat := bedrag * koers v.koersdag / 100

/-- **Wie maanden te vroeg dollars stort, draagt zelf het koersrisico.** Bij een storting op 1 maart en een oprichting op 1 juni telt de koers van 1 juni; ligt er precies een maand tussen, dan
die van de storting. Een vrije keuze van de dag bestaat alleen bij een beursgang direct na de uitgifte. -/
theorem art2_80a_dollars : let maart := Datum.nr ⟨2026, 3, 1⟩; let juni := Datum.nr ⟨2026, 6, 1⟩
    let v : VreemdeStorting := { gestortOp := maart, oprichting := some juni, uiterlijk := juni }
    let koers : Dag → Nat := fun d => if d < juni then 92 else 85
    v.voldaan 1000 koers = 850 ∧ ({ v with oprichting := some (Datum.nr ⟨2026, 4, 1⟩) } : VreemdeStorting).voldaan 1000 koers = 920 ∧ ({ v with oprichting := none } : VreemdeStorting).koersdag = maart ∧
    ({ v with gekozenDag := some (juni - 10) } : VreemdeStorting).koersdag = juni ∧ ({ v with gekozenDag := some (juni - 10), notering := .gereglementeerdeMarkt, onverwijldToegelaten := true } : VreemdeStorting).koersdag = juni - 10 ∧
    ({ v with gekozenDag := some (Datum.nr ⟨2026, 3, 31⟩), notering := .gereglementeerdeMarkt, onverwijldToegelaten := true } : VreemdeStorting).koersdag = juni ∧
    ({ v with gekozenDag := some (juni + 1), notering := .gereglementeerdeMarkt, onverwijldToegelaten := true } : VreemdeStorting).koersdag = juni ∧
    ({ v with gekozenDag := some (Datum.nr ⟨2026, 4, 1⟩), notering := .gereglementeerdeMarkt, onverwijldToegelaten := true } : VreemdeStorting).koersdag = Datum.nr ⟨2026, 4, 1⟩ ∧
    ({ v with gekozenDag := some (juni - 10), notering := .multilateraleHandelsfaciliteit, onverwijldToegelaten := true } : VreemdeStorting).koersdag = juni ∧
    ({ v with gekozenDag := some (juni - 10), notering := .multilateraleHandelsfaciliteit, onverwijldToegelaten := true, vergunningLidstaat := true } : VreemdeStorting).koersdag = juni - 10 ∧
    ({ v with gekozenDag := some (juni - 10), notering := .gereglementeerdeMarkt } : VreemdeStorting).koersdag = juni := by decide +kernel

/-- Art. 2:80b lid 2: de inbreng in natura is verschuldigd vanaf het nemen van het aandeel, of vanaf de dag waartegen een bijstorting is uitgeschreven of waarop zij is afgesproken. `onverwijld`:
zij is daarna zonder uitstel gedaan (oordeel). Eerder inbrengen mag. -/
@[artikel "2:80b" 2]
def art2_80b_lid2_opTijd (genomen : Dag) (bijstortingTegen : Option Dag) (ingebracht : Dag) (onverwijld : Bool) : Bool := decide (ingebracht ≤ bijstortingTegen.getD genomen) || onverwijld

/-- Wat men een aandeelhouder wil opleggen (art. 2:81). -/
@[artikel "2:81"]
inductive Aandeelhoudersverplichting where
  /-- Nog `extra` storten, terwijl op het nominale bedrag al `alGestort` is gestort. -/
  | storten (nominaal alGestort extra : Nat)
  /-- Iets anders, zoals leveren, geld lenen of niet concurreren. -/
  | overig
  deriving DecidableEq, Repr

/-- Art. 2:81: deze verplichting kan aan een aandeelhouder worden opgelegd. Tegen zijn wil kan niet "enige verplichting boven de storting tot het nominale bedrag", ook niet door de statuten te
wijzigen. -/
@[artikel "2:81"]
def art2_81_kanOpleggen (v : Aandeelhoudersverplichting) (ingestemd : Bool) : Bool :=
  ingestemd || match v with
    | .storten nominaal alGestort extra => decide (alGestort + extra ≤ nominaal)
    | .overig => false

/-- **Een meerderheid kan de minderheid geen geld laten bijleggen, en ook niet laten leveren.** Volstorten tot het nominale bedrag kan wel worden gevraagd. -/
theorem art2_81_bijleggen (n x : Nat) (h : 0 < x) : art2_81_kanOpleggen (.storten n n x) false = false ∧ art2_81_kanOpleggen (.storten n n x) true = true ∧ art2_81_kanOpleggen (.storten (n + x) n x) false = true ∧
    art2_81_kanOpleggen .overig false = false ∧ art2_81_kanOpleggen .overig true = true := by
  simp [art2_81_kanOpleggen]; omega

/-- **Een vrachtwagen die als inbreng is afgesproken, moet na het nemen van het aandeel direct komen**, of op de afgesproken latere dag. Eerder brengen is niet te laat. -/
theorem art2_80b_vrachtwagen (d : Dag) : art2_80b_lid2_opTijd d none d false = true ∧ art2_80b_lid2_opTijd d (some (d + 30)) (d + 30) false = true ∧ art2_80b_lid2_opTijd d none (d + 30) false = false ∧
    art2_80b_lid2_opTijd d none (d + 1) true = true ∧ art2_80b_lid2_opTijd d (some (d + 30)) (d + 3) false = true := by simp [art2_80b_lid2_opTijd]

/-- Art. 2:83: het bedrag dat tegenover deze latere verkrijger als gestort geldt, ook als de nv kan bewijzen dat het niet is
gestort. Is hij te goeder trouw, dan geldt een aandeel aan toonder als volgestort, en een aandeel op naam als gestort voor
"hetgeen een vanwege de vennootschap op het aandeelbewijs gestelde verklaring als storting op het nominale bedrag vermeldt"
(`verklaring`; een aantekening van een ander telt niet). -/
@[artikel "2:83"]
def art2_83_geldtAlsGestort (nominaal werkelijkGestort : Nat) (w : Wetenschap) (aanToonder : Bool) (verklaring : Option Nat) : Nat :=
  if !w.teGoederTrouw then werkelijkGestort
  else max werkelijkGestort (if aanToonder then nominaal else min nominaal (verklaring.getD 0))

/-- **Wat er op het papier als gestort staat, daar mag een eerlijke koper op vertrouwen, maar niet op meer.** Staat er een kwart, dan kan de nv de rest nog opvragen. Wie twijfelde, kan een aanslag
krijgen voor alles wat openstaat. -/
theorem art2_83_koper (v : Option Nat) : art2_83_geldtAlsGestort 100 0 {} true v = 100 ∧ art2_83_geldtAlsGestort 100 0 {} false (some 100) = 100 ∧
    art2_83_geldtAlsGestort 100 0 {} false (some 25) = 25 ∧ art2_83_geldtAlsGestort 100 40 {} false (some 25) = 40 ∧ art2_83_geldtAlsGestort 100 10 {} false none = 10 ∧ art2_83_geldtAlsGestort 100 0 {} false none = 0 ∧
    art2_83_geldtAlsGestort 100 0 { redenTotTwijfel := true } true v = 0 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Wie het nog niet gestorte deel van de aandelen opvraagt. -/
@[artikel "2:84"]
inductive Opvrager where
  | bestuur | vereffenaar | curator
  deriving DecidableEq, Repr

/-- Art. 2:84: hij kan nu alle nog niet gedane stortingen uitschrijven en innen. Voor vereffenaar en curator doet het er niet toe wat de statuten daarover zeggen. -/
@[artikel "2:84"]
def Opvrager.magInnen (o : Opvrager) (statutenLatenToe : Bool) : Bool := o != .bestuur || statutenLatenToe

/-- **Gaat de nv failliet, dan moet iedereen zijn aandelen ineens volstorten**, ook als de statuten uitstel beloofden. -/
theorem art2_84_curator (s : Bool) : Opvrager.curator.magInnen s = true ∧ Opvrager.vereffenaar.magInnen s = true ∧ Opvrager.bestuur.magInnen s = s := by cases s <;> decide

/-! ## Aandelen aan toonder (art. 2:82) -/

/-- Wat er met een oud aandeelbewijs aan toonder is gebeurd. -/
@[artikel "2:82" 1, artikel "2:82" 3, artikel "2:82" 4, artikel "2:82" 5, artikel "2:82" 6, artikel "2:82" 9]
structure Toonderstuk where
  /-- De dag waarop de vennootschap het aandeel bij statutenwijziging op naam stelde (lid 3). -/
  opNaamGesteld : Option Dag := none
  /-- De dag waarop het in bewaring kwam bij het centraal instituut of een intermediair. -/
  inBewaring : Option Dag := none
  /-- De dag waarop het bij de vennootschap is ingeleverd, of waarop de houder zich er later mee meldde (lid 9). -/
  ingeleverd : Option Dag := none
  /-- De dag waarop de vennootschap het vervangende aandeel van lid 9 gaf. -/
  vervangen : Option Dag := none
  deriving DecidableEq, Repr

/-- Hoe het ervoor staat met de houder. -/
@[artikel "2:82" 1, artikel "2:82" 4, artikel "2:82" 5, artikel "2:82" 6, artikel "2:82" 9]
inductive Toonderstand where
  /-- Een geldig aandeel aan toonder, in bewaring (lid 1). -/
  | aanToonder
  /-- Op naam, maar hij kan zijn rechten pas uitoefenen als hij het bewijs inlevert (lid 4 en 5). -/
  | opNaamOpgeschort
  /-- Op naam, met alle rechten. -/
  | opNaam
  /-- De vennootschap kreeg het aandeel om niet; hij kan nog een vervangend aandeel vragen (lid 6 en 9). -/
  | vanVennootschapTerugTeVragen
  /-- Hij meldde zich op tijd en "heeft recht op een vervangend aandeel op naam", maar kreeg het nog niet (lid 9). -/
  | rechtOpVervangend
  /-- De vijf jaar zijn voorbij. -/
  | kwijt
  deriving DecidableEq, Repr

/-- Art. 2:82 lid 4: de dag vanaf wanneer een los toonderstuk van rechtswege op naam luidt. -/
@[artikel "2:82" 4]
def art2_82_opNaamSinds : Dag := Datum.nr ⟨2020, 1, 1⟩

/-- Art. 2:82 lid 6: de laatste dag om het bewijs in te leveren of in bewaring te geven. -/
@[artikel "2:82" 6]
def art2_82_uiterlijkInleveren : Dag := Datum.nr ⟨2020, 12, 31⟩

/-- Art. 2:82 lid 9: de laatste dag om een vervangend aandeel te vragen: vijf jaar na de verkrijging door de vennootschap. Gelezen als verkregen op de dag na de laatste inleverdag. -/
@[artikel "2:82" 9]
def art2_82_uiterlijkMelden : Dag := Kalender.jarenLater (art2_82_uiterlijkInleveren + 1) 5

/-- Art. 2:82 lid 4–6 en 9: de stand op een dag vanaf 1 januari 2020. Bewaring in 2020 voorkomt dat de vennootschap het aandeel
krijgt (lid 6), maar het luidt dan al op naam en de rechten rusten "tot na inlevering van het aandeelbewijs aan de
vennootschap" (lid 5). Bewaring op 1 januari 2020 zelf telt nog voor lid 4 ("die op 1 januari 2020 niet in bewaring zijn
gegeven").

Lid 6 noemt een bewijs dat "niet uiterlijk op 31 december 2020 in bewaring is gegeven …, dan wel na omzetting in een aandeel op
naam, niet uiterlijk op deze datum is ingeleverd". Gelezen als: een van beide is genoeg om het aandeel te houden. De andere
lezing: na omzetting op naam helpt alleen inleveren. Dan had de datum voor de bewaring geen zin, want alles wat op 1 januari 2020
los was, luidt sindsdien op naam (lid 4). -/
@[artikel "2:82" 4, artikel "2:82" 5, artikel "2:82" 6, artikel "2:82" 9]
def Toonderstuk.stand (t : Toonderstuk) (op : Dag) : Toonderstand :=
  let gebeurd := fun (dag : Option Dag) (uiterlijk : Dag) => dag.any fun d => decide (d ≤ op ∧ d ≤ uiterlijk)
  let behouden := gebeurd t.inBewaring art2_82_uiterlijkInleveren || gebeurd t.ingeleverd art2_82_uiterlijkInleveren
  if gebeurd t.inBewaring art2_82_opNaamSinds && t.inBewaring.any (fun d => t.opNaamGesteld.all (d < ·)) then .aanToonder
  else if behouden && gebeurd t.ingeleverd op then .opNaam
  else if behouden || op ≤ art2_82_uiterlijkInleveren then .opNaamOpgeschort
  else if gebeurd t.ingeleverd art2_82_uiterlijkMelden then
    if gebeurd t.vervangen op then .opNaam else .rechtOpVervangend
  else if op ≤ art2_82_uiterlijkMelden then .vanVennootschapTerugTeVragen else .kwijt

/-- **Wie nu nog een oud aandeelbewijs op zolder vindt, is te laat.** Tot en met 1 januari 2026 kon hij een vervangend aandeel vragen; vandaag is het aandeel definitief van de vennootschap. Wie zich op tijd meldde, houdt dat recht. -/
theorem art2_82_zolder : let oud : Toonderstuk := {}
    oud.stand (Datum.nr ⟨2020, 6, 1⟩) = .opNaamOpgeschort ∧ oud.stand (Datum.nr ⟨2020, 12, 31⟩) = .opNaamOpgeschort ∧ oud.stand (Datum.nr ⟨2021, 1, 1⟩) = .vanVennootschapTerugTeVragen ∧
    oud.stand (Datum.nr ⟨2026, 1, 1⟩) = .vanVennootschapTerugTeVragen ∧ oud.stand (Datum.nr ⟨2026, 1, 2⟩) = .kwijt ∧ oud.stand peildatum.nr = .kwijt ∧
    ({ ingeleverd := some (Datum.nr ⟨2026, 1, 1⟩) } : Toonderstuk).stand peildatum.nr = .rechtOpVervangend ∧
    ({ ingeleverd := some (Datum.nr ⟨2026, 1, 1⟩), vervangen := some (Datum.nr ⟨2026, 2, 1⟩) } : Toonderstuk).stand peildatum.nr = .opNaam ∧ ({ ingeleverd := some (Datum.nr ⟨2026, 1, 2⟩) } : Toonderstuk).stand peildatum.nr = .kwijt ∧
    ({ inBewaring := some (Datum.nr ⟨2019, 12, 31⟩) } : Toonderstuk).stand peildatum.nr = .aanToonder ∧ ({ inBewaring := some (Datum.nr ⟨2020, 1, 1⟩) } : Toonderstuk).stand peildatum.nr = .aanToonder ∧
    ({ inBewaring := some (Datum.nr ⟨2020, 1, 2⟩) } : Toonderstuk).stand peildatum.nr = .opNaamOpgeschort ∧
    ({ inBewaring := some (Datum.nr ⟨2021, 1, 1⟩) } : Toonderstuk).stand peildatum.nr = .kwijt ∧ ({ ingeleverd := some (Datum.nr ⟨2020, 6, 1⟩) } : Toonderstuk).stand (Datum.nr ⟨2020, 5, 31⟩) = .opNaamOpgeschort := by
  decide +kernel

/-- Art. 2:82 lid 1: een aandeel aan toonder kan nu nog worden uitgegeven: de statuten laten het toe en het is een verzamelbewijs dat in bewaring gaat. -/
@[artikel "2:82" 1]
def art2_82_lid1_magUitgeven (statutenLatenToe verzamelbewijs inBewaring : Bool) : Bool := statutenLatenToe && verzamelbewijs && inBewaring

/-- Art. 2:82 lid 2: de vennootschap moet een aandeel "op verzoek van een aandeelhouder" omwisselen van naam naar toonder of omgekeerd; naar toonder alleen als het is volgestort. -/
@[artikel "2:82" 2]
def art2_82_lid2_moetOmwisselen (verzocht beideSoorten statutenAnders naarToonder volgestort : Bool) : Bool :=
  verzocht && beideSoorten && !statutenAnders && (!naarToonder || volgestort)

/-- Art. 2:82 lid 2 en 2:85 lid 4: wat de aandeelhouder of lezer moet betalen als de vennootschap dit vraagt: "ten hoogste" de
kostprijs. Te veel vragen neemt de plicht niet weg. -/
@[artikel "2:82" 2, artikel "2:85" 4]
def hooguitKostprijs (gevraagd kostprijs : Nat) : Nat := min gevraagd kostprijs

/-- Art. 2:82 lid 3 en 10: wat de vennootschap moest doen: de losse toonderstukken uiterlijk 31 december 2019 bij statutenwijziging op naam stellen, dat in een landelijk dagblad bekendmaken "onder
vermelding van het bepaalde in lid 4 tot en met 9", en bij de eerstvolgende statutenwijziging de statuten aanpassen. -/
@[artikel "2:82" 3, artikel "2:82" 10]
def art2_82_lid3_voldaan (losseStukken : Bool) (statutenwijziging : Option Dag) (inDagblad vermeldtLid4Tot9 : Bool) (laterGewijzigd laterAangepast : Bool) : Bool :=
  (!losseStukken || (statutenwijziging.any (· < art2_82_opNaamSinds) && inDagblad && vermeldtLid4Tot9)) && (!laterGewijzigd || laterAangepast)

/-- Art. 2:82 lid 5: de houder kan de rechten uit een aandeel dat op naam is gesteld uitoefenen. Dat kan na inlevering van het
bewijs; werd hij door fusie of splitsing houder van een aandeel op naam, dan "volstaat" overleggen. -/
@[artikel "2:82" 5]
def art2_82_lid5_kanUitoefenen (doorFusieOfSplitsing overgelegd ingeleverd : Bool) : Bool :=
  ingeleverd || (doorFusieOfSplitsing && overgelegd)

/-- Art. 2:82 lid 6, laatste zin: de vennootschap mag een aandeel dat zij om niet kreeg weer vervreemden. Zij "houdt de aandelen
totdat de termijn als bedoeld in lid 9 is verlopen". -/
@[artikel "2:82" 6]
def art2_82_lid6_magVervreemden (op : Dag) : Bool := decide (art2_82_uiterlijkMelden < op)

/-- **Tonen is genoeg na een fusie, anders moet het papier worden ingeleverd.** Een te hoge prijs ontslaat de nv niet van het omwisselen: de aandeelhouder betaalt de kostprijs. De weesaandelen kon
de nv pas vanaf 2 januari 2026 verkopen. -/
theorem art2_82_lid2_teDuur : art2_82_lid2_moetOmwisselen true true false false false = true ∧ hooguitKostprijs 6 5 = 5 ∧ hooguitKostprijs 0 5 = 0 ∧
    art2_82_lid2_moetOmwisselen false true false false false = false ∧ art2_82_lid2_moetOmwisselen true true false true false = false ∧
    art2_82_lid2_moetOmwisselen true true false true true = true ∧ art2_82_lid2_moetOmwisselen true true true true true = false ∧
    art2_82_lid2_moetOmwisselen true false false true true = false ∧ art2_82_lid5_kanUitoefenen false true false = false ∧
    art2_82_lid5_kanUitoefenen true true false = true ∧ art2_82_lid5_kanUitoefenen true false false = false ∧ art2_82_lid5_kanUitoefenen false false true = true ∧
    art2_82_lid6_magVervreemden (Datum.nr ⟨2026, 1, 1⟩) = false ∧ art2_82_lid6_magVervreemden (Datum.nr ⟨2026, 1, 2⟩) = true := by decide +kernel

/-- Art. 2:82 lid 6 en 8: kreeg de vennootschap zo alle aandelen, dan gaat er een over op de gezamenlijke bestuurders. Uitkomst: (aandelen van de vennootschap, aandelen van de bestuurders); zo
staan zij ook als aandeelhouder in het register. -/
@[artikel "2:82" 6, artikel "2:82" 8]
def art2_82_lid8_naVerkrijging (geplaatst eigen omNiet : Nat) : Nat × Nat :=
  if 0 < omNiet ∧ geplaatst ≤ eigen + omNiet then (eigen + omNiet - 1, 1) else (eigen + omNiet, 0)

/-- Art. 2:82 lid 8, laatste zin: wat iedere bestuurder hoofdelijk aan de vennootschap betaalt: de waarde op het tijdstip van de
overgang, met de wettelijke rente vanaf dat tijdstip. `voet`: de rentevoet per dag (art. 6:120). -/
@[artikel "2:82" 8]
def art2_82_lid8_betalen (voet : Dag → Nat) (waarde : Nat) (overgang betaaldOp : Dag) : Nat :=
  waarde + art6_119_rente voet waarde overgang betaaldOp

/-- **Een vennootschap kan nooit al haar aandelen zelf hebben**: komt niemand zich melden, dan krijgen de bestuurders er een, zodat een ander dan de nv een aandeel heeft, zoals art. 2:64 wil. Zij
betalen het met rente, en de nv kan elk van hen voor het hele bedrag aanspreken. -/
theorem art2_82_lid8_een : let v := art2_82_lid8_naVerkrijging 100 0 100
    v = (99, 1) ∧ art2_82_lid8_naVerkrijging 100 0 99 = (99, 0) ∧ art2_82_lid8_naVerkrijging 100 99 1 = (99, 1) ∧ art2_82_lid8_naVerkrijging 100 100 0 = (100, 0) ∧
    art2_64_nv ⟨true, true, true, true, decide (0 < v.2), true⟩ = true ∧ art2_64_nv ⟨true, true, true, true, decide (0 < (100, 0).2), true⟩ = false ∧
    art2_82_lid8_betalen (fun _ => 400) 10000 (Datum.nr ⟨2021, 1, 1⟩) (Datum.nr ⟨2021, 1, 1⟩) = 10000 ∧
    art2_82_lid8_betalen (fun _ => 400) 10000 (Datum.nr ⟨2021, 1, 1⟩) (Datum.nr ⟨2022, 1, 1⟩) = 10400 ∧
    VerdelingAansprakelijkheid.hoofdelijk.teVorderen 10400 3 = (10400, 1) ∧
    art2_82_lid1_magUitgeven true false true = false ∧ art2_82_lid1_magUitgeven true true false = false ∧ art2_82_lid1_magUitgeven false true true = false ∧ art2_82_lid1_magUitgeven true true true = true ∧
    art2_82_lid3_voldaan true (some art2_82_opNaamSinds) true true false false = false ∧ art2_82_lid3_voldaan true (some (art2_82_opNaamSinds - 1)) true true false false = true ∧
    art2_82_lid3_voldaan true (some 0) false true false false = false ∧ art2_82_lid3_voldaan true (some 0) true false false false = false ∧
    art2_82_lid3_voldaan false none false false true false = false ∧ art2_82_lid3_voldaan false none false false true true = true := by decide +kernel

/-! ## Het register (art. 2:85) -/

/-- Een vruchtgebruik of pandrecht in het register (art. 2:85 lid 1, tweede zin). -/
@[artikel "2:85" 1]
structure Beperktrechtvermelding where
  naamEnAdres : Bool := true
  datumVerkrijging : Bool := true
  datumErkenningOfBetekening : Bool := true
  /-- Welke rechten hij heeft "overeenkomstig de leden 2 en 4 van de artikelen 88 en 89": stem en certificaatrechten. -/
  toekomendeRechten : Bool := true
  deriving DecidableEq, Repr

/-- Een inschrijving in het register van aandeelhouders. -/
@[artikel "2:85" 1, artikel "2:85" 2]
structure Registerregel where
  naamEnAdres : Bool := true
  datumVerkrijging : Bool := true
  datumErkenningOfBetekening : Bool := true
  gestortBedrag : Bool := true
  /-- Voor elk vruchtgebruik of pandrecht op het aandeel wat er is vermeld; `none`: het staat er niet in. -/
  beperkteRechten : List (Option Beperktrechtvermelding) := []
  /-- Een verleend ontslag van aansprakelijkheid (art. 2:90) is aangetekend; `none`: er is er geen. -/
  ontslagAangetekend : Option Bool := none
  deriving DecidableEq, Repr

/-- Art. 2:85 lid 1 en 2: het register is op dit punt volledig. -/
@[artikel "2:85" 1, artikel "2:85" 2]
def Registerregel.volledig (r : Registerregel) : Bool :=
  r.naamEnAdres && r.datumVerkrijging && r.datumErkenningOfBetekening && r.gestortBedrag && r.ontslagAangetekend.getD true &&
    r.beperkteRechten.all fun b => b.any fun v => v.naamEnAdres && v.datumVerkrijging && v.datumErkenningOfBetekening && v.toekomendeRechten

/-- Wie het register wil zien. -/
@[artikel "2:85" 3, artikel "2:85" 4]
inductive Registerlezer where
  | aandeelhouder
  /-- `metCertificaatrechten`: hij heeft de rechten van lid 4 van art. 2:88 of 2:89. -/
  | vruchtgebruikerOfPandhouder (metCertificaatrechten : Bool)
  | buitenstaander
  deriving DecidableEq, Repr

/-- Art. 2:85 lid 4: hij mag het inzien. `nietVolgestort`: de gegevens over niet volgestorte aandelen; die zijn openbaar. `buitenlandsDeel`: het deel dat elders wordt gehouden wegens de wet of
beursregels daar. -/
@[artikel "2:85" 4]
def Registerlezer.magInzien (l : Registerlezer) (nietVolgestort buitenlandsDeel : Bool) : Bool :=
  nietVolgestort || (!buitenlandsDeel && match l with
    | .aandeelhouder => true
    | .vruchtgebruikerOfPandhouder c => c
    | .buitenstaander => false)

/-- Art. 2:85 lid 3: hij krijgt op verzoek gratis een uittreksel over zijn eigen recht. -/
@[artikel "2:85" 3]
def Registerlezer.uittreksel : Registerlezer → Bool
  | .buitenstaander => false
  | _ => true

/-- Art. 2:85 lid 3: het uittreksel is goed: "om niet", en rust er een vruchtgebruik of pandrecht op het aandeel, dan staat erin
aan wie de rechten van lid 2 en 4 van art. 2:88 en 2:89 toekomen. -/
@[artikel "2:85" 3]
def art2_85_lid3_uittrekselGoed (prijs : Nat) (beperktRecht vermeldtRechthebbende : Bool) : Bool :=
  prijs == 0 && (!beperktRecht || vermeldtRechthebbende)

/-- **Het uittreksel is gratis, een afschrift van de openbare gegevens hooguit tegen kostprijs.** Is het aandeel verpand, dan zegt het uittreksel wie er stemt. -/
theorem art2_85_uittreksel : art2_85_lid3_uittrekselGoed 0 false false = true ∧ art2_85_lid3_uittrekselGoed 1 false false = false ∧
    art2_85_lid3_uittrekselGoed 0 true false = false ∧ art2_85_lid3_uittrekselGoed 0 true true = true ∧ hooguitKostprijs 10 4 = 4 := by decide

/-- **Schuldeisers kunnen zien wie er nog moet storten, maar niet wie de andere aandeelhouders zijn.** Een pandhouder zonder certificaatrechten krijgt een uittreksel over zijn eigen pand en geen
inzage in de rest. -/
theorem art2_85_inzage (l : Registerlezer) (b : Bool) : l.magInzien true b = true ∧ Registerlezer.buitenstaander.magInzien false b = false ∧
    (Registerlezer.vruchtgebruikerOfPandhouder false).magInzien false false = false ∧ (Registerlezer.vruchtgebruikerOfPandhouder true).magInzien false false = true ∧
    Registerlezer.aandeelhouder.magInzien false false = true ∧ Registerlezer.aandeelhouder.magInzien false true = false ∧
    (Registerlezer.vruchtgebruikerOfPandhouder false).uittreksel = true ∧ Registerlezer.buitenstaander.uittreksel = false := by
  refine ⟨by simp [Registerlezer.magInzien], by cases b <;> decide, ?_⟩; decide

/-- **In het register mag niets ontbreken**: elk van de gegevens is nodig, en een pandrecht dat er niet of maar half in staat, maakt het onvolledig. -/
theorem art2_85_volledig : Registerregel.volledig {} = true ∧ Registerregel.volledig { naamEnAdres := false } = false ∧
    Registerregel.volledig { datumVerkrijging := false } = false ∧ Registerregel.volledig { datumErkenningOfBetekening := false } = false ∧
    Registerregel.volledig { gestortBedrag := false } = false ∧ Registerregel.volledig { ontslagAangetekend := some false } = false ∧
    Registerregel.volledig { ontslagAangetekend := some true, beperkteRechten := [some {}, some {}] } = true ∧
    Registerregel.volledig { beperkteRechten := [some {}, none] } = false ∧
    Registerregel.volledig { beperkteRechten := [some { naamEnAdres := false }] } = false ∧
    Registerregel.volledig { beperkteRechten := [some { datumVerkrijging := false }] } = false ∧
    Registerregel.volledig { beperkteRechten := [some { datumErkenningOfBetekening := false }] } = false ∧
    Registerregel.volledig { beperkteRechten := [some { toekomendeRechten := false }] } = false := by decide

/-! ## Uitgifte en levering (art. 2:86–2:86c) -/

/-- Het stuk waarop de vennootschap de erkenning zet of dat haar wordt betekend. -/
@[artikel "2:86b" 1, artikel "2:86b" 3, artikel "2:86c" 2]
inductive Leveringsstuk where
  | akte
  /-- "een notarieel afschrift of uittreksel" -/
  | notarieelAfschrift
  /-- Een afschrift of uittreksel dat de vervreemder heeft gewaarmerkt. -/
  | doorVervreemderGewaarmerkt
  | gewoonAfschrift
  deriving DecidableEq, Repr

/-- Hoe de vennootschap een levering erkent, of hoe zij haar wordt betekend. -/
@[artikel "2:86a" 2, artikel "2:86b" 1, artikel "2:86b" 2, artikel "2:86b" 3, artikel "2:86c" 2, artikel "2:86c" 3]
inductive Erkenningswijze where
  /-- In de akte zelf. -/
  | inAkte
  /-- Op een overgelegd stuk. `gedagtekend`: met een gedagtekende verklaring erop. -/
  | opAfschrift (stuk : Leveringsstuk) (gedagtekend : Bool)
  | betekening (stuk : Leveringsstuk)
  /-- Uit eigen beweging, door inschrijving in het register. `alGevraagd`: erkenning was al verzocht of de akte was al betekend; `partijenBericht`: aanstonds een aangetekende brief aan partijen, met het verzoek alsnog een afschrift of uittreksel over te leggen. -/
  | eigenBeweging (kentHandeling alGevraagd partijenBericht : Bool)
  /-- Bij beursaandelen: een aantekening op het afgegeven aandeelbewijs, of een nieuw bewijs op naam van de verkrijger. -/
  | opAandeelbewijs
  deriving DecidableEq, Repr

/-- Art. 2:86a lid 2 en 2:86b: de erkenning of betekening is geldig bij een gewone nv. Bij erkenning uit eigen beweging telt de inschrijving; de brief is een plicht daarna (`plichtNagekomen`). -/
@[artikel "2:86a" 2, artikel "2:86b" 1, artikel "2:86b" 2, artikel "2:86b" 3]
def Erkenningswijze.geldig : Erkenningswijze → Bool
  | .inAkte => true
  | .opAfschrift s gedagtekend => s == .notarieelAfschrift && gedagtekend
  | .betekening s => s == .notarieelAfschrift
  | .eigenBeweging kent al _ => kent && !al
  | .opAandeelbewijs => false

/-- Art. 2:86c lid 2 en 3: de erkenning of betekening is geldig bij een beursvennootschap. Ook de akte zelf en een door de
vervreemder gewaarmerkt afschrift zijn goed. Bij niet volgestorte aandelen kan "de erkenning slechts geschieden wanneer de akte
een vaste dagtekening draagt"; voor betekening zegt de wet dat niet. -/
@[artikel "2:86c" 2, artikel "2:86c" 3]
def Erkenningswijze.geldigBeurs (e : Erkenningswijze) (volgestortOfVasteDag bewijsAfgegeven : Bool) : Bool := match e with
  | .inAkte => volgestortOfVasteDag
  | .opAfschrift s gedagtekend => volgestortOfVasteDag && s != .gewoonAfschrift && gedagtekend
  | .betekening s => s != .gewoonAfschrift
  | .eigenBeweging .. => false
  | .opAandeelbewijs => volgestortOfVasteDag && bewijsAfgegeven

/-- Wat er met het aandeel op naam gebeurt (art. 2:86 lid 1 en 2:86c). -/
@[artikel "2:86" 1, artikel "2:86c" 1, artikel "2:86c" 4]
inductive Aandeelhandeling where
  /-- Levering van het aandeel, of van een beperkt recht zoals vruchtgebruik. -/
  | levering
  | uitgifte (bijOprichting : Bool)
  /-- Vestiging van een pandrecht. -/
  | verpanding
  deriving DecidableEq, Repr

/-- Hoe een aandeel op naam, of een beperkt recht daarop, van hand verandert. -/
@[artikel "2:86" 1, artikel "2:86c" 1, artikel "2:86c" 2]
structure Aandelenlevering where
  handeling : Aandeelhandeling := .levering
  notering : Notering := .geen
  /-- Op goede gronden is te verwachten dat de aandelen spoedig worden genoteerd. -/
  spoedigGenoteerd : Bool := false
  bestemdeAkte : Bool := true
  /-- Verleden voor een in Nederland gevestigde notaris, met de betrokkenen als partij. -/
  notarieel : Bool := false
  /-- Een geregistreerde onderhandse akte (voor stil pand, art. 3:239 lid 1). -/
  geregistreerd : Bool := false
  vennootschapPartij : Bool := false
  /-- Hoe de vennootschap de levering erkende of hoe zij haar is betekend; `none`: nog niet. -/
  erkenning : Option Erkenningswijze := none
  nietVolgestort : Bool := false
  vasteDagtekening : Bool := false
  /-- Er is een aandeelbewijs uitgegeven en de statuten vragen afgifte daarvan (art. 2:86c lid 3). -/
  statutenVragenBewijs : Bool := false
  /-- Het bewijs is "verloren, ontvreemd of vernietigd". -/
  bewijsWeg : Bool := false
  /-- Het kan "volgens de statuten … worden vervangen". -/
  bewijsVervangbaar : Bool := false
  bewijsAfgegeven : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:86c lid 1: de lichtere vorm geldt: een beursvennootschap in ruime zin, of een die dat spoedig wordt. -/
@[artikel "2:86c" 1]
def Aandelenlevering.beursvorm (l : Aandelenlevering) : Bool := l.notering.ruim || l.spoedigGenoteerd

/-- Art. 2:86a lid 1 en 2:86c lid 2: de vennootschap was partij, of de levering is geldig erkend of betekend. -/
@[artikel "2:86a" 1, artikel "2:86c" 2]
def Aandelenlevering.bekendBijVennootschap (l : Aandelenlevering) : Bool :=
  l.vennootschapPartij || l.erkenning.any fun e =>
    if l.beursvorm then e.geldigBeurs (!l.nietVolgestort || l.vasteDagtekening) l.bewijsAfgegeven else e.geldig

/-- Art. 2:86c lid 3: afgifte van het aandeelbewijs is nodig. Dat vervalt alleen als het weg is én "niet volgens de statuten kan
worden vervangen". -/
@[artikel "2:86c" 3]
def Aandelenlevering.bewijsNodig (l : Aandelenlevering) : Bool :=
  l.statutenVragenBewijs && !(l.bewijsWeg && !l.bewijsVervangbaar)

/-- Art. 2:86c lid 4 en 3:239 lid 1: een pandrecht op beursaandelen kan stil worden gevestigd: bij authentieke of geregistreerde
onderhandse akte, "zonder erkenning door of betekening aan de vennootschap". Meer neemt lid 4 niet weg. Vragen de statuten
afgifte van het aandeelbewijs (lid 3), dan geldt dat ook hier: "de levering" is volgens lid 1 en 2 ook die van een beperkt recht.
De andere lezing: lid 3 vraagt afgifte "bovendien", naast de erkenning, en vervalt met haar. -/
@[artikel "2:86c" 4]
def Aandelenlevering.stilPand (l : Aandelenlevering) : Bool :=
  l.beursvorm && l.handeling == .verpanding && l.bestemdeAkte && (l.notarieel || l.geregistreerd) &&
    (!l.bewijsNodig || l.bewijsAfgegeven)

/-- Art. 2:86 lid 1 en 2:86c lid 2–4: aan de vorm van uitgifte of levering is voldaan. Art. 2:86 lid 1 zondert beursaandelen uit
en art. 2:86c regelt alleen hun levering, dus voor hun uitgifte geldt geen vorm. Bij de oprichting is er geen aparte akte nodig. -/
@[artikel "2:86" 1, artikel "2:86c" 2, artikel "2:86c" 3, artikel "2:86c" 4]
def Aandelenlevering.vormGoed (l : Aandelenlevering) : Bool :=
  match l.handeling with
  | .uitgifte bijOprichting => bijOprichting || l.beursvorm || (l.bestemdeAkte && l.notarieel)
  | _ =>
    if l.beursvorm then l.stilPand || (l.bestemdeAkte && l.bekendBijVennootschap && (!l.bewijsNodig || l.bewijsAfgegeven))
    else l.bestemdeAkte && l.notarieel

/-- Art. 2:86a lid 1: de verkrijger kan de rechten uit het aandeel uitoefenen: na erkenning, betekening of inschrijving, of als de vennootschap zelf partij was. De levering zelf werkt al eerder. Voor
uitgifte geldt dit niet: het lid gaat over "de levering". -/
@[artikel "2:86a" 1]
def Aandelenlevering.rechtenUitoefenen (l : Aandelenlevering) : Bool :=
  l.vormGoed && (match l.handeling with | .uitgifte _ => true | _ => l.bekendBijVennootschap)

/-- **Aandelen in een gewone nv verkoop je bij de notaris, beursaandelen niet.** Een briefje op de keukentafel levert niets op; bij een beursvennootschap is het genoeg als zij erkent. -/
theorem art2_86_notaris : let e : Option Erkenningswijze := some .inAkte
    Aandelenlevering.vormGoed {} = false ∧ Aandelenlevering.vormGoed { notarieel := true } = true ∧ Aandelenlevering.vormGoed { erkenning := e } = false ∧
    Aandelenlevering.vormGoed { notarieel := true, bestemdeAkte := false } = false ∧
    Aandelenlevering.vormGoed { notering := .vergelijkbaarBuitenEU, erkenning := e } = true ∧
    Aandelenlevering.vormGoed { spoedigGenoteerd := true, erkenning := e } = true ∧ Aandelenlevering.vormGoed { notering := .gereglementeerdeMarkt } = false ∧
    Aandelenlevering.vormGoed { notering := .gereglementeerdeMarkt, vennootschapPartij := true } = true ∧
    Aandelenlevering.vormGoed { notering := .gereglementeerdeMarkt, vennootschapPartij := true, bestemdeAkte := false } = false := by decide

/-- **Een beursvennootschap geeft nieuwe aandelen uit zonder akte van levering, een gewone nv niet.** Alleen wat bij de oprichting wordt geplaatst, staat al in de oprichtingsakte, en een oprichter kan
meteen stemmen. -/
theorem art2_86_uitgifte : Aandelenlevering.vormGoed { handeling := .uitgifte false } = false ∧
    Aandelenlevering.vormGoed { handeling := .uitgifte false, notarieel := true } = true ∧
    Aandelenlevering.vormGoed { handeling := .uitgifte false, notering := .gereglementeerdeMarkt, bestemdeAkte := false } = true ∧
    Aandelenlevering.vormGoed { handeling := .uitgifte true } = true ∧
    Aandelenlevering.vormGoed { handeling := .uitgifte true, spoedigGenoteerd := true } = true ∧
    Aandelenlevering.rechtenUitoefenen { handeling := .uitgifte true } = true ∧
    Aandelenlevering.rechtenUitoefenen { handeling := .uitgifte false } = false := by decide

/-- **Op de beurs is een door de verkoper gewaarmerkte kopie genoeg, bij een gewone nv alleen een notarieel stuk.** Zonder vaste datum op de akte kan de nv de levering van half betaalde aandelen niet
erkennen; een deurwaarder kan haar wel betekenen. -/
theorem art2_86c_erkenning : let l : Aandelenlevering := { notering := .gereglementeerdeMarkt }
    let kopie := Erkenningswijze.opAfschrift .doorVervreemderGewaarmerkt true
    ({ l with erkenning := some kopie } : Aandelenlevering).vormGoed = true ∧ kopie.geldig = false ∧
    ({ l with erkenning := some (.opAfschrift .akte true) } : Aandelenlevering).vormGoed = true ∧
    ({ l with erkenning := some (.opAfschrift .akte false) } : Aandelenlevering).vormGoed = false ∧
    ({ l with erkenning := some (.opAfschrift .gewoonAfschrift true) } : Aandelenlevering).vormGoed = false ∧
    ({ l with erkenning := some (.betekening .gewoonAfschrift) } : Aandelenlevering).vormGoed = false ∧
    ({ l with erkenning := some (.eigenBeweging true false true) } : Aandelenlevering).vormGoed = false ∧
    ({ l with nietVolgestort := true, erkenning := some .inAkte } : Aandelenlevering).vormGoed = false ∧
    ({ l with nietVolgestort := true, erkenning := some kopie } : Aandelenlevering).vormGoed = false ∧
    ({ l with nietVolgestort := true, vasteDagtekening := true, erkenning := some .inAkte } : Aandelenlevering).vormGoed = true ∧
    ({ l with nietVolgestort := true, erkenning := some (.betekening .akte) } : Aandelenlevering).vormGoed = true := by decide

/-- **Wie zijn aandeelbewijs kwijt is, hoeft het alleen niet af te geven als het ook niet te vervangen is.** Geeft hij het af, dan kan de nv op het bewijs zelf erkennen. -/
theorem art2_86c_bewijsKwijt : let l : Aandelenlevering := { notering := .gereglementeerdeMarkt, statutenVragenBewijs := true, erkenning := some .inAkte }
    l.vormGoed = false ∧ ({ l with bewijsAfgegeven := true } : Aandelenlevering).vormGoed = true ∧
    ({ l with bewijsWeg := true } : Aandelenlevering).vormGoed = true ∧
    ({ l with bewijsWeg := true, bewijsVervangbaar := true } : Aandelenlevering).vormGoed = false ∧
    ({ l with bewijsAfgegeven := true, erkenning := some .opAandeelbewijs } : Aandelenlevering).vormGoed = true ∧
    ({ l with statutenVragenBewijs := false, erkenning := some .opAandeelbewijs } : Aandelenlevering).vormGoed = false ∧
    ({ l with bewijsAfgegeven := true, nietVolgestort := true, erkenning := some .opAandeelbewijs } : Aandelenlevering).vormGoed = false := by decide

/-- **Na de notaris ben je eigenaar, maar stemmen kan pas als de vennootschap het weet.** Een gewone kopie opsturen is niet genoeg, en inschrijven uit eigen beweging kan niet meer als al om erkenning is
gevraagd. -/
theorem art2_86a_stemmen : let l : Aandelenlevering := { notarieel := true }
    let met := fun (e : Erkenningswijze) => ({ l with erkenning := some e } : Aandelenlevering).rechtenUitoefenen
    l.vormGoed = true ∧ l.rechtenUitoefenen = false ∧ met (.eigenBeweging true false true) = true ∧ met (.eigenBeweging true true true) = false ∧
    met .inAkte = true ∧ met (.betekening .notarieelAfschrift) = true ∧ met (.betekening .gewoonAfschrift) = false ∧
    met (.opAfschrift .gewoonAfschrift true) = false ∧ ({ l with vennootschapPartij := true } : Aandelenlevering).rechtenUitoefenen = true ∧
    ({ l with notarieel := false, erkenning := some .inAkte } : Aandelenlevering).rechtenUitoefenen = false := by decide

/-- De vaste gegevens in een akte van uitgifte of levering (art. 2:86 lid 2 onder a, d en e). -/
@[artikel "2:86" 2]
inductive Aktegegeven where
  /-- a: de titel, en hoe het aandeel is verkregen. -/ | titelEnVerkrijging
  /-- d -/ | aantalEnSoort
  /-- e: naam, woonplaats en adres van de vennootschap. -/ | vennootschap
  deriving DecidableEq, Repr

/-- Art. 2:86 lid 2: de akte is volledig, ook over ieder die partij is (onder b en c). -/
@[artikel "2:86" 2]
def art2_86_lid2_volledig (partijen : List Aktepersoon) (vermeld : List Aktegegeven) : Bool :=
  [Aktegegeven.titelEnVerkrijging, .aantalEnSoort, .vennootschap].all vermeld.contains && partijen.all (·.volledig)

/-- Art. 2:86a lid 2, tweede zin: de vennootschap berichtte partijen, voor zover dat moest. -/
@[artikel "2:86a" 2]
def Erkenningswijze.plichtNagekomen : Erkenningswijze → Bool
  | .eigenBeweging _ _ bericht => bericht
  | _ => true

/-- Art. 2:86a lid 2, laatste zin: na ontvangst van het afschrift zet de vennootschap een aantekening op het stuk, en "als datum
van erkenning wordt de dag van de inschrijving vermeld". Uitkomst: die datum; `none`: er is nog geen stuk. -/
@[artikel "2:86a" 2]
def art2_86a_lid2_erkenningsdatum (ingeschreven : Dag) (stukOntvangen : Option Dag) : Option Dag := stukOntvangen.map fun _ => ingeschreven

/-- Art. 2:86a lid 3: een levering die niet in het register is verwerkt, kan aan deze persoon worden tegengeworpen: niet aan de vennootschap, en niet aan een ander die "te goeder trouw de in het
aandeelhoudersregister ingeschreven persoon als aandeelhouder" of beperkt gerechtigde beschouwde (`gingUitVanRegister`). -/
@[artikel "2:86a" 3]
def art2_86a_lid3_tegenwerpelijk (inRegisterVerwerkt isVennootschap gingUitVanRegister : Bool) (w : Wetenschap) : Bool :=
  inRegisterVerwerkt || (!isVennootschap && !(gingUitVanRegister && w.teGoederTrouw))

/-- **Wie het register niet laat bijwerken, kan zijn aandelen niet laten gelden tegen wie het register vertrouwde.** Wie nooit van de ingeschrevene is uitgegaan, wordt niet beschermd. Een gewone kopie
van de akte is niet genoeg om erkenning te krijgen, en bij erkenning uit eigen beweging telt de dag van inschrijven, niet die waarop het afschrift komt. -/
theorem art2_86b_kopie (b : Bool) (w : Wetenschap) (d : Dag) : (Erkenningswijze.opAfschrift .gewoonAfschrift true).geldig = false ∧ (Erkenningswijze.opAfschrift .notarieelAfschrift false).geldig = false ∧
    (Erkenningswijze.opAfschrift .notarieelAfschrift true).geldig = true ∧ (Erkenningswijze.betekening .akte).geldig = false ∧ (Erkenningswijze.betekening .notarieelAfschrift).geldig = true ∧
    (Erkenningswijze.eigenBeweging true false b).geldig = true ∧ (Erkenningswijze.eigenBeweging true true b).geldig = false ∧ (Erkenningswijze.eigenBeweging false false b).geldig = false ∧
    Erkenningswijze.opAandeelbewijs.geldig = false ∧
    Erkenningswijze.inAkte.geldig = true ∧ (Erkenningswijze.eigenBeweging true false false).plichtNagekomen = false ∧ (Erkenningswijze.betekening .akte).plichtNagekomen = true ∧
    art2_86a_lid2_erkenningsdatum d (some (d + 9)) = some d ∧ art2_86a_lid2_erkenningsdatum d none = none ∧
    art2_86a_lid3_tegenwerpelijk false true b w = false ∧ art2_86a_lid3_tegenwerpelijk false false true {} = false ∧ art2_86a_lid3_tegenwerpelijk false false false {} = true ∧
    art2_86a_lid3_tegenwerpelijk false false true { kende := true } = true ∧ art2_86a_lid3_tegenwerpelijk true true true w = true := by
  simp [Erkenningswijze.geldig, Erkenningswijze.plichtNagekomen, art2_86a_lid2_erkenningsdatum, art2_86a_lid3_tegenwerpelijk, Wetenschap.teGoederTrouw]

/-- **Vergeet de akte een geboortedatum van een partij, dan is zij onvolledig; een bv heeft er geen.** Van een bv hoort wel de rechtsvorm erin. -/
theorem art2_86_lid2_geboortedatum : let alles : List Aktegegeven := [.titelEnVerkrijging, .aantalEnSoort, .vennootschap]
    let zonder : List Personalia := [.naam, .voornamen, .geboorteplaats, .rechtsvorm, .woonplaats, .adres]
    art2_86_lid2_volledig [{}, { rechtspersoon := true }] alles = true ∧ art2_86_lid2_volledig [{}, { vermeld := zonder }] alles = false ∧
    art2_86_lid2_volledig [{ rechtspersoon := true, vermeld := zonder }] alles = true ∧
    art2_86_lid2_volledig [{ rechtspersoon := true, vermeld := [.naam, .woonplaats, .adres] }] alles = false ∧
    art2_86_lid2_volledig [{}] [.aantalEnSoort, .vennootschap] = false ∧ art2_86_lid2_volledig [{}] [.titelEnVerkrijging, .vennootschap] = false ∧
    art2_86_lid2_volledig [{}] [.titelEnVerkrijging, .aantalEnSoort] = false := by decide

/-- Art. 2:86c lid 4 met art. 3:239 lid 3: de pandhouder met een stil pand mag het aan de vennootschap laten erkennen of betekenen wanneer dat bij een vordering mag: bij een tekortkoming, met goede
grond om die te vrezen, of op een ander afgesproken moment. -/
@[artikel "2:86c" 4]
def art2_86c_lid4_magOpenbaarMaken (l : Aandelenlevering) (tekortgeschoten goedeVrees : Bool) (afgesproken : Option Bool) : Bool :=
  l.stilPand && pandOpenbaarMaken tekortgeschoten goedeVrees true afgesproken

/-- **De bank kan beursaandelen in stilte in pand nemen; de nv merkt het pas als de lening misgaat.** Nodig is een notariële of geregistreerde akte. Tot de nv het weet, kan de bank geen rechten uit de
aandelen uitoefenen. Bij een gewone nv bestaat dat stille pand niet, en verkopen kan nooit in stilte. Eisen de statuten dat het aandeelbewijs bij de nv wordt afgegeven, dan lukt het ook niet stil. -/
theorem art2_86c_stilPand (t v : Bool) : let p : Aandelenlevering := { handeling := .verpanding, notering := .gereglementeerdeMarkt, geregistreerd := true }
    p.vormGoed = true ∧ p.rechtenUitoefenen = false ∧ ({ p with erkenning := some .inAkte } : Aandelenlevering).rechtenUitoefenen = true ∧
    ({ p with geregistreerd := false } : Aandelenlevering).vormGoed = false ∧ ({ p with geregistreerd := false, notarieel := true } : Aandelenlevering).vormGoed = true ∧
    ({ p with geregistreerd := false, erkenning := some .inAkte } : Aandelenlevering).vormGoed = true ∧
    ({ p with handeling := .levering } : Aandelenlevering).vormGoed = false ∧ ({ p with notering := .geen } : Aandelenlevering).vormGoed = false ∧
    ({ p with statutenVragenBewijs := true } : Aandelenlevering).vormGoed = false ∧
    ({ p with statutenVragenBewijs := true, bewijsAfgegeven := true } : Aandelenlevering).vormGoed = true ∧
    art2_86c_lid4_magOpenbaarMaken p false false none = false ∧ art2_86c_lid4_magOpenbaarMaken p true false none = true ∧
    art2_86c_lid4_magOpenbaarMaken p false false (some true) = true ∧
    art2_86c_lid4_magOpenbaarMaken { p with notering := .geen } t v (some true) = false := by cases t <;> cases v <;> decide

/-! ## Vorige houders, de enige houder en gelijke behandeling (art. 2:90–2:92 en 2:92b) -/

/-- Een ontslag van verdere aansprakelijkheid (art. 2:90 lid 1, tweede zin). -/
@[artikel "2:90" 1]
structure Vorigehouderontslag where
  /-- De dag waarop de authentieke akte is verleden of de onderhandse is geregistreerd. -/
  op : Dag
  /-- "Het bestuur … tezamen met de raad van commissarissen." -/
  doorBestuur : Bool := true
  doorRaad : Bool := true
  authentiekOfGeregistreerd : Bool := true
  deriving DecidableEq, Repr

/-- Art. 2:90 lid 1: een vorige houder van een niet volgestort aandeel moet deze storting nog betalen. Een geldig ontslag helpt niet voor stortingen "uitgeschreven binnen een jaar na de dag" van de
akte. Letterlijk gelezen: wat op die dag of eerder is uitgeschreven, valt wel onder het ontslag. -/
@[artikel "2:90" 1]
def art2_90_blijftAansprakelijk (ontslag : Option Vorigehouderontslag) (uitgeschreven : Dag) : Bool :=
  ontslag.all fun o => !(o.doorBestuur && o.doorRaad && o.authentiekOfGeregistreerd) ||
    decide (o.op < uitgeschreven ∧ uitgeschreven ≤ Kalender.jarenLater o.op 1)

/-- Art. 2:90 lid 2: wat de vorige houder die betaalde, op latere houders kan verhalen: hij krijgt het recht van de vennootschap. Uitkomst: (van de vennootschap nog te vorderen, van een latere houder te
vorderen door hem). -/
@[artikel "2:90" 2]
def art2_90_lid2_verhaal (schuld betaald : Nat) : Nat × Nat := (schuld - betaald, min schuld betaald)

/-- **Wie half betaalde aandelen verkoopt, is er niet vanaf.** Ook met een kwijting kan de nv nog een jaar bij hem terecht. Een kwijting van alleen het bestuur, of in een gewone brief, helpt niet. Wat hij
betaalt, kan hij bij de koper halen. -/
theorem art2_90_halfBetaald (s b : Nat) (h : b ≤ s) : let d := Datum.nr ⟨2026, 9, 1⟩; let later := Datum.nr ⟨2030, 1, 1⟩
    art2_90_blijftAansprakelijk none later = true ∧ art2_90_blijftAansprakelijk (some { op := d }) (Datum.nr ⟨2027, 9, 1⟩) = true ∧ art2_90_blijftAansprakelijk (some { op := d }) (Datum.nr ⟨2027, 9, 2⟩) = false ∧
    art2_90_blijftAansprakelijk (some { op := d }) (d + 1) = true ∧ art2_90_blijftAansprakelijk (some { op := d }) d = false ∧ art2_90_blijftAansprakelijk (some { op := d }) (d - 30) = false ∧
    art2_90_blijftAansprakelijk (some { op := d, doorRaad := false }) later = true ∧ art2_90_blijftAansprakelijk (some { op := d, doorBestuur := false }) later = true ∧
    art2_90_blijftAansprakelijk (some { op := d, authentiekOfGeregistreerd := false }) later = true ∧
    (art2_90_lid2_verhaal s b).1 + (art2_90_lid2_verhaal s b).2 = s ∧ (art2_90_lid2_verhaal s b).2 = b ∧
    (VerdelingAansprakelijkheid.hoofdelijk).teVorderen s 2 = (s, 1) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, rfl⟩ <;> simp only [art2_90_lid2_verhaal] <;> omega

/-- Wanneer de enige houder van alle toonderaandelen dat moet melden. -/
@[artikel "2:91a" 1, artikel "2:91a" 2]
inductive Enighouderfeit where
  /-- Lid 1: hij kreeg alle aandelen. -/
  | alleVerkregen
  /-- Lid 2: een derde kreeg er een of meer. -/
  | nietMeerAlle
  /-- Lid 2: hij overleed, of fuseerde of splitste en hield op te bestaan; de verkrijgers melden het. -/
  | overledenOfGefuseerd
  deriving DecidableEq, Repr

/-- Art. 2:91a lid 1 en 2: de kennisgeving aan de vennootschap is goed: schriftelijk, en binnen acht dagen, of binnen een maand na overlijden, fusie of splitsing. -/
@[artikel "2:91a" 1, artikel "2:91a" 2]
def Enighouderfeit.gemeld (f : Enighouderfeit) (op : Dag) (schriftelijk : Bool) (gemeld : Option Dag) : Bool :=
  schriftelijk && binnenTermijn op (if f == .overledenOfGefuseerd then .maanden 1 else .dagen 8) gemeld

/-- Iemand die aandelen heeft. -/
@[artikel "2:91a" 3, artikel "2:91a" 4]
structure Aandelenbezit where
  houder : Nat
  aandelen : Nat
  /-- De vennootschap zelf of een dochter. -/
  vennootschapOfDochter : Bool := false
  /-- Het nummer van de huwelijksgemeenschap of gemeenschap van geregistreerd partnerschap waar zij in vallen. -/
  gemeenschap : Option Nat := none
  deriving DecidableEq, Repr

/-- Art. 2:91a lid 4: aandelen van de vennootschap of haar dochters "worden … niet meegeteld". -/
@[artikel "2:91a" 4]
def meetellendBezit (bezit : List Aandelenbezit) : List Aandelenbezit :=
  bezit.filter fun b => !b.vennootschapOfDochter && decide (0 < b.aandelen)

/-- Art. 2:91a lid 3 en 4 en 2:137 lid 1: er is één aandeelhouder: aandelen van de vennootschap en haar dochters tellen niet mee, en partners met alle aandelen in hun gemeenschap gelden als een. -/
@[artikel "2:91a" 3, artikel "2:91a" 4, artikel "2:137" 1]
def eenAandeelhouder (bezit : List Aandelenbezit) : Bool :=
  match meetellendBezit bezit with
  | [] => false
  | b :: bs => bs.all (·.houder == b.houder) || (b.gemeenschap.isSome && bs.all (·.gemeenschap == b.gemeenschap))

/-- Art. 2:91a lid 1 en 3: wie moet melden dat er één houder is: de houder van alle aandelen aan toonder, en als zij in een gemeenschap vallen "ieder van de deelgenoten" (`deelgenoten`, per gemeenschap). Bij
aandelen op naam niemand: de vennootschap ziet het in haar register. -/
@[artikel "2:91a" 1, artikel "2:91a" 3]
def art2_91a_melders (bezit : List Aandelenbezit) (aanToonder : Bool) (deelgenoten : Nat → List Nat) : List Nat :=
  if !aanToonder || !eenAandeelhouder bezit then [] else match meetellendBezit bezit with
    | [] => []
    | b :: bs => match b.gemeenschap.filter fun g => bs.all (·.gemeenschap == some g) with
      | some g => deelgenoten g
      | none => [b.houder]

/-- **Vallen alle toonderaandelen in een huwelijksgemeenschap, dan moeten beide partners het melden**, ook als er maar één ze heeft gekocht. Een houder met privé-aandelen meldt het alleen zelf. -/
theorem art2_91a_beidePartners : let paar : Nat → List Nat := fun _ => [1, 2]
    art2_91a_melders [⟨1, 100, false, some 9⟩] true paar = [1, 2] ∧ art2_91a_melders [⟨1, 100, false, some 9⟩] false paar = [] ∧
    art2_91a_melders [⟨1, 100, false, none⟩, ⟨7, 10, true, none⟩] true paar = [1] ∧ art2_91a_melders [⟨1, 50, false, some 9⟩, ⟨1, 50, false, none⟩] true paar = [1] ∧
    art2_91a_melders [⟨1, 50, false, none⟩, ⟨3, 50, false, none⟩] true paar = [] := by decide

/-- **Een echtpaar met alle aandelen in de gemeenschap is samen één aandeelhouder**, een broer en zus niet. Wat de nv zelf nog in de kast heeft, telt niet. Na de laatste aankoop zijn er acht dagen
om het te melden, na een overlijden een maand. -/
theorem art2_91a_echtpaar : let d := Datum.nr ⟨2026, 9, 1⟩
    eenAandeelhouder [⟨1, 50, false, some 9⟩, ⟨2, 50, false, some 9⟩] = true ∧ eenAandeelhouder [⟨1, 50, false, none⟩, ⟨2, 50, false, none⟩] = false ∧
    eenAandeelhouder [⟨1, 90, false, none⟩, ⟨7, 10, true, none⟩] = true ∧ eenAandeelhouder [⟨7, 10, true, none⟩] = false ∧ eenAandeelhouder [⟨1, 50, false, some 9⟩, ⟨2, 50, false, some 8⟩] = false ∧
    eenAandeelhouder [⟨1, 90, false, none⟩, ⟨2, 0, false, none⟩] = true ∧
    Enighouderfeit.alleVerkregen.gemeld d true (some (d + 8)) = true ∧ Enighouderfeit.alleVerkregen.gemeld d false (some (d + 8)) = false ∧
    Enighouderfeit.nietMeerAlle.gemeld d true (some (d + 9)) = false ∧ Enighouderfeit.overledenOfGefuseerd.gemeld d true (some (d + 30)) = true ∧
      Enighouderfeit.overledenOfGefuseerd.gemeld d true (some (d + 31)) = false := by decide +kernel

/-- Art. 2:92 lid 1: hoeveel ieder krijgt of moet dragen van wat over de aandelen wordt verdeeld: "gelijke rechten en verplichtingen" naar het bedrag van de aandelen, als de statuten niet anders bepalen. `statutair`: de verdeelsleutel uit de
statuten. -/
@[artikel "2:92" 1]
def art2_92_verdeling (bedrag : Nat) (nominaal : List Nat) (statutair : Option (List Nat)) : List Nat := evenredig bedrag (statutair.getD nominaal)

/-- Art. 2:92 lid 2: de vennootschap mag deze houders verschillend behandelen: alleen als hun omstandigheden niet gelijk zijn. -/
@[artikel "2:92" 2]
def art2_92_lid2_verschilMag (gelijkeOmstandigheden : Bool) : Bool := !gelijkeOmstandigheden

/-- Art. 2:92 lid 3: aan aandelen hangt een bijzonder recht op zeggenschap: het staat in de statuten en hoort bij een bepaalde soort, of bij de bv (art. 2:201 lid 3) een bepaalde aanduiding. -/
@[artikel "2:92" 3]
def art2_92_lid3_bijzonderRecht (inStatuten bepaaldeSoort : Bool) : Bool := inStatuten && bepaaldeSoort

/-- **Gelijke aandelen, gelijk dividend.** Twee keer zoveel aandelen geeft twee keer zoveel, tenzij de statuten een andere sleutel geven. Een vriendje voorrang geven kan niet, en een voorrecht zonder
grondslag in de statuten bestaat niet. -/
theorem art2_92_gelijk : art2_92_verdeling 900 [100, 200] none = [300, 600] ∧ art2_92_verdeling 900 [100, 200] (some [2, 1]) = [600, 300] ∧ art2_92_lid2_verschilMag true = false ∧
    art2_92_lid3_bijzonderRecht false true = false ∧ art2_92_lid3_bijzonderRecht true false = false ∧ art2_92_lid3_bijzonderRecht true true = true := by decide

/-- Art. 2:92b: er mogen geen certificaten aan toonder meer komen, en zolang er nog een uitstaat, slapen de rechten van het aandeel. Uitkomst: (uitgifte van dit certificaat mag, rechten van het
aandeel uit te oefenen). -/
@[artikel "2:92b"]
def art2_92b_certificaat (aanToonder staatUit : Bool) : Bool × Bool := (!aanToonder, !(aanToonder && staatUit))

/-- **Achter een certificaat aan toonder kan niemand meer meestemmen**: niet de houder en ook niet het administratiekantoor met het aandeel. Een certificaat op naam verandert niets. -/
theorem art2_92b_toonder (s : Bool) : art2_92b_certificaat true true = (false, false) ∧ art2_92b_certificaat false s = (true, true) ∧ (art2_92b_certificaat true false).2 = true := by cases s <;> decide

/-- **De houder van een weesaandeel kan zich nog melden als de drie jaar van art. 2:98a lid 3 al voorbij zijn.** Daarom schakelt art. 2:82 lid 7 dat lid uit (`EigenBezit.naarBestuurders`), maar voor
de verkrijging om niet "als bedoeld in lid 5". Die verkrijging staat in lid 6; lid 5 gaat over het inleveren van het bewijs. -/
@[verkeerdeVerwijzing in "2:82" lid 7, staat "2:82" lid 5, bedoeld "2:82" lid 6]
theorem art2_82_lid7_verkeerdLid : Kalender.jarenLater (art2_82_uiterlijkInleveren + 1) 3 < art2_82_uiterlijkMelden ∧
    ({} : Toonderstuk).stand (Kalender.jarenLater (art2_82_uiterlijkInleveren + 1) 3 + 1) = .vanVennootschapTerugTeVragen := by decide +kernel

/-! ## Grenzen -/

/-- **Bij 94 procent van een groot bedrag telt de laatste euro.** -/
theorem art2_80_vierennegentig : Aandeelneming.koersToegestaan { nominaal := 10000, koers := 9500, beroepsmatigPlaatser := true, minderOvereengekomen := true, bedongenUitstel := 200 } 9400 = true ∧
    Aandeelneming.koersToegestaan { nominaal := 10000, koers := 9500, beroepsmatigPlaatser := true, minderOvereengekomen := true, bedongenUitstel := 200 } 9399 = false ∧
    Aandeelneming.direct { nominaal := 101, koers := 100, bedongenUitstel := 50, beroepsmatigPlaatser := true, minderOvereengekomen := true } = 95 ∧
    Aandeelneming.direct { nominaal := 100, koers := 100, bedongenUitstel := 75, beroepsmatigPlaatser := true, minderOvereengekomen := true } = 25 := by decide

/-- **Precies een maand voor de oprichting storten is niet "vroeger dan een maand".** Een dag eerder wel; dan telt de dag van oprichting. Kiest de nv de laatste stortingsdag zelf, dan mag dat. -/
theorem art2_80a_maand : let o := Datum.nr ⟨2026, 4, 1⟩
    let v (gestort : Datum) (g : Option Dag) : VreemdeStorting := { gestortOp := gestort.nr, oprichting := some o, gekozenDag := g, uiterlijk := o, notering := .gereglementeerdeMarkt, onverwijldToegelaten := true }
    (v ⟨2026, 3, 1⟩ none).koersdag = Datum.nr ⟨2026, 3, 1⟩ ∧ (v ⟨2026, 2, 28⟩ none).koersdag = o ∧ (v ⟨2026, 3, 1⟩ (some o)).koersdag = o := by decide +kernel

/-- **De dag van inleveren of bewaren telt zelf mee, maar alleen inleveren geeft de rechten terug.** Wie zijn bewijs op 31 december 2020 in bewaring gaf, is zijn aandeel niet kwijt; stemmen kan hij
pas als hij het inlevert, ook jaren later. Een aandeel dat al in 2019 op naam was gesteld, wordt door bewaring niet weer een toonderaandeel. -/
theorem art2_82_zelfdeDag : let l := Datum.nr ⟨2020, 12, 31⟩
    ({ ingeleverd := some l } : Toonderstuk).stand l = .opNaam ∧ ({ inBewaring := some l } : Toonderstuk).stand l = .opNaamOpgeschort ∧ ({ inBewaring := some l } : Toonderstuk).stand (l + 4000) = .opNaamOpgeschort ∧
    ({ inBewaring := some l, ingeleverd := some (l + 4000) } : Toonderstuk).stand (l + 4000) = .opNaam ∧
    ({ opNaamGesteld := some (l - 500), inBewaring := some (l - 400) } : Toonderstuk).stand l = .opNaamOpgeschort ∧
    ({ opNaamGesteld := some (l - 400), inBewaring := some (l - 500) } : Toonderstuk).stand l = .aanToonder ∧
    ({ opNaamGesteld := some (l - 400), inBewaring := some (l - 400) } : Toonderstuk).stand l = .opNaamOpgeschort ∧
    ({ inBewaring := some (Datum.nr ⟨2019, 12, 31⟩) } : Toonderstuk).stand (Datum.nr ⟨2019, 12, 31⟩) = .aanToonder ∧ art2_82_lid3_voldaan true none true true false false = false := by decide +kernel

/-- **Ook met één aandeel tel je mee, en een derde houder verbreekt het geheel.** -/
theorem art2_91a_derde : eenAandeelhouder [⟨1, 99, false, none⟩, ⟨2, 1, false, none⟩] = false ∧ eenAandeelhouder [⟨1, 98, false, none⟩, ⟨1, 1, false, none⟩, ⟨2, 1, false, none⟩] = false ∧
    eenAandeelhouder [⟨1, 98, false, some 9⟩, ⟨2, 1, false, some 9⟩, ⟨3, 1, false, none⟩] = false := by decide

end Wetgeving.BurgerlijkWetboek
