import Basis.Looptijd
import Basis.VerkeerdeVerwijzing
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.NvOprichting
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Goederen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Pand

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
  deriving DecidableEq, Repr

/-- Art. 2:80 lid 1: wat bij het nemen moet worden gestort: het nominale bedrag, min een uitstel van hooguit drie vierde daarvan, en alles wat boven het nominale bedrag is afgesproken. -/
@[artikel "2:80" 1]
def Aandeelneming.direct (a : Aandeelneming) : Nat := (a.nominaal - min a.bedongenUitstel (3 * a.nominaal / 4)) + (a.koers - a.nominaal)

/-- Art. 2:80 lid 1 en 2: het aandeel kan voor deze prijs worden genomen: niet onder het nominale bedrag, behalve door een beroepsmatige plaatser die ten minste 94 procent direct in geld stort. -/
@[artikel "2:80" 1, artikel "2:80" 2]
def Aandeelneming.koersToegestaan (a : Aandeelneming) (directInGeld : Nat) : Bool :=
  decide (a.nominaal ≤ a.koers) || (a.beroepsmatigPlaatser && decide (94 * a.nominaal ≤ 100 * directInGeld))

/-- **Een kwart van het nominale bedrag en het hele agio moeten er meteen zijn**, wat er ook is afgesproken. -/
theorem art2_80_kwart (n agio u : Nat) : let a : Aandeelneming := { nominaal := 4 * n, koers := 4 * n + agio, bedongenUitstel := u }
    n + agio ≤ a.direct ∧ (3 * n ≤ u → a.direct = n + agio) ∧ (u ≤ 3 * n → a.direct = 4 * n - u + agio) := by
  simp only [Aandeelneming.direct]; omega

/-- **Onder pari uitgeven kan niet, behalve aan een bank die de hele uitgifte overneemt en 94 procent betaalt.** -/
theorem art2_80_onderPari : let a : Aandeelneming := { nominaal := 100, koers := 95 }
    a.koersToegestaan 95 = false ∧ ({ a with beroepsmatigPlaatser := true } : Aandeelneming).koersToegestaan 94 = true ∧
    ({ a with beroepsmatigPlaatser := true } : Aandeelneming).koersToegestaan 93 = false ∧ ({ a with koers := 100 } : Aandeelneming).koersToegestaan 0 = true := by decide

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
  /-- `bijOprichting`: voor of bij de oprichting; `toegestaan`: door de akte van oprichting, of daarna door de nv. -/
  | vreemdGeld (toegestaan : Bool)
  /-- Een andere inbreng die is overeengekomen. `waardeerbaar`: naar economische maatstaven. -/
  | inNatura (overeengekomen waardeerbaar : Bool)
  /-- "Een recht op het verrichten van werk of diensten." -/
  | werkOfDiensten
  deriving DecidableEq, Repr

/-- Art. 2:80a lid 1 en 2 en 2:80b lid 1: deze storting kan. -/
@[artikel "2:80a" 1, artikel "2:80a" 2, artikel "2:80b" 1]
def Storting.toegestaan : Storting → Bool
  | .euro => true
  | .vreemdGeld t => t
  | .inNatura o w => o && w
  | .werkOfDiensten => false

/-- **Wie belooft een jaar voor de zaak te werken, heeft daarmee zijn aandelen niet betaald.** Dollars en een vrachtwagen kunnen wel, als dat is afgesproken. -/
theorem art2_80b_werk (s : Storting) : (s.toegestaan = true ↔ s = .euro ∨ s = .vreemdGeld true ∨ s = .inNatura true true) := by
  cases s with
  | vreemdGeld t => cases t <;> decide
  | inNatura o w => cases o <;> cases w <;> decide
  | _ => decide

/-- Een storting in vreemd geld. -/
@[artikel "2:80a" 3]
structure VreemdeStorting where
  gestortOp : Dag
  /-- De dag van oprichting; `none`: gestort na de oprichting. -/
  oprichting : Option Dag
  /-- De dag die de nv heeft gekozen, omdat de aandelen direct na de uitgifte naar de beurs gaan. -/
  gekozenDag : Option Dag := none
  /-- De laatste dag waarop moet worden gestort. -/
  uiterlijk : Dag
  notering : Notering := .geen
  /-- De handelsfaciliteit heeft een vergunning uit een andere lidstaat. -/
  vergunningLidstaat : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:80a lid 3: de dag waarvan de wisselkoers telt: de dag van storting, of die van de oprichting als meer dan een maand daarvoor is gestort. De nv kan bij een beursgang een dag kiezen
binnen twee maanden voor de laatste stortingsdag. De ruime kring van `Notering` geldt, maar een multilaterale handelsfaciliteit alleen met een vergunning uit een andere lidstaat. -/
@[artikel "2:80a" 3]
def VreemdeStorting.koersdag (v : VreemdeStorting) : Dag :=
  let gewoon := v.oprichting.elim v.gestortOp fun o => if Kalender.maandenLater v.gestortOp 1 < o then o else v.gestortOp
  let magKiezen := v.notering.ruim && (v.notering != .multilateraleHandelsfaciliteit || v.vergunningLidstaat)
  match v.gekozenDag with
  | some g => if magKiezen && decide (g ≤ v.uiterlijk ∧ v.uiterlijk ≤ Kalender.maandenLater g 2) then g else gewoon
  | none => gewoon

/-- Art. 2:80a lid 3: het bedrag in eurocent waarvoor aan de stortingsplicht is voldaan. `koers`: eurocenten voor honderd eenheden, per dag. -/
@[artikel "2:80a" 3]
def VreemdeStorting.voldaan (v : VreemdeStorting) (bedrag : Nat) (koers : Dag → Nat) : Nat := bedrag * koers v.koersdag / 100

/-- **Wie maanden te vroeg dollars stort, draagt zelf het koersrisico.** Bij een storting op 1 maart en een oprichting op 1 juni telt de koers van 1 juni; ligt er precies een maand tussen, dan
die van de storting. Een vrije keuze van de dag bestaat alleen bij een beursgang. -/
theorem art2_80a_dollars : let maart := Datum.nr ⟨2026, 3, 1⟩; let juni := Datum.nr ⟨2026, 6, 1⟩
    let v : VreemdeStorting := { gestortOp := maart, oprichting := some juni, uiterlijk := juni }
    let koers : Dag → Nat := fun d => if d < juni then 92 else 85
    v.voldaan 1000 koers = 850 ∧ ({ v with oprichting := some (Datum.nr ⟨2026, 4, 1⟩) } : VreemdeStorting).voldaan 1000 koers = 920 ∧ ({ v with oprichting := none } : VreemdeStorting).koersdag = maart ∧
    ({ v with gekozenDag := some (juni - 10) } : VreemdeStorting).koersdag = juni ∧ ({ v with gekozenDag := some (juni - 10), notering := .gereglementeerdeMarkt } : VreemdeStorting).koersdag = juni - 10 ∧
    ({ v with gekozenDag := some (Datum.nr ⟨2026, 3, 31⟩), notering := .gereglementeerdeMarkt } : VreemdeStorting).koersdag = juni ∧
    ({ v with gekozenDag := some (juni + 1), notering := .gereglementeerdeMarkt } : VreemdeStorting).koersdag = juni ∧
    ({ v with gekozenDag := some (Datum.nr ⟨2026, 4, 1⟩), notering := .gereglementeerdeMarkt } : VreemdeStorting).koersdag = Datum.nr ⟨2026, 4, 1⟩ ∧
    ({ v with gekozenDag := some (juni - 10), notering := .multilateraleHandelsfaciliteit } : VreemdeStorting).koersdag = juni ∧
    ({ v with gekozenDag := some (juni - 10), notering := .multilateraleHandelsfaciliteit, vergunningLidstaat := true } : VreemdeStorting).koersdag = juni - 10 := by decide +kernel

/-- Art. 2:80b lid 2: de inbreng in natura is verschuldigd vanaf het nemen van het aandeel, of vanaf de dag waartegen een bijstorting is uitgeschreven of waarop zij is afgesproken. `onverwijld`:
zij is daarna zonder uitstel gedaan (oordeel). -/
@[artikel "2:80b" 2]
def art2_80b_lid2_opTijd (genomen : Dag) (bijstortingTegen : Option Dag) (ingebracht : Dag) (onverwijld : Bool) : Bool := decide (ingebracht = bijstortingTegen.getD genomen) || onverwijld

/-- Art. 2:81: deze verplichting kan aan een aandeelhouder worden opgelegd. Boven het nominale bedrag van zijn aandeel kan niets tegen zijn wil, ook niet door de statuten te wijzigen. -/
@[artikel "2:81"]
def art2_81_kanOpleggen (nominaal alGestort extra : Nat) (ingestemd : Bool) : Bool := decide (alGestort + extra ≤ nominaal) || ingestemd

/-- **Een meerderheid kan de minderheid geen geld laten bijleggen.** Volstorten tot het nominale bedrag kan wel worden gevraagd. -/
theorem art2_81_bijleggen (n x : Nat) (h : 0 < x) : art2_81_kanOpleggen n n x false = false ∧ art2_81_kanOpleggen n n x true = true ∧ art2_81_kanOpleggen (n + x) n x false = true := by
  simp [art2_81_kanOpleggen]; omega

/-- **Een vrachtwagen die in de statuten als inbreng staat, moet na het nemen van het aandeel direct komen**, of op de afgesproken latere dag. -/
theorem art2_80b_vrachtwagen (d : Dag) : art2_80b_lid2_opTijd d none d false = true ∧ art2_80b_lid2_opTijd d (some (d + 30)) (d + 30) false = true ∧ art2_80b_lid2_opTijd d none (d + 30) false = false ∧
    art2_80b_lid2_opTijd d none (d + 1) true = true := by simp [art2_80b_lid2_opTijd]

/-- Art. 2:83: de nv mag tegen deze latere verkrijger bewijzen dat het aandeel niet is volgestort. `verklaringOpBewijs`: bij een aandeel op naam staat op het aandeelbewijs dat is gestort; `aanToonder`:
dan is die verklaring niet nodig. -/
@[artikel "2:83"]
def art2_83_magBewijzen (w : Wetenschap) (aanToonder verklaringOpBewijs : Bool) : Bool := !(w.teGoederTrouw && (aanToonder || verklaringOpBewijs))

/-- **Staat er "volgestort" op het papier, dan mag een eerlijke koper daarop vertrouwen.** Wie twijfelde, kan een aanslag krijgen. Zonder verklaring op een aandeel op naam moet hij het zelf
navragen. -/
theorem art2_83_koper (v : Bool) : art2_83_magBewijzen {} true v = false ∧ art2_83_magBewijzen {} false true = false ∧ art2_83_magBewijzen {} false false = true ∧
    art2_83_magBewijzen { redenTotTwijfel := true } true v = true := by cases v <;> decide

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
@[artikel "2:82" 1, artikel "2:82" 4, artikel "2:82" 5, artikel "2:82" 6, artikel "2:82" 9]
structure Toonderstuk where
  /-- De dag waarop het in bewaring kwam bij het centraal instituut of een intermediair. -/
  inBewaring : Option Dag := none
  /-- De dag waarop het bij de vennootschap is ingeleverd. -/
  ingeleverd : Option Dag := none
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

/-- Art. 2:82 lid 4–6 en 9: de stand op een dag vanaf 1 januari 2020. -/
@[artikel "2:82" 4, artikel "2:82" 5, artikel "2:82" 6, artikel "2:82" 9]
def Toonderstuk.stand (t : Toonderstuk) (op : Dag) : Toonderstand :=
  if t.inBewaring.any fun d => decide (d ≤ op ∧ d < art2_82_opNaamSinds) then .aanToonder
  else if (t.ingeleverd.any fun d => decide (d ≤ op ∧ d ≤ art2_82_uiterlijkMelden)) || t.inBewaring.any fun d => decide (d ≤ op ∧ d ≤ art2_82_uiterlijkInleveren) then .opNaam
  else if op ≤ art2_82_uiterlijkInleveren then .opNaamOpgeschort
  else if op ≤ art2_82_uiterlijkMelden then .vanVennootschapTerugTeVragen else .kwijt

/-- **Wie nu nog een oud aandeelbewijs op zolder vindt, is te laat.** Tot 1 januari 2026 kon hij een vervangend aandeel vragen; vandaag is het aandeel definitief van de vennootschap. -/
theorem art2_82_zolder : let oud : Toonderstuk := {}
    oud.stand (Datum.nr ⟨2020, 6, 1⟩) = .opNaamOpgeschort ∧ oud.stand (Datum.nr ⟨2020, 12, 31⟩) = .opNaamOpgeschort ∧ oud.stand (Datum.nr ⟨2021, 1, 1⟩) = .vanVennootschapTerugTeVragen ∧
    oud.stand (Datum.nr ⟨2026, 1, 1⟩) = .vanVennootschapTerugTeVragen ∧ oud.stand (Datum.nr ⟨2026, 1, 2⟩) = .kwijt ∧ oud.stand peildatum.nr = .kwijt ∧
    ({ ingeleverd := some (Datum.nr ⟨2026, 1, 1⟩) } : Toonderstuk).stand peildatum.nr = .opNaam ∧ ({ ingeleverd := some (Datum.nr ⟨2026, 1, 2⟩) } : Toonderstuk).stand peildatum.nr = .kwijt ∧
    ({ inBewaring := some (Datum.nr ⟨2019, 12, 31⟩) } : Toonderstuk).stand peildatum.nr = .aanToonder ∧ ({ inBewaring := some (Datum.nr ⟨2020, 1, 1⟩) } : Toonderstuk).stand peildatum.nr = .opNaam ∧
    ({ inBewaring := some (Datum.nr ⟨2021, 1, 1⟩) } : Toonderstuk).stand peildatum.nr = .kwijt ∧ ({ ingeleverd := some (Datum.nr ⟨2020, 6, 1⟩) } : Toonderstuk).stand (Datum.nr ⟨2020, 5, 31⟩) = .opNaamOpgeschort := by
  decide +kernel

/-- Art. 2:82 lid 1: een aandeel aan toonder kan nu nog worden uitgegeven: de statuten laten het toe en het is een verzamelbewijs dat in bewaring gaat. -/
@[artikel "2:82" 1]
def art2_82_lid1_magUitgeven (statutenLatenToe verzamelbewijs inBewaring : Bool) : Bool := statutenLatenToe && verzamelbewijs && inBewaring

/-- Art. 2:82 lid 2: de vennootschap moet een aandeel op verzoek omwisselen van naam naar toonder of omgekeerd, tegen hooguit de kostprijs; naar toonder alleen als het is volgestort. -/
@[artikel "2:82" 2]
def art2_82_lid2_moetOmwisselen (beideSoorten statutenAnders naarToonder volgestort : Bool) (gevraagdePrijs kostprijs : Nat) : Bool :=
  beideSoorten && !statutenAnders && (!naarToonder || volgestort) && decide (gevraagdePrijs ≤ kostprijs)

/-- Art. 2:82 lid 3 en 10: wat de vennootschap moest doen: de losse toonderstukken uiterlijk 31 december 2019 bij statutenwijziging op naam stellen en dat in een landelijk dagblad bekendmaken, en
bij de eerstvolgende statutenwijziging daarna de statuten aanpassen. -/
@[artikel "2:82" 3, artikel "2:82" 10]
def art2_82_lid3_voldaan (losseStukken : Bool) (statutenwijziging : Option Dag) (inDagblad : Bool) (laterGewijzigd laterAangepast : Bool) : Bool :=
  (!losseStukken || (statutenwijziging.any (· < art2_82_opNaamSinds) && inDagblad)) && (!laterGewijzigd || laterAangepast)

/-- Art. 2:82 lid 7 en 8: kreeg de vennootschap zo alle aandelen, dan gaat er een over op de gezamenlijke bestuurders. De grens van art. 2:98a lid 3 (een tiende, na drie jaar) geldt voor deze
aandelen niet. Uitkomst: (aandelen van de vennootschap, aandelen van de bestuurders). -/
@[artikel "2:82" 7, artikel "2:82" 8]
def art2_82_lid8_naVerkrijging (geplaatst eigen omNiet : Nat) : Nat × Nat := if geplaatst ≤ eigen + omNiet then (eigen + omNiet - 1, 1) else (eigen + omNiet, 0)

/-- **Een vennootschap kan nooit al haar aandelen zelf hebben**: komt niemand zich melden, dan krijgen de bestuurders er een, zodat aan art. 2:64 is voldaan. -/
theorem art2_82_lid8_een : art2_82_lid8_naVerkrijging 100 0 100 = (99, 1) ∧ art2_82_lid8_naVerkrijging 100 0 99 = (99, 0) ∧ art2_64_nv ⟨true, true, true, true, true, true⟩ = true ∧
    art2_82_lid1_magUitgeven true false true = false ∧ art2_82_lid1_magUitgeven true true false = false ∧ art2_82_lid1_magUitgeven false true true = false ∧ art2_82_lid1_magUitgeven true true true = true ∧
    art2_82_lid2_moetOmwisselen true false true false 0 0 = false ∧ art2_82_lid2_moetOmwisselen true false false false 5 5 = true ∧ art2_82_lid2_moetOmwisselen true false false false 6 5 = false ∧
    art2_82_lid2_moetOmwisselen true true false true 0 5 = false ∧ art2_82_lid2_moetOmwisselen false false false true 0 5 = false ∧ art2_82_lid3_voldaan true (some art2_82_opNaamSinds) true false false = false ∧
    art2_82_lid3_voldaan true (some (art2_82_opNaamSinds - 1)) true false false = true ∧ art2_82_lid3_voldaan true (some 0) false false false = false ∧
    art2_82_lid3_voldaan false none false true false = false ∧ art2_82_lid3_voldaan false none false true true = true := by decide +kernel

/-! ## Het register (art. 2:85) -/

/-- Een inschrijving in het register van aandeelhouders. -/
@[artikel "2:85" 1, artikel "2:85" 2]
structure Registerregel where
  naamEnAdres : Bool := true
  datumVerkrijging : Bool := true
  datumErkenningOfBetekening : Bool := true
  gestortBedrag : Bool := true
  /-- Bij vruchtgebruik of pand: ook die rechthebbende, met data en wie het stemrecht en de rechten van een certificaathouder heeft. `none`: geen beperkt recht. -/
  beperktRechtVermeld : Option Bool := none
  /-- Een verleend ontslag van aansprakelijkheid (art. 2:90) is aangetekend; `none`: er is er geen. -/
  ontslagAangetekend : Option Bool := none
  deriving DecidableEq, Repr

/-- Art. 2:85 lid 1 en 2: het register is op dit punt volledig. -/
@[artikel "2:85" 1, artikel "2:85" 2]
def Registerregel.volledig (r : Registerregel) : Bool :=
  r.naamEnAdres && r.datumVerkrijging && r.datumErkenningOfBetekening && r.gestortBedrag && r.beperktRechtVermeld.getD true && r.ontslagAangetekend.getD true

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

/-- **Schuldeisers kunnen zien wie er nog moet storten, maar niet wie de andere aandeelhouders zijn.** Een pandhouder zonder certificaatrechten krijgt een uittreksel over zijn eigen pand en geen
inzage in de rest. -/
theorem art2_85_inzage (l : Registerlezer) (b : Bool) : l.magInzien true b = true ∧ Registerlezer.buitenstaander.magInzien false b = false ∧
    (Registerlezer.vruchtgebruikerOfPandhouder false).magInzien false false = false ∧ (Registerlezer.vruchtgebruikerOfPandhouder true).magInzien false false = true ∧
    Registerlezer.aandeelhouder.magInzien false false = true ∧ Registerlezer.aandeelhouder.magInzien false true = false ∧
    (Registerlezer.vruchtgebruikerOfPandhouder false).uittreksel = true ∧ Registerlezer.buitenstaander.uittreksel = false := by
  refine ⟨by simp [Registerlezer.magInzien], by cases b <;> decide, ?_⟩; decide

/-- **In het register mag niets ontbreken**: elk van de gegevens is nodig, en een pandrecht dat er niet in staat, maakt het onvolledig. -/
theorem art2_85_volledig (r : Registerregel) (h : r.volledig = true) : r.naamEnAdres = true ∧ r.datumVerkrijging = true ∧ r.datumErkenningOfBetekening = true ∧ r.gestortBedrag = true ∧
    r.beperktRechtVermeld ≠ some false ∧ r.ontslagAangetekend ≠ some false ∧ ({} : Registerregel).volledig = true := by
  obtain ⟨a, b, c, d, e, f⟩ := r
  simp only [Registerregel.volledig, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  refine ⟨h1, h2, h3, h4, ?_, ?_, rfl⟩ <;> intro hh <;> simp_all

/-! ## Uitgifte en levering (art. 2:86–2:86c) -/

/-- Hoe een aandeel op naam, of een beperkt recht daarop, van hand verandert. -/
@[artikel "2:86" 1, artikel "2:86c" 1, artikel "2:86c" 2]
structure Aandelenlevering where
  notering : Notering := .geen
  /-- Op goede gronden is te verwachten dat de aandelen spoedig worden genoteerd. -/
  spoedigGenoteerd : Bool := false
  /-- Uitgifte bij de oprichting: de akte van oprichting volstaat. -/
  bijOprichting : Bool := false
  bestemdeAkte : Bool := true
  /-- Verleden voor een in Nederland gevestigde notaris, met de betrokkenen als partij. -/
  notarieel : Bool := false
  vennootschapPartij : Bool := false
  /-- De vennootschap erkende de levering schriftelijk, of de akte is haar betekend. -/
  erkendOfBetekend : Bool := false
  /-- Een niet volgestort aandeel, waarvoor de akte een vaste dagtekening moet hebben om erkend te kunnen worden. -/
  nietVolgestort : Bool := false
  vasteDagtekening : Bool := false
  /-- De statuten vragen afgifte van het aandeelbewijs (art. 2:86c lid 3), en dat is niet verloren, gestolen of vernietigd. -/
  bewijsVereist : Bool := false
  bewijsAfgegeven : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:86c lid 1: de lichtere vorm geldt: een beursvennootschap in ruime zin, of een die dat spoedig wordt. -/
@[artikel "2:86c" 1]
def Aandelenlevering.beursvorm (l : Aandelenlevering) : Bool := l.notering.ruim || l.spoedigGenoteerd

/-- Art. 2:86 lid 1 en 2:86c lid 2 en 3: aan de vorm van uitgifte of levering is voldaan. -/
@[artikel "2:86" 1, artikel "2:86c" 2, artikel "2:86c" 3]
def Aandelenlevering.vormGoed (l : Aandelenlevering) : Bool :=
  if l.beursvorm then
    l.bestemdeAkte && (l.vennootschapPartij || (l.erkendOfBetekend && (!l.nietVolgestort || l.vasteDagtekening))) && (!l.bewijsVereist || l.bewijsAfgegeven)
  else l.bijOprichting || (l.bestemdeAkte && l.notarieel)

/-- Art. 2:86a lid 1: de verkrijger kan de rechten uit het aandeel uitoefenen: na erkenning, betekening of inschrijving, of als de vennootschap zelf partij was. De levering zelf werkt al eerder. -/
@[artikel "2:86a" 1]
def Aandelenlevering.rechtenUitoefenen (l : Aandelenlevering) (ingeschreven : Bool) : Bool := l.vormGoed && (l.vennootschapPartij || l.erkendOfBetekend || ingeschreven)

/-- **Aandelen in een gewone nv verkoop je bij de notaris, beursaandelen niet.** Een briefje op de keukentafel levert niets op; bij een beursvennootschap is het genoeg als zij erkent. -/
theorem art2_86_notaris : Aandelenlevering.vormGoed {} = false ∧ Aandelenlevering.vormGoed { notarieel := true } = true ∧ Aandelenlevering.vormGoed { erkendOfBetekend := true } = false ∧
    Aandelenlevering.vormGoed { bijOprichting := true } = true ∧ Aandelenlevering.vormGoed { notering := .vergelijkbaarBuitenEU, erkendOfBetekend := true } = true ∧
    Aandelenlevering.vormGoed { spoedigGenoteerd := true, erkendOfBetekend := true } = true ∧ Aandelenlevering.vormGoed { notering := .gereglementeerdeMarkt } = false ∧
    Aandelenlevering.vormGoed { notering := .gereglementeerdeMarkt, vennootschapPartij := true } = true ∧
    Aandelenlevering.vormGoed { notering := .gereglementeerdeMarkt, vennootschapPartij := true, bestemdeAkte := false } = false ∧
    Aandelenlevering.vormGoed { notering := .gereglementeerdeMarkt, erkendOfBetekend := true, nietVolgestort := true } = false ∧
    Aandelenlevering.vormGoed { notering := .gereglementeerdeMarkt, erkendOfBetekend := true, nietVolgestort := true, vasteDagtekening := true } = true ∧
    Aandelenlevering.vormGoed { notering := .gereglementeerdeMarkt, erkendOfBetekend := true, bewijsVereist := true } = false ∧
    Aandelenlevering.vormGoed { notering := .gereglementeerdeMarkt, erkendOfBetekend := true, bewijsVereist := true, bewijsAfgegeven := true } = true := by decide

/-- **Na de notaris ben je eigenaar, maar stemmen kan pas als de vennootschap het weet.** -/
theorem art2_86a_stemmen : let l : Aandelenlevering := { notarieel := true }
    l.vormGoed = true ∧ l.rechtenUitoefenen false = false ∧ l.rechtenUitoefenen true = true ∧ ({ l with erkendOfBetekend := true } : Aandelenlevering).rechtenUitoefenen false = true ∧
    ({ l with vennootschapPartij := true } : Aandelenlevering).rechtenUitoefenen false = true ∧ ({ l with notarieel := false } : Aandelenlevering).rechtenUitoefenen true = false := by decide

/-- De gegevens in een akte van uitgifte of levering (art. 2:86 lid 2). -/
@[artikel "2:86" 2]
inductive Aktegegeven where
  /-- a: de titel, en hoe het aandeel is verkregen. -/ | titelEnVerkrijging
  /-- b: personalia van de mensen die partij zijn. -/ | natuurlijkePersonen
  /-- c: gegevens van de rechtspersonen die partij zijn. -/ | rechtspersonen
  /-- d -/ | aantalEnSoort
  /-- e: naam, woonplaats en adres van de vennootschap. -/ | vennootschap
  deriving DecidableEq, Repr

/-- Art. 2:86 lid 2: de akte is volledig, naar gelang mensen of rechtspersonen partij zijn. -/
@[artikel "2:86" 2]
def art2_86_lid2_volledig (mensen rechtspersonen : Bool) (vermeld : List Aktegegeven) : Bool :=
  ([Aktegegeven.titelEnVerkrijging, .aantalEnSoort, .vennootschap] ++ (if mensen then [Aktegegeven.natuurlijkePersonen] else []) ++ if rechtspersonen then [Aktegegeven.rechtspersonen] else []).all vermeld.contains

/-- Hoe de vennootschap een levering erkent. -/
@[artikel "2:86a" 2, artikel "2:86b" 1, artikel "2:86b" 2, artikel "2:86b" 3]
inductive Erkenningswijze where
  /-- In de akte zelf. -/
  | inAkte
  /-- Op een overgelegd notarieel afschrift of uittreksel. `gedagtekend`: met een gedagtekende verklaring op het stuk. -/
  | opAfschrift (notarieel gedagtekend : Bool)
  /-- Betekening van een notarieel afschrift of uittreksel. -/
  | betekening (notarieel : Bool)
  /-- Uit eigen beweging, door inschrijving in het register. `alGevraagd`: erkenning was al verzocht of de akte was al betekend; `partijenBericht`: aanstonds een aangetekende brief aan partijen. -/
  | eigenBeweging (kentHandeling alGevraagd partijenBericht : Bool)
  deriving DecidableEq, Repr

/-- Art. 2:86a lid 2 en 2:86b: de erkenning of betekening is geldig. Bij erkenning uit eigen beweging telt de inschrijving; de brief is een plicht daarna (`plichtNagekomen`). -/
@[artikel "2:86a" 2, artikel "2:86b" 1, artikel "2:86b" 2, artikel "2:86b" 3]
def Erkenningswijze.geldig : Erkenningswijze → Bool
  | .inAkte => true
  | .opAfschrift n g => n && g
  | .betekening n => n
  | .eigenBeweging kent al _ => kent && !al

/-- Art. 2:86a lid 2, tweede zin: de vennootschap berichtte partijen, voor zover dat moest. -/
@[artikel "2:86a" 2]
def Erkenningswijze.plichtNagekomen : Erkenningswijze → Bool
  | .eigenBeweging _ _ bericht => bericht
  | _ => true

/-- Art. 2:86a lid 3: een levering die niet in het register is verwerkt, kan aan deze persoon worden tegengeworpen. `opRegisterVertrouwd`: de vennootschap, of een ander die te goeder trouw de
ingeschrevene als aandeelhouder beschouwde. -/
@[artikel "2:86a" 3]
def art2_86a_lid3_tegenwerpelijk (inRegisterVerwerkt isVennootschap : Bool) (w : Wetenschap) : Bool := inRegisterVerwerkt || (!isVennootschap && !w.teGoederTrouw)

/-- **Wie het register niet laat bijwerken, kan zijn aandelen niet laten gelden tegen wie het register vertrouwde.** Een gewone kopie van de akte is niet genoeg om erkenning te krijgen. -/
theorem art2_86b_kopie (b : Bool) (w : Wetenschap) : (Erkenningswijze.opAfschrift false true).geldig = false ∧ (Erkenningswijze.opAfschrift true false).geldig = false ∧
    (Erkenningswijze.opAfschrift true true).geldig = true ∧ (Erkenningswijze.betekening false).geldig = false ∧ (Erkenningswijze.betekening true).geldig = true ∧
    (Erkenningswijze.eigenBeweging true false b).geldig = true ∧ (Erkenningswijze.eigenBeweging true true b).geldig = false ∧ (Erkenningswijze.eigenBeweging false false b).geldig = false ∧
    Erkenningswijze.inAkte.geldig = true ∧ (Erkenningswijze.eigenBeweging true false false).plichtNagekomen = false ∧ (Erkenningswijze.betekening true).plichtNagekomen = true ∧
    art2_86a_lid3_tegenwerpelijk false true w = false ∧ art2_86a_lid3_tegenwerpelijk false false {} = false ∧ art2_86a_lid3_tegenwerpelijk false false { kende := true } = true ∧
    art2_86a_lid3_tegenwerpelijk true true w = true := by simp [Erkenningswijze.geldig, Erkenningswijze.plichtNagekomen, art2_86a_lid3_tegenwerpelijk, Wetenschap.teGoederTrouw]

/-- **Vergeet de akte een geboortedatum van een partij, dan is zij onvolledig; een bv heeft er geen.** -/
theorem art2_86_lid2_geboortedatum (m r : Bool) : art2_86_lid2_volledig true r [.titelEnVerkrijging, .aantalEnSoort, .vennootschap, .rechtspersonen] = false ∧
    art2_86_lid2_volledig false r [.titelEnVerkrijging, .aantalEnSoort, .vennootschap, .rechtspersonen] = true ∧ art2_86_lid2_volledig m true [.titelEnVerkrijging, .aantalEnSoort, .vennootschap, .natuurlijkePersonen] = false ∧
    art2_86_lid2_volledig m r [.aantalEnSoort, .vennootschap, .natuurlijkePersonen, .rechtspersonen] = false ∧ art2_86_lid2_volledig m r [.titelEnVerkrijging, .vennootschap, .natuurlijkePersonen, .rechtspersonen] = false ∧
    art2_86_lid2_volledig m r [.titelEnVerkrijging, .aantalEnSoort, .natuurlijkePersonen, .rechtspersonen] = false := by cases m <;> cases r <;> decide

/-- Art. 2:86c lid 4: een pandrecht op beursaandelen kan ook stil worden gevestigd. De pandhouder mag het aan de vennootschap laten erkennen of betekenen wanneer art. 3:239 lid 3 dat bij een
vordering toelaat: bij een tekortkoming, of met goede grond om die te vrezen. -/
@[artikel "2:86c" 4]
def art2_86c_lid4_magOpenbaarMaken (l : Aandelenlevering) (tekortgeschoten goedeVrees : Bool) (afgesproken : Option Bool) : Bool :=
  l.beursvorm && pandOpenbaarMaken tekortgeschoten goedeVrees true afgesproken

/-- **De bank kan beursaandelen in stilte in pand nemen; de nv merkt het pas als de lening misgaat.** Bij een gewone nv bestaat dat stille pand op aandelen niet. -/
theorem art2_86c_stilPand (t v : Bool) : art2_86c_lid4_magOpenbaarMaken { notering := .gereglementeerdeMarkt } false false none = false ∧
    art2_86c_lid4_magOpenbaarMaken { notering := .gereglementeerdeMarkt } true false none = true ∧ art2_86c_lid4_magOpenbaarMaken { notering := .gereglementeerdeMarkt } false false (some true) = true ∧
    art2_86c_lid4_magOpenbaarMaken {} t v (some true) = false := by cases t <;> cases v <;> decide

/-! ## Vorige houders, de enige houder en gelijke behandeling (art. 2:90–2:92 en 2:92b) -/

/-- Art. 2:90 lid 1: een vorige houder van een niet volgestort aandeel moet deze storting nog betalen. `ontslagen`: de dag van de authentieke of geregistreerde akte waarmee bestuur en raad van
commissarissen hem ontsloegen; voor wat binnen een jaar daarna wordt uitgeschreven, helpt dat niet. -/
@[artikel "2:90" 1]
def art2_90_blijftAansprakelijk (ontslagen : Option Dag) (doorBestuurEnRaad : Bool) (uitgeschreven : Dag) : Bool :=
  !doorBestuurEnRaad || ontslagen.all fun d => decide (uitgeschreven ≤ Kalender.jarenLater d 1)

/-- Art. 2:90 lid 2: wat de vorige houder die betaalde, op latere houders kan verhalen: hij krijgt het recht van de vennootschap. Uitkomst: (van de vennootschap nog te vorderen, van een latere houder te
vorderen door hem). -/
@[artikel "2:90" 2]
def art2_90_lid2_verhaal (schuld betaald : Nat) : Nat × Nat := (schuld - betaald, min schuld betaald)

/-- **Wie half betaalde aandelen verkoopt, is er niet vanaf.** Ook met een kwijting kan de nv nog een jaar bij hem terecht. Hij kan het daarna halen bij de koper, voor het hele bedrag. -/
theorem art2_90_halfBetaald (s b : Nat) (h : b ≤ s) : let d := Datum.nr ⟨2026, 9, 1⟩
    art2_90_blijftAansprakelijk none true (d + 5000) = true ∧ art2_90_blijftAansprakelijk (some d) true (Datum.nr ⟨2027, 9, 1⟩) = true ∧ art2_90_blijftAansprakelijk (some d) true (Datum.nr ⟨2027, 9, 2⟩) = false ∧
    art2_90_blijftAansprakelijk (some d) false (Datum.nr ⟨2030, 1, 1⟩) = true ∧ (art2_90_lid2_verhaal s b).1 + (art2_90_lid2_verhaal s b).2 = s ∧ (art2_90_lid2_verhaal s b).2 = b ∧
    (VerdelingAansprakelijkheid.hoofdelijk).teVorderen s 2 = (s, 1) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, rfl⟩ <;> simp only [art2_90_lid2_verhaal] <;> omega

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

/-- Art. 2:91a lid 1 en 2: de schriftelijke kennisgeving was op tijd: binnen acht dagen, of binnen een maand na overlijden, fusie of splitsing. -/
@[artikel "2:91a" 1, artikel "2:91a" 2]
def Enighouderfeit.opTijd (f : Enighouderfeit) (op : Dag) (gemeld : Option Dag) : Bool :=
  binnenTermijn op (if f == .overledenOfGefuseerd then .maanden 1 else .dagen 8) gemeld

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

/-- Art. 2:91a lid 3 en 4 en 2:137 lid 1: er is één aandeelhouder: aandelen van de vennootschap en haar dochters tellen niet mee, en partners met alle aandelen in hun gemeenschap gelden als een. -/
@[artikel "2:91a" 3, artikel "2:91a" 4, artikel "2:137" 1]
def eenAandeelhouder (bezit : List Aandelenbezit) : Bool :=
  let echt := bezit.filter fun b => !b.vennootschapOfDochter && decide (0 < b.aandelen)
  match echt with
  | [] => false
  | b :: bs => bs.all (·.houder == b.houder) || (b.gemeenschap.isSome && bs.all (·.gemeenschap == b.gemeenschap))

/-- **Een echtpaar met alle aandelen in de gemeenschap is samen één aandeelhouder**, een broer en zus niet. Wat de nv zelf nog in de kast heeft, telt niet. Na de laatste aankoop zijn er acht dagen
om het te melden, na een overlijden een maand. -/
theorem art2_91a_echtpaar : let d := Datum.nr ⟨2026, 9, 1⟩
    eenAandeelhouder [⟨1, 50, false, some 9⟩, ⟨2, 50, false, some 9⟩] = true ∧ eenAandeelhouder [⟨1, 50, false, none⟩, ⟨2, 50, false, none⟩] = false ∧
    eenAandeelhouder [⟨1, 90, false, none⟩, ⟨7, 10, true, none⟩] = true ∧ eenAandeelhouder [⟨7, 10, true, none⟩] = false ∧ eenAandeelhouder [⟨1, 50, false, some 9⟩, ⟨2, 50, false, some 8⟩] = false ∧
    eenAandeelhouder [⟨1, 90, false, none⟩, ⟨2, 0, false, none⟩] = true ∧
    Enighouderfeit.alleVerkregen.opTijd d (some (d + 8)) = true ∧ Enighouderfeit.nietMeerAlle.opTijd d (some (d + 9)) = false ∧ Enighouderfeit.overledenOfGefuseerd.opTijd d (some (d + 30)) = true ∧
      Enighouderfeit.overledenOfGefuseerd.opTijd d (some (d + 31)) = false := by decide +kernel

/-- Art. 2:92 lid 1: hoeveel iemand krijgt van wat over de aandelen wordt verdeeld: naar het bedrag van de aandelen, als de statuten niet anders bepalen. `statutair`: de verdeelsleutel uit de
statuten. -/
@[artikel "2:92" 1]
def art2_92_verdeling (bedrag : Nat) (nominaal : List Nat) (statutair : Option (List Nat)) : List Nat := evenredig bedrag (statutair.getD nominaal)

/-- Art. 2:92 lid 2: de vennootschap mag deze houders verschillend behandelen: alleen als hun omstandigheden niet gelijk zijn. -/
@[artikel "2:92" 2]
def art2_92_lid2_verschilMag (gelijkeOmstandigheden : Bool) : Bool := !gelijkeOmstandigheden

/-- Art. 2:92 lid 3: aan aandelen hangt een bijzonder recht op zeggenschap: het staat in de statuten en hoort bij een bepaalde soort. -/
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

/-- **De nv hoeft de weesaandelen niet binnen drie jaar kwijt te raken**: art. 2:82 lid 7 schakelt art. 2:98a lid 3 uit voor de verkrijging om niet "als bedoeld in lid 5". Die verkrijging staat in lid 6; lid 5 gaat
over het inleveren van het bewijs. Pas na de laatste meldingsdag is het aandeel voorgoed van de nv, en die dag ligt meer dan drie jaar na de verkrijging. -/
@[verkeerdeVerwijzing in "2:82" lid 7, staat "2:82" lid 5, bedoeld "2:82" lid 6]
theorem art2_82_lid7_verkeerdLid : Kalender.jarenLater (art2_82_uiterlijkInleveren + 1) 3 < art2_82_uiterlijkMelden ∧
    ({} : Toonderstuk).stand (Kalender.jarenLater (art2_82_uiterlijkInleveren + 1) 3 + 1) = .vanVennootschapTerugTeVragen := by decide +kernel

/-! ## Grenzen -/

/-- **Bij 94 procent van een groot bedrag telt de laatste euro.** -/
theorem art2_80_vierennegentig : Aandeelneming.koersToegestaan { nominaal := 10000, koers := 9500, beroepsmatigPlaatser := true } 9400 = true ∧
    Aandeelneming.koersToegestaan { nominaal := 10000, koers := 9500, beroepsmatigPlaatser := true } 9399 = false := by decide

/-- **Precies een maand voor de oprichting storten is niet "vroeger dan een maand".** Een dag eerder wel; dan telt de dag van oprichting. Kiest de nv de laatste stortingsdag zelf, dan mag dat. -/
theorem art2_80a_maand : let o := Datum.nr ⟨2026, 4, 1⟩
    let v (gestort : Datum) (g : Option Dag) : VreemdeStorting := { gestortOp := gestort.nr, oprichting := some o, gekozenDag := g, uiterlijk := o, notering := .gereglementeerdeMarkt }
    (v ⟨2026, 3, 1⟩ none).koersdag = Datum.nr ⟨2026, 3, 1⟩ ∧ (v ⟨2026, 2, 28⟩ none).koersdag = o ∧ (v ⟨2026, 3, 1⟩ (some o)).koersdag = o := by decide +kernel

/-- **De dag van inleveren of bewaren telt zelf mee.** Wie op 31 december 2020 inlevert of in bewaring geeft, is op tijd en heeft die dag zijn rechten terug. -/
theorem art2_82_zelfdeDag : let l := Datum.nr ⟨2020, 12, 31⟩
    ({ ingeleverd := some l } : Toonderstuk).stand l = .opNaam ∧ ({ inBewaring := some l } : Toonderstuk).stand l = .opNaam ∧ ({ inBewaring := some l } : Toonderstuk).stand (l + 400) = .opNaam ∧
    ({ inBewaring := some (Datum.nr ⟨2019, 12, 31⟩) } : Toonderstuk).stand (Datum.nr ⟨2019, 12, 31⟩) = .aanToonder ∧ art2_82_lid3_voldaan true none true false false = false := by decide +kernel

/-- **Ook met één aandeel tel je mee, en een derde houder verbreekt het geheel.** -/
theorem art2_91a_derde : eenAandeelhouder [⟨1, 99, false, none⟩, ⟨2, 1, false, none⟩] = false ∧ eenAandeelhouder [⟨1, 98, false, none⟩, ⟨1, 1, false, none⟩, ⟨2, 1, false, none⟩] = false ∧
    eenAandeelhouder [⟨1, 98, false, some 9⟩, ⟨2, 1, false, some 9⟩, ⟨3, 1, false, none⟩] = false := by decide

end Wetgeving.BurgerlijkWetboek
