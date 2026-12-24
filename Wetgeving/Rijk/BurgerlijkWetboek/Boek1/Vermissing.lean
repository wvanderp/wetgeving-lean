import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.GeboorteEnOverlijden
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Woonplaats
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.OuderlijkGezag

/-!
# Burgerlijk Wetboek Boek 1, titel 18: afwezigheid, vermissing en vaststelling van overlijden (art. 1:409–1:430)

Bron: BWBR0002656, toestand 1 januari 2024 (`BWBR0002656_2024-01-01_0.xml`), geldend op de
peildatum 9 februari 2024. <https://wetten.overheid.nl/BWBR0002656/2024-02-09>
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Bewind bij afwezigheid (art. 1:409–1:411) -/

/-- Waarom iemand als afwezig geldt. -/
@[artikel "1:409" 1, artikel "1:409" 2]
inductive Afwezigheid where
  | woonplaatsVerlaten
  /-- Lid 2: gelijkgesteld. -/
  | bestaanOnzeker
  /-- Lid 2: gelijkgesteld, ook als hij gewoon zijn woonplaats nog heeft. -/
  | onbereikbaar
  deriving DecidableEq, Repr

/-- Art. 1:409 lid 1: de kantonrechter benoemt een bewindvoerder als de afwezige onvoldoende heeft geregeld en ingrijpen nodig is, op verzoek van een belanghebbende of het openbaar ministerie. Andere regelingen, zoals art. 11 van de Wet op de economische delicten, sluiten bij dit bewind aan. -/
@[artikel "1:409" 1, artikel "1:409" 2]
def art1_409_bewind (afwezig : Option Afwezigheid) (onvoldoendeGeregeld noodzakelijk verzoek : Bool) : Bool := afwezig.isSome && onvoldoendeGeregeld && noodzakelijk && verzoek

/-- Art. 1:410 lid 1 en 1:420 lid 2: welke regels voor de voogd ook hier gelden, tenzij de kantonrechter anders bepaalt. Daarbovenop een jaarlijkse rekening. -/
@[artikel "1:410" 1, artikel "1:420" 2]
def art1_410_vanToepassing (artikelnummer : Nat) (lid : Nat := 1) : Bool :=
  (decide (338 ≤ artikelnummer) && decide (artikelnummer ≤ 340)) || (decide (342 ≤ artikelnummer) && decide (artikelnummer ≤ 357)) || (artikelnummer == 358 && lid == 1) ||
    (decide (359 ≤ artikelnummer) && decide (artikelnummer ≤ 363))

/-- **De bewindvoerder van een afwezige heeft dezelfde machtigingen nodig als een voogd**, maar art. 1:341 (verzwegen vorderingen van de voogd) en het loon van art. 1:358 lid 3 gelden niet: zijn beloning volgt uit een ministeriële regeling. -/
@[artikel "1:410" 2, artikel "1:420" 3]
theorem art1_410_verschil : [345, 346, 349, 350, 351].all (art1_410_vanToepassing ·) = true ∧ art1_410_vanToepassing 341 = false ∧ art1_410_vanToepassing 358 3 = false := by decide

/-- Art. 1:410 lid 3–5: goedkeuring van de rekening sluit een latere vraag van de rechthebbende niet uit, als die niet onredelijk is; de bewindvoerder mag ook andere belangen behartigen en kan altijd worden vervangen. -/
@[artikel "1:410" 3, artikel "1:410" 4, artikel "1:410" 5, artikel "1:420" 4]
def art1_410_opnieuwRekening (redelijk : Bool) : Bool := redelijk

/-- Hoe het bewind eindigt. -/
@[artikel "1:411"]
inductive EindeAfwezigheidsbewind where
  | samenBesloten (op : Dag)
  /-- Opzegging door de rechthebbende. -/
  | opgezegd (op : Dag)
  | doodStaatVast (op : Dag)
  deriving DecidableEq, Repr

/-- Art. 1:411: de dag van het einde; opzegging met een maand. -/
@[artikel "1:411"]
def EindeAfwezigheidsbewind.dag : EindeAfwezigheidsbewind → Dag
  | .samenBesloten op | .doodStaatVast op => op
  | .opgezegd op => Kalender.maandenLater op 1

/-! ## Vermissing (art. 1:412–1:425) -/

/-- Art. 1:412: valt aan iemand wiens bestaan onzeker is een erfenis, legaat of levensverzekering toe, dan kan de rechtbank wie anders recht zou hebben machtigen; blijkt hij toch te hebben geleefd, dan moet het terug zoals bij vermissing. -/
@[artikel "1:412" 1, artikel "1:412" 2, artikel "1:412" 3, artikel "1:412" 4]
def art1_412_machtiging (bestaanOnzeker andersGerechtigd verzoek : Bool) : Bool := bestaanOnzeker && andersGerechtigd && verzoek

/-- Art. 1:413 lid 2: hoeveel jaar iemand vermist moet zijn: vijf, of een als de omstandigheden zijn dood waarschijnlijk maken. -/
@[artikel "1:413" 2]
def art1_413_jaren (doodWaarschijnlijk : Bool) : Nat := if doodWaarschijnlijk then 1 else 5

/-- Art. 1:413 lid 1 en 3: vanaf welke dag belanghebbenden of het openbaar ministerie de vaststelling van vermissing kunnen vragen. -/
@[artikel "1:413" 1, artikel "1:413" 2, artikel "1:413" 3]
def art1_413_vanaf (vertrekOfLaatsteTijding : Dag) (doodWaarschijnlijk : Bool) : Dag := Kalender.jarenLater vertrekOfLaatsteTijding (art1_413_jaren doodWaarschijnlijk)

/-- Art. 1:414 lid 1 en 1:416: de oproep geeft minstens een maand; tegen het bevel daartoe staat niets open. -/
@[artikel "1:414" 1, artikel "1:416"]
def art1_414_oproepGeldig (oproep zitting : Dag) : Bool := decide (Kalender.maandenLater oproep 1 ≤ zitting)

/-- Art. 1:414 lid 2: verschijnt niemand en blijkt niet dat hij leeft, dan stelt de rechtbank de vermissing vast; zij mag eerst nog een keer oproepen en bewijs vragen. Lid 4: de kosten kunnen ten laste van het vermogen van de vermiste komen. -/
@[artikel "1:414" 2, artikel "1:414" 4]
def art1_414_vaststellen (verschenen anderBewijstLeven : Bool) : Bool := !verschenen && !anderBewijstLeven

/-- Art. 1:414 lid 3: de dag van de vermissing: de dag na het laatste levensteken, tenzij er aanwijzingen zijn dat hij langer leefde. Lid 5: de vermissing heeft de gevolgen van overlijden, en wel vanaf die dag. -/
@[artikel "1:414" 3, artikel "1:414" 5]
def art1_414_dag (laatsteBericht : Dag) (leefdeNogTot : Option Dag) : Dag := (leefdeNogTot.getD laatsteBericht) + 1

/-- **De vermiste is overleden op een dag ruim voordat iemand het kon vragen.** Zijn erfgenamen worden dus bepaald naar minstens een jaar terug; wie intussen overleed, erfde nog. -/
theorem art1_414_terugwerkend (laatste : Datum) (h : laatste = ⟨2023, 2, 9⟩) :
    art1_414_dag laatste.nr none = Datum.nr ⟨2023, 2, 10⟩ ∧ art1_413_vanaf laatste.nr true = Datum.nr ⟨2024, 2, 9⟩ ∧ art1_413_vanaf laatste.nr false = Datum.nr ⟨2028, 2, 9⟩ := by
  subst h; decide +kernel

/-- Art. 1:417 lid 1 en 1:429: waar de beschikking wordt ingeschreven. Bij vermissing in de verlaten woonplaats, anders in Den Haag; bij een verklaring van overlijden (art. 1:426) altijd in Den Haag. -/
@[artikel "1:417" 1, artikel "1:429"]
def inschrijvingOverlijden (vermissing : Bool) (verlatenWoonplaats : Option Plaats) : Plaats := if vermissing then verlatenWoonplaats.getD "'s-Gravenhage" else "'s-Gravenhage"

/-- Art. 1:417 lid 2 en 1:430 lid 1: de akte van vermissing levert dwingend bewijs van overlijden op tegenover iedereen; die van art. 1:429 geldt als een gewone overlijdensakte (art. 1:19f lid 1). Tegenbewijs blijft mogelijk (art. 1:422). -/
@[artikel "1:417" 2, artikel "1:430" 1]
def art1_417_bewijst (onjuistheidBewezen : Bool) : Bool := !onjuistheidBewezen

/-- Wat erfgenamen en legatarissen van een vermiste moeten doen of laten. -/
@[artikel "1:418" 1, artikel "1:418" 2, artikel "1:418" 3, artikel "1:418" 4, artikel "1:418" 5, artikel "1:418" 6, artikel "1:419", artikel "1:421"]
inductive ErfgenaamPlicht where
  /-- Lid 1: zekerheid voordat zij de goederen in bezit nemen. -/
  | zekerheid
  /-- Lid 2. -/
  | boedelbeschrijving
  /-- Lid 3: registergoederen alleen vervreemden of bezwaren om gewichtige redenen en met verlof. -/
  | registergoederenBehouden
  /-- Lid 4: verdeling bij authentieke akte. -/
  | authentiekeVerdeling
  /-- Lid 5. -/
  | nietVerkwisten
  /-- Lid 6. -/
  | inlichtingen
  deriving DecidableEq, Repr

/-- Art. 1:418 lid 7 en 1:421: geldt de plicht nog? Uiterlijk vijf jaar na de akte vervallen zij; de rechter kan ze eerder laten vervallen of niet opleggen. De echtgenoot die uit de gemeenschap krijgt, heeft dezelfde plichten, behalve de zekerheid. -/
@[artikel "1:418" 7, artikel "1:421"]
def ErfgenaamPlicht.geldt (p : ErfgenaamPlicht) (akte op : Dag) (rechterLietVervallen verkrijgtAlsEchtgenoot : Bool) : Bool :=
  decide (op ≤ Kalender.jarenLater akte 5) && !rechterLietVervallen && !(p == .zekerheid && verkrijgtAlsEchtgenoot)

/-- Art. 1:420 lid 1: komt een erfgenaam zijn plichten niet na, dan kan er een bewindvoerder voor zijn deel komen, tot hij ze alsnog nakomt. -/
@[artikel "1:420" 1]
def art1_420_bewindvoerder (plichtNietNagekomen alsnogNagekomen : Bool) : Bool := plichtNietNagekomen && !alsnogNagekomen

/-- Wat iemand moet teruggeven als de vermiste terugkeert. -/
@[artikel "1:422" 1, artikel "1:423" 1, artikel "1:423" 2, artikel "1:423" 3]
structure Teruggave where
  /-- De goederen zelf, of wat er nog van is, met de prijs van wat is verkocht. -/
  goederen : Bool
  /-- Het deel van de vruchten in procenten. -/
  vruchten : Nat
  /-- Vergoeding voor wat er niet meer is, en rekening en verantwoording. -/
  vergoedingEnRekening : Bool
  deriving DecidableEq, Repr

/-- Art. 1:422 lid 1 en 1:423: hoe later de fout blijkt, hoe minder wie te goeder trouw was teruggeeft. Lid 3 vervalt de verbintenis na twintig jaar voor iedereen. -/
@[artikel "1:422" 1, artikel "1:423" 1, artikel "1:423" 2, artikel "1:423" 3]
def art1_423_teruggave (akte bewezen : Dag) (goedeTrouw : Bool) : Teruggave :=
  if Kalender.jarenLater akte 20 < bewezen then ⟨false, 0, false⟩
  else if !goedeTrouw then ⟨true, 100, true⟩
  else if Kalender.jarenLater akte 10 < bewezen then ⟨true, 0, false⟩
  else if bewezen ≤ Kalender.jarenLater akte 5 then ⟨true, 50, true⟩
  else ⟨true, 0, true⟩

/-- **Wie na drie jaar terugkeert krijgt zijn goederen en de helft van de opbrengst, na zeven jaar geen opbrengst meer, na twaalf alleen wat er nog is, na eenentwintig niets.** -/
theorem art1_423_trap :
    let a := Datum.nr ⟨2000, 1, 1⟩
    [3, 7, 12, 21].map (fun n => art1_423_teruggave a (Datum.nr ⟨2000 + n, 1, 1⟩) true) = [⟨true, 50, true⟩, ⟨true, 0, true⟩, ⟨true, 0, false⟩, ⟨false, 0, false⟩] := by decide +kernel

/-- **Ook wie wist dat de vermiste leefde, mag na twintig jaar alles houden**: art. 1:423 lid 3 eist geen goede trouw. -/
theorem art1_423_kwadeTrouw : art1_423_teruggave (Datum.nr ⟨2000, 1, 1⟩) (Datum.nr ⟨2020, 1, 2⟩) false = ⟨false, 0, false⟩ := by decide +kernel

/-- Art. 1:422 lid 2 en 3: derden te goeder trouw houden wat zij kregen; bij een schenking kan de begunstigde wel een vergoeding moeten betalen. Een al uitbetaalde of opeisbare levensverzekering blijft bij de begunstigde. -/
@[artikel "1:422" 2, artikel "1:422" 3]
def art1_422_vergoedingMogelijk (vervreemdOmNiet hadVoordeel : Bool) : Bool := vervreemdOmNiet && hadVoordeel

/-- Art. 1:425 lid 1: hertrouwde de partner en leefde de vermiste nog, dan geldt het eerste huwelijk voor de afstamming van kinderen van voor het nieuwe huwelijk toch als ontbonden op de dag in de akte. Zo telt de 306-dagenregel van art. 1:199 vanaf die dag. -/
@[artikel "1:425" 1]
def art1_425_vader (dagInAkte geboren : Dag) : Option TweedeOuder := ({ geboren := geboren, overledenPartner := some { wie := .man, overleden := dagInAkte } } : Geboortesituatie).tweedeOuder

/-- **Een kind dat een jaar na de verdwijning wordt geboren, heeft de vermiste niet als vader, ook niet als hij levend terugkomt.** -/
theorem art1_425_naVerdwijning (d : Nat) : art1_425_vader d (d + 365) = none ∧ art1_425_vader d (d + 200) = some (.overledene .man) := by
  simp [art1_425_vader, Geboortesituatie.tweedeOuder, Geboortesituatie.overledeneIsOuder, OverledenPartner.uitgesloten]

/-- Art. 1:425 lid 2: de teruggekeerde ouder kan het gezag terugvragen; samen met de andere ouder, of als er geen gezag of een voogd is, met de soepele toets. -/
@[artikel "1:425" 2]
def art1_425_toets (samenMetAndereOuder : Bool) (h : HuidigGezag) : Gezagstoets := if samenMetAndereOuder || h != .andereOuder then .tenzijVerwaarlozing else .alleenIndienWenselijk

/-- Dat is precies de maatstaf van art. 1:253c lid 3 en 4. -/
theorem art1_425_als253c (h : HuidigGezag) : art1_425_toets false h = (Gezagsverzoek.inPlaatsVan h).toets := by cases h <;> rfl

/-! ## Verklaring van overlijden (art. 1:426–1:430) -/

/-- De band met Nederland. -/
@[artikel "1:426" 1, artikel "1:426" 2]
structure BandMetNederland where
  /-- Alleen bij vermissing (lid 1 onder A). -/
  inNederland : Bool := false
  /-- Tijdens een reis met een in Nederland thuisbehorend schip of luchtvaartuig. -/
  nederlandsVaartuig : Bool := false
  nederlander : Bool := false
  woonOfVerblijfplaats : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:426 lid 1: geen lichaam gevonden, maar het overlijden is zeker, en er is een band met Nederland. Een wachttijd is er niet. -/
@[artikel "1:426" 1]
def art1_426_lid1 (lichaamGevonden overlijdenZeker : Bool) (b : BandMetNederland) : Bool :=
  !lichaamGevonden && overlijdenZeker && (b.inNederland || b.nederlandsVaartuig || b.nederlander || b.woonOfVerblijfplaats)

/-- Art. 1:426 lid 2: buiten Nederland overleden, zonder overlijdensakte. Lid 3: het verzoek bevat zo mogelijk de gegevens van art. 1:427. -/
@[artikel "1:426" 2, artikel "1:426" 3]
def art1_426_lid2 (overledenBuitenNederland akteBeschikbaar : Bool) (b : BandMetNederland) : Bool :=
  overledenBuitenNederland && !akteBeschikbaar && (b.nederlandsVaartuig || b.nederlander || b.woonOfVerblijfplaats)

/-- **Van een vliegramp kan het overlijden meteen worden vastgesteld, van een verdwijning pas na een jaar.** Het verschil is of de dood zeker is (art. 1:426) of alleen waarschijnlijk (art. 1:413). -/
theorem art1_426_zekerOfWaarschijnlijk (d : Dag) : art1_426_lid1 false true { nederlander := true } = true ∧ art1_413_vanaf d true = Kalender.jarenLater d 1 := ⟨rfl, rfl⟩

/-- Art. 1:427: de beschikking noemt de dag en zo mogelijk het uur; is de dag onbekend, dan stelt de rechtbank hem vast. Lid 2 noemt de verdere gegevens, waaronder nog "de kunne". -/
@[artikel "1:427" 1, artikel "1:427" 2]
def art1_427_dag (bekend : Option Dag) (doorRechtbankVastgesteld : Dag) : Dag := bekend.getD doorRechtbankVastgesteld

/-- Art. 1:430 lid 2: keert de overleden verklaarde terug, dan gelden art. 1:422, 1:423 en 1:425. De plichten van erfgenamen (art. 1:418–1:421) worden niet genoemd: zij hoeven geen zekerheid te stellen. -/
@[artikel "1:430" 2]
def art1_430_vanToepassing (artikelnummer : Nat) : Bool := [422, 423, 425].contains artikelnummer

end Wetgeving.BurgerlijkWetboek
