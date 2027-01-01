import Basis.Verwijzing

/-!
# Burgerlijk Wetboek Boek 2: dochter, groep en deelneming (art. 2:24a–2:24c)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

Vennootschappen hebben een nummer. Een belang staat op naam van de houder. Houdt hij de aandelen voor een ander of zijn zij
verpand, dan zegt `Belang.houding` dat en rekenen de regels de rechten toe volgens art. 2:24a lid 3 en 4.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Wat een pandhouder over de stem op verpande aandelen te zeggen heeft (art. 2:24a lid 4, 2:89 lid 2 en 3 en 2:198 lid 2 en 3). -/
@[artikel "2:24a" 4]
inductive Pandzeggenschap where
  /-- Niets: "De aandeelhouder heeft het stemrecht op de verpande aandelen." -/
  | geen
  /-- De aandeelhouder heeft het stemrecht, maar de pandhouder mag door een afspraak bepalen hoe die het gebruikt. -/
  | afspraak
  /-- Het stemrecht zelf komt toe aan de pandhouder (`art2_89_pandhouderStemt` en `art2_198_pandhouderStemt`). -/
  | stemrecht
  deriving DecidableEq, Repr

/-- Art. 2:24a lid 4: de pandhouder "mag bepalen hoe de rechten worden uitgeoefend": door een afspraak, of omdat hij zelf het stemrecht heeft. -/
@[artikel "2:24a" 4]
def Pandzeggenschap.bepaalt (z : Pandzeggenschap) : Bool := z != .geen

/-- Hoe iemand zijn aandelen houdt (art. 2:24a lid 3 en 4). -/
@[artikel "2:24a" 3, artikel "2:24a" 4]
inductive Aandeelhouding where
  | eigenRekening
  /-- Lid 3: voor rekening van een ander. `anderBepaalt`: die mag bepalen hoe de rechten worden gebruikt, of kan de aandelen naar zich toe halen. -/
  | voorRekeningVan (ander : Nat) (anderBepaalt : Bool)
  /-- Lid 4: verpand. `zeggenschap`: of de pandhouder mag bepalen hoe de rechten worden gebruikt, en of hij zelf het stemrecht heeft; `gewoneLening`: het pand dekt een lening uit zijn gewone
  bedrijf; `eigenBelang`: hij heeft de rechten in eigen belang gebruikt. -/
  | verpand (pandhouder : Nat) (zeggenschap : Pandzeggenschap) (gewoneLening eigenBelang : Bool)
  deriving DecidableEq, Repr

/-- Art. 2:24a lid 3 en 4: bij wie de rechten tellen. `none`: bij niemand. -/
@[artikel "2:24a" 3, artikel "2:24a" 4]
def Aandeelhouding.stemmenBij (houder : Nat) : Aandeelhouding → Option Nat
  | .eigenRekening => some houder
  | .voorRekeningVan ander b => if b then some ander else none
  | .verpand p z l e => if z.bepaalt && (!l || e) then some p else some houder

/-- Art. 2:24a lid 3: bij wie de andere rechten aan de aandelen tellen, zoals een eigen recht om bestuurders te benoemen.
Lid 4 rekent bij pand alleen de stemrechten toe aan de pandhouder; wat uit die stemmen volgt, gaat mee (`stemmenBij`). -/
@[artikel "2:24a" 3, artikel "2:24a" 4]
def Aandeelhouding.benoemingBij (houder : Nat) : Aandeelhouding → Option Nat
  | .verpand .. => some houder
  | h => h.stemmenBij houder

/-- Art. 2:24c lid 1: wie "voor eigen rekening … kapitaal verschaffen of doen verschaffen". Wie aandelen voor een ander
houdt, verschaft niet zelf; die ander doet verschaffen. -/
@[artikel "2:24c" 1]
def Aandeelhouding.kapitaalBij (houder : Nat) : Aandeelhouding → Nat
  | .voorRekeningVan ander _ => ander
  | _ => houder

/-- **Een bank die geld uitleent tegen verpande aandelen, krijgt er niet vanzelf een dochter bij**: pas als zij de stemmen in haar eigen belang gebruikt. Of zij zelf stemt of de aandeelhouder
door een afspraak laat stemmen, maakt hier niet uit. Heeft zij niets te zeggen, dan tellen de stemmen nooit bij haar. -/
theorem art2_24a_lid4_bank (houder bank : Nat) (l e : Bool) :
    (Aandeelhouding.verpand bank .stemrecht true false).stemmenBij houder = some houder ∧ (Aandeelhouding.verpand bank .stemrecht true true).stemmenBij houder = some bank ∧
    (Aandeelhouding.verpand bank .afspraak l e).stemmenBij houder = (Aandeelhouding.verpand bank .stemrecht l e).stemmenBij houder ∧
    (Aandeelhouding.verpand bank .geen l e).stemmenBij houder = some houder := ⟨rfl, rfl, rfl, rfl⟩

/-- Art. 2:24d: een lidmaatschap of aandeel is stemgerechtigd, wettelijk
stemloos of stemloos door een statutaire regeling voor een bv (art. 2:228 lid 5). -/
@[artikel "2:24d" 1, artikel "2:24d" 2]
inductive StemrechtVoorTelling where
  | stemgerechtigd | wettelijkStemloos | statutairStemloosBv
  deriving DecidableEq, Repr

/-- Art. 2:24d lid 1 en 2: zonder stem tellen lidmaatschappen of aandelen niet mee.
De opgesomde wettelijke berekeningen tellen statutair stemloze bv-aandelen wel mee. -/
@[artikel "2:24d" 1, artikel "2:24d" 2]
def StemrechtVoorTelling.teltMee (artikelnummer : String) : StemrechtVoorTelling → Bool
  | .stemgerechtigd => true
  | .wettelijkStemloos => false
  | .statutairStemloosBv =>
    (["24c", "63a", "152", "201a", "220", "224a", "262", "265a", "333a lid 2",
      "334ii lid 2", "336a lid 1", "346", "379 lid 1", "379 lid 2", "407 lid 2", "408 lid 1", "414"] :
      List String).contains artikelnummer

/-- Een rechtspersoon met zijn totalen: stemmen in de algemene vergadering, bestuurders, commissarissen en geplaatst kapitaal. -/
structure Vennootschap where
  nr : Nat
  stemmen : Nat
  bestuurders : Nat := 0
  commissarissen : Nat := 0
  kapitaal : Nat := 0
  deriving DecidableEq, Repr

/-- Wat de een in de ander heeft. -/
@[artikel "2:24a" 1, artikel "2:24a" 2]
structure Belang where
  houder : Nat
  van : Nat
  /-- De houder is "lid of aandeelhouder" (lid 1 onder b). -/
  lidOfAandeelhouder : Bool := false
  /-- Voor eigen rekening, voor een ander, of verpand (lid 3 en 4). -/
  houding : Aandeelhouding := .eigenRekening
  /-- De stemrechten die hij kan uitoefenen, "al dan niet krachtens overeenkomst met andere stemgerechtigden": stemmen waarover hij
  door een stemovereenkomst beschikt, tellen hier mee en niet bij de ander. -/
  stemmen : Nat := 0
  /-- Hoeveel bestuurders en commissarissen hij met deze stemmen kan benoemen of ontslaan, ook krachtens zo'n overeenkomst en "ook
  indien alle stemgerechtigden stemmen". Deze macht volgt de stemmen, ook bij pand (lid 4). -/
  bestuurders : Nat := 0
  commissarissen : Nat := 0
  /-- Hoeveel bestuurders en commissarissen hij kan benoemen of ontslaan door een eigen recht, los van de stemmen: krachtens de statuten
  of door een bijzondere soort aandelen. Dit recht blijft bij pand bij de aandeelhouder. -/
  bestuurdersEigenRecht : Nat := 0
  commissarissenEigenRecht : Nat := 0
  /-- Het verschafte kapitaal. Houdt hij de aandelen voor een ander, dan telt het bij die ander (`Aandeelhouding.kapitaalBij`). -/
  kapitaal : Nat := 0
  /-- Of voor deze aandelen kan worden gestemd (art. 2:24d). Heeft iemand twee soorten, neem dan twee belangen op. -/
  stemrecht : StemrechtVoorTelling := .stemgerechtigd
  /-- Lid 2: hij is vennoot en "volledig jegens schuldeisers aansprakelijk" in een vennootschap onder eigen naam. -/
  volledigAansprakelijk : Bool := false
  /-- Hoeveel aandelen dit zijn. `none`: niet opgegeven; dat is iets anders dan nul. -/
  aantal : Option Nat := none
  /-- De soort of aanduiding van deze aandelen in de statuten, zoals "B" (art. 2:228 lid 5). -/
  aanduiding : String := ""
  /-- Deze aandelen geven volgens de statuten van een bv geen recht op winst of reserves (art. 2:216 lid 7). -/
  winstrechtloos : Bool := false
  /-- De vruchtgebruiker die voor deze aandelen het stemrecht heeft. Een pandhouder met stemrecht staat in `houding`. -/
  vruchtgebruiker : Option Nat := none
  /-- Het vruchtgebruik of pandrecht was er al "voordat het aandeel" aan de houder toebehoorde (art. 2:118 lid 7 en 2:228 lid 6). -/
  beperktRechtEerder : Bool := false
  deriving DecidableEq, Repr

/-- De vennootschappen en wat zij in elkaar hebben. -/
structure Concern where
  vennootschappen : List Vennootschap
  belangen : List Belang
  deriving DecidableEq, Repr

/-- De belangen die deze houders samen in één vennootschap hebben. -/
def Concern.samen (c : Concern) (houders : List Nat) (van : Nat) : List Belang := c.belangen.filter fun b => houders.contains b.houder && b.van == van

/-- Art. 2:24a lid 1 met lid 3 en 4: de belangen in `van` waarvan de stemmen aan deze houders worden toegerekend. Aandelen zonder stem
tellen volgens art. 2:24d niet mee; lid 2 van dat artikel maakt voor art. 2:24a geen uitzondering. -/
@[artikel "2:24a" 1, artikel "2:24a" 3, artikel "2:24a" 4, artikel "2:24d" 1]
def Concern.stemmendVoor (c : Concern) (houders : List Nat) (van : Nat) : List Belang :=
  c.belangen.filter fun b => b.van == van && b.stemrecht.teltMee "24a" && (b.houding.stemmenBij b.houder).any houders.contains

/-- Art. 2:24a lid 1 onder a met lid 3 en 4: de stemmen in `van` die aan deze houders worden toegerekend. -/
@[artikel "2:24a" 1, artikel "2:24a" 3, artikel "2:24a" 4]
def Concern.stemmenVan (c : Concern) (houders : List Nat) (van : Nat) : Nat := ((c.stemmendVoor houders van).map (·.stemmen)).sum

/-- Art. 2:24a lid 1 onder b: `wie` is in `van` "lid of aandeelhouder", ook door aandelen die een ander voor zijn rekening houdt (lid 3). Een
pandhouder is dat niet door het pand: lid 4 rekent hem alleen stemrechten toe. -/
@[artikel "2:24a" 1, artikel "2:24a" 3, artikel "2:24a" 4]
def Concern.isLidVan (c : Concern) (van wie : Nat) : Bool :=
  c.belangen.any fun b => b.van == van && b.lidOfAandeelhouder && b.houding.benoemingBij b.houder == some wie

/-- Art. 2:24a lid 1 onder b met lid 3 en 4: hoeveel bestuurders of commissarissen van `van` deze houders "alleen of samen" kunnen benoemen
of ontslaan. Onder b geldt alleen als "de rechtspersoon of een of meer van zijn dochtermaatschappijen lid of aandeelhouder zijn": een van
hen is genoeg, en dan tellen ook de stemmen en rechten van de anderen. Wat uit de stemmen volgt (`metStemmen`), telt bij wie de stemmen
heeft; een `eigenRecht` blijft bij pand bij de aandeelhouder. Gekozen lezing: pand alleen maakt niemand aandeelhouder, dus een pandhouder
valt niet onder b als ook geen van zijn dochters een aandeel heeft; zijn stemmen tellen wel onder a. Andere lezing: met de stemrechten
krijgt hij voor lid 1 ook de plaats van de aandeelhouder. -/
@[artikel "2:24a" 1, artikel "2:24a" 3, artikel "2:24a" 4]
def Concern.benoembaar (c : Concern) (houders : List Nat) (van : Nat) (metStemmen eigenRecht : Belang → Nat) : Nat :=
  if houders.any (c.isLidVan van) then
    ((c.stemmendVoor houders van).map metStemmen).sum +
      ((c.belangen.filter fun b => b.van == van && (b.houding.benoemingBij b.houder).any houders.contains).map eigenRecht).sum
  else 0

/-- Art. 2:24a lid 1 en 2: deze houders kunnen "alleen of samen meer dan de helft" van de stemmen uitbrengen, of als lid of
aandeelhouder van de bestuurders of commissarissen benoemen, of een van hen is als vennoot volledig aansprakelijk. -/
@[artikel "2:24a" 1, artikel "2:24a" 2]
def Concern.beheerst (c : Concern) (houders : List Nat) (v : Vennootschap) : Bool :=
  decide (v.stemmen < 2 * c.stemmenVan houders v.nr) ||
    decide (v.bestuurders < 2 * c.benoembaar houders v.nr (·.bestuurders) (·.bestuurdersEigenRecht)) ||
    decide (v.commissarissen < 2 * c.benoembaar houders v.nr (·.commissarissen) (·.commissarissenEigenRecht)) || (c.samen houders v.nr).any (·.volledigAansprakelijk)

/-- Art. 2:24a: de dochtermaatschappijen van `moeder`. Belangen van dochters tellen mee, dus er wordt net zo vaak opnieuw gekeken als er
vennootschappen zijn. -/
@[artikel "2:24a" 1, artikel "2:24a" 2]
def Concern.dochters (c : Concern) (moeder : Nat) : List Nat :=
  c.vennootschappen.foldl (fun ds _ => ((c.vennootschappen.filter fun v => v.nr != moeder && c.beheerst (moeder :: ds) v).map (·.nr))) []

/-- **Precies de helft is niet genoeg.** Wie niet meer dan de helft van de stemmen, bestuurders en commissarissen heeft en geen vennoot is, beheerst niet. -/
theorem art2_24a_helft (c : Concern) (hs : List Nat) (v : Vennootschap) (h1 : 2 * c.stemmenVan hs v.nr ≤ v.stemmen)
    (h2 : 2 * c.benoembaar hs v.nr (·.bestuurders) (·.bestuurdersEigenRecht) ≤ v.bestuurders)
    (h3 : 2 * c.benoembaar hs v.nr (·.commissarissen) (·.commissarissenEigenRecht) ≤ v.commissarissen)
    (h4 : (c.samen hs v.nr).any (·.volledigAansprakelijk) = false) : c.beheerst hs v = false := by
  simp only [Concern.beheerst, h4, Bool.or_false, Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt]
  exact ⟨⟨h1, h2⟩, h3⟩

/-- **Wie drie van de vijf bestuurders mag benoemen, heeft pas een dochter als hij ook lid of aandeelhouder is.** -/
theorem art2_24a_lidOfAandeelhouder : let c (lid : Bool) : Concern :=
      { vennootschappen := [⟨2, 100, 5, 0, 0⟩]
        belangen := [{ houder := 1, van := 2, lidOfAandeelhouder := lid, bestuurders := 3 }] }
    let eigen (lid : Bool) : Concern :=
      { vennootschappen := [⟨2, 100, 5, 5, 0⟩]
        belangen := [{ houder := 1, van := 2, lidOfAandeelhouder := lid, commissarissenEigenRecht := 3 }] }
    (c true).dochters 1 = [2] ∧ (c false).dochters 1 = [] ∧ (eigen true).dochters 1 = [2] ∧ (eigen false).dochters 1 = [] := by decide

/-- **Een stroman heeft geen dochter, zijn opdrachtgever wel**, als die over de rechten beslist; anders heeft niemand er een.
Zijn 60 van de 100 stemmen verpand aan iemand die erover beslist, dan heeft alleen de pandhouder een dochter, ook als met die stemmen
alle bestuurders zijn te benoemen. Een eigen benoemingsrecht krachtens de statuten blijft wel bij de aandeelhouder. -/
theorem art2_24a_toerekening : let c (h : Aandeelhouding) (stemmen bestuurders eigen : Nat) : Concern :=
      { vennootschappen := [⟨2, 100, 5, 0, 0⟩]
        belangen := [{ houder := 1, van := 2, lidOfAandeelhouder := true, houding := h, stemmen, bestuurders,
                       bestuurdersEigenRecht := eigen }] }
    let stroman := Aandeelhouding.voorRekeningVan 9 true
    let pand := Aandeelhouding.verpand 9 .afspraak false false
    (c stroman 60 5 0).dochters 1 = [] ∧ (c stroman 60 0 0).dochters 9 = [2] ∧ (c stroman 0 0 3).dochters 9 = [2] ∧
    (c stroman 0 0 3).dochters 1 = [] ∧
    (c (.voorRekeningVan 9 false) 60 5 3).dochters 1 = [] ∧ (c (.voorRekeningVan 9 false) 60 5 3).dochters 9 = [] ∧
    (c pand 60 5 0).dochters 1 = [] ∧ (c pand 60 5 0).dochters 9 = [2] ∧
    (c pand 0 0 3).dochters 1 = [2] ∧ (c pand 0 0 3).dochters 9 = [] := by decide

/-- **Een bank met 40 van de 100 stemmen uit pand, genoeg om alle bestuurders te benoemen, heeft geen dochter zolang zij zelf geen aandeel heeft.**
Met een eigen aandeel valt zij wel onder b. De aandeelhouder die de stemmen kwijt is, heeft er geen. Laat de bank zelf iemand voor haar
rekening een aandeel houden, dan is zij ook aandeelhouder; een aandeel in een andere vennootschap helpt haar niet. Heeft haar dochter 3 een
aandeel, dan is dat genoeg, ook al benoemt de bank met haar eigen stemmen; is 3 geen dochter, dan niet. Hetzelfde geldt voor een eigen
benoemingsrecht van de moeder. -/
theorem art2_24a_pandhouder : let c (eigen : List Belang) : Concern :=
      { vennootschappen := [⟨2, 100, 5, 0, 0⟩]
        belangen := { houder := 1, van := 2, lidOfAandeelhouder := true, houding := .verpand 9 .afspraak false false, stemmen := 40,
                      bestuurders := 5 } :: eigen }
    let metDrie (stemmenIn3 : Nat) (belang : Belang) : Concern :=
      { vennootschappen := [⟨2, 100, 5, 0, 0⟩, ⟨3, 100, 0, 0, 0⟩]
        belangen := [belang, { houder := 9, van := 3, stemmen := stemmenIn3 },
                     { houder := 3, van := 2, lidOfAandeelhouder := true, stemmen := 1 }] }
    let via (n : Nat) := metDrie n { houder := 1, van := 2, lidOfAandeelhouder := true, houding := .verpand 9 .afspraak false false,
                                     stemmen := 40, bestuurders := 5 }
    let recht (n : Nat) := metDrie n { houder := 9, van := 2, bestuurdersEigenRecht := 3 }
    (c []).dochters 9 = [] ∧ (c []).dochters 1 = [] ∧
    (c [{ houder := 9, van := 2, lidOfAandeelhouder := true, stemmen := 1 }]).dochters 9 = [2] ∧
    (c [{ houder := 9, van := 2, lidOfAandeelhouder := false }]).dochters 9 = [] ∧
    (c [{ houder := 9, van := 3, lidOfAandeelhouder := true }]).dochters 9 = [] ∧
    (c [{ houder := 8, van := 2, lidOfAandeelhouder := true, houding := .voorRekeningVan 9 true }]).dochters 9 = [2] ∧
    (via 60).dochters 9 = [2, 3] ∧ (via 50).dochters 9 = [] ∧ (recht 60).dochters 9 = [2, 3] ∧ (recht 50).dochters 9 = [] := by decide

/-- **Alleen je eigen benoemingsrecht in deze vennootschap telt.** Een aandeelhouder krijgt geen dochter door het recht van een ander, door een recht
in een andere vennootschap, of door een recht aan aandelen die hij voor een ander houdt zonder dat die ander erover beslist. -/
theorem art2_24a_benoemingsrecht : let c (recht : Belang) : Concern :=
      { vennootschappen := [⟨2, 100, 5, 0, 0⟩]
        belangen := [{ houder := 1, van := 2, lidOfAandeelhouder := true, stemmen := 1 }, { recht with bestuurdersEigenRecht := 3 }] }
    (c { houder := 1, van := 2 }).dochters 1 = [2] ∧ (c { houder := 8, van := 2 }).dochters 1 = [] ∧
    (c { houder := 1, van := 4 }).dochters 1 = [] ∧
    (c { houder := 1, van := 2, houding := .voorRekeningVan 8 false }).dochters 1 = [] := by decide

/-- **Stemloze aandelen maken geen dochter**, ook niet als de stemloosheid uit de statuten van een bv komt (art. 2:24d). -/
theorem art2_24a_stemloos : let c (stem : StemrechtVoorTelling) (stemmen bestuurders : Nat) : Concern :=
      { vennootschappen := [⟨2, 100, 5, 0, 0⟩]
        belangen := [{ houder := 1, van := 2, lidOfAandeelhouder := true, stemrecht := stem, stemmen, bestuurders }] }
    (c .stemgerechtigd 60 0).dochters 1 = [2] ∧ (c .statutairStemloosBv 60 0).dochters 1 = [] ∧
    (c .wettelijkStemloos 60 0).dochters 1 = [] ∧ (c .statutairStemloosBv 0 5).dochters 1 = [] := by decide

/-- Moeder 1 heeft 60 van de 100 stemmen in 2. Samen hebben 1 en 2 er 51 van de 100 in 3, geen van beide alleen. -/
def voorbeeldConcern : Concern :=
  { vennootschappen := [⟨1, 100, 0, 0, 0⟩, ⟨3, 100, 0, 0, 1000⟩, ⟨2, 100, 0, 0, 1000⟩]
    belangen := [{ houder := 1, van := 2, stemmen := 60, kapitaal := 600 }, { houder := 1, van := 3, stemmen := 20, kapitaal := 100 },
      { houder := 2, van := 3, stemmen := 31, kapitaal := 100 }] }

/-- **Een kleindochter is ook een dochter**, zelfs als moeder en dochter elk te weinig stemmen hebben. Voor de dochter zelf is zij dat niet. -/
theorem art2_24a_kleindochter : (voorbeeldConcern.dochters 1).contains 3 = true ∧ (voorbeeldConcern.dochters 1).contains 2 = true ∧
    voorbeeldConcern.dochters 2 = [] := by decide

/-- Art. 2:24b: een groep is "een economische eenheid waarin rechtspersonen en vennootschappen organisatorisch zijn verbonden". Beide zijn feiten. -/
@[artikel "2:24b"]
def art2_24b_groep (economischeEenheid organisatorischVerbonden : Bool) : Bool := economischeEenheid && organisatorischVerbonden

/-- Art. 2:24b, tweede zin: groepsmaatschappijen zijn "met elkaar in een groep … verbonden". `a` en `b`: het nummer van de groep
waarin elk zit (`art2_24b_groep`), `none` als hij in geen groep zit. -/
@[artikel "2:24b"]
def art2_24b_groepsmaatschappijen (a b : Option Nat) : Bool := a.isSome && a == b

/-- **Meer dan de helft van de stemmen maakt een dochter, maar nog geen groepsmaatschappij.** Een belegger die een bedrijf op afstand houdt, heeft een
dochter zonder groep. -/
theorem art2_24b_dochterZonderGroep (e : Bool) : (voorbeeldConcern.dochters 1).contains 2 = true ∧ art2_24b_groep e false = false := by
  refine ⟨by decide, by simp [art2_24b_groep]⟩

/-- Het kapitaal dat deze houders voor eigen rekening in `van` verschaffen of doen verschaffen, geteld voor artikel `voor`:
zonder de aandelen die volgens art. 2:24d niet meetellen. -/
@[artikel "2:24c" 1, artikel "2:24d" 1, artikel "2:24d" 2]
def Concern.kapitaalVan (c : Concern) (voor : String) (houders : List Nat) (van : Nat) : Nat :=
  ((c.belangen.filter fun b => b.van == van && houders.contains (b.houding.kapitaalBij b.houder) && b.stemrecht.teltMee voor).map
    (·.kapitaal)).sum

/-- Het geplaatste kapitaal van `v` voor artikel `voor`, zonder de aandelen die volgens art. 2:24d niet meetellen. Ook aandelen
die `v` zelf houdt, staan daarvoor in de belangen. -/
@[artikel "2:24d" 1, artikel "2:24d" 2]
def Concern.geplaatstVoor (c : Concern) (voor : String) (v : Vennootschap) : Nat :=
  v.kapitaal - ((c.belangen.filter fun b => b.van == v.nr && !b.stemrecht.teltMee voor).map (·.kapitaal)).sum

/-- Het kapitaal dat een rechtspersoon met zijn dochters voor eigen rekening in een ander steekt (art. 2:24c lid 1). -/
@[artikel "2:24c" 1]
def Concern.verschaftKapitaal (c : Concern) (moeder van : Nat) : Nat := c.kapitaalVan "24c" (moeder :: c.dochters moeder) van

/-- Art. 2:24c lid 1: een deelneming in een rechtspersoon: kapitaal verschaffen om "duurzaam verbonden te zijn ten dienste van de eigen werkzaamheid".
`duurzaam`: wat daarover vaststaat; `none` als niets is gebleken. Vanaf een vijfde van het geplaatste kapitaal wordt een deelneming vermoed. -/
@[artikel "2:24c" 1]
def Concern.deelneming (c : Concern) (moeder : Nat) (v : Vennootschap) (duurzaam : Option Bool) : Bool :=
  let k := c.verschaftKapitaal moeder v.nr
  decide (0 < k) && duurzaam.getD (decide (c.geplaatstVoor "24c" v ≤ 5 * k))

/-- Art. 2:24c lid 2: een deelneming in vennootschap `van`: "hij of een dochtermaatschappij" is daarin volledig aansprakelijke vennoot, of
anderszins vennoot met een duurzame band. `anderszinsVennoten`: de andere vennoten, elk met de vraag of hij vennoot is "teneinde met die
vennootschap duurzaam verbonden te zijn ten dienste van de eigen werkzaamheid". -/
@[artikel "2:24c" 2]
def Concern.deelnemingInVennootschap (c : Concern) (moeder van : Nat) (anderszinsVennoten : List (Nat × Bool)) : Bool :=
  let samen := moeder :: c.dochters moeder
  (c.samen samen van).any (·.volledigAansprakelijk) || anderszinsVennoten.any fun (wie, duurzaam) => samen.contains wie && duurzaam

/-- **Tien procent van moeder en tien procent van dochter is samen een vermoede deelneming.** De dochter alleen haalt de grens niet. Het vermoeden is te
weerleggen. -/
theorem art2_24c_samen : let v : Vennootschap := ⟨3, 100, 0, 0, 1000⟩
    voorbeeldConcern.deelneming 1 v none = true ∧ voorbeeldConcern.deelneming 2 v none = false ∧ voorbeeldConcern.deelneming 1 v (some false) = false ∧
    voorbeeldConcern.deelneming 2 v (some true) = true := by decide

/-- Een volledig aansprakelijke vennoot heeft altijd een deelneming, en de vennootschap is dan ook zijn dochter. -/
theorem art2_24c_vennoot (c : Concern) (m : Nat) (v : Vennootschap) (l : List (Nat × Bool))
    (h : (c.samen [m] v.nr).any (·.volledigAansprakelijk) = true) :
    c.deelnemingInVennootschap m v.nr l = true ∧ c.beheerst [m] v = true := by
  refine ⟨?_, by simp [Concern.beheerst, h]⟩
  simp only [Concern.samen, List.any_eq_true, List.mem_filter] at h
  obtain ⟨b, ⟨hb, hv⟩, ha⟩ := h
  simp only [Concern.deelnemingInVennootschap, Concern.samen, Bool.or_eq_true, List.any_eq_true, List.mem_filter]
  refine Or.inl ⟨b, ⟨hb, ?_⟩, ha⟩
  simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.and_eq_true] at hv ⊢
  exact ⟨by simp [hv.1], hv.2⟩

/-- **Is de dochter vennoot, dan heeft de moeder ook een deelneming in de vennootschap.** Een gewone vennoot heeft er een als de band
duurzaam is; een vennoot buiten het concern telt niet mee. -/
theorem art2_24c_dochterIsVennoot : let c : Concern := { voorbeeldConcern with
      belangen := { houder := 2, van := 4, volledigAansprakelijk := true } :: voorbeeldConcern.belangen }
    c.deelnemingInVennootschap 1 4 [] = true ∧ voorbeeldConcern.deelnemingInVennootschap 1 4 [] = false ∧
    voorbeeldConcern.deelnemingInVennootschap 1 4 [(2, true)] = true ∧
    voorbeeldConcern.deelnemingInVennootschap 1 4 [(2, false)] = false ∧
    voorbeeldConcern.deelnemingInVennootschap 1 4 [(9, true)] = false := by decide

/-- **Wie 250 van de 1000 aandelen heeft, waarvan 100 zonder stem volgens de wet, haalt het vermoeden niet**: 150 van 900 is minder dan een
vijfde. Zijn die 100 statutair stemloze bv-aandelen, dan tellen zij wel mee. Houdt een ander ze voor zijn rekening, dan doet hij verschaffen. -/
theorem art2_24d_deelneming : let v : Vennootschap := ⟨2, 0, 0, 0, 1000⟩
    let c (stem : StemrechtVoorTelling) (h : Aandeelhouding) : Concern := { vennootschappen := [v], belangen :=
      [{ houder := 1, van := 2, kapitaal := 150 }, { houder := 1, van := 2, kapitaal := 100, stemrecht := stem, houding := h }] }
    (c .wettelijkStemloos .eigenRekening).deelneming 1 v none = false ∧
    (c .statutairStemloosBv .eigenRekening).deelneming 1 v none = true ∧
    (c .stemgerechtigd (.voorRekeningVan 9 false)).deelneming 1 v none = false ∧
    (c .stemgerechtigd (.voorRekeningVan 9 false)).verschaftKapitaal 9 2 = 100 ∧
    (c .wettelijkStemloos .eigenRekening).geplaatstVoor "24c" v = 900 := by decide

/-- Bij de dochtertoets tellen statutair stemloze aandelen niet mee. Bij de
kapitaaltoets voor de deelneming uit art. 2:24c tellen zij wel mee. -/
theorem art2_24d_stemloosKapitaal :
    StemrechtVoorTelling.statutairStemloosBv.teltMee "24a" = false ∧
    StemrechtVoorTelling.statutairStemloosBv.teltMee "24c" = true ∧
    StemrechtVoorTelling.wettelijkStemloos.teltMee "24c" = false ∧
    StemrechtVoorTelling.statutairStemloosBv.teltMee "408 lid 1" = true := by decide

/-- **Twee bedrijven die allebei buiten een groep staan, zijn geen groepsmaatschappijen van elkaar.** Eén aandeel van de vijf is genoeg voor het
vermoeden van een deelneming; zonder kapitaal is er geen, hoe duurzaam de band ook is. -/
theorem art2_24b_24c_grens : let v : Vennootschap := ⟨2, 0, 0, 0, 5⟩
    let c (k : Nat) : Concern := { vennootschappen := [v], belangen := [{ houder := 1, van := 2, kapitaal := k }] }
    art2_24b_groepsmaatschappijen (some 7) (some 7) = true ∧ art2_24b_groepsmaatschappijen (some 7) (some 8) = false ∧
    art2_24b_groepsmaatschappijen none none = false ∧ art2_24b_groepsmaatschappijen (some 7) none = false ∧
    (c 1).deelneming 1 v none = true ∧ (c 0).deelneming 1 v (some true) = false := by decide

end Wetgeving.BurgerlijkWetboek
