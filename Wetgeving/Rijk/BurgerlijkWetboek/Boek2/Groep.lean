import Basis.Verwijzing

/-!
# Burgerlijk Wetboek Boek 2: dochter, groep en deelneming (art. 2:24a–2:24c)

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

Vennootschappen hebben een nummer. Aandelen die iemand voor een ander houdt of die zijn verpand, tellen bij degene die
`Aandeelhouding.stemmenBij` aanwijst; de lijst met belangen is de stand daarna.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Hoe iemand zijn aandelen houdt (art. 2:24a lid 3 en 4). -/
@[artikel "2:24a" 3, artikel "2:24a" 4]
inductive Aandeelhouding where
  | eigenRekening
  /-- Lid 3: voor rekening van een ander. `anderBepaalt`: die mag bepalen hoe de rechten worden gebruikt, of kan de aandelen naar zich toe halen. -/
  | voorRekeningVan (ander : Nat) (anderBepaalt : Bool)
  /-- Lid 4: verpand. `bepaalt`: de pandhouder mag bepalen hoe de rechten worden gebruikt; `gewoneLening`: het pand dekt een lening uit zijn gewone
  bedrijf; `eigenBelang`: hij heeft de rechten in eigen belang gebruikt. -/
  | verpand (pandhouder : Nat) (bepaalt gewoneLening eigenBelang : Bool)
  deriving DecidableEq, Repr

/-- Art. 2:24a lid 3 en 4: bij wie de rechten tellen. `none`: bij niemand. -/
@[artikel "2:24a" 3, artikel "2:24a" 4]
def Aandeelhouding.stemmenBij (houder : Nat) : Aandeelhouding → Option Nat
  | .eigenRekening => some houder
  | .voorRekeningVan ander b => if b then some ander else none
  | .verpand p b l e => if b && (!l || e) then some p else some houder

/-- **Een bank die geld uitleent tegen verpande aandelen, krijgt er niet vanzelf een dochter bij**: pas als zij de stemmen in haar eigen belang gebruikt. -/
theorem art2_24a_lid4_bank (houder bank : Nat) : (Aandeelhouding.verpand bank true true false).stemmenBij houder = some houder ∧
    (Aandeelhouding.verpand bank true true true).stemmenBij houder = some bank := ⟨rfl, rfl⟩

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
  stemmen : Nat := 0
  /-- Hoeveel bestuurders en commissarissen de houder kan benoemen of ontslaan, ook als iedereen stemt. Hij is lid of aandeelhouder. -/
  bestuurders : Nat := 0
  commissarissen : Nat := 0
  /-- Verschaft kapitaal, voor eigen rekening. -/
  kapitaal : Nat := 0
  /-- Lid 2: hij is vennoot en "volledig jegens schuldeisers aansprakelijk" in een vennootschap onder eigen naam. -/
  volledigAansprakelijk : Bool := false
  deriving DecidableEq, Repr

/-- De vennootschappen en wat zij in elkaar hebben. -/
structure Concern where
  vennootschappen : List Vennootschap
  belangen : List Belang
  deriving DecidableEq, Repr

/-- De belangen die deze houders samen in één vennootschap hebben. -/
def Concern.samen (c : Concern) (houders : List Nat) (van : Nat) : List Belang := c.belangen.filter fun b => houders.contains b.houder && b.van == van

/-- Art. 2:24a lid 1 en 2: deze houders kunnen "alleen of samen meer dan de helft" van de stemmen uitbrengen, of van de bestuurders of commissarissen
benoemen, of een van hen is als vennoot volledig aansprakelijk. -/
@[artikel "2:24a" 1, artikel "2:24a" 2]
def Concern.beheerst (c : Concern) (houders : List Nat) (v : Vennootschap) : Bool :=
  let b := c.samen houders v.nr
  decide (v.stemmen < 2 * (b.map (·.stemmen)).sum) || decide (v.bestuurders < 2 * (b.map (·.bestuurders)).sum) ||
    decide (v.commissarissen < 2 * (b.map (·.commissarissen)).sum) || b.any (·.volledigAansprakelijk)

/-- Art. 2:24a: de dochtermaatschappijen van `moeder`. Belangen van dochters tellen mee, dus er wordt net zo vaak opnieuw gekeken als er
vennootschappen zijn. -/
@[artikel "2:24a" 1, artikel "2:24a" 2]
def Concern.dochters (c : Concern) (moeder : Nat) : List Nat :=
  c.vennootschappen.foldl (fun ds _ => ((c.vennootschappen.filter fun v => v.nr != moeder && c.beheerst (moeder :: ds) v).map (·.nr))) []

/-- **Precies de helft is niet genoeg.** Wie niet meer dan de helft van de stemmen, bestuurders en commissarissen heeft en geen vennoot is, beheerst niet. -/
theorem art2_24a_helft (c : Concern) (hs : List Nat) (v : Vennootschap) (h1 : 2 * ((c.samen hs v.nr).map (·.stemmen)).sum ≤ v.stemmen)
    (h2 : 2 * ((c.samen hs v.nr).map (·.bestuurders)).sum ≤ v.bestuurders) (h3 : 2 * ((c.samen hs v.nr).map (·.commissarissen)).sum ≤ v.commissarissen)
    (h4 : (c.samen hs v.nr).any (·.volledigAansprakelijk) = false) : c.beheerst hs v = false := by
  simp only [Concern.beheerst, h4, Bool.or_false, Bool.or_eq_false_iff, decide_eq_false_iff_not, Nat.not_lt]
  exact ⟨⟨h1, h2⟩, h3⟩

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

/-- **Meer dan de helft van de stemmen maakt een dochter, maar nog geen groepsmaatschappij.** Een belegger die een bedrijf op afstand houdt, heeft een
dochter zonder groep. -/
theorem art2_24b_dochterZonderGroep (e : Bool) : (voorbeeldConcern.dochters 1).contains 2 = true ∧ art2_24b_groep e false = false := by
  refine ⟨by decide, by simp [art2_24b_groep]⟩

/-- Het kapitaal dat een rechtspersoon met zijn dochters voor eigen rekening in een ander steekt (art. 2:24c lid 1). -/
@[artikel "2:24c" 1]
def Concern.verschaftKapitaal (c : Concern) (moeder van : Nat) : Nat := ((c.samen (moeder :: c.dochters moeder) van).map (·.kapitaal)).sum

/-- Art. 2:24c lid 1: een deelneming in een rechtspersoon: kapitaal verschaffen om "duurzaam verbonden te zijn ten dienste van de eigen werkzaamheid".
`duurzaam`: wat daarover vaststaat; `none` als niets is gebleken. Vanaf een vijfde van het geplaatste kapitaal wordt een deelneming vermoed. -/
@[artikel "2:24c" 1]
def Concern.deelneming (c : Concern) (moeder : Nat) (v : Vennootschap) (duurzaam : Option Bool) : Bool :=
  let k := c.verschaftKapitaal moeder v.nr
  decide (0 < k) && duurzaam.getD (decide (v.kapitaal ≤ 5 * k))

/-- Art. 2:24c lid 2: een deelneming in een vennootschap: als volledig aansprakelijke vennoot, of als andere vennoot met een duurzame band. -/
@[artikel "2:24c" 2]
def art2_24c_lid2_inVennootschap (volledigAansprakelijk anderszinsVennoot duurzaam : Bool) : Bool := volledigAansprakelijk || (anderszinsVennoot && duurzaam)

/-- **Tien procent van moeder en tien procent van dochter is samen een vermoede deelneming.** De dochter alleen haalt de grens niet. Het vermoeden is te
weerleggen. -/
theorem art2_24c_samen : let v : Vennootschap := ⟨3, 100, 0, 0, 1000⟩
    voorbeeldConcern.deelneming 1 v none = true ∧ voorbeeldConcern.deelneming 2 v none = false ∧ voorbeeldConcern.deelneming 1 v (some false) = false ∧
    voorbeeldConcern.deelneming 2 v (some true) = true := by decide

/-- Een volledig aansprakelijke vennoot heeft altijd een deelneming, en de vennootschap is dan ook zijn dochter. -/
theorem art2_24c_vennoot (d a : Bool) (c : Concern) (m : Nat) (v : Vennootschap) (h : (c.samen [m] v.nr).any (·.volledigAansprakelijk) = true) :
    art2_24c_lid2_inVennootschap true a d = true ∧ c.beheerst [m] v = true := by simp [art2_24c_lid2_inVennootschap, Concern.beheerst, h]

/-- Art. 2:24d: een lidmaatschap of aandeel is stemgerechtigd, wettelijk
stemloos of stemloos door een statutaire regeling voor een bv (art. 2:228 lid 5). -/
@[artikel "2:24d" 1, artikel "2:24d" 2]
inductive StemrechtVoorTelling where
  | stemgerechtigd | wettelijkStemloos | statutairStemloosBv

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

/-- Bij de dochtertoets tellen statutair stemloze aandelen niet mee. Bij de
kapitaaltoets voor de deelneming uit art. 2:24c tellen zij wel mee. -/
theorem art2_24d_stemloosKapitaal :
    StemrechtVoorTelling.statutairStemloosBv.teltMee "24a" = false ∧
    StemrechtVoorTelling.statutairStemloosBv.teltMee "24c" = true ∧
    StemrechtVoorTelling.wettelijkStemloos.teltMee "24c" = false ∧
    StemrechtVoorTelling.statutairStemloosBv.teltMee "408 lid 1" = true := by decide

/-- Art. 2:24c en 2:24d lid 2: in de kapitaaltelling voor een deelneming
blijft statutair stemloos kapitaal van een bv meetellen. -/
@[artikel "2:24c" 1, artikel "2:24d" 2]
def Concern.verschaftKapitaalMetStemrecht (c : Concern) (moeder van : Nat)
    (stemrecht : Belang → StemrechtVoorTelling) : Nat :=
  (((c.samen (moeder :: c.dochters moeder) van).filter
    (fun belang => (stemrecht belang).teltMee "24c")).map (·.kapitaal)).sum

/-- De kapitaaltelling blijft gelijk als alle belangen statutair stemloze
bv-aandelen zijn. De dochterrelaties worden door deze kapitaaltelling niet gewijzigd. -/
theorem art2_24d_kapitaal (c : Concern) (moeder van : Nat) :
    c.verschaftKapitaalMetStemrecht moeder van (fun _ => .statutairStemloosBv) =
      c.verschaftKapitaal moeder van := by
  have h : (c.samen (moeder :: c.dochters moeder) van).filter (fun _ => true) =
      c.samen (moeder :: c.dochters moeder) van := List.filter_eq_self.mpr (fun _ _ => rfl)
  simp [Concern.verschaftKapitaalMetStemrecht, Concern.verschaftKapitaal, StemrechtVoorTelling.teltMee, h]

end Wetgeving.BurgerlijkWetboek
