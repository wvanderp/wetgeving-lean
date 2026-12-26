import Basis.Verwijzing
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Minderjarigheid

/-!
# Burgerlijk Wetboek Boek 1, titel 2: het recht op de naam (art. 1:4–1:8)

Bron: BWBR0002656, toestand 5 juli 2025 (`BWBR0002656_2025-07-05_0.xml`).
<https://wetten.overheid.nl/BWBR0002656/2025-07-05>

De naam van de partner gebruiken (art. 1:9) staat in `Boek1/Naamgebruik.lean`. De naamskeuze is die van na 1 januari 2024: ouders
kunnen ook beide namen geven.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Voornamen (art. 1:4) -/

/-- Art. 1:4 lid 2: de ambtenaar weigert ongepaste voornamen, en geslachtsnamen die niet ook als voornaam gebruikelijk zijn. -/
@[artikel "1:4" 2]
def art1_4_weigeren (ongepast isGeslachtsnaam ookGebruikelijkeVoornaam : Bool) : Bool :=
  ongepast || (isGeslachtsnaam && !ookGebruikelijkeVoornaam)

/-- Art. 1:4 lid 1 en 3: de voornamen in de geboorteakte. `opgegeven` zijn paren (naam, geweigerd); blijft er niets over, dan geeft de
ambtenaar zelf namen. De tweede waarde zegt of de akte dat laatste vermeldt. -/
@[artikel "1:4" 1, artikel "1:4" 3]
def art1_4_voornamen (opgegeven : List (String × Bool)) (ambtshalve : List String) : List String × Bool :=
  match (opgegeven.filter (!·.2)).map (·.1) with
  | [] => (ambtshalve, true)
  | ns => (ns, false)

/-- Niemand blijft zonder voornaam, zolang de ambtenaar er zelf een weet. -/
theorem art1_4_nooitZonder (o : List (String × Bool)) (a : List String) (h : a ≠ []) : (art1_4_voornamen o a).1 ≠ [] := by
  unfold art1_4_voornamen; split <;> simp_all

/-- Art. 1:4 lid 4: de rechtbank kan de voornamen wijzigen op verzoek van de betrokkene of zijn wettelijke vertegenwoordiger. -/
@[artikel "1:4" 4]
def art1_4_lid4_wijzigen (verzoekBetrokkeneOfVertegenwoordiger rechtbankGelast : Bool) : Bool :=
  verzoekBetrokkeneOfVertegenwoordiger && rechtbankGelast

/-! ## De geslachtsnaam van een kind (art. 1:5) -/

/-- Een geslachtsnaam: een of twee delen. Een naam die van oudsher uit meer woorden bestaat, is hier één deel; twee delen betekent een
combinatie van namen van ouders in de zin van lid 14. -/
abbrev Geslachtsnaam := List String

/-- Lid 14: een combinatie neemt van elke kant hoogstens één deel. -/
@[artikel "1:5" 14]
def combinatie (a b k : Geslachtsnaam) : Bool :=
  match k with
  | [x, y] => (a.contains x && b.contains y) || (b.contains x && a.contains y)
  | _ => false

/-- Hoe de familierechtelijke betrekking met de ouders ontstaat. -/
@[artikel "1:5" 1, artikel "1:5" 2, artikel "1:5" 3, artikel "1:5" 4, artikel "1:5" 6]
inductive Naamgeval where
  /-- Lid 1: alleen een moeder. -/
  | eenOuder
  /-- Lid 2: erkenning of gerechtelijke vaststelling van het vaderschap. -/
  | erkenningOfVaststelling
  /-- Lid 3, eerste zin: adoptie door gehuwden van verschillend geslacht. -/
  | adoptieGehuwdManVrouw
  /-- Lid 3, tweede zin: adoptie door ongehuwden of door gehuwden van hetzelfde geslacht. -/
  | adoptieOverig
  /-- Lid 3, derde zin: adoptie door één persoon. -/
  | adoptieAlleen
  /-- Lid 3, vierde zin: adoptie door de partner van een ouder. -/
  | partneradoptie
  /-- Lid 4 en 5 onder a: geboorte met twee ouders. -/
  | geboorteTweeOuders
  /-- Lid 4 en 5 onder b: gezamenlijk gezag van rechtswege met een partner die geen ouder is (art. 1:253sa). -/
  | gezagArt253sa
  /-- Lid 6: de hertrouwde moeder ontkent het ouderschap van haar overleden partner. -/
  | ontkenningHertrouwd
  deriving DecidableEq, Repr

/-- Is het adoptie? Dan mag ook de eigen naam van het kind in de keuze. -/
def Naamgeval.adoptie : Naamgeval → Bool
  | .adoptieGehuwdManVrouw | .adoptieOverig | .adoptieAlleen | .partneradoptie => true
  | _ => false

/-- De namen waaruit gekozen wordt. -/
structure Naambronnen where
  /-- Naam van de moeder uit wie het kind is geboren, of van de enige of eerste (adoptief)ouder. -/
  moeder : Geslachtsnaam
  /-- Naam van de vader; lid 13 stelt de moeder die het kind niet heeft gebaard met hem gelijk. Bij lid 4 b en lid 6 de partner. -/
  vader : Geslachtsnaam
  /-- De naam die het kind al had. -/
  oorspronkelijk : Geslachtsnaam := []
  deriving DecidableEq, Repr

/-- De naam als niemand iets kiest. Lid 2, 3 en 5: bij geboorte met twee ouders en bij adoptie door man en vrouw die getrouwd zijn die van de
vader; bij erkenning die van de moeder; bij adoptie door één persoon die van de adoptant. -/
@[artikel "1:5" 1, artikel "1:5" 2, artikel "1:5" 3, artikel "1:5" 5, artikel "1:5" 6, artikel "1:5" 13]
def Naamgeval.zonderKeuze (n : Naambronnen) : Naamgeval → Geslachtsnaam
  | .eenOuder | .erkenningOfVaststelling | .gezagArt253sa | .adoptieAlleen => n.moeder
  | .adoptieGehuwdManVrouw | .geboorteTweeOuders | .ontkenningHertrouwd => n.vader
  | .adoptieOverig | .partneradoptie => n.oorspronkelijk

/-- Lid 2–4, 6 en 14: de namen die gekozen mogen worden. Wie alleen adopteert, kiest uit zijn eigen naam (`moeder`) en die van het kind; een tweede ouder is er niet. -/
@[artikel "1:5" 2, artikel "1:5" 3, artikel "1:5" 4, artikel "1:5" 6, artikel "1:5" 14]
def Naamgeval.keuzeToegestaan (n : Naambronnen) (g : Naamgeval) (k : Geslachtsnaam) : Bool :=
  g != .eenOuder &&
    (k == n.moeder || (g != .adoptieAlleen && (k == n.vader || combinatie n.moeder n.vader k)) ||
      (g.adoptie && (k == n.oorspronkelijk || combinatie n.moeder n.oorspronkelijk k ||
        (g != .adoptieAlleen && combinatie n.vader n.oorspronkelijk k))))

/-- Alles wat de naam bepaalt. -/
@[artikel "1:5" 7, artikel "1:5" 8, artikel "1:5" 9]
structure Naamsituatie where
  geval : Naamgeval
  bronnen : Naambronnen
  /-- Een gezamenlijke verklaring. Lid 9: van één ouder als de ander is overleden, wegens zijn toestand onder curatele staat of een mentor
  heeft; dan hoeft de ander niet mee te tekenen. -/
  keuzeOuders : Option Geslachtsnaam := none
  /-- Lid 8: de naam van het eerste kind van dezelfde ouders. -/
  eersteKind : Option Geslachtsnaam := none
  /-- Lid 7: het kind is zestien of ouder en verklaart zelf. -/
  leeftijd : Nat := 0
  keuzeKind : Option Geslachtsnaam := none
  deriving Repr

/-- Lid 8: bij adoptie mag in afwijking van het eerste kind steeds de eigen naam van het kind, los of gecombineerd met een naamdeel dat het
eerste kind ook heeft. -/
@[artikel "1:5" 8]
def Naamsituatie.afwijkendBijAdoptie (s : Naamsituatie) (eerste k : Geslachtsnaam) : Bool :=
  s.geval.adoptie && (k == s.bronnen.oorspronkelijk || combinatie eerste s.bronnen.oorspronkelijk k)

/-- **Art. 1:5: de geslachtsnaam van het kind.** Een kind van zestien kiest zelf (lid 7), een volgend kind volgt het eerste (lid 8), en anders
geldt een toegestane keuze van de ouders of de naam zonder keuze. Leeskeuze: lid 7 spreekt van een betrekking "met beide ouders" en geldt dus niet bij
adoptie door één persoon. Andere lezing: ook dan kiest een kind van zestien zelf, omdat lid 7 naar heel lid 3 verwijst. -/
@[artikel "1:5"]
def Naamsituatie.naam (s : Naamsituatie) : Geslachtsnaam :=
  let standaard := s.geval.zonderKeuze s.bronnen
  let mag (k : Geslachtsnaam) := s.geval.keuzeToegestaan s.bronnen k
  if s.geval == .eenOuder then standaard
  else if 16 ≤ s.leeftijd ∧ s.geval ≠ .adoptieAlleen then (s.keuzeKind.filter mag).getD standaard
  else match s.eersteKind with
    | some e => (s.keuzeOuders.filter fun k => mag k && s.afwijkendBijAdoptie e k).getD e
    | none => (s.keuzeOuders.filter mag).getD standaard

/-- **Kinderen van dezelfde ouders heten hetzelfde**: buiten adoptie en onder de zestien telt een andere keuze voor het tweede kind niet. -/
theorem art1_5_lid8_zelfdeNaam (s : Naamsituatie) (e : Geslachtsnaam) (h : s.eersteKind = some e) (a : s.geval.adoptie = false)
    (o : s.geval ≠ .eenOuder) (l : s.leeftijd < 16) : s.naam = e := by
  simp [Naamsituatie.naam, h, o, Nat.not_le.2 l, Naamsituatie.afwijkendBijAdoptie, a, Option.filter]
  cases s.keuzeOuders <;> simp

/-- **Namen worden niet langer met elke generatie** (lid 14): uit namen van hoogstens twee delen komt een naam van hoogstens twee delen. -/
theorem art1_5_lid14_hoogstensTwee (n : Naambronnen) (g : Naamgeval) (k : Geslachtsnaam) (m : n.moeder.length ≤ 2) (v : n.vader.length ≤ 2)
    (o : n.oorspronkelijk.length ≤ 2) (h : g.keuzeToegestaan n k = true) : k.length ≤ 2 := by
  have c (a b : Geslachtsnaam) (h : combinatie a b k = true) : k.length ≤ 2 := by
    unfold combinatie at h; split at h <;> simp_all
  simp only [Naamgeval.keuzeToegestaan, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h.2 with (h | ⟨_, h | h⟩) | ⟨_, (h | h) | ⟨_, h⟩⟩
  · exact h ▸ m
  · exact h ▸ v
  · exact c _ _ h
  · exact h ▸ o
  · exact c _ _ h
  · exact c _ _ h

/-- **Zwijgen kiest voor de vader als de ouders getrouwd zijn, en voor de moeder als hij heeft erkend.** Dezelfde ouders, dezelfde stilte, een
andere naam. -/
theorem art1_5_zwijgen (n : Naambronnen) :
    ({ geval := .geboorteTweeOuders, bronnen := n } : Naamsituatie).naam = n.vader ∧
      ({ geval := .erkenningOfVaststelling, bronnen := n } : Naamsituatie).naam = n.moeder := ⟨rfl, rfl⟩

/-- **Wie alleen adopteert, geeft het kind zijn naam tenzij hij iets anders verklaart; adopteren twee ongehuwden, dan houdt het kind zijn eigen naam.** Sinds 1 juli 2025 kan ook de
enige adoptant de oude naam van het kind laten staan. -/
theorem art1_5_lid3_alleen (n : Naambronnen) :
    ({ geval := .adoptieAlleen, bronnen := n } : Naamsituatie).naam = n.moeder ∧
      ({ geval := .adoptieOverig, bronnen := n } : Naamsituatie).naam = n.oorspronkelijk ∧
      ({ geval := .adoptieAlleen, bronnen := n, keuzeOuders := some n.oorspronkelijk } : Naamsituatie).naam = n.oorspronkelijk := by
  simp [Naamsituatie.naam, Naamgeval.zonderKeuze, Naamgeval.keuzeToegestaan, Naamgeval.adoptie, Option.filter]

/-- **Wie alleen adopteert, kan geen naam van een ander doorgeven, ook niet van een partner die niet mee adopteert.** Alleen zijn eigen naam en die van het kind doen mee, los of samen. -/
theorem art1_5_lid3_geenDerde :
    let n : Naambronnen := ⟨["De Vries"], ["Smit"], ["Jansen"]⟩
    ([["Smit"], ["De Vries", "Smit"], ["Smit", "Jansen"]].any (Naamgeval.adoptieAlleen.keuzeToegestaan n)) = false ∧
      ([["De Vries"], ["Jansen"], ["De Vries", "Jansen"], ["Jansen", "De Vries"]].all (Naamgeval.adoptieAlleen.keuzeToegestaan n)) = true := by decide

/-- **Een kind van zeventien kiest zelf zijn naam als twee mensen het adopteren, maar niet als één persoon dat doet**: lid 7 noemt alleen de betrekking "met beide ouders". -/
theorem art1_5_lid7_eenAdoptant :
    let s : Naamsituatie := { geval := .adoptieGehuwdManVrouw, bronnen := ⟨["De Vries"], ["Smit"], ["Jansen"]⟩, leeftijd := 17, keuzeKind := some ["Jansen"] }
    s.naam = ["Jansen"] ∧ { s with geval := .adoptieAlleen }.naam = ["De Vries"] := by decide

example : ({ geval := .geboorteTweeOuders, bronnen := ⟨["De Vries"], ["Smit", "Bakker"], []⟩,
             keuzeOuders := some ["De Vries", "Bakker"] } : Naamsituatie).naam = ["De Vries", "Bakker"] ∧
    ({ geval := .geboorteTweeOuders, bronnen := ⟨["De Vries"], ["Smit", "Bakker"], []⟩,
       keuzeOuders := some ["De Vries", "Smit", "Bakker"] } : Naamsituatie).naam = ["Smit", "Bakker"] := by decide

/-- Lid 9: een ouder verklaart alleen als de ander vóór het laatste moment is overleden zonder dat gekozen is, wegens zijn lichamelijke of
geestelijke toestand onder curatele staat, of een mentor heeft. Curatele wegens drank of drugs telt dus niet. -/
@[artikel "1:5" 9]
def art1_5_lid9_alleen (overledenZonderKeuze curateleWegensToestand mentorschap : Bool) : Bool :=
  overledenZonderKeuze || curateleWegensToestand || mentorschap

/-- Lid 10 en 12: soms bepaalt een koninklijk besluit de naam: ouders onbekend (tot dan een voorlopige naam), of een kind uit een huwelijk met
een lid van het koninklijk huis. -/
@[artikel "1:5" 10, artikel "1:5" 12]
def art1_5_bijKoninklijkBesluit (oudersOnbekend uitHuwelijkKoninklijkHuis : Bool) : Bool := oudersOnbekend || uitHuwelijkKoninklijkHuis

/-- Lid 11: krijgt een kind van een adellijke vader door lid 2–9 niet zijn naam, dan gaat de adeldom niet over. **Bij een combinatienaam zegt
de tekst niet of dat "zijn geslachtsnaam" is.** Hier: nee, alleen de hele naam telt; ruim gelezen (`ookDeel`) telt een deel ook. -/
@[artikel "1:5" 11]
def art1_5_lid11_adeldom (vader kind : Geslachtsnaam) (ookDeel : Bool := false) : Bool :=
  kind == vader || (ookDeel && kind.any vader.contains)

/-- De twee lezingen lopen uiteen bij een combinatienaam, die pas sinds 2024 kan. -/
theorem art1_5_lid11_lezingen :
    art1_5_lid11_adeldom ["Van Hogendorp"] ["De Vries", "Van Hogendorp"] = false ∧
      art1_5_lid11_adeldom ["Van Hogendorp"] ["De Vries", "Van Hogendorp"] true = true := by decide

/-! ## Bewijs, wijziging en misbruik (art. 1:6–1:8) -/

/-- Art. 1:6: de geboorteakte bewijst de geslachtsnaam dwingend; andere stukken leggen het af. -/
@[artikel "1:6"]
def art1_6_bewezenNaam (akte : Option Geslachtsnaam) (anders : Option Geslachtsnaam) : Option Geslachtsnaam := akte <|> anders

/-- Art. 1:7 lid 1 en 2: de Koning wijzigt een naam op verzoek van de persoon of zijn vertegenwoordiger, of stelt een onbekende naam vast. De
gronden staan in een AMvB (lid 5). -/
@[artikel "1:7" 1, artikel "1:7" 2, artikel "1:7" 5]
def art1_7_kan (verzoek naamOnbekend grondVolgensAmvb : Bool) : Bool := verzoek && (naamOnbekend || grondVolgensAmvb)

/-- Art. 1:7 lid 3: de wijziging werkt door naar een kind dat op de dag van het besluit minderjarig is en onder het gezag van de
betrokkene staat. -/
@[artikel "1:7" 3]
def art1_7_lid3_volgtKind (geboren besluit : Datum) (onderZijnGezag : Bool) : Bool := art1_233_minderjarig geboren besluit && onderZijnGezag

/-- Art. 1:7 lid 4: een naam van de Koning blijft staan na een latere erkenning of vaststelling van het ouderschap. -/
@[artikel "1:7" 4]
def art1_7_lid4_naam (vanDeKoning : Option Geslachtsnaam) (naErkenning : Geslachtsnaam) : Geslachtsnaam := vanDeKoning.getD naErkenning

/-- Art. 1:7 lid 6: wie het voornemen tot inwilliging hoort. Die mededeling geldt als beschikking. -/
@[artikel "1:7" 6]
inductive Naamvoornemenontvanger where
  | verzoeker
  /-- Degene wiens geslachtsnaam is verzocht. -/
  | naamgever
  | ouders
  /-- Degene aan wie de minderjarige zijn huidige naam rechtstreeks ontleent. -/
  | huidigeNaamgever
  deriving DecidableEq, Repr

@[artikel "1:7" 6]
def Naamvoornemenontvanger.krijgtBericht (minderjarig : Bool) : Naamvoornemenontvanger → Bool
  | .verzoeker | .naamgever => true
  | .ouders | .huidigeNaamgever => minderjarig

/-- Art. 1:7 lid 7: twintig weken voor de mededeling. -/
@[artikel "1:7" 7]
def art1_7_lid7_uiterlijk (verzoek : Dag) : Dag := verzoek + weken 20

/-- Art. 1:8: andermans naam voeren is onrechtmatig als het zonder toestemming is en de schijn wekt die ander te zijn of bij zijn geslacht of
gezin te horen. Alleen dezelfde naam hebben is dus niet genoeg. -/
@[artikel "1:8"]
def art1_8_onrechtmatig (toestemming wektSchijn : Bool) : Bool := !toestemming && wektSchijn

end Wetgeving.BurgerlijkWetboek
