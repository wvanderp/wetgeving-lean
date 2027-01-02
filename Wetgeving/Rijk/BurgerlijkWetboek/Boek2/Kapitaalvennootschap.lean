import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Administratie
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Rechtsvormen

/-!
# Burgerlijk Wetboek Boek 2: wat de titels over nv en bv delen

Bron: BWBR0003045, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0003045/2026-07-01>

Stemmingen, beursnotering, het vermogen van de vennootschap en termijnen. Titel 4 (naamloze vennootschap) rekent ermee; titel 5 (besloten vennootschap) kan
dezelfde definities gebruiken. Bedragen zijn hele getallen in de eenheid die de gebruiker kiest, bijvoorbeeld eurocent.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Termijnen -/

/-- Iets is gedaan op of na `van` en uiterlijk op de laatste dag van een termijn die op die dag begint. Op korte termijnen past de Algemene termijnenwet. -/
def binnenTermijn (van : Dag) (duur : AlgemeneTermijnenwet.Termijnduur) (gedaan : Option Dag) : Bool :=
  gedaan.any fun d => decide (van ≤ d) && (AlgemeneTermijnenwet.einddag van duur).any (d ≤ ·)

/-- **Loopt een termijn van acht dagen af op een zondag, dan mag het maandag nog.** Vrijdag 2 oktober 2026 plus acht dagen is zaterdag de 10e; maandag de 12e is op tijd,
dinsdag niet. -/
theorem binnenTermijn_weekend : let d := Datum.nr ⟨2026, 10, 2⟩
    binnenTermijn d (.dagen 8) (some (d + 10)) = true ∧ binnenTermijn d (.dagen 8) (some (d + 11)) = false ∧ binnenTermijn d (.dagen 8) none = false := by
  decide +kernel

/-! ## Notering (art. 1:1 van de Wet op het financieel toezicht) -/

/-- Waar aandelen of certificaten van een vennootschap worden verhandeld. Boek 2 trekt de kring per artikel anders. Staan alleen certificaten
genoteerd, dan zegt `Notering.metMedewerking` of dat meetelt voor de artikelen die medewerking van de vennootschap eisen. -/
inductive Notering where
  | geen
  /-- Een gereglementeerde markt, zoals een effectenbeurs. -/
  | gereglementeerdeMarkt
  /-- Een multilaterale handelsfaciliteit. -/
  | multilateraleHandelsfaciliteit
  /-- Een vergelijkbaar systeem uit een staat die geen lidstaat is. -/
  | vergelijkbaarBuitenEU
  deriving DecidableEq, Repr

/-- "toegelaten tot de handel op een gereglementeerde markt": de smalle kring, bijvoorbeeld in art. 2:113 lid 5, 2:135a en 2:167. -/
@[artikel "2:113" 5, artikel "2:135a" 1, artikel "2:167" 1]
def Notering.beurs (n : Notering) : Bool := n == .gereglementeerdeMarkt

/-- "een gereglementeerde markt of een multilaterale handelsfaciliteit … of een … vergelijkbaar systeem": de ruime kring, bijvoorbeeld in art. 2:86c, 2:98 en 2:114b. -/
@[artikel "2:86c" 1, artikel "2:98" 2, artikel "2:114b" 1]
def Notering.ruim (n : Notering) : Bool := n != .geen

/-- "aandelen … of met medewerking van de vennootschap uitgegeven certificaten daarvan" (art. 2:113 lid 5, 2:135a lid 1 en 2:167 lid 1; art. 2:114b
lid 10 stelt alleen zulke certificaten met aandelen gelijk): de notering die voor die artikelen telt. Art. 2:86c lid 1 en 2:98 lid 9 noemen
certificaten zonder die eis. -/
@[artikel "2:113" 5, artikel "2:114b" 10, artikel "2:135a" 1, artikel "2:167" 1]
def Notering.metMedewerking (n : Notering) (aandelenGenoteerd certificatenMetMedewerking : Bool) : Notering :=
  if aandelenGenoteerd || certificatenMetMedewerking then n else .geen

/-- **Laat een aandeelhouder buiten de vennootschap om certificaten naar de beurs brengen, dan gelden de beursregels van art. 2:113 niet.** -/
theorem notering_metMedewerking (n : Notering) : (n.metMedewerking false false).beurs = false ∧ (n.metMedewerking false false).ruim = false ∧
    n.metMedewerking true false = n ∧ n.metMedewerking false true = n := by cases n <;> decide

vereist WetOpHetFinancieelToezicht art "1:1" voor Notering omdat "wat een gereglementeerde markt en een multilaterale handelsfaciliteit is"

/-- **Een notering in New York telt soms wel en soms niet.** Zij valt in de ruime kring en niet in de smalle; wie in de smalle valt, valt altijd in de ruime. -/
theorem notering_kringen (n : Notering) : (n.beurs = true → n.ruim = true) ∧ Notering.vergelijkbaarBuitenEU.ruim = true ∧
    Notering.vergelijkbaarBuitenEU.beurs = false ∧ Notering.multilateraleHandelsfaciliteit.beurs = false ∧ Notering.geen.ruim = false := by cases n <;> decide

/-! ## Stemmingen in de algemene vergadering -/

/-- De uitslag van een stemming. Kapitaal is het nominale bedrag aan geplaatste aandelen. -/
@[artikel "2:120" 1, artikel "2:120" 2]
structure Stemming where
  voor : Nat
  /-- "de uitgebrachte stemmen": voor en tegen samen, zonder onthoudingen. -/
  uitgebracht : Nat
  /-- Het kapitaal dat de voorstemmers vertegenwoordigen. -/
  kapitaalVoor : Nat := 0
  /-- Het kapitaal dat in de vergadering is vertegenwoordigd. -/
  vertegenwoordigd : Nat := 0
  /-- "het gehele geplaatste kapitaal". Net als bij `vertegenwoordigd` tellen aandelen waarvoor volgens de wet geen stem kan worden uitgebracht niet mee, zoals
  eigen aandelen van de vennootschap (art. 2:24d lid 1 en 2:118 lid 7); bij een bv ook stemrechtloze aandelen niet. -/
  geplaatst : Nat := 1
  deriving DecidableEq, Repr

/-- Art. 2:120 lid 1: de volstrekte meerderheid is meer dan de helft van de uitgebrachte stemmen. -/
@[artikel "2:120" 1]
def Stemming.volstrekt (s : Stemming) : Bool := decide (s.uitgebracht < 2 * s.voor)

/-- "een meerderheid van ten minste twee derden der uitgebrachte stemmen". -/
def Stemming.tweeDerden (s : Stemming) : Bool := decide (0 < s.uitgebracht ∧ 2 * s.uitgebracht ≤ 3 * s.voor)

/-- "met algemene stemmen … in een vergadering, waarin het gehele geplaatste kapitaal vertegenwoordigd is" (art. 2:114 lid 2, 2:115 lid 1 en 2:121). -/
@[artikel "2:114" 2, artikel "2:115" 1, artikel "2:121" 1]
def Stemming.eenstemmigVoltallig (s : Stemming) : Bool := decide (0 < s.uitgebracht ∧ s.voor = s.uitgebracht ∧ s.geplaatst ≤ s.vertegenwoordigd)

/-- "ten minste twee derden der uitgebrachte stemmen …, indien minder dan de helft van het geplaatste kapitaal in de vergadering is vertegenwoordigd"
(art. 2:96a lid 7, 2:99 lid 6 en 2:121a lid 1); anders is de volstrekte meerderheid genoeg. -/
@[artikel "2:96a" 7, artikel "2:99" 6, artikel "2:121a" 1]
def Stemming.zwaarderBijLageOpkomst (s : Stemming) : Bool := if 2 * s.vertegenwoordigd < s.geplaatst then s.tweeDerden else s.volstrekt

/-- "twee derden van de uitgebrachte stemmen die meer dan de helft van het geplaatste kapitaal vertegenwoordigen": zo zet de vergadering een kwaliteitseis of een bindende
voordracht opzij (art. 2:132 lid 2, 2:133 lid 2 en 2:142 lid 1). -/
@[artikel "2:132" 2, artikel "2:133" 2, artikel "2:142" 1]
def Stemming.doorbreekt (s : Stemming) : Bool := s.tweeDerden && decide (s.geplaatst < 2 * s.kapitaalVoor)

/-- "volstrekte meerderheid van de uitgebrachte stemmen, vertegenwoordigend ten minste een derde van het geplaatste kapitaal" (art. 2:158 lid 9 en 2:161a lid 1). -/
@[artikel "2:158" 9, artikel "2:161a" 1]
def Stemming.metDerdeKapitaal (s : Stemming) : Bool := s.volstrekt && decide (s.geplaatst ≤ 3 * s.kapitaalVoor)

/-- **De helft is geen meerderheid, en hoe minder mensen er komen, hoe meer er voor moeten zijn.** Zes van tien stemmen zijn genoeg als de helft van het kapitaal er is, en te
weinig als dat er net niet is. -/
theorem stemming_opkomst (u k : Nat) : Stemming.volstrekt { voor := u, uitgebracht := 2 * u } = false ∧
    Stemming.zwaarderBijLageOpkomst { voor := 6, uitgebracht := 10, vertegenwoordigd := k, geplaatst := 2 * k } = true ∧
    Stemming.zwaarderBijLageOpkomst { voor := 6, uitgebracht := 10, vertegenwoordigd := k, geplaatst := 2 * k + 1 } = false ∧
    Stemming.zwaarderBijLageOpkomst { voor := 6, uitgebracht := 9, vertegenwoordigd := k, geplaatst := 2 * k + 1 } = true := by
  simp [Stemming.volstrekt, Stemming.zwaarderBijLageOpkomst, Stemming.tweeDerden]

/-- **Precies de helft van het kapitaal doorbreekt een voordracht niet, precies een derde zegt wel het vertrouwen op.** -/
theorem stemming_kapitaal (k : Nat) : Stemming.doorbreekt { voor := 2, uitgebracht := 3, kapitaalVoor := k, geplaatst := 2 * k } = false ∧
    Stemming.doorbreekt { voor := 2, uitgebracht := 3, kapitaalVoor := k + 1, geplaatst := 2 * k + 1 } = true ∧
    Stemming.metDerdeKapitaal { voor := 2, uitgebracht := 3, kapitaalVoor := k, geplaatst := 3 * k } = true ∧
    Stemming.metDerdeKapitaal { voor := 2, uitgebracht := 3, kapitaalVoor := k, geplaatst := 3 * k + 1 } = false := by
  simp [Stemming.doorbreekt, Stemming.metDerdeKapitaal, Stemming.volstrekt, Stemming.tweeDerden]; omega

/-- **Wie iedereen meekrijgt terwijl iedereen er is, haalt elke meerderheid.** Blijft één aandeel weg, dan is er geen voltallige vergadering meer. -/
theorem stemming_eenstemmig (s : Stemming) (h : s.eenstemmigVoltallig = true) : s.volstrekt = true ∧ s.tweeDerden = true ∧
    ({ s with geplaatst := s.vertegenwoordigd + 1 } : Stemming).eenstemmigVoltallig = false := by
  simp [Stemming.eenstemmigVoltallig, Stemming.volstrekt, Stemming.tweeDerden] at *
  omega

/-! ## Het vermogen -/

/-- De stand van het vermogen volgens een balans of een tussentijdse opstelling. -/
@[artikel "2:98" 2, artikel "2:98c" 2, artikel "2:105" 2, artikel "2:108a"]
structure Vermogensstand where
  /-- Kan negatief zijn. -/
  eigenVermogen : Int
  /-- "het gestorte en opgevraagde deel van het kapitaal". -/
  gestortEnOpgevraagd : Nat
  /-- "de reserves die krachtens de wet of de statuten moeten worden aangehouden". -/
  verplichteReserves : Nat := 0
  deriving DecidableEq, Repr

/-- Wat vrij is: het eigen vermogen boven het gestorte en opgevraagde kapitaal en de verplichte reserves (art. 2:98 lid 2, 2:98c lid 2 onder b en 2:105 lid 2). -/
@[artikel "2:98" 2, artikel "2:98c" 2, artikel "2:105" 2]
def Vermogensstand.vrij (v : Vermogensstand) : Nat := (v.eigenVermogen - v.gestortEnOpgevraagd - v.verplichteReserves).toNat

/-- De stand nadat een bedrag de vennootschap heeft verlaten. -/
def Vermogensstand.na (v : Vermogensstand) (bedrag : Nat) : Vermogensstand := { v with eigenVermogen := v.eigenVermogen - bedrag }

/-- **Tot en met de vrije ruimte blijft het kapitaal gedekt, één eurocent meer niet.** Een negatief vermogen laat geen ruimte. -/
theorem Vermogensstand.vrij_grens (v : Vermogensstand) (b : Nat) (hb : 0 < b) :
    b ≤ v.vrij ↔ (v.gestortEnOpgevraagd + v.verplichteReserves : Int) ≤ (v.na b).eigenVermogen := by
  simp only [Vermogensstand.vrij, Vermogensstand.na]; omega

/-- **Twee keer uitkeren helpt niet**: wat de eerste keer weggaat, is de tweede keer niet meer vrij. -/
theorem Vermogensstand.vrij_na (v : Vermogensstand) (b : Nat) : (v.na b).vrij = v.vrij - b := by
  simp only [Vermogensstand.vrij, Vermogensstand.na]; omega

/-! ## Naam en jaarstukken -/

/-- Waarin een rechtspersoon zijn naam gebruikt. -/
@[artikel "2:56" 2, artikel "2:75" 1]
inductive Uiting where
  /-- "geschriften, gedrukte stukken en aankondigingen", zoals een brief, factuur of website. -/
  | geschrift
  | telegramOfReclame
  deriving DecidableEq, Repr

/-- Art. 2:56 lid 2 en 2:75 lid 1: hier moet de volledige naam staan. -/
@[artikel "2:56" 2, artikel "2:75" 1]
def Uiting.volledigeNaam (u : Uiting) : Bool := u == .geschrift

/-- De laatste dag voor het opmaken van de jaarrekening: zoveel maanden na het boekjaar, en langer als de vergadering dat wegens bijzondere omstandigheden besluit, tot een
maximum (art. 2:58 lid 1 en 2:101 lid 1). -/
@[artikel "2:58" 1, artikel "2:101" 1]
def opmaakUiterlijk (eindeBoekjaar : Dag) (maanden maxVerlenging verleend : Nat) (bijzondereOmstandigheden : Bool) : Dag :=
  maandenNaAfloop eindeBoekjaar (maanden + if bijzondereOmstandigheden then min verleend maxVerlenging else 0)

/-- "Ten laste van de door de wet voorgeschreven reserves mag een tekort slechts worden gedelgd voor zover de wet dat toestaat" (art. 2:58 lid 4 en 2:104). Uitkomst: het
deel van het tekort dat uit de reserves kan worden weggeboekt. -/
@[artikel "2:58" 4, artikel "2:104"]
def tekortDelgbaar (tekort vrijeReserves wettelijkeReserves daarvanToegestaan : Nat) : Nat := min tekort (vrijeReserves + min wettelijkeReserves daarvanToegestaan)

/-- **Een wettelijke reserve is geen spaarpot voor verliezen.** Staat de wet niets toe, dan tellen alleen de vrije reserves. -/
theorem tekortDelgbaar_wettelijk (t v w : Nat) : tekortDelgbaar t v w 0 = min t v ∧ tekortDelgbaar t v w w = min t (v + w) := by simp [tekortDelgbaar]

/-! ## Grenzen -/

/-- **Een termijn kan op de eerste dag al worden gehaald, en niet ervoor.** Een vergadering waarin niemand stemt, besluit niets. Iemand die alleen is en al het kapitaal heeft, is voltallig. -/
theorem grensgevallen : let d := Datum.nr ⟨2026, 9, 1⟩
    binnenTermijn d (.dagen 8) (some d) = true ∧ binnenTermijn d (.dagen 8) (some (d - 1)) = false ∧ Stemming.tweeDerden { voor := 0, uitgebracht := 0 } = false ∧
    Stemming.eenstemmigVoltallig { voor := 1, uitgebracht := 1, vertegenwoordigd := 100, geplaatst := 100 } = true ∧ Uiting.geschrift.volledigeNaam = true ∧
    opmaakUiterlijk (Datum.nr ⟨2025, 12, 31⟩) 6 4 9 true = Datum.nr ⟨2026, 10, 31⟩ ∧ opmaakUiterlijk (Datum.nr ⟨2025, 12, 31⟩) 6 4 9 false = Datum.nr ⟨2026, 6, 30⟩ := by decide +kernel

end Wetgeving.BurgerlijkWetboek
