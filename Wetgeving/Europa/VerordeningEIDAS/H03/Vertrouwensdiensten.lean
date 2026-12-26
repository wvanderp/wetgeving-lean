import Basis.Verwijzing

/-!
# eIDAS-verordening, art. 19 bis, 24, 46 ter: verleners van vertrouwensdiensten

Bron: geconsolideerde tekst van 18 oktober 2024 (CELEX 02014R0910-20241018).
<https://eur-lex.europa.eu/legal-content/NL/TXT/?uri=CELEX:02014R0910-20241018>

Een vertrouwensdienst geeft bijvoorbeeld certificaten voor handtekeningen uit. Art. 17, 18 en 19 zijn geschrapt; het toezicht staat nu in
art. 46 ter en de meldplicht in art. 19 bis en 24.
-/

namespace Wetgeving.VerordeningEIDAS

/-- Artikelen uit de oorspronkelijke tekst die niet meer bestaan. -/
def geschrapteArtikelen : List String := ["17", "18", "19"]

/-- Art. 19 bis lid 1 onder b en 24 lid 2 onder f ter: een inbreuk of verstoring met een aanzienlijk effect moet "onverwijld en in elk geval"
binnen 24 uur worden gemeld aan het toezichthoudend orgaan, of de verlener nu gekwalificeerd is of niet. -/
@[artikel "19 bis" 1, artikel "24" 2]
def meldingOpTijd (aanzienlijkEffect : Bool) (urenNaKennis : Option Nat) : Bool :=
  !aanzienlijkEffect || urenNaKennis.any (· ≤ 24)

/-- Niet melden is bij een ernstige storing nooit goed; na 24 uur is het te laat. -/
theorem melding_grens : meldingOpTijd true (some 24) = true ∧ meldingOpTijd true (some 25) = false ∧ meldingOpTijd true none = false := by
  decide

/-- Hoe een gekwalificeerde verlener iemands identiteit vaststelt voor een certificaat (art. 24 lid 1 bis). -/
@[artikel "24" 1]
inductive Identificatie where
  /-- a: de Europese portemonnee of een aangemeld middel met niveau "hoog". -/
  | portemonneeOfMiddelHoog
  /-- b: een gekwalificeerd certificaat, dat zelf op grond van a, c of d is afgegeven. -/
  | bestaandCertificaat (afgegevenOpGrondVanB : Bool)
  /-- c: een andere methode, bevestigd door een conformiteitsbeoordelingsinstantie. -/
  | andereMethode (bevestigd : Bool)
  /-- d: in persoon. -/
  | fysiekAanwezig
  /-- Een aangemeld middel met niveau "substantieel". Dat mocht volgens het oude lid 1 onder b. -/
  | middelSubstantieel
  deriving DecidableEq, Repr

/-- Art. 24 lid 1 bis: de methode is toegestaan. -/
@[artikel "24" 1]
def Identificatie.toegestaan : Identificatie → Bool
  | .portemonneeOfMiddelHoog | .fysiekAanwezig => true
  | .bestaandCertificaat viaB => !viaB
  | .andereMethode bevestigd => bevestigd
  | .middelSubstantieel => false

/-- **Certificaten stapelen kan niet**, en een inlogmiddel met niveau "substantieel" is niet meer genoeg. -/
theorem identificatie_strenger : (Identificatie.bestaandCertificaat true).toegestaan = false ∧
    Identificatie.middelSubstantieel.toegestaan = false := by decide

/-- Wanneer het toezichthoudend orgaan controleert (art. 46 ter lid 3). -/
@[artikel "46 ter" 3]
inductive Toezichtmoment where
  | vooraf | achteraf
  deriving DecidableEq, Repr

/-- Art. 46 ter lid 3: gekwalificeerde verleners vooraf en achteraf (a), andere alleen achteraf en na een melding (b). -/
@[artikel "46 ter" 3]
def art46ter_lid3_toezicht (gekwalificeerd melding : Bool) : List Toezichtmoment :=
  if gekwalificeerd then [.vooraf, .achteraf] else if melding then [.achteraf] else []

/-- Zonder signaal kijkt niemand naar een gewone verlener; vooraf wordt hij nooit gecontroleerd. -/
theorem art46ter_gewoneVerlener (m : Bool) :
    art46ter_lid3_toezicht false false = [] ∧ Toezichtmoment.vooraf ∉ art46ter_lid3_toezicht false m := by
  cases m <;> decide

end Wetgeving.VerordeningEIDAS
