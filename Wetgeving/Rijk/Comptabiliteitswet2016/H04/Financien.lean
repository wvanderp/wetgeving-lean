import Wetgeving.Rijk.Comptabiliteitswet2016.H04.Voorhang

/-!
# Comptabiliteitswet 2016: de minister van Financiën als toezichthouder en regelgever (art. 3.10, 4.11–4.16, 4.20, 5.9, 6.6, 6.8 en 7.40)

Bron: BWBR0039429, toestand van 4 juni 2026.
<https://wetten.overheid.nl/BWBR0039429/2026-06-04>
-/

namespace Wetgeving.Comptabiliteitswet2016

/-! ## Toezicht op de begroting (art. 4.11–4.13) -/

/-- Redenen van Financiën om bezwaar te maken tegen een ontwerpbegroting (art. 4.12 lid 4). -/
@[artikel "4.12" 4]
inductive Bezwaargrond where
  /-- a: strijdig met het algemene financiële beleid of doelmatig beheer. -/
  | financieelBeleid
  /-- b: het bedrag is te hoog of te laag voor het doel. -/
  | wanverhouding
  /-- c: het toezicht op het begrotingsbeheer geeft aanleiding. -/
  | uitToezicht
  | politiekOneens
  deriving DecidableEq, Repr

/-- Art. 4.12 lid 1 en 4 en 4.13 lid 2: moet Financiën bezwaar maken? "maakt bezwaar": het is een plicht, geen keuze. Dat geldt ook bij andere voorstellen met financiële gevolgen. -/
@[artikel "4.11" 1, artikel "4.12" 1, artikel "4.12" 4, artikel "4.13" 2]
def moetBezwaarMaken (gronden : List Bezwaargrond) : Bool := gronden.any (· != .politiekOneens)

/-- Art. 4.12 lid 2: mag een ministerie deze verplichting aangaan? Onder voorafgaand toezicht alleen met instemming van Financiën vooraf. -/
@[artikel "4.12" 2]
def magAangaan (artikelAangewezen financienStemdeVoorafIn : Bool) : Bool := !artikelAangewezen || financienStemdeVoorafIn

/-- Een voorstel, voornemen of toezegging van een minister (art. 4.13 lid 1). -/
@[artikel "4.13" 1]
structure Plan where
  /-- Een voorstel van wet over een begrotingsstaat valt erbuiten. -/
  begrotingswet : Bool
  financieleGevolgen : Bool
  /-- Het oordeel van Financiën: `none` als het er nog niet is, anders of het gunstig was. -/
  oordeel : Option Bool
  deriving DecidableEq, Repr

/-- Art. 4.13 lid 1: mag het plan naar de ministerraad of de Staten-Generaal? Het oordeel moet er zijn; dat het gunstig is, staat er niet. -/
@[artikel "4.13" 1]
def Plan.magNaarBuiten (p : Plan) : Bool := p.begrotingswet || !p.financieleGevolgen || p.oordeel.isSome

/-- **Financiën moet gehoord zijn, maar heeft geen veto over plannen.** Een negatief oordeel houdt een plan niet tegen. Over een aangewezen begrotingsartikel heeft het dat veto wel. -/
theorem financien_oordeelGeenVeto (b : Bool) : (Plan.mk false true (some b)).magNaarBuiten = true ∧ (Plan.mk false true none).magNaarBuiten = false ∧ (Plan.mk true true none).magNaarBuiten = true ∧ (Plan.mk false false none).magNaarBuiten = true ∧ magAangaan true false = false ∧ magAangaan true true = true ∧ magAangaan false false = true ∧
    moetBezwaarMaken [.politiekOneens] = false ∧ moetBezwaarMaken [.politiekOneens, .wanverhouding] = true ∧ moetBezwaarMaken [.financieelBeleid] = true ∧ moetBezwaarMaken [.uitToezicht] = true := by cases b <;> decide

/-! ## Informatie en toegang (art. 4.12 lid 3 en 4.14–4.16) -/

/-- Van wie Financiën iets wil. -/
@[artikel "4.14" 1, artikel "4.15" 1]
inductive Informatieplichtige where
  | minister | college
  deriving DecidableEq, Repr

/-- Een wijziging in de inrichting van begroting, jaarverslag, administratie of financieel-economische dienst (art. 4.14). -/
@[artikel "4.14" 1, artikel "4.14" 2]
structure Inrichtingswijziging where
  gemeld : Bool
  structureel : Bool
  overeenstemming : Bool
  deriving DecidableEq, Repr

/-- Art. 4.14: mag de wijziging? Voor ministers en colleges gelijk (`_van`). -/
@[artikel "4.14" 1, artikel "4.14" 2]
def Inrichtingswijziging.mag (w : Inrichtingswijziging) (_van : Informatieplichtige) : Bool := w.gemeld && (!w.structureel || w.overeenstemming)

/-- Art. 4.12 lid 3 en 4.15 lid 1 en 2: moet deze de informatie en toegang geven waar Financiën om vraagt? Alleen "Onze Ministers" staan genoemd. -/
@[artikel "4.12" 3, artikel "4.15" 1, artikel "4.15" 2]
def moetToegangGeven : Informatieplichtige → Bool
  | .minister => true
  | .college => false

/-- Art. 4.16: Financiën deelt zijn bedenkingen mee, ook als de informatie van een college kwam. Aan wie: "Onze Ministers". -/
@[artikel "4.16"]
def bedenkingenAan (heeftBedenkingen : Bool) : Option Informatieplichtige := if heeftBedenkingen then some .minister else none

/-- **De Tweede Kamer hoeft de minister van Financiën niet in haar boeken te laten kijken**, maar kan haar begroting ook niet zonder hem anders inrichten. -/
theorem college_eigenBoeken (s : Bool) : moetToegangGeven .college = false ∧ moetToegangGeven .minister = true ∧ (Inrichtingswijziging.mk true s false).mag .college = !s ∧ (Inrichtingswijziging.mk true s true).mag .college = true ∧ (Inrichtingswijziging.mk false s true).mag .college = false ∧
    bedenkingenAan true ≠ some .college ∧ bedenkingenAan false = none := by cases s <;> decide

/-! ## Regels stellen (art. 3.10, 4.20, 5.9, 6.6, 6.8 en 7.40) -/

/-- Waarover bij of krachtens deze wet regels komen. Waar art. 7.40 lid 3 fijner onderscheidt dan art. 4.20, staan de delen apart. -/
@[artikel "3.10", artikel "4.20" 1, artikel "4.20" 2, artikel "4.20" 4, artikel "4.20" 5, artikel "5.9", artikel "6.6", artikel "6.8"]
inductive Regelonderwerp where
  /-- Art. 4.20 lid 1 onder a. -/
  | inrichtingBegroting | inrichtingVerantwoording
  /-- Onder b. -/
  | begrotingsproces | verantwoordingsproces
  /-- Onder c. -/
  | begrotingsinformatie | verantwoordingsinformatie
  /-- Onder d. -/
  | begrotingsbeheer | financieelBeheer
  /-- Onder e. -/
  | begrotingsadministratie | andereAdministratie
  /-- Onder f. -/
  | rechtshandelingen
  /-- Lid 2 onder a tot en met g. -/
  | interdepartementaalOverleg | auditadvies | roerendMaterieel | afstoten | beleidsinstrumenten | beleidsonderzoek | agentschappen
  /-- Lid 4 onder a en b. -/
  | financieleDienst | auditdienst
  /-- Lid 5 onder a en b. -/
  | onroerendMaterieel | onroerendPrivaatrechtelijk
  /-- Art. 3.10. -/
  | foutenrapportage
  /-- Art. 5.9. -/
  | schatkistbankieren
  /-- Art. 6.6. -/
  | verslagenWettelijkeTaak
  /-- Art. 6.8. -/
  | toezichtSchatkistbankieren
  deriving DecidableEq, Repr

/-- Wie de regels stelt. -/
@[artikel "4.20" 1, artikel "4.20" 4, artikel "4.20" 5]
inductive Regelgever where
  | financien | volkshuisvesting
  /-- Bij (of krachtens) algemene maatregel van bestuur. -/
  | regering
  deriving DecidableEq, Repr

/-- Art. 3.10, 4.20, 5.9, 6.6 en 6.8: wie. -/
@[artikel "3.10", artikel "4.20" 1, artikel "4.20" 2, artikel "4.20" 4, artikel "4.20" 5, artikel "5.9", artikel "6.6", artikel "6.8"]
def Regelonderwerp.regelgever : Regelonderwerp → Regelgever
  | .onroerendMaterieel | .onroerendPrivaatrechtelijk => .volkshuisvesting
  | .financieleDienst | .auditdienst | .verslagenWettelijkeTaak => .regering
  | _ => .financien

/-- Zijn de regels verplicht ("stelt", "worden gesteld") of een keuze ("kan", "kunnen")? -/
@[artikel "3.10", artikel "4.20" 1, artikel "4.20" 2, artikel "4.20" 4, artikel "4.20" 5, artikel "5.9", artikel "6.6", artikel "6.8"]
def Regelonderwerp.verplicht : Regelonderwerp → Bool
  | .inrichtingBegroting | .inrichtingVerantwoording | .begrotingsproces | .verantwoordingsproces | .begrotingsinformatie | .verantwoordingsinformatie | .begrotingsbeheer | .financieelBeheer | .begrotingsadministratie | .andereAdministratie | .rechtshandelingen
  | .financieleDienst | .auditdienst | .foutenrapportage => true
  | _ => false

/-- Art. 4.20 lid 3: eerst op hoofdlijnen overleg met de Tweede Kamer: lid 1 onder a en c en lid 2 onder f. -/
@[artikel "4.20" 3]
def Regelonderwerp.overlegTweedeKamer : Regelonderwerp → Bool
  | .inrichtingBegroting | .inrichtingVerantwoording | .begrotingsinformatie | .verantwoordingsinformatie | .beleidsonderzoek => true
  | _ => false

/-- Art. 7.40 lid 3: overleg met de Rekenkamer over alle regels bij of krachtens deze wet, behalve de vier over de begroting zelf. -/
@[artikel "7.40" 3]
def Regelonderwerp.overlegRekenkamer : Regelonderwerp → Bool
  | .inrichtingBegroting | .begrotingsproces | .begrotingsbeheer | .begrotingsadministratie => false
  | _ => true

/-- Zijn de overleggen gevoerd die voor dit onderwerp nodig zijn? -/
@[artikel "4.20" 3, artikel "7.40" 3]
def Regelonderwerp.vaststelbaar (r : Regelonderwerp) (kamerOverlegd rekenkamerOverlegd : Bool) : Bool := (!r.overlegTweedeKamer || kamerOverlegd) && (!r.overlegRekenkamer || rekenkamerOverlegd)

/-- **Over de begroting praat Financiën met de Kamer, over de verantwoording ook met de Rekenkamer.** Er zijn drie onderwerpen waarover met geen van beide hoeft te worden overlegd, alle drie van de begrotingskant. -/
theorem regels_overleg (r : Regelonderwerp) : Regelonderwerp.inrichtingBegroting.vaststelbaar true false = true ∧ Regelonderwerp.inrichtingVerantwoording.vaststelbaar true false = false ∧ Regelonderwerp.inrichtingVerantwoording.vaststelbaar true true = true ∧
    (r.vaststelbaar false false = true ↔ r = .begrotingsproces ∨ r = .begrotingsbeheer ∨ r = .begrotingsadministratie) ∧ (r.vaststelbaar false true = false ↔ r ∈ [.inrichtingBegroting, .inrichtingVerantwoording, .begrotingsinformatie, .verantwoordingsinformatie, .beleidsonderzoek]) := by cases r <;> decide

/-- **Gebouwen horen bij Volkshuisvesting, meubels bij Financiën.** Voor zijn eigen controleur, de Auditdienst Rijk, kan Financiën de regels niet alleen schrijven: dat moet bij amvb. -/
theorem regels_wie (r : Regelonderwerp) : (r.regelgever = .volkshuisvesting ↔ r = .onroerendMaterieel ∨ r = .onroerendPrivaatrechtelijk) ∧ Regelonderwerp.roerendMaterieel.regelgever = .financien ∧ (r.regelgever = .regering ↔ r = .auditdienst ∨ r = .financieleDienst ∨ r = .verslagenWettelijkeTaak) ∧ Regelonderwerp.auditdienst.verplicht = true ∧
    (r.regelgever = .volkshuisvesting → r.verplicht = false) ∧ Regelonderwerp.foutenrapportage.verplicht = true ∧ (r.verplicht = false → r.overlegTweedeKamer = true → r = .beleidsonderzoek) ∧ Regelonderwerp.schatkistbankieren.verplicht = false ∧ Regelonderwerp.verslagenWettelijkeTaak.verplicht = false := by cases r <;> decide

/-- Een wettelijke regel buiten deze wet waarover met de Rekenkamer wordt overlegd (art. 7.40 lid 1 en 2). -/
@[artikel "7.40" 1, artikel "7.40" 2]
inductive Rekenkameronderwerp where
  /-- Lid 1 onder a: haar taken of bevoegdheden. -/
  | takenRekenkamer
  /-- Lid 1 onder b: een wet als bedoeld in art. 4.7 lid 3 onder a; `oprichting`: zij gaat over het oprichten van een rechtspersoon. -/
  | grondslagDeelneming (oprichting : Bool)
  /-- Lid 2: ontwerp-EU-regels; `overRekenkamers`. -/
  | euRegels (overRekenkamers : Bool)
  deriving DecidableEq, Repr

/-- Art. 7.40 lid 1 en 2: is overleg nodig? -/
@[artikel "7.40" 1, artikel "7.40" 2]
def Rekenkameronderwerp.overlegNodig : Rekenkameronderwerp → Bool
  | .takenRekenkamer => true
  | .grondslagDeelneming b | .euRegels b => b

/-- Art. 7.40 lid 1 en 2: met welke ministers de vakminister het samen doet. -/
@[artikel "7.40" 1, artikel "7.40" 2]
def Rekenkameronderwerp.samenMet : Rekenkameronderwerp → List Minister
  | .euRegels _ => [.buitenlandseZaken, .financien]
  | _ => [.financien]

/-- Art. 7.40 lid 4: de termijn voor het overleg is redelijk (oordeel). -/
@[artikel "7.40" 4]
def overlegGeldig (gevoerd redelijkeTermijn : Bool) : Bool := gevoerd && redelijkeTermijn

/-- **Aan de positie van de Rekenkamer wordt niet gesleuteld zonder haar te horen**, en Financiën zit er altijd bij. Een advies met een onredelijk korte termijn telt niet. -/
theorem rekenkamer_gehoord (r : Rekenkameronderwerp) (g : Bool) : r.samenMet.contains .financien = true ∧ Rekenkameronderwerp.takenRekenkamer.overlegNodig = true ∧ (r.samenMet.contains .buitenlandseZaken = true ↔ ∃ b, r = .euRegels b) ∧ overlegGeldig g false = false ∧ overlegGeldig true true = true ∧ overlegGeldig false true = false ∧
    (r.overlegNodig = false ↔ r = .grondslagDeelneming false ∨ r = .euRegels false) := by
  rcases r with _ | b | b
  · cases g <;> simp [Rekenkameronderwerp.samenMet, Rekenkameronderwerp.overlegNodig, overlegGeldig]
  all_goals cases b <;> cases g <;> simp [Rekenkameronderwerp.samenMet, Rekenkameronderwerp.overlegNodig, overlegGeldig]

end Wetgeving.Comptabiliteitswet2016
