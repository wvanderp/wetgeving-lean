import Wetgeving.Rijk.WetInlichtingenEnVeiligheidsdiensten2017.H02.Taken

/-!
# Wiv 2017: de bevoegdheden en wie toestemming geeft

Bron: zie `H01/Begrippen.lean`.

De wet verspreidt over § 3.2.3, § 3.2.5 en hoofdstuk 4 een groot aantal bevoegdheden, elk met een eigen regel over
toestemming en duur. Dit bestand zet die regels in één tabel: per bevoegdheid de vindplaats, wie toestemming mag geven, hoe
lang en of de toetsingscommissie meekijkt. Zo laat zich van de hele wet tegelijk bewijzen waar het toezicht vooraf ontbreekt.
De inhoudelijke eisen per bevoegdheid staan in `Inzet.lean` en `Communicatie.lean`.

Eén artikel levert meer regels op als de toestemming verschilt: observeren binnen een woning (art. 40 lid 3) is een andere
regel dan observeren daarbuiten (art. 40 lid 2).
-/

namespace Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017

/-- Een handeling waarvoor de wet een eigen toestemmingsregel heeft. -/
@[artikel "38", artikel "40", artikel "41", artikel "42", artikel "43", artikel "44", artikel "45", artikel "47", artikel
  "48", artikel "49", artikel "50",
  artikel "53", artikel "54", artikel "55", artikel "56", artikel "57", artikel "72", artikel "73"]
inductive Bevoegdheid where
  /-- Art. 38: stelselmatig gegevens over personen verzamelen uit open bronnen. -/
  | openBronnen
  /-- Art. 40 lid 1: observeren en volgen. -/
  | observeren
  /-- Art. 40 lid 3: observatie- en registratiemiddelen binnen een woning. -/
  | observerenInWoning
  /-- Art. 41: agenten. -/
  | agent
  /-- Art. 42 lid 1: besloten plaatsen en gesloten voorwerpen doorzoeken, identiteitsonderzoek aan voorwerpen. -/
  | doorzoeken
  /-- Art. 42 lid 4: een woning doorzoeken. -/
  | doorzoekenWoning
  /-- Art. 43 lid 1. -/
  | dnaOnderzoek
  /-- Art. 43 lid 4: langer wachten met het DNA-onderzoek. -/
  | dnaLangerWachten
  /-- Art. 43 lid 6: het DNA-resultaat voor iets anders gebruiken. -/
  | dnaVerdereVerwerking
  /-- Art. 44: brieven en andere geadresseerde zendingen openen. -/
  | brievenOpenen
  /-- Art. 45 lid 1: geautomatiseerde werken verkennen en binnendringen. -/
  | binnendringen
  /-- Art. 45 lid 5: binnendringen via het werk van een derde. -/
  | binnendringenViaDerde
  /-- Art. 45 lid 9: iemand opdragen gegevens in een geautomatiseerd werk te ontsleutelen. -/
  | ontsleutelopdrachtWerk
  /-- Art. 47: gericht aftappen. -/
  | tap
  /-- Art. 47 lid 8: militair verkeer uit of naar andere landen, zonder medewerking van een aanbieder. -/
  | tapMilitairVerkeer
  /-- Art. 48: onderzoeksopdrachtgericht ("bulk") aftappen. -/
  | bulkinterceptie
  /-- Art. 49 lid 1: kenmerken en identiteit bij de bulk vaststellen. -/
  | bulkVerkennen
  /-- Art. 49 lid 2: selectiecriteria vaststellen en verifiëren, nieuwe personen vinden. -/
  | bulkSelectieonderzoek
  /-- Art. 50 lid 1 onder a: selecteren uit de bulk, en dus de inhoud kennen. -/
  | bulkSelecteren
  /-- Art. 50 lid 1 onder b en lid 4: data-analyse op metagegevens die personen of organisaties moet identificeren. -/
  | bulkDataAnalyse
  /-- Art. 53 bij een gerichte tap: een aanbieder tot medewerking opdragen. -/
  | medewerkingTap
  /-- Art. 53 bij bulkinterceptie. -/
  | medewerkingBulk
  /-- Art. 54: opgeslagen telecommunicatie en andere opgeslagen gegevens opvragen. -/
  | opgeslagenGegevens
  /-- Art. 55: verkeersgegevens. -/
  | verkeersgegevens
  /-- Art. 56: naam, adres en nummer van een gebruiker. -/
  | gebruikersgegevens
  /-- Art. 57: iemand opdragen communicatie te ontsleutelen. -/
  | ontsleutelopdrachtCommunicatie
  /-- Art. 72: een rechtspersoon oprichten en inzetten. -/
  | rechtspersoon
  /-- Art. 73: maatregelen bevorderen of treffen. -/
  | maatregel
  deriving DecidableEq, Repr

namespace Bevoegdheid

def alle : List Bevoegdheid :=
  [.openBronnen, .observeren, .observerenInWoning, .agent, .doorzoeken, .doorzoekenWoning, .dnaOnderzoek, .dnaLangerWachten,
    .dnaVerdereVerwerking, .brievenOpenen, .binnendringen, .binnendringenViaDerde, .ontsleutelopdrachtWerk, .tap,
      .tapMilitairVerkeer,
    .bulkinterceptie, .bulkVerkennen, .bulkSelectieonderzoek, .bulkSelecteren, .bulkDataAnalyse, .medewerkingTap,
      .medewerkingBulk,
    .opgeslagenGegevens, .verkeersgegevens, .gebruikersgegevens, .ontsleutelopdrachtCommunicatie, .rechtspersoon, .maatregel]

theorem mem_alle (b : Bevoegdheid) : b ∈ alle := by cases b <;> decide

end Bevoegdheid

/-- Waar in de wet de bevoegdheid staat. Art. 27, 28, 30 en 71 verwijzen naar deze paragrafen. -/
@[artikel "28", artikel "71"]
inductive Paragraaf where
  /-- § 3.2.3: open bronnen. -/
  | openBronnen
  /-- § 3.2.5: bijzondere bevoegdheden. -/
  | bijzonder
  /-- Hoofdstuk 4: overige bijzondere bevoegdheden. -/
  | overigeBijzondere
  deriving DecidableEq, Repr

@[artikel "28", artikel "71"]
def Bevoegdheid.paragraaf : Bevoegdheid → Paragraaf
  | .openBronnen => .openBronnen
  | .rechtspersoon | .maatregel => .overigeBijzondere
  | _ => .bijzonder

/-- Een artikel en lid van deze wet. -/
abbrev Lid := Nat × Nat

/-- Het artikellid dat de toestemming regelt. -/
def Bevoegdheid.toestemmingslid : Bevoegdheid → Lid
  | .openBronnen => (38, 2)
  | .observeren => (40, 2)
  | .observerenInWoning => (40, 3)
  | .agent => (41, 2)
  | .doorzoeken => (42, 3)
  | .doorzoekenWoning => (42, 4)
  | .dnaOnderzoek => (43, 2)
  | .dnaLangerWachten => (43, 4)
  | .dnaVerdereVerwerking => (43, 6)
  | .brievenOpenen => (44, 1)
  | .binnendringen => (45, 3)
  | .binnendringenViaDerde => (45, 5)
  | .ontsleutelopdrachtWerk => (45, 10)
  | .tap => (47, 2)
  | .tapMilitairVerkeer => (47, 8)
  | .bulkinterceptie => (48, 2)
  | .bulkVerkennen | .bulkSelectieonderzoek => (49, 4)
  | .bulkSelecteren => (50, 2)
  | .bulkDataAnalyse => (50, 4)
  | .medewerkingTap | .medewerkingBulk => (53, 2)
  | .opgeslagenGegevens => (54, 2)
  | .verkeersgegevens => (55, 2)
  | .gebruikersgegevens => (56, 4)
  | .ontsleutelopdrachtCommunicatie => (57, 2)
  | .rechtspersoon => (72, 2)
  | .maatregel => (73, 2)

/-! ## Wie toestemming geeft -/

/-- Wie toestemming voor de inzet kan geven. -/
inductive Verlener where
  | rechtbankDenHaag
  | minister
  /-- Het hoofd van de dienst, namens de minister. -/
  | hoofd
  /-- Een ondergeschikte die het hoofd bij schriftelijk besluit heeft aangewezen. -/
  | aangewezenAmbtenaar
  deriving DecidableEq, Repr

/-- "Onze betrokken Minister of namens deze het hoofd van een dienst"; het hoofd kan ondergeschikten aanwijzen, en de
minister krijgt een afschrift van dat besluit. Deze formule staat woordelijk in art. 38, 40, 41, 42, 72 en 73. -/
@[artikel "38" 2, artikel "40" 2, artikel "41" 2, artikel "42" 3, artikel "72" 2, artikel "73" 2]
def doorgemandateerd : List Verlener := [.minister, .hoofd, .aangewezenAmbtenaar]

/-- Wie in een gewoon geval toestemming mag geven. Art. 56 eist geen toestemming, maar een opdracht "door of namens het hoofd". -/
@[artikel "38" 2, artikel "40" 2, artikel "40" 3, artikel "41" 2, artikel "42" 3, artikel "42" 4, artikel "43" 2, artikel
  "43" 4, artikel "43" 6,
  artikel "44" 1, artikel "45" 3, artikel "45" 5, artikel "45" 10, artikel "47" 2, artikel "47" 8, artikel "48" 2,
    artikel "49" 4, artikel "50" 2,
  artikel "50" 4, artikel "53" 2, artikel "54" 2, artikel "55" 2, artikel "56" 4, artikel "57" 2, artikel "72" 2, artikel "73" 2]
def Bevoegdheid.verleners : Bevoegdheid → List Verlener
  | .openBronnen | .observeren | .agent | .doorzoeken | .rechtspersoon | .maatregel => doorgemandateerd
  | .brievenOpenen => [.rechtbankDenHaag]
  | .tapMilitairVerkeer => [.hoofd]
  | .verkeersgegevens => [.minister, .hoofd]
  | .gebruikersgegevens => [.hoofd, .aangewezenAmbtenaar]
  | _ => [.minister]

/-! ## Hoe lang -/

/-- Hoe lang een toestemming ten hoogste geldt. -/
@[artikel "29" 1, artikel "72" 3]
inductive Geldigheid where
  | termijn (t : Termijn)
  /-- Art. 72 lid 3: de duur van het onderzoek, met de afbouw. -/
  | duurOnderzoek
  /-- Art. 56: een opdracht zonder toestemming heeft geen geldigheidsduur. -/
  | geen
  deriving DecidableEq, Repr

/-- De hoogste duur van een toestemming; steeds te verlengen met eenzelfde periode. Drie maanden is de hoofdregel van art. 29
lid 1. Voor art. 43 lid 4 geldt ook drie maanden, maar zonder "telkens"; `Bewaren.lean` rekent daarmee. -/
@[artikel "29" 1, artikel "41" 8, artikel "43" 4, artikel "44" 4, artikel "48" 2, artikel "49" 4, artikel "50" 2, artikel
  "50" 4, artikel "53" 3,
  artikel "72" 3]
def Bevoegdheid.geldigheid : Bevoegdheid → Geldigheid
  | .agent | .bulkinterceptie | .bulkVerkennen | .bulkDataAnalyse | .medewerkingBulk => .termijn (.jaren 1)
  | .rechtspersoon => .duurOnderzoek
  | .gebruikersgegevens => .geen
  | _ => .termijn (.maanden 3)

/-- De drie stappen van de bulk hebben een aflopende duur: binnenhalen en verkennen een jaar, zoeken en selecteren drie
maanden. Medewerking van een aanbieder duurt nooit langer dan de interceptie waarvoor zij nodig is. -/
theorem bulk_duur :
    Bevoegdheid.bulkinterceptie.geldigheid = .termijn (.jaren 1) ∧ Bevoegdheid.bulkSelecteren.geldigheid = .termijn (.maanden 3) ∧
      Bevoegdheid.medewerkingBulk.geldigheid = Bevoegdheid.bulkinterceptie.geldigheid ∧
      Bevoegdheid.medewerkingTap.geldigheid = Bevoegdheid.tap.geldigheid := by decide

/-! ## De toetsingscommissie (art. 32 lid 2 en 36 lid 1) -/

/-- Art. 32 lid 2 en 36 lid 1: de leden waarvan de toetsingscommissie de toestemming toetst, letterlijk overgenomen. Beide
artikelen geven dezelfde lijst. -/
@[artikel "32" 2, artikel "36" 1]
def art32_lid2_toestemmingen : List Lid :=
  [(40, 3), (42, 4), (43, 2), (43, 4), (45, 3), (45, 5), (45, 10), (47, 2), (48, 2), (49, 4), (50, 2), (50, 4), (53, 2),
    (54, 2), (57, 2)]

/-- Toetst de toetsingscommissie een toestemming voor deze bevoegdheid? -/
@[artikel "32" 1, artikel "32" 2, artikel "36" 1]
def Bevoegdheid.getoetst (b : Bevoegdheid) : Bool := art32_lid2_toestemmingen.contains b.toestemmingslid

/-- Elk lid op de lijst regelt echt een toestemming: er staat geen dode verwijzing op. -/
theorem art32_geenDodeVerwijzing : ∀ l ∈ art32_lid2_toestemmingen, ∃ b ∈ Bevoegdheid.alle, b.toestemmingslid = l := by decide

/-- De toetsingscommissie kijkt alleen naar toestemmingen die niemand anders dan de minister kan geven. Wat het hoofd of de
rechtbank mag toestaan, ziet zij nooit. -/
theorem art32_alleenMinister (b : Bevoegdheid) (h : b.getoetst = true) : b.verleners = [.minister] := by
  cases b <;> first | rfl | (exfalso; revert h; decide)

/-- **Bijna alles wat de minister zelf moet toestaan, wordt getoetst, op één ding na.** Verdere verwerking van een
DNA-resultaat (art. 43 lid 6), ook verstrekking aan een derde, vraagt toestemming van de minister, maar art. 32 noemt van
art. 43 alleen lid 2 en 4. -/
theorem art32_gat (b : Bevoegdheid) :
    (b.verleners = [.minister] ∧ b.getoetst = false) ↔ b = .dnaVerdereVerwerking := by
  cases b <;> decide

/-- Komt vóór de inzet iemand buiten de dienst en het ministerie eraan te pas? -/
@[artikel "32" 2, artikel "44" 1]
def Bevoegdheid.onafhankelijkVooraf (b : Bevoegdheid) : Bool := b.getoetst || b.verleners == [.rechtbankDenHaag]

/-- **Waar in een gewoon geval niemand van buiten vooraf meekijkt.** Hier hangt alles af van het toezicht achteraf. -/
theorem zonderOnafhankelijkeToets :
    Bevoegdheid.alle.filter (!·.onafhankelijkVooraf) =
      [.openBronnen, .observeren, .agent, .doorzoeken, .dnaVerdereVerwerking, .tapMilitairVerkeer, .verkeersgegevens,
        .gebruikersgegevens,
        .rechtspersoon, .maatregel] := by decide

/-- **De woning maakt het verschil.** Buiten een woning kan een aangewezen ambtenaar observeren en doorzoeken toestaan;
binnen een woning beslist de minister en toetst de commissie. -/
theorem woning_strenger :
    (Bevoegdheid.observeren.verleners.contains .aangewezenAmbtenaar ∧
      Bevoegdheid.doorzoeken.verleners.contains .aangewezenAmbtenaar) ∧
      ∀ b ∈ [Bevoegdheid.observerenInWoning, .doorzoekenWoning], b.verleners = [.minister] ∧ b.getoetst = true := by decide

end Wetgeving.WetInlichtingenEnVeiligheidsdiensten2017
