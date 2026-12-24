import Basis.Verwijzing
import Wetgeving.Rijk.WetOpDeIdentificatieplicht.H01.Documenten
import Wetgeving.Rijk.RegelingModelLegitimatiebewijsAwb.H01.Legitimatiebewijs

/-!
# Awb titel 5.2: toezicht op de naleving

Bron: BWBR0005537, toestand 2024-01-01_0, geldend op 9 februari 2024. Art. 5:11–5:20.
-/

namespace Wetgeving.Awb

/-- Art. 5:11: hoe iemand met het toezicht is belast. -/
@[artikel "5:11"]
inductive Toezichtgrondslag where
  /-- Rechtstreeks door een wettelijk voorschrift, zoals APV 6:2 lid 1. -/
  | bijWettelijkVoorschrift
  /-- Bij een besluit krachtens een wettelijk voorschrift, zoals APV 6:2 lid 2. `werkt`: het
  aanwijzingsbesluit is in werking (art. 3:40). -/
  | krachtensWettelijkVoorschrift (werkt : Bool)
  deriving DecidableEq, Repr

/-- Art. 5:11: toezichthouder ten aanzien van een voorschrift `v`. `belastMet` geeft voor welke
voorschriften het toezicht is opgedragen. -/
@[artikel "5:11"]
def art5_11_toezichthouder {V : Type} (g : Option Toezichtgrondslag) (belastMet : V → Bool)
    (v : V) : Bool :=
  belastMet v && match g with
    | none => false
    | some .bijWettelijkVoorschrift => true
    | some (.krachtensWettelijkVoorschrift werkt) => werkt

/-- Art. 5:15–5:19: de bevoegdheden van een toezichthouder. -/
@[artikel "5:15"]
inductive Toezichtbevoegdheid where
  | plaatsBetreden            -- 5:15
  | inlichtingenVorderen      -- 5:16
  | identiteitsbewijsVorderen -- 5:16a
  | zakelijkeGegevensInzien   -- 5:17
  | zakenOnderzoeken          -- 5:18
  | vervoermiddelOnderzoeken  -- 5:19
  deriving DecidableEq, Repr

/-- Art. 5:13 en 5:14: een toezichthouder mag een bevoegdheid gebruiken als dat redelijkerwijs
voor zijn taak nodig is en voorschrift of aanwijzingsbesluit haar niet uitsluit. -/
@[artikel "5:13", artikel "5:14"]
def art5_13_14_magUitoefenen (toezichthouder redelijkerwijsNodig : Bool)
    (uitgesloten : List Toezichtbevoegdheid) (b : Toezichtbevoegdheid) : Bool :=
  toezichthouder && redelijkerwijsNodig && !uitgesloten.contains b

/-- Art. 5:15 lid 1: elke plaats, behalve een woning zonder toestemming van de bewoner. -/
@[artikel "5:15" 1]
def art5_15_magBetreden (magUitoefenen woning toestemmingBewoner : Bool) : Bool :=
  magUitoefenen && (!woning || toestemmingBewoner)

/-- Art. 5:12: het legitimatiebewijs dat een toezichthouder bij zich draagt. -/
@[artikel "5:12"]
structure Legitimatiebewijs where
  /-- Lid 1: uitgegeven door het bestuursorgaan onder verantwoordelijkheid waarvan hij werkzaam is. -/
  uitgegevenDoorVerantwoordelijkOrgaan : Bool
  /-- Lid 3: wat op het bewijs staat, volgens het model van de ministeriële regeling. -/
  bewijs : RegelingModelLegitimatiebewijsAwb.Legitimatiebewijs
  deriving DecidableEq, Repr

/-- Art. 5:12 leden 1–3: het bewijs volgt het model, is aanwezig en wordt op verzoek getoond. -/
@[artikel "5:12"]
def art5_12_nageleefd (l : Option Legitimatiebewijs) (gevraagd getoond : Bool) : Bool :=
  l.any (fun l => l.uitgegevenDoorVerantwoordelijkOrgaan &&
    RegelingModelLegitimatiebewijsAwb.volgtModel l.bewijs) && (!gevraagd || getoond)

/-- Art. 5:12 lid 3, tweede zin: het bewijs bevat een foto en vermeldt in ieder geval naam en
hoedanigheid. Wie het model volgt, voldoet daaraan. -/
theorem art5_12_lid3_fotoNaamHoedanigheid (l : RegelingModelLegitimatiebewijsAwb.Legitimatiebewijs)
    (h : RegelingModelLegitimatiebewijsAwb.volgtModel l = true) :
    l.foto = true ∧ l.naam = true ∧ l.hoedanigheid = true := by
  simp only [RegelingModelLegitimatiebewijsAwb.volgtModel, RegelingModelLegitimatiebewijsAwb.art1_volledig,
    Bool.and_eq_true] at h
  simp_all

/-- Art. 5:16a: voldoet wat iemand toont aan de vordering van een identiteitsbewijs? -/
@[artikel "5:16a"]
def art5_16a_voldaan (getoond : Option WetOpDeIdentificatieplicht.Document) : Bool :=
  getoond.any WetOpDeIdentificatieplicht.art1_identiteitsbewijs

/-- Art. 5:20 leden 1–2: de plicht om mee te werken. `redelijk`: gevorderd bij de uitoefening van
zijn bevoegdheden, redelijkerwijs en binnen een redelijke termijn. -/
@[artikel "5:20"]
def art5_20_medewerkingsplicht (magUitoefenen redelijk geheimhoudingsplichtStaatInDeWeg : Bool) :
    Bool :=
  magUitoefenen && redelijk && !geheimhoudingsplichtStaatInDeWeg

/-- Een woning zonder toestemming vraagt een afzonderlijke bevoegdheid buiten art. 5:15, zoals
APV 6:3 met de Algemene wet op het binnentreden. -/
theorem art5_15_nietInWoning (m : Bool) : art5_15_magBetreden m true false = false := by
  cases m <;> rfl

/-- Zonder grondslag is niemand toezichthouder. -/
theorem art5_11_grondslagNodig {V : Type} (f : V → Bool) (v : V) :
    art5_11_toezichthouder none f v = false := by simp [art5_11_toezichthouder]

/-! ## Wat een toezichthouder bij elke bevoegdheid mag -/

/-- Handelingen die bij een bevoegdheid horen (art. 5:15–5:19). -/
@[artikel "5:15", artikel "5:16", artikel "5:17", artikel "5:18", artikel "5:19"]
inductive Toezichthandeling where
  /-- Art. 5:15 lid 1: benodigde apparatuur meenemen. -/
  | apparatuurMeenemen
  /-- Art. 5:15 lid 2: toegang met de sterke arm. `nodig`: zonder kan het niet. -/
  | toegangMetSterkeArm (nodig : Bool)
  /-- Art. 5:15 lid 3: zich laten vergezellen. `aangewezen`: door de toezichthouder zelf. -/
  | laatZichVergezellen (aangewezen : Bool)
  /-- Art. 5:16. -/
  | inlichtingenVorderen
  /-- Art. 5:16a. -/
  | identiteitsbewijsVorderen
  /-- Art. 5:17 lid 1: inzage. `zakelijk`: het gaat om zakelijke gegevens en bescheiden, niet om privéstukken. -/
  | inzageVorderen (zakelijk : Bool)
  /-- Art. 5:17 lid 2. -/
  | kopieren
  /-- Art. 5:17 lid 3 en 5:18 lid 4: voor korte tijd meenemen, als het niet ter plaatse kan en tegen schriftelijk
  bewijs. -/
  | gegevensMeenemen (terPlaatseMogelijk korteTijd bewijs : Bool)
  | zakenMeenemen (terPlaatseMogelijk korteTijd bewijs : Bool)
  /-- Art. 5:18 lid 1. -/
  | onderzoekenOpnemenOfBemonsteren
  /-- Art. 5:18 lid 2. -/
  | verpakkingOpenen
  /-- Art. 5:19 lid 1 en 2: het vervoermiddel of de lading. `taak`: hij heeft daar een toezichthoudende taak voor, of
  die lading wordt naar zijn redelijk oordeel vervoerd. -/
  | vervoermiddelOfLadingOnderzoeken (taak : Bool)
  /-- Art. 5:19 lid 3: wettelijk voorgeschreven bescheiden van de bestuurder. -/
  | bescheidenBestuurder (voorgeschreven taak : Bool)
  /-- Art. 5:19 lid 4: stilhouden en overbrengen. `volgensRegeling`: op de wijze van de ministeriële regeling (lid 5).
  -/
  | latenStilhouden (volgensRegeling : Bool)
  deriving DecidableEq, Repr

/-- Bij welke bevoegdheid de handeling hoort. -/
@[artikel "5:15", artikel "5:16", artikel "5:16a", artikel "5:17", artikel "5:18", artikel "5:19"]
def Toezichthandeling.bevoegdheid : Toezichthandeling → Toezichtbevoegdheid
  | .apparatuurMeenemen | .toegangMetSterkeArm _ | .laatZichVergezellen _ => .plaatsBetreden
  | .inlichtingenVorderen => .inlichtingenVorderen
  | .identiteitsbewijsVorderen => .identiteitsbewijsVorderen
  | .inzageVorderen _ | .kopieren | .gegevensMeenemen .. => .zakelijkeGegevensInzien
  | .zakenMeenemen .. | .onderzoekenOpnemenOfBemonsteren | .verpakkingOpenen => .zakenOnderzoeken
  | .vervoermiddelOfLadingOnderzoeken _ | .bescheidenBestuurder .. | .latenStilhouden _ => .vervoermiddelOnderzoeken

/-- Art. 5:15 lid 2–3 en 5:16–5:19: de handeling is toegestaan. `magUitoefenen` is de uitkomst van
`art5_13_14_magUitoefenen` voor elke bevoegdheid. -/
@[artikel "5:15" 2, artikel "5:15" 3, artikel "5:16", artikel "5:17" 1, artikel "5:17" 2, artikel "5:17" 3,
  artikel "5:18" 1, artikel "5:18" 2, artikel "5:18" 4, artikel "5:19" 1, artikel "5:19" 2, artikel "5:19" 3,
  artikel "5:19" 4, artikel "5:19" 5]
def Toezichthandeling.toegestaan (magUitoefenen : Toezichtbevoegdheid → Bool) (h : Toezichthandeling) : Bool :=
  magUitoefenen h.bevoegdheid && match h with
    | .toegangMetSterkeArm nodig => nodig
    | .laatZichVergezellen aangewezen => aangewezen
    | .inzageVorderen zakelijk => zakelijk
    | .gegevensMeenemen ter kort bewijs | .zakenMeenemen ter kort bewijs => !ter && kort && bewijs
    | .vervoermiddelOfLadingOnderzoeken taak => taak
    | .bescheidenBestuurder voorgeschreven taak => voorgeschreven && taak
    | .latenStilhouden volgensRegeling => volgensRegeling
    | _ => true

/-- Wat ter plaatse kan worden gekopieerd, mag niet mee. -/
theorem art5_17_lid3_terPlaatse (m : Toezichtbevoegdheid → Bool) (k b : Bool) :
    (Toezichthandeling.gegevensMeenemen true k b).toegestaan m = false := by simp [Toezichthandeling.toegestaan]

/-- De zorg voor monsters en resultaten (art. 5:18 lid 3, 5 en 6). -/
@[artikel "5:18" 3, artikel "5:18" 5, artikel "5:18" 6]
structure Art5_18_Monster where
  /-- Lid 3: de belanghebbende vroeg om een tweede monster, het was mogelijk, en geen voorschrift bepaalt anders. -/
  tweedeMonsterGevraagd : Bool := false
  tweedeMonsterMogelijk : Bool := true
  andersBepaald : Bool := false
  tweedeMonsterGenomen : Bool := false
  /-- Lid 5. -/
  teruggaveMogelijk : Bool
  teruggegeven : Bool
  /-- Lid 6. -/
  resultaatGevraagd : Bool := false
  zoSpoedigMogelijkMeegedeeld : Bool := false
  deriving DecidableEq, Repr

@[artikel "5:18" 3, artikel "5:18" 5, artikel "5:18" 6]
def Art5_18_Monster.inOrde (m : Art5_18_Monster) : Bool :=
  (!m.tweedeMonsterGevraagd || !m.tweedeMonsterMogelijk || m.andersBepaald || m.tweedeMonsterGenomen) &&
    (!m.teruggaveMogelijk || m.teruggegeven) && (!m.resultaatGevraagd || m.zoSpoedigMogelijkMeegedeeld)

/-- Art. 5:20 lid 3: weigert iemand de medewerking die hij moet geven, dan kan het bestuursorgaan onder
verantwoordelijkheid waarvan de toezichthouder werkzaam is, een last onder bestuursdwang opleggen (en dus ook een last
onder dwangsom, art. 5:32). Lid 4, over de rechtsgang, staat in `H08/Bevoegdheid.lean`. -/
@[artikel "5:20" 3]
def art5_20_lid3_lastMogelijk (verantwoordelijkOrgaan plicht meegewerkt : Bool) : Bool :=
  verantwoordelijkOrgaan && plicht && !meegewerkt

end Wetgeving.Awb
