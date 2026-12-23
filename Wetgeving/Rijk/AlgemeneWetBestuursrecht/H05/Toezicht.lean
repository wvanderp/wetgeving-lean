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

end Wetgeving.Awb
