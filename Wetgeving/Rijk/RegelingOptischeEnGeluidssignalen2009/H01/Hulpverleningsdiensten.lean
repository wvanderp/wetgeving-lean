import Basis.Verwijzing
import Wetgeving.Rijk.RVV1990.H02.Signalen

/-!
# Regeling optische en geluidssignalen 2009: aangewezen hulpverleningsdiensten (art. 1 en 2)

Bron: BWBR0025357, toestand 5 januari 2021 (`BWBR0025357_2021-01-05_0.xml` uit de
BWB-repository), geldend tot 1 juli 2026 en dus op de peildatum 9 februari 2024.
<https://wetten.overheid.nl/BWBR0025357/2024-02-09>

APV 5:33 lid 3 onder a zondert het gebruik uit door "andere krachtens artikel 29, eerste lid,
[RVV 1990] door de bevoegde minister aangewezen hulpverleningsdiensten". Dit is die aanwijzing.
-/

namespace Wetgeving.RegelingOptischeEnGeluidssignalen2009

/-- Art. 1 lid 2: de aangewezen diensten, met de beperkingen die daar staan. -/
@[artikel "1" 2]
inductive Dienst where
  /-- a: door de directie van het Rode Kruis aangewezen onderdelen van Noodhulp Nationaal. -/
  | rodeKruisNoodhulp
  /-- b: Stichting Sanquin, voor een spoedtransport van bloed of bloedproducten. -/
  | sanquin (spoedtransportBloed : Bool)
  /-- c: Prorail, voor ongevallen op het spoor. -/
  | prorail (ongevalOpSpoor : Bool)
  /-- d onder 1°. -/
  | veiligheidsregio
  /-- d onder 2°: operationele onderdelen van het Instituut Fysieke Veiligheid. -/
  | instituutFysiekeVeiligheid
  /-- d onder 3°. -/
  | landelijkOperationeelCoordinatiecentrum
  /-- e: Stafafdeling Beveiliging, Bewaking & Vervoer, Arrondissementale Stafdienst Amsterdam. -/
  | arrondissementaleStafdienstAmsterdam
  /-- f. -/
  | milieudienstZuidHollandZuid
  /-- g. -/
  | dcmrMilieudienstRijnmond
  /-- h: divisie Rotterdam Port Authority van Havenbedrijf Rotterdam N.V., uitrukwagens. -/
  | rotterdamPortAuthority (uitrukwagen : Bool)
  /-- i: functionarissen van de Landelijke Vervoersdienst Justitie of de Landelijke Bijzondere
  Bijstandsverlening, aangewezen door de minister van Veiligheid en Justitie. -/
  | dienstJustitieleInrichtingen (aangewezenFunctionaris : Bool)
  /-- j: het orgaancentrum, spoedeisend vervoer van transplantatieorganen of -teams. -/
  | orgaancentrum (spoedvervoerTransplantatie : Bool)
  /-- k: door de KNBRD aangewezen reddingsbrigades. -/
  | reddingsbrigade (aangewezenDoorKNBRD : Bool)
  /-- l: de Koninklijke Marechaussee. -/
  | marechaussee
  /-- l: andere bijstandseenheden, aangewezen door de minister van Defensie. -/
  | bijstandseenheidDefensie (aangewezen : Bool)
  /-- m. -/
  | militairGeneeskundigeDienst
  /-- n: Dienst Bedrijfsbeveiliging van TATA Steel IJmuiden B.V. -/
  | bedrijfsbeveiligingTataSteel
  /-- o onder 1°: de hoofdofficier van het landelijk parket. -/
  | hoofdofficierLandelijkParket
  /-- o onder 2°. -/
  | nederlandsForensischInstituut
  /-- p onder 1°–3°: milieuongevallendienst, radiologische dienst of incidentcoördinator van het
  RIVM. -/
  | rivm
  /-- q onder 1°: explosievenopruiming van Defensie. -/
  | explosievenopruimingDefensie
  /-- q onder 2°. -/
  | brandweerDefensie
  /-- q onder 3°: Coördinatiecentrum Expertise Arbeidsomstandigheden en Gezondheid, metingen bij
  stralingsincidenten. -/
  | ceag (metingStralingsincident : Bool)
  /-- q onder 4°: onderdelen van de CBRN-Responscapaciteit. -/
  | cbrnRespons
  /-- r: bedrijfsbrandweer van Schiphol of een luchthaven van nationale betekenis. -/
  | luchthavenbrandweer
  /-- s: weginspecteurs en officieren van dienst van Rijkswaterstaat. -/
  | rijkswaterstaat
  /-- Een dienst die niet in art. 1 lid 2 staat, bijv. een particuliere beveiliger. -/
  | overig
  deriving DecidableEq, Repr

/-- Art. 1 lid 2: de dienst is voor deze inzet aangewezen. -/
@[artikel "1" 2]
def art1_lid2_aangewezen : Dienst → Bool
  | .overig => false
  | .sanquin b | .prorail b | .rotterdamPortAuthority b | .dienstJustitieleInrichtingen b
  | .orgaancentrum b | .reddingsbrigade b | .bijstandseenheidDefensie b | .ceag b => b
  | _ => true

/-- Art. 2: wanneer sprake is van een dringende taak. -/
@[artikel "2"]
inductive Taak where
  /-- a: een voor de mens levensbedreigende situatie die directe hulp vergt. -/
  | levensbedreigend
  /-- b: het voorkomen van zo'n situatie of van ernstige schade aan gebouwen of goederen. -/
  | voorkomen
  /-- c: een ernstige verstoring van de openbare orde of de rechtsorde, waarvoor een directe en
  snelle inzet noodzakelijk is. -/
  | ernstigeOrdeverstoring
  | overig
  deriving DecidableEq, Repr

/-- Art. 2. -/
@[artikel "2"]
def art2_dringendeTaak (t : Taak) : Bool := t != .overig

/-- Art. 1: aangewezen zijn de diensten van lid 2, voor zover hun taak daarin voorziet
(`takenpakket`) en ingezet voor een dringende taak (lid 1 met art. 2). -/
@[artikel "1"]
def art1_aangewezen (d : Dienst) (takenpakket : Bool) (t : Taak) : Bool :=
  art1_lid2_aangewezen d && takenpakket && art2_dringendeTaak t

/-- Koppelpunt voor RVV 1990 art. 29 lid 1 en APV 5:33 lid 3 onder a: de aanwijzing vult de
"andere hulpverleningsdienst" van het RVV. De APV vraagt alleen of de dienst is aangewezen; of
zij op dat moment een dringende taak vervult, doet er voor de APV niet toe. -/
@[artikel "1" 2]
def art29_dienst (d : Dienst) : RVV1990.Art29_Dienst :=
  .andereHulpverleningsdienst (art1_lid2_aangewezen d)

/-- De RVV-bevoegdheid volgt nu uit de regeling. -/
theorem art29_lid1_uit_regeling (d : Dienst) :
    RVV1990.art29_lid1_dienst (art29_dienst d) = art1_lid2_aangewezen d := rfl

/-- Een weginspecteur van Rijkswaterstaat en de DCMR Milieudienst Rijnmond zijn aangewezen; een
provinciale weginspecteur of een boa van de gemeente staat niet op de lijst. -/
example : art1_lid2_aangewezen .rijkswaterstaat = true ∧
    art1_lid2_aangewezen .dcmrMilieudienstRijnmond = true ∧
    art1_lid2_aangewezen .overig = false := by decide

end Wetgeving.RegelingOptischeEnGeluidssignalen2009
