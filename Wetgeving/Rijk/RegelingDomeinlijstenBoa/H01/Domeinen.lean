import Basis.Verwijzing

/-!
# Regeling domeinlijsten buitengewoon opsporingsambtenaar, art. 1 en 2 en Domein I (Openbare ruimte)

Bron: BWBR0041447, toestand 1 januari 2024, geldend op de peildatum 9 februari 2024.
<https://wetten.overheid.nl/BWBR0041447/2024-02-09>

De bijlage somt per domein de voorschriften op waarvan de boa overtredingen opspoort. Alleen Domein I is
uitgewerkt: daarnaar verwijst het Nissewaardse besluit voor het ROBT.

Keuzes:
* De eis van een handhavingsarrangement en die van instemming bij digitaal handhaven staan in punt 10 onder
  de regels voor fietsers en voetgangers, zonder letter of nummer. Het model past ze op heel punt 10 toe. De
  andere lezing is dat het arrangement alleen bij fietsers en voetgangers nodig is.
* "Artikelen 424 t/m 429" Sr en de andere reeksen omvatten ook de tussengevoegde artikelen, zoals
  426bis. Een toevoeging bij het laatste artikel van de reeks (429quater) valt erbuiten.
-/

namespace Wetgeving.RegelingDomeinlijstenBoa

/-- Een artikelnummer van het Wetboek van Strafrecht: 437ter is `⟨437, "ter"⟩`. -/
structure SrArtikel where
  nr : Nat
  toevoeging : String := ""
  deriving DecidableEq, Repr

/-- Domein I, punt 16: de artikelen van het Wetboek van Strafrecht. -/
@[artikel "1"]
def domeinI_16_strafrecht (a : SrArtikel) : Bool :=
  ([⟨175, ""⟩, ⟨184, ""⟩, ⟨184, "a"⟩, ⟨185, ""⟩, ⟨188, ""⟩, ⟨199, ""⟩, ⟨225, ""⟩, ⟨231, ""⟩, ⟨239, ""⟩,
    ⟨266, ""⟩, ⟨350, ""⟩, ⟨351, ""⟩, ⟨351, "bis"⟩, ⟨352, ""⟩, ⟨416, ""⟩, ⟨417, "bis"⟩, ⟨429, ""⟩,
    ⟨430, "a"⟩, ⟨435, ""⟩, ⟨437, ""⟩, ⟨437, "bis"⟩, ⟨437, "ter"⟩, ⟨438, ""⟩, ⟨443, ""⟩, ⟨447, "b"⟩,
    ⟨447, "c"⟩, ⟨447, "d"⟩, ⟨447, "e"⟩, ⟨453, ""⟩, ⟨461, ""⟩] : List SrArtikel).contains a ||
  (decide (424 ≤ a.nr) && decide (a.nr ≤ 428)) || (decide (458 ≤ a.nr) && decide (a.nr ≤ 460))

/-- Domein I, punt 16a: alleen voor de eigen veiligheid van de boa. -/
@[artikel "1"]
def domeinI_16a_strafrecht (a : SrArtikel) : Bool :=
  ([⟨177, ""⟩, ⟨179, ""⟩, ⟨180, ""⟩, ⟨181, ""⟩, ⟨182, ""⟩, ⟨284, ""⟩, ⟨285, ""⟩, ⟨300, ""⟩] :
    List SrArtikel).contains a

/-- Domein I, punt 10: het verkeer. -/
@[artikel "1"]
inductive Verkeersvoorschrift where
  /-- Art. 5 WVW 1994 en het RVV 1990, voor stilstaand verkeer. -/
  | stilstaand
  /-- Rijdend verkeer: een artikel van het RVV. -/
  | rijdendRvv (artikel : Nat)
  /-- Art. 62 RVV met een bord uit hoofdstuk C of D van bijlage I; `leefbaarheid`: in relatie tot de
  leefbaarheid. -/
  | geslotenOfRijrichting (leefbaarheid : Bool)
  /-- Fietsers en voetgangers: art. 35, 35a en 61a RVV, en art. 62 met 68 lid 1 onder c of 69 lid 1
  onder b. `nietGemotoriseerd`: het gaat om niet-gemotoriseerd verkeer of voetgangers. -/
  | fietserOfVoetganger (nietGemotoriseerd : Bool)
  deriving DecidableEq, Repr

@[artikel "1"]
def domeinI_10_verkeer : Verkeersvoorschrift → Bool
  | .stilstaand => true
  | .rijdendRvv a => [4, 5, 6, 8, 10, 28, 57, 60, 82].contains a
  | .geslotenOfRijrichting leefbaarheid => leefbaarheid
  | .fietserOfVoetganger nietGemotoriseerd => nietGemotoriseerd

/-- De uitzonderingen bij de Woningwet (punt 18) en bij omgevingsplanactiviteiten (punt 23). -/
@[artikel "1"]
structure Bouwfeit where
  /-- Begaan in samenhang met andere economische delicten. -/
  metAndereDelicten : Bool
  /-- Een omgevingsplanactiviteit die bestaat uit een milieubelastende activiteit. -/
  milieubelastend : Bool
  deriving DecidableEq, Repr

@[artikel "1"]
def Bouwfeit.toegestaan (b : Bouwfeit) : Bool := !b.metAndereDelicten && !b.milieubelastend

/-- Domein I, punt 23: de artikelen van de Omgevingswet, per opsommingsteken. -/
@[artikel "1"]
inductive Omgevingswetfeit where
  /-- Art. 2.38 en 4.3 lid 1 onder g. -/
  | lokaalVerbod
  /-- Art. 4.3 lid 1 onder a en 5.1 lid 1 onder a. -/
  | bouwen (feit : Bouwfeit)
  /-- Art. 4.3 lid 1 onder b en c, 5.1 lid 1 onder a en lid 2 onder c, 5.3 en 10.1 lid 1 Wm:
  `leefbaarheidOfLozing`: het feit raakt de leefbaarheid van de publieke ruimte, of is een lozing op of in
  de bodem, op een oppervlaktewaterlichaam of op een zuiveringtechnisch werk. -/
  | milieu (leefbaarheidOfLozing : Bool)
  /-- Art. 5.1 lid 1 onder a en 5.4: een vergunning is vereist voor het vellen van een houtopstand of voor
  handelsreclame. -/
  | vellenOfHandelsreclame
  deriving DecidableEq, Repr

@[artikel "1"]
def Omgevingswetfeit.toegestaan : Omgevingswetfeit → Bool
  | .lokaalVerbod | .vellenOfHandelsreclame => true
  | .bouwen feit => feit.toegestaan
  | .milieu leefbaarheidOfLozing => leefbaarheidOfLozing

/-- De voorschriften van Domein I, in de volgorde van de bijlage. -/
@[artikel "1"]
inductive DomeinI_Voorschrift where
  | besluitPersonenvervoer2000                         -- 1
  | binnenvaartpolitiereglementH7                      -- 2
  | binnenvaartwet                                     -- 3
  | alcoholwet                                         -- 4
  | huisvestingswet2014                                -- 5
  /-- 6: `aangewezen`: het bevoegde bestuursorgaan heeft hem daarvoor aangewezen. -/
  | verordeningOfKeur (aangewezen : Bool)
  | tabaksEnRookwarenwet                               -- 7
  | visserijwet1963                                    -- 8
  | vuurwerkbesluitArt2_3_6                            -- 9
  /-- 10: `arrangement`: de randvoorwaarden staan in een gezamenlijk handhavingsarrangement;
  `digitaalZonderInstemming`: digitale handhaving zonder instemming van het Parket Centrale Verwerking
  Openbaar Ministerie. -/
  | verkeer (voorschrift : Verkeersvoorschrift) (arrangement digitaalZonderInstemming : Bool)
  | wamArt30_34                                        -- 11
  | kansspelenTitelVA                                  -- 12
  | wetOpenbareManifestaties                           -- 13
  | wetPersonenvervoer2000Art72_73_74_82a_82b          -- 14
  | wetVeiligheidsregios                               -- 15
  /-- 16: `genoemdOnderdeel`: van art. 231 lid 2, van art. 266 met 267 onder 2° en van art. 435 onder 4°;
  bij de andere artikelen doet het er niet toe. -/
  | strafrecht (artikel : SrArtikel) (genoemdOnderdeel : Bool := true)
  /-- 16a: `genoemdOnderdeel`: van art. 300 alleen met 304 onder 3°. -/
  | strafrechtEigenVeiligheid (artikel : SrArtikel) (eigenVeiligheid : Bool)
      (genoemdOnderdeel : Bool := true)
  | winkeltijdenwet                                    -- 17
  | woningwet (feit : Bouwfeit)                        -- 18
  | wrakkenwet                                         -- 19
  | zondagswet                                         -- 20
  /-- 21: een ander feit, in een onderzoek of project waarmee een officier van justitie hem belastte, zolang
  dat duurt. -/
  | anderFeit (opgedragenEnLopend : Bool)
  | wetPubliekeGezondheidArt6d_lid8                    -- 22
  | omgevingswet (feit : Omgevingswetfeit)             -- 23
  deriving DecidableEq, Repr

/-- **Koppelpunt aanwijzing ROBT Nissewaard.** Art. 1 met de bijlage: het voorschrift hoort bij Domein I. -/
@[artikel "1"]
def domeinI_omvat : DomeinI_Voorschrift → Bool
  | .verordeningOfKeur aangewezen => aangewezen
  | .verkeer v arrangement digitaalZonderInstemming =>
      domeinI_10_verkeer v && arrangement && !digitaalZonderInstemming
  | .strafrecht a onderdeel =>
      domeinI_16_strafrecht a &&
        (onderdeel || !([⟨231, ""⟩, ⟨266, ""⟩, ⟨435, ""⟩] : List SrArtikel).contains a)
  | .strafrechtEigenVeiligheid a eigen onderdeel =>
      domeinI_16a_strafrecht a && eigen && (onderdeel || a != ⟨300, ""⟩)
  | .woningwet feit => feit.toegestaan
  | .anderFeit opgedragen => opgedragen
  | .omgevingswet feit => feit.toegestaan
  | _ => true

/-- Aanhef van Domein I: de boa mag het feit opsporen als dat noodzakelijk is voor zijn functie en taak en de
wet zich er niet tegen verzet. -/
@[artikel "1"]
def domeinI_magOpsporen (v : DomeinI_Voorschrift) (noodzakelijkVoorTaak wetVerzetZich : Bool) : Bool :=
  domeinI_omvat v && noodzakelijkVoorTaak && !wetVerzetZich

/-- Art. 2: waarnaar een akte of aanwijzing met een domein verwijst. -/
@[artikel "2"]
inductive Domeinlijst where
  /-- De Beleidsregels buitengewoon opsporingsambtenaar. -/
  | beleidsregels
  | dezeRegeling
  deriving DecidableEq, Repr

/-- Art. 2: een verwijzing naar een domein uit de Beleidsregels geldt als verwijzing naar het domein uit
deze regeling. -/
@[artikel "2"]
def art2_geldtAls (_ : Domeinlijst) : Domeinlijst := .dezeRegeling

/-- Mishandeling (art. 300 Sr) mag de boa alleen opsporen voor zijn eigen veiligheid; vernieling (art. 350)
altijd. Diefstal (art. 310) hoort niet bij Domein I. -/
example : domeinI_omvat (.strafrecht ⟨300, ""⟩) = false ∧
    domeinI_omvat (.strafrechtEigenVeiligheid ⟨300, ""⟩ true) = true ∧
    domeinI_omvat (.strafrecht ⟨350, ""⟩) = true ∧
    domeinI_omvat (.strafrecht ⟨310, ""⟩) = false ∧
    domeinI_omvat (.strafrecht ⟨426, "bis"⟩) = true := by decide

/-- Rijden door rood (art. 68 RVV) staat niet in de lijst voor rijdend verkeer; rijden op de stoep (art. 10
RVV) wel, met een handhavingsarrangement. -/
example : domeinI_omvat (.verkeer (.rijdendRvv 68) true false) = false ∧
    domeinI_omvat (.verkeer (.rijdendRvv 10) true false) = true ∧
    domeinI_omvat (.verkeer (.rijdendRvv 10) false false) = false := by decide

end Wetgeving.RegelingDomeinlijstenBoa
