import Wetgeving.Rijk.Gemeentewet.H05.Commissies
import Wetgeving.Rijk.Gemeentewet.H08.AlgemeneBepalingen
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H05.Toezicht

/-!
# Gemeentewet, hoofdstuk VIII: voorzien bij taakverwaarlozing (art. 123–124h)

Bron: BWBR0005416, toestand 1 oktober 2026.
<https://wetten.overheid.nl/BWBR0005416/2026-10-01>

Bestuursdwang (art. 125) staat in `H08/AlgemeneBepalingen.lean`.
-/

namespace Wetgeving.Gemeentewet

/-- Art. 123 lid 1–3: laat een bestuurscommissie een gevorderde beslissing liggen, dan voorziet het orgaan dat de bevoegdheden overdroeg.
Dat geldt alleen voor medebewind. -/
@[artikel "123" 1, artikel "123" 2, artikel "123" 3]
def art123_voorziet (overgedragenDoor : Orgaan) (b : Art108_Bevoegdheid) (nietOfNietNaarBehoren : Bool) : Option Orgaan :=
  if b == .medebewind && nietOfNietNaarBehoren then some overgedragenDoor else none

/-- Wie in de plaats van het gemeentebestuur treedt. -/
@[artikel "124" 1, artikel "124a" 1, artikel "124b" 1]
inductive Toezichthouder where
  | gedeputeerdeStaten | commissarisVanDeKoning
  /-- Onze Minister wie het aangaat. -/
  | minister
  deriving DecidableEq, Repr

/-- Een ministerie in de bijlage bij art. 124b, met de wetten waarvoor zijn minister de toezichthouder is. -/
@[artikel "124b" 1]
def bijlage124b : List (String × List String) :=
  [("BZK", ["Ambtenarenwet 2017", "Paspoortwet", "Wet algemene bepalingen burgerservicenummer",
      "hoofdstukken 1 en 4 van de Wet basisregistratie personen", "Kieswet", "Wet terugvordering staatssteun",
      "afdeling 20.5 van de Omgevingswet", "Bekendmakingswet",
      "Wet op de Nederlandse identiteitskaart"]),
    ("SZW", ["Participatiewet", "Wet inburgering 2021",
      "Wet inkomensvoorziening oudere en gedeeltelijk arbeidsongeschikte werkloze werknemers",
      "Wet inkomensvoorziening oudere en gedeeltelijk arbeidsongeschikte gewezen zelfstandigen",
      "Wet gemeentelijke schuldhulpverlening", "Wet sociale werkvoorziening", "Wet kinderopvang"]),
    ("IenM", ["Wet vervoer gevaarlijke stoffen", "Havenbeveiligingswet", "Wet basisregistratie adressen en gebouwen",
      "Wet basisregistratie grootschalige topografie"]),
    ("VWS", ["Alcoholwet", "Wet publieke gezondheid", "Wet maatschappelijke ondersteuning 2015", "Jeugdwet",
      "Wet op de jeugdverblijven", "Wet ambulancezorgvoorzieningen", "Wet marktordening gezondheidszorg"]),
    ("OCW", ["Wet op het primair onderwijs", "Wet voortgezet onderwijs 2020", "Wet op de expertisecentra",
      "Wet educatie en beroepsonderwijs"]),
    ("Financiën", ["Wet waardering onroerende zaken"]),
    ("VenJ", ["Wet veiligheidsregio's", "Jeugdwet", "Wet Centraal Orgaan opvang asielzoekers",
      "Wet gemeentelijke taak mogelijk maken asielopvangvoorzieningen", "Wet marktordening gezondheidszorg"])]

vereist WetTerugvorderingStaatssteun art "7" voor bijlage124b omdat "een van de wetten met toezicht door de minister"

/-- Art. 124b lid 1: de ministeries die voor een wet bevoegd zijn. -/
@[artikel "124b" 1]
def bevoegdeMinisteries (wet : String) : List String := (bijlage124b.filter (·.2.contains wet)).map (·.1)

/-- Elke wet in de bijlage heeft één minister, behalve de Jeugdwet en de Wet marktordening gezondheidszorg: die staan onder VWS en onder
Veiligheid en Justitie. -/
theorem bijlage124b_tweeMinisters :
    (bijlage124b.flatMap (·.2)).all (fun w => (bevoegdeMinisteries w).length == 1 ||
      ["Jeugdwet", "Wet marktordening gezondheidszorg"].contains w) = true ∧
    bevoegdeMinisteries "Jeugdwet" = ["VWS", "VenJ"] ∧
    bevoegdeMinisteries "Wet marktordening gezondheidszorg" = ["VWS", "VenJ"] := by decide +kernel

/-- Art. 124 lid 1 en 124b lid 1: wie voorziet: voor wetten in de bijlage de minister, anders gedeputeerde staten, of de commissaris van
de Koning als het de burgemeester betreft. -/
@[artikel "124" 1, artikel "124b" 1]
def toezichthouder (inBijlage : Bool) (verwaarlozer : Orgaan) : Toezichthouder :=
  if inBijlage then .minister else if verwaarlozer == .burgemeester then .commissarisVanDeKoning else .gedeputeerdeStaten

/-- Een verzoek van de minister om in te grijpen (art. 124a lid 1). -/
@[artikel "124a" 1]
structure Art124a_Verzoek where
  /-- De minister vindt ingrijpen gewenst wegens een zwaarwegend algemeen belang. -/
  zwaarwegendAlgemeenBelang : Bool
  /-- In overeenstemming met de Minister van BZK. -/
  overeenstemmingBZK : Bool
  /-- De laatste dag van de termijn voor gedeputeerde staten of de commissaris. -/
  termijn : Dag
  /-- De dag waarop zij toepassing gaven aan art. 124 lid 1. -/
  toegepast : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 124a lid 1: na een vruchteloos verzoek gaat de bevoegdheid over op de minister. -/
@[artikel "124a" 1]
def Art124a_Verzoek.overgegaan (v : Art124a_Verzoek) (dag : Dag) : Bool :=
  v.zwaarwegendAlgemeenBelang && v.overeenstemmingBZK && decide (v.termijn < dag) && !v.toegepast.any (· ≤ v.termijn)

/-- Wie op deze dag bevoegd is, na een eventueel verzoek. -/
@[artikel "124a" 1, artikel "124b" 1]
def bevoegdOp (inBijlage : Bool) (verwaarlozer : Orgaan) (v : Option Art124a_Verzoek) (dag : Dag) : Toezichthouder :=
  if v.any (·.overgegaan dag) then .minister else toezichthouder inBijlage verwaarlozer

/-- Wat het gemeentebestuur naliet (art. 124 lid 1). -/
@[artikel "124" 1]
structure Taakverwaarlozing where
  bevoegdheid : Art108_Bevoegdheid
  /-- Een beslissing, handeling of resultaat blijft uit, komt te laat of is niet naar behoren. -/
  inGebreke : Bool
  deriving DecidableEq, Repr

/-- Het besluit tot indeplaatsstelling (art. 124 lid 2–4). -/
@[artikel "124" 2, artikel "124" 3, artikel "124" 4]
structure Indeplaatsstelling where
  verwaarlozing : Taakverwaarlozing
  spoed : Bool := false
  /-- Lid 2: de laatste dag waarop het gemeentebestuur zelf nog kan voorzien. -/
  termijn : Dag
  /-- De dag waarop het gemeentebestuur alsnog heeft voorzien. -/
  alsnogVoorzien : Option Dag := none
  /-- Art. 124d: de dag van intrekking. -/
  ingetrokken : Option Dag := none
  /-- Lid 4: voornemen en besluit zijn in het juiste blad vermeld (`Toezichthouder.blad`) en aan de raad gezonden. -/
  medegedeeld : Bool := true
  deriving DecidableEq, Repr

/-- Art. 124 lid 1 en 2: mag het besluit op deze dag worden uitgevoerd? Behalve bij spoed pas als de termijn voorbij is en het
gemeentebestuur niet zelf heeft voorzien. -/
@[artikel "124" 1, artikel "124" 2, artikel "124" 3, artikel "124d"]
def Indeplaatsstelling.magUitvoeren (i : Indeplaatsstelling) (dag : Dag) : Bool :=
  i.verwaarlozing.bevoegdheid == .medebewind && i.verwaarlozing.inGebreke && (i.spoed || decide (i.termijn < dag)) &&
    !i.alsnogVoorzien.any (· ≤ dag) && !i.ingetrokken.any (· ≤ dag)

/-- In de autonome huishouding kan niemand in de plaats van het gemeentebestuur treden, ook niet bij spoed. -/
theorem Indeplaatsstelling.nooitAutonoom (i : Indeplaatsstelling) (d : Dag) (h : i.verwaarlozing.bevoegdheid = .autonomie) :
    i.magUitvoeren d = false := by
  simp [magUitvoeren, h]

/-- Het gemeentebestuur kan de ingreep tot het laatst afwenden door het zelf te doen. -/
theorem Indeplaatsstelling.afTeWenden (i : Indeplaatsstelling) (d : Dag) (h : i.alsnogVoorzien = some d) : i.magUitvoeren d = false := by
  simp [magUitvoeren, h]

/-- Art. 124 lid 3: bij een resultaat dat te laat dreigt te komen, noemt het besluit per onderdeel een termijn. Elk onderdeel dat niet op
tijd af is, neemt de toezichthouder over. `onderdelen`: termijn en dag waarop het klaar was. -/
@[artikel "124" 3]
def art124_lid3_overgenomen (onderdelen : List (Dag × Option Dag)) (dag : Dag) : List Nat :=
  (List.range onderdelen.length).filter fun i => match onderdelen[i]? with
    | some (t, klaar) => decide (t < dag) && !klaar.any (· ≤ t)
    | none => false

example : art124_lid3_overgenomen [(10, some 9), (20, none), (40, none)] 30 = [1] := by decide

/-- Een officieel publicatieblad. -/
inductive Publicatieblad where
  | gemeenteblad | provinciaalBlad | staatscourant
  deriving DecidableEq, Repr

/-- Art. 124 lid 4, 124a lid 2 en 124b lid 1: waar een indeplaatsstelling en het voornemen daartoe worden meegedeeld: in het blad van wie
ingrijpt. -/
@[artikel "124" 4, artikel "124a" 2, artikel "124b" 1]
def Toezichthouder.blad : Toezichthouder → Publicatieblad
  | .minister => .staatscourant
  | .gedeputeerdeStaten | .commissarisVanDeKoning => .provinciaalBlad

/-- Art. 124 lid 4 en 124b lid 2: wie bericht krijgt. De minister licht vooraf gedeputeerde staten in als het een wet uit de bijlage
is. -/
@[artikel "124" 4, artikel "124b" 2]
def mededelingInOrde (door : Toezichthouder) (inBijlage : Bool) (bladen : List Publicatieblad)
    (raad gedeputeerdeStatenVooraf : Bool) : Bool :=
  bladen.contains door.blad && raad && (!(inBijlage && door == .minister) || gedeputeerdeStatenVooraf)

/-- Wie alleen het gemeenteblad volgt, mist het: een mededeling daarin is niet genoeg. -/
theorem mededeling_gemeentebladNietGenoeg (door : Toezichthouder) (b r g : Bool) :
    mededelingInOrde door b [.gemeenteblad] r g = false := by
  cases door <;> simp [mededelingInOrde, Toezichthouder.blad]

/-- Art. 124c lid 1: bij de uitvoering heeft de toezichthouder de bevoegdheden van het verwaarlozende orgaan, niet meer. In rechte
vertegenwoordigt dan niet de burgemeester (art. 171) maar de commissaris de gemeente. -/
@[artikel "124c" 1]
def art124c_bevoegdheden {B : Type} (vanOrgaan : B → Bool) (b : B) : Bool := vanOrgaan b

/-- Art. 124 lid 1 en 124c lid 2: de kosten komen ten laste van de gemeente. Die haalt bij derden wat zij ook zelf had kunnen verhalen,
zo nodig bij dwangbevel. De rest betaalt zij. -/
@[artikel "124" 1, artikel "124c" 2]
def art124c_lastenGemeente (kosten verhaalbaarBijDerden : Nat) : Nat := kosten - verhaalbaarBijDerden

/-- Art. 124d: de toezichthouder kan het besluit intrekken als aannemelijk is dat het gemeentebestuur "zonder voorbehoud" zal voorzien.
Een plicht is het niet. -/
@[artikel "124d"]
def art124d_magIntrekken (aannemelijk zonderVoorbehoud : Bool) : Bool := aannemelijk && zonderVoorbehoud

/-- Art. 124e en 124g lid 2: de aangewezen ambtenaren mogen plaatsen betreden, inlichtingen en een identiteitsbewijs vorderen en gegevens
inzien (art. 5:15–5:17 Awb), zich aan art. 5:12 en 5:13 houdend. Zaken en voertuigen onderzoeken mogen zij niet. Interpretatiekeuze:
"5:15 tot en met 5:17" omvat ook het later ingevoegde art. 5:16a. -/
@[artikel "124e", artikel "124g" 2]
def toezichtambtenaarBevoegd (aangewezen redelijkerwijsNodig : Bool) (b : Awb.Toezichtbevoegdheid) : Bool :=
  aangewezen && redelijkerwijsNodig &&
    b ∈ [.plaatsBetreden, .inlichtingenVorderen, .identiteitsbewijsVorderen, .zakelijkeGegevensInzien]

/-- Het rechtsmiddel tegen een besluit dat de toezichthouder namens de gemeente nam (art. 124f). -/
@[artikel "124f" 1, artikel "124f" 2]
structure Rechtsgang where
  bezwaarBij : Toezichthouder
  verweerder : Toezichthouder
  deriving DecidableEq, Repr

/-- Art. 124f lid 1 en 2: bezwaar gaat naar de toezichthouder, en die is in beroep de verweerder. Het gemeentebestuur staat erbuiten. -/
@[artikel "124f" 1, artikel "124f" 2, artikel "124a" 2, artikel "124b" 1]
def Toezichthouder.rechtsgang (t : Toezichthouder) : Rechtsgang := ⟨t, t⟩

/-- Art. 124f lid 3: tegen het besluit dat namens hem is genomen, kan het gemeentebestuur niet in beroep. Tegen het besluit tot
indeplaatsstelling zelf sluit dit lid beroep niet uit. -/
@[artikel "124f" 3]
def art124f_lid3_beroepGemeentebestuur (tegenBesluitNamensOrgaan : Bool) : Bool := !tegenBesluitNamensOrgaan

/-- Wat de toezichthouder bij de uitvoering van het gemeentebestuur kan verlangen (art. 124g). -/
@[artikel "124g" 1, artikel "124g" 2]
inductive Medewerking where
  | aanwijzingOpvolgen
  /-- Gemeenteambtenaren ter beschikking stellen, "op eerste vordering". -/
  | ambtenarenLeveren
  | informatieGeven
  /-- Lid 2: faciliteiten voor de aangewezen ambtenaren. -/
  | faciliteiten
  deriving DecidableEq, Repr

/-- Art. 124g lid 1 en 2 naar de letter: ambtenaren en informatie op eerste vordering noemt lid 1 alleen bij gedeputeerde staten en de
commissaris, niet bij de minister. -/
@[artikel "124g" 1, artikel "124g" 2]
def Toezichthouder.kanVerlangen (t : Toezichthouder) : Medewerking → Bool
  | .ambtenarenLeveren | .informatieGeven => t != .minister
  | _ => true

/-- De minister staat dus zwakker dan de provincie, hoewel hij in haar plaats komt. De algemene plicht om mee te werken blijft. -/
theorem Toezichthouder.ministerZwakker :
    Toezichthouder.minister.kanVerlangen .informatieGeven = false ∧
    Toezichthouder.gedeputeerdeStaten.kanVerlangen .informatieGeven = true ∧
    Toezichthouder.minister.kanVerlangen .aanwijzingOpvolgen = true := by decide

/-- Art. 124h: regels over systematische informatie voor het toezicht kunnen bij AMvB op voordracht van de Minister van BZK; nadere regels
in een ministeriële regeling of provinciale verordening. -/
@[artikel "124h"]
def art124h_ontvanger (inBijlage : Bool) : Toezichthouder := if inBijlage then .minister else .gedeputeerdeStaten

end Wetgeving.Gemeentewet
