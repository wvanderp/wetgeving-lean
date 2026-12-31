import Basis.Verwijzing
import Wetgeving.Rijk.Binnenvaartpolitiereglement.H01.AlgemeneBepalingen

/-!
# Binnenvaartpolitiereglement, hoofdstuk 8: snelle motorboten, waterskiën en watersport

Bron en keuzes: zie `H01/Begrippen`. Hoofdstuk 8 legt verplichtingen op de eigenaar of houder
(art. 8.04), de bestuurder (art. 8.05) en de schipper (art. 8.07) van een snelle motorboot, en
op zwemmers en andere watersporters (art. 8.08).
-/

namespace Wetgeving.Binnenvaartpolitiereglement

/-! ## Art. 8.01–8.03: registratie en inrichting -/

/-- Art. 8.01 lid 1 en 2: registratie ten name van de eigenaar bij de aangewezen instelling, met
registratieteken en registratiebewijs; het bewijs is tijdens het varen aan boord. -/
@[artikel "8.01"]
def art8_01_nageleefd (geregistreerdOpNaamEigenaar bewijsAanBoord varend : Bool) : Bool :=
  geregistreerdOpNaamEigenaar && (!varend || bewijsAanBoord)

/-- Art. 8.02: het registratieteken: letters en een nummer, ten minste 150 mm hoog, 100 mm
breed en 20 mm stamdikte, aan beide zijden, goed waarneembaar en in een afwijkende kleur. Lid 2:
als de constructie dat niet toelaat, ten minste 100, 60 en 15 mm. -/
@[artikel "8.02"]
structure Registratieteken where
  hoogte : Nat     -- mm
  breedte : Nat    -- mm
  stamdikte : Nat  -- mm
  beideZijden : Bool
  waarneembaarEnAfwijkendeKleur : Bool
  deriving DecidableEq, Repr

@[artikel "8.02"]
def art8_02_voldoet (t : Registratieteken) (constructieBeperkt : Bool) : Bool :=
  let (h, b, s) := if constructieBeperkt then (100, 60, 15) else (150, 100, 20)
  decide (h ≤ t.hoogte) && decide (b ≤ t.breedte) && decide (s ≤ t.stamdikte) &&
    t.beideZijden && t.waarneembaarEnAfwijkendeKleur

/-- Art. 8.03 onder a–f: de inrichting van een snelle motorboot. -/
@[artikel "8.03"]
structure Art8_03_Inrichting where
  /-- a: geen gevaar voor brand of ontploffing en geen hinder door rook, damp of walm. -/
  brandveiligEnZonderWalm : Bool
  /-- b: uitlaatgassen door een behoorlijk geluiddempende voorziening. -/
  geluiddemper : Bool
  /-- c: deugdelijke en doelmatige stuurinrichting. -/
  stuurinrichting : Bool
  /-- d: dodemansknop (bij onderbreken van de besturing direct (nagenoeg) stilstand), niet nodig
  bij een gesloten binnenbesturing. -/
  dodemansinrichting : Bool
  geslotenBinnenbesturing : Bool := false
  /-- e: een reddingsvest onder handbereik voor iedere opvarende. -/
  reddingsvesten : Nat
  opvarenden : Nat
  /-- f: een deugdelijk brandblusapparaat. -/
  brandblusser : Bool
  deriving DecidableEq, Repr

@[artikel "8.03"]
def art8_03_voldoet (i : Art8_03_Inrichting) : Bool :=
  i.brandveiligEnZonderWalm && i.geluiddemper && i.stuurinrichting &&
    (i.dodemansinrichting || i.geslotenBinnenbesturing) &&
    decide (i.opvarenden ≤ i.reddingsvesten) && i.brandblusser

/-- Art. 8.04 en 8.07: wie mede verantwoordelijk is. De eigenaar of houder voor 8.01–8.03, de
schipper voor 8.05 en 8.06; de bestuurder (8.05) zelf. -/
@[artikel "8.04", artikel "8.07"]
def art8_verantwoordelijken (artikel : String) : List Verantwoordelijke :=
  match artikel with
  | "8.01" | "8.02" | "8.03" => [.schipper, .eigenaarOfHouder]
  | "8.05" => [.bestuurder, .schipper]
  | "8.06" => [.schipper]
  | _ => [.schipper]

/-- **Een gesloten stuurhut maakt de dodemansknop overbodig**, bij de inrichting (8.03 onder d) en bij het varen (8.05 lid 1 onder b). Een vest per opvarende blijft verplicht. -/
theorem art8_03_geslotenStuurhut (i : Art8_03_Inrichting) (d : Bool) (h : i.opvarenden > i.reddingsvesten) :
    art8_03_voldoet { i with geslotenBinnenbesturing := true, dodemansinrichting := d } = false ∧
      art8_03_voldoet { i with geslotenBinnenbesturing := true, dodemansinrichting := d, reddingsvesten := i.opvarenden } =
        art8_03_voldoet { i with geslotenBinnenbesturing := true, dodemansinrichting := true, reddingsvesten := i.opvarenden } := by
  have : ¬ i.opvarenden ≤ i.reddingsvesten := Nat.not_le.2 h
  simp [art8_03_voldoet, this]

/-- Het bewijs hoeft alleen tijdens het varen aan boord te zijn (8.01 lid 2); geregistreerd zijn moet altijd. -/
theorem art8_01_bewijs (bewijs varend : Bool) :
    art8_01_nageleefd true bewijs varend = (!varend || bewijs) ∧ art8_01_nageleefd false bewijs varend = false := by cases bewijs <;> cases varend <;> decide

/-- Bevinding: art. 8.01 lid 1 noemt de Minister van Infrastructuur en Milieu, lid 3 nog de
Minister van Verkeer en Waterstaat. -/
@[artikel "8.01"]
def art8_01_ministers : List String := ["Infrastructuur en Milieu", "Verkeer en Waterstaat"]

/-! ## Art. 8.05: de bestuurder -/

/-- Art. 8.05: het gedrag van de bestuurder van een snelle motorboot. -/
@[artikel "8.05"]
structure Art8_05_Gedrag where
  /-- Lid 1 onder a: gezeten op de bestuurdersplaats (lid 4: tenzij de boot ook (of alleen)
  staande veilig kan worden bestuurd). -/
  gezeten : Bool
  staandBestuurbaar : Bool := false
  /-- Lid 1 onder b: gebruikt de dodemansinrichting van art. 8.03 onder d. -/
  dodemansinrichtingInGebruik : Bool
  geslotenBinnenbesturing : Bool := false
  /-- Lid 1 onder c: veroorzaakt geen hinder of gevaar (open norm). -/
  hinderOfGevaar : Bool := false
  /-- Lid 2: onnodige geluidhinder door de motor. -/
  onnodigeGeluidhinder : Bool := false
  /-- Lid 3: de motor van de stilliggende boot draait onnodig lang of zonder redelijk doel. -/
  motorOnnodigStationair : Bool := false
  /-- Lid 5: bestuurt staande en draagt een reddingsvest. -/
  reddingsvest : Bool := false
  deriving DecidableEq, Repr

@[artikel "8.05"]
def art8_05_overtreding (g : Art8_05_Gedrag) : Bool :=
  (!g.gezeten && !g.staandBestuurbaar) ||
    (!g.dodemansinrichtingInGebruik && !g.geslotenBinnenbesturing) ||
    g.hinderOfGevaar || g.onnodigeGeluidhinder || g.motorOnnodigStationair ||
    (!g.gezeten && !g.geslotenBinnenbesturing && !g.reddingsvest)

/-- **Wie op een staand bestuurbare waterscooter staat, draagt een reddingsvest**; in een gesloten stuurhut hoeft dat niet, en zittend ook niet (lid 4 en 5). -/
theorem art8_05_staand :
    let g : Art8_05_Gedrag := { gezeten := false, staandBestuurbaar := true, dodemansinrichtingInGebruik := true }
    art8_05_overtreding g = true ∧ art8_05_overtreding { g with reddingsvest := true } = false ∧
      art8_05_overtreding { g with geslotenBinnenbesturing := true, dodemansinrichtingInGebruik := false } = false ∧
      art8_05_overtreding { g with gezeten := true } = false := by decide

/-! ## Art. 8.06: snel varen en waterskiën -/

/-- Art. 8.06 lid 1: de aanwijzing van een vaarweg(gedeelte) door de bevoegde autoriteit. Zij kan
het verbod opheffen of een andere maximumsnelheid stellen, en onderscheid maken naar dag en
nacht, bedrijfsmatige en recreatieve vaart en veerdiensten. -/
@[artikel "8.06" 1]
structure Snelvaarzone where
  /-- `none`: geen maximum. -/
  maximum : Option MPerUur
  /-- De aanwijzing geldt voor het tijdstip en de soort vaart. -/
  geldt : Bool := true
  deriving DecidableEq, Repr

/-- Art. 8.06 lid 1: de maximumsnelheid van een snelle motorboot. Buiten een aanwijzing 20 km per
uur ten opzichte van het water. -/
@[artikel "8.06" 1]
def art8_06_lid1_maximum (zone : Option Snelvaarzone) : Option MPerUur :=
  match zone with
  | some z => if z.geldt then z.maximum else some (kmPerUur 20)
  | none => some (kmPerUur 20)

@[artikel "8.06" 1]
def art8_06_lid1_overtreding (v : Vaartuig) (snelheid : MPerUur) (zone : Option Snelvaarzone) :
    Bool :=
  art1_01_A17_snelleMotorboot v &&
    match art8_06_lid1_maximum zone with
    | some m => decide (m < snelheid)
    | none => false

/-- Bevinding: art. 8.06 lid 1 begrenst alleen de snelle motorboot (een klein schip dat sneller
dan 20 km per uur kan). Een kleine motorboot die hoogstens 20 km per uur haalt, kan 20 km per uur
niet overschrijden; een groot schip valt erbuiten. Het BPR kent geen algemene snelheidslimiet; die
komt uit verkeerstekens (B.6) of andere regelgeving. -/
theorem art8_06_alleenSnelleMotorboot :
    art8_06_lid1_overtreding
      { lengte := 2500, voortbeweging := .motor, maximumSnelheid := kmPerUur 35 }
      (kmPerUur 30) none = false := rfl

/-- Art. 8.06 lid 2: waterskiën (of iets soortgelijks, of dat laten doen) is verboden, behalve
overdag op vaarwegen die de bevoegde autoriteit aanwijst. -/
@[artikel "8.06" 2]
def art8_06_lid2_overtreding (waterskien aangewezenVaarweg overdag : Bool) : Bool :=
  waterskien && !(aangewezenVaarweg && overdag)

/-- Art. 8.06 lid 3: wie waterskiërs voortbeweegt, heeft een mede-opvarende van ten minste 15 jaar
als uitkijk. Lid 4: de skiër veroorzaakt geen gevaar of hinder. -/
@[artikel "8.06" 3]
def art8_06_lid3_nageleefd (sleeptSkiers : Bool) (leeftijdUitkijk : Option Nat) : Bool :=
  !sleeptSkiers || (leeftijdUitkijk.map (fun l => decide (15 ≤ l))).getD false

/-- **Waterskiën kan alleen overdag, op een aangewezen vaarweg en met een uitkijk van 15.** De uitkijk mag dus jonger zijn dan wie stuurt (18 jaar, art. 1.09 lid 1 onder a). -/
theorem art8_06_waterskien (v : Vaartuig) (h : art1_01_A17_snelleMotorboot v = true) :
    art8_06_lid2_overtreding true true true = false ∧ art8_06_lid2_overtreding true true false = true ∧ art8_06_lid2_overtreding true false true = true ∧
      art8_06_lid3_nageleefd true (some 15) = true ∧ art8_06_lid3_nageleefd true (some 14) = false ∧ art8_06_lid3_nageleefd true none = false ∧
      art1_09_leeftijdVoldoet v 15 false = false := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  simp [art1_09_leeftijdVoldoet, art1_09_lid1_minimumleeftijd, h]

/-! ## Art. 8.08: watersport zonder schip -/

/-- Art. 8.08 lid 2 onder a–g: waar zwemmen, watersport zonder schip en onderwatersport verboden
zijn. -/
@[artikel "8.08" 2]
inductive Zwemverbodsplaats where
  /-- a: op een wachtplaats of in de onmiddellijke nabijheid van een brug, sluis of stuw. -/
  | bijKunstwerk
  /-- b: in gedeelten voor de doorgaande scheepvaart. -/
  | doorgaandeScheepvaart
  /-- c: in routes van veerponten. -/
  | veerpontroute
  /-- d: in havens en nabij de ingangen daarvan. -/
  | haven
  /-- e: in de nabijheid van meergelegenheden. -/
  | meergelegenheid
  /-- f: in gebieden voor snelvaren of waterskiën. -/
  | snelvaargebied
  /-- g: in door de bevoegde autoriteit aangewezen gebieden. -/
  | aangewezen
  deriving DecidableEq, Repr

/-- Feiten bij art. 8.08. -/
@[artikel "8.08"]
structure Art8_08_Feiten where
  /-- Zwemmen, watersport zonder schip of onderwatersport. -/
  zwemmenOfWatersport : Bool
  plaatsen : List Zwemverbodsplaats
  /-- Lid 1: houdt voldoende afstand van varende schepen en werkende drijvende werktuigen. -/
  voldoendeAfstand : Bool := true
  /-- Lid 3: vrijstelling of ontheffing van de bevoegde autoriteit (met voorschriften). -/
  vrijstellingOfOntheffing : Bool := false
  voorschriftenNageleefd : Bool := true
  deriving DecidableEq, Repr

/-- Art. 8.08 lid 2 en 3: het zwemverbod is overtreden. -/
@[artikel "8.08" 2]
def art8_08_lid2_overtreding (f : Art8_08_Feiten) : Bool :=
  f.zwemmenOfWatersport && !f.plaatsen.isEmpty &&
    !(f.vrijstellingOfOntheffing && f.voorschriftenNageleefd)

/-- Art. 8.08 lid 1 en 2: overtreding van het artikel. -/
@[artikel "8.08"]
def art8_08_overtreding (f : Art8_08_Feiten) : Bool :=
  (f.zwemmenOfWatersport && !f.voldoendeAfstand) || art8_08_lid2_overtreding f

/-- Zwemmen in een jachthaven is verboden, tenzij met ontheffing. -/
example : art8_08_overtreding { zwemmenOfWatersport := true, plaatsen := [.haven] } = true := rfl
example : art8_08_overtreding
    { zwemmenOfWatersport := true, plaatsen := [.haven], vrijstellingOfOntheffing := true } =
      false := rfl

/-- Bevinding: "watersport zonder gebruik te maken van een schip" omvat kitesurfen niet: een
kiteboard is een "door een vlieger voortbewogen plank" en daarmee een vaartuig waarop art. 9.05
lid 2 ziet. Een zwemmer midden op een rustig, breed meer buiten de plaatsen van lid 2 handelt
niet in strijd met art. 8.08, ook als het meer een vaarweg is. -/
theorem art8_08_openWater :
    art8_08_overtreding { zwemmenOfWatersport := true, plaatsen := [] } = false := rfl

/-! ## Art. 8.09: bunkeren van LNG -/

/-- Art. 8.09 lid 2: een toegang of opening aan boord tijdens het bunkeren van LNG. -/
@[artikel "8.09" 2]
inductive Opening where
  /-- a: aanzuigopening van een motor. -/
  | aanzuigMotor (inBedrijf : Bool)
  /-- b: ventilatieopening van een machinekamer. -/
  | machinekamer (motorenInBedrijf : Bool)
  /-- c: ventilatieopening van een ruimte met een overdrukinstallatie. -/
  | overdrukruimte
  /-- d: ventilatieopening van een airconditioning. -/
  | airconditioning (gasdetectie : Bool)
  /-- Elke andere toegang of opening vanaf het dek of naar de buitenlucht. -/
  | andere
  deriving DecidableEq, Repr

/-- Art. 8.09 lid 2: de opening mag tijdens het bunkeren open. Elke opening mag kort open als dat noodzakelijk is en de schipper het goed vindt. -/
@[artikel "8.09" 2]
def art8_09_lid2_magOpen (o : Opening) (kortNoodzakelijkMetToestemming : Bool) : Bool :=
  kortNoodzakelijkMetToestemming || match o with
    | .aanzuigMotor b | .machinekamer b => b
    | .overdrukruimte => true
    | .airconditioning g => g
    | .andere => false

/-- Art. 8.09 lid 3: roken tijdens het bunkeren van LNG, ook met een elektronische sigaret. Het verbod geldt aan boord en in de bunkerzone, maar niet in de
accommodatie en het stuurhuis als ramen, deuren, schijnlichten en luiken dicht zijn. -/
@[artikel "8.09" 3]
def art8_09_lid3_rokenVerboden (aanBoordOfInBunkerzone inAccommodatieOfStuurhuis allesDicht : Bool) : Bool :=
  aanBoordOfInBunkerzone && !(inAccommodatieOfStuurhuis && allesDicht)

/-- Art. 8.09: het bunkeren van LNG, van voorbereiding tot ontluchten. -/
@[artikel "8.09"]
structure LngBunkeren where
  /-- Lid 1 onder a. -/
  blusmiddelenOperationeel : Bool
  /-- Lid 1 onder b: middelen tussen schip en kade om mensen te evacueren. -/
  evacuatiemiddelen : Bool
  /-- Lid 2: de openingen die open staan, met de vraag of dat kort, noodzakelijk en met toestemming is. -/
  open_ : List (Opening × Bool) := []
  /-- Lid 3: er wordt in strijd met het verbod gerookt. -/
  verbodenGerookt : Bool := false
  /-- Lid 4: alle ruimten die vanaf het dek toegankelijk zijn, zijn na het bunkeren ontlucht. -/
  naderhandOntlucht : Bool
  deriving DecidableEq, Repr

/-- Art. 8.09 lid 1–4: het bunkeren is volgens de regels gegaan. -/
@[artikel "8.09"]
def art8_09_nageleefd (b : LngBunkeren) : Bool :=
  b.blusmiddelenOperationeel && b.evacuatiemiddelen && b.open_.all (fun (o, k) => art8_09_lid2_magOpen o k) && !b.verbodenGerookt &&
    b.naderhandOntlucht

/-- **Een open kombuisraam bederft het bunkeren**, ook als verder alles klopt; een draaiende motor mag lucht blijven aanzuigen, maar de opening van een
stilstaande motor moet dicht. -/
theorem art8_09_openRaam :
    let b : LngBunkeren := { blusmiddelenOperationeel := true, evacuatiemiddelen := true, naderhandOntlucht := true }
    art8_09_nageleefd { b with open_ := [(.aanzuigMotor true, false)] } = true ∧
      art8_09_nageleefd { b with open_ := [(.aanzuigMotor false, false)] } = false ∧
      art8_09_nageleefd { b with open_ := [(.aanzuigMotor true, false), (.andere, false)] } = false := by decide

/-- **Wie binnen rookt met het raam open, rookt verboden**, en op het dek is roken bij het bunkeren altijd verboden. -/
theorem art8_09_roken (dicht : Bool) :
    art8_09_lid3_rokenVerboden true true false = true ∧ art8_09_lid3_rokenVerboden true false dicht = true := by
  cases dicht <;> decide

end Wetgeving.Binnenvaartpolitiereglement
