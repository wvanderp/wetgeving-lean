import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender

/-!
# Awb, afdeling 4.2.1 en 4.2.2 (art. 4:21–4:28): subsidie, grondslag en subsidieplafond

Bron: BWBR0005537, toestand 2024-01-01_0, geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0005537/2024-02-09>

Bedragen zijn hele euro's.
-/

namespace Wetgeving.Awb

open Wetgeving.Kalender (jarenLater)

/-! ## Afdeling 4.2.1: inleidende bepalingen -/

/-- Een aanspraak op financiële middelen (art. 4:21). -/
@[artikel "4:21"]
structure Art4_21_Aanspraak where
  doorBestuursorgaan : Bool
  /-- Lid 1: verstrekt met het oog op bepaalde activiteiten van de aanvrager. -/
  voorActiviteitenAanvrager : Bool
  /-- Lid 1: betaling voor goederen of diensten die aan het bestuursorgaan zijn geleverd. -/
  betalingVoorLevering : Bool
  /-- Lid 2: volgt uit een voorschrift over belastingen, premies voor de sociale verzekeringen of de
  inkomensafhankelijke bijdrage van de Zorgverzekeringswet. -/
  belastingOfPremie : Bool := false
  /-- Lid 3: het voorschrift voorziet uitsluitend in verstrekking aan publiekrechtelijke rechtspersonen. -/
  alleenPubliekrechtelijkeRechtspersonen : Bool := false
  /-- Lid 4: bekostiging van onderwijs en onderzoek. -/
  bekostigingOnderwijsOfOnderzoek : Bool := false
  deriving DecidableEq, Repr

vereist WetFinancieringSocialeVerzekeringen voor Art4_21_Aanspraak omdat "art. 4:21 lid 2 onder b: premieheffing"
vereist Zorgverzekeringswet voor Art4_21_Aanspraak omdat "art. 4:21 lid 2 onder c: inkomensafhankelijke bijdrage"

/-- Art. 4:21 lid 1: "subsidie". De naam die het bestuursorgaan gebruikt, doet er niet toe. -/
@[artikel "4:21" 1]
def art4_21_lid1_subsidie (a : Art4_21_Aanspraak) : Bool :=
  a.doorBestuursorgaan && a.voorActiviteitenAanvrager && !a.betalingVoorLevering

/-- Art. 4:21: titel 4.2 geldt, bij onderwijs en onderzoek overeenkomstig. -/
@[artikel "4:21" 2, artikel "4:21" 3, artikel "4:21" 4]
def titel4_2_geldt (a : Art4_21_Aanspraak) : Bool :=
  (art4_21_lid1_subsidie a || a.bekostigingOnderwijsOfOnderzoek) &&
    !a.belastingOfPremie && !a.alleenPubliekrechtelijkeRechtspersonen

/-- Waarop een verstrekking berust (art. 4:23). -/
@[artikel "4:23"]
inductive Art4_23_Grondslag where
  /-- Lid 1: een wettelijk voorschrift dat regelt voor welke activiteiten subsidie kan worden verstrekt. -/
  | wettelijkVoorschrift (regeltActiviteiten : Bool)
  /-- Lid 2: een AMvB die niet op een wet berust. `wetsvoorstelOp`: de dag waarop een voorstel van wet dat de subsidie
  regelt bij de Staten-Generaal is ingediend. -/
  | zelfstandigeAmvb (inWerking : Dag) (wetsvoorstelOp : Option Dag)
  /-- Lid 3 onder a: in afwachting van een wettelijk voorschrift. `begin_` is het begin van de overbrugging.
  `wetsvoorstel`: de dag van indiening bij de Staten-Generaal, en de dag waarop het is verworpen of in werking is
  getreden. -/
  | inAfwachting (begin_ : Dag) (wetsvoorstel : Option (Dag × Option Dag))
  /-- Lid 3 onder b: rechtstreeks op grond van een programma van de Europese Unie. -/
  | euProgramma
  /-- Lid 3 onder c: de begroting vermeldt de ontvanger en het maximum. -/
  | begroting (vermeldtOntvanger vermeldtMaximum : Bool)
  /-- Lid 3 onder d: een incidenteel geval, voor zoveel jaren. -/
  | incidenteel (jaren : Nat)
  | geen
  deriving DecidableEq, Repr

/-- Art. 4:23 lid 1–3: op dag `nu` mag subsidie worden verstrekt. -/
@[artikel "4:23" 1, artikel "4:23" 2, artikel "4:23" 3]
def art4_23_magVerstrekken (nu : Dag) : Art4_23_Grondslag → Bool
  | .wettelijkVoorschrift regelt => regelt
  | .zelfstandigeAmvb inWerking voorstel =>
    decide (nu < jarenLater inWerking 4) || voorstel.any (· < jarenLater inWerking 4)
  | .inAfwachting b voorstel =>
    decide (nu ≤ jarenLater b 1) ||
      voorstel.any fun (ingediend, einde) => decide (ingediend ≤ jarenLater b 1) && !einde.any (· ≤ nu)
  | .euProgramma => true
  | .begroting ontvanger maximum => ontvanger && maximum
  | .incidenteel jaren => decide (jaren ≤ 4)
  | .geen => false

/-- Zonder enige grondslag is er geen bevoegdheid om te subsidiëren. -/
theorem art4_23_legaliteit (nu : Dag) : art4_23_magVerstrekken nu .geen = false := rfl

/-- Art. 4:23 lid 4: van verstrekkingen volgens lid 3 onder a en d verschijnt jaarlijks een verslag. -/
@[artikel "4:23" 4]
def art4_23_lid4_verslag : Art4_23_Grondslag → Bool
  | .inAfwachting .. | .incidenteel _ => true
  | _ => false

/-- Art. 4:24: berust de subsidie op een wettelijk voorschrift, dan verschijnt ten minste eens in de vijf jaar een
verslag over doeltreffendheid en effecten, tenzij een wettelijk voorschrift anders bepaalt. `vorige` is het vorige
verslag of het begin van de regeling. -/
@[artikel "4:24"]
def art4_24_verslagTijdig (opVoorschrift andersBepaald : Bool) (vorige volgende : Dag) : Bool :=
  !opVoorschrift || andersBepaald || decide (volgende ≤ jarenLater vorige 5)

/-! ## Afdeling 4.2.2: het subsidieplafond -/

/-- Art. 4:22: het subsidieplafond: wat in een tijdvak ten hoogste beschikbaar is krachtens een bepaald voorschrift. -/
@[artikel "4:22"]
structure Subsidieplafond where
  bedrag : Nat
  /-- De eerste dag van het tijdvak. -/
  begin_ : Dag
  eind : Dag
  /-- Art. 4:25 lid 1: vastgesteld bij of krachtens wettelijk voorschrift. -/
  bijOfKrachtensVoorschrift : Bool
  bekendgemaakt : Dag
  /-- Art. 4:26 lid 1 en 2: de verdeling is bij of krachtens wettelijk voorschrift bepaald en bij de bekendmaking
  vermeld. -/
  verdelingBepaald : Bool
  verdelingVermeld : Bool
  deriving DecidableEq, Repr

/-- Art. 4:25 lid 1, 4:26 en 4:27 lid 1: het plafond is naar behoren vastgesteld en bekendgemaakt. -/
@[artikel "4:25" 1, artikel "4:26" 1, artikel "4:26" 2, artikel "4:27" 1]
def Subsidieplafond.inOrde (p : Subsidieplafond) : Bool :=
  p.bijOfKrachtensVoorschrift && p.verdelingBepaald && p.verdelingVermeld && decide (p.bekendgemaakt < p.begin_)

/-- Art. 4:28: de omstandigheden waarin een late verlaging toch werkt; alle drie zijn nodig. -/
@[artikel "4:28"]
structure Art4_28_Begrotingsvoorbehoud where
  /-- a: aanvragen moesten worden ingediend voordat de begroting was vastgesteld of goedgekeurd. -/
  aanvraagVoorBegroting : Bool
  /-- b: de verlaging vloeit voort uit de vaststelling of goedkeuring van de begroting. -/
  verlagingUitBegroting : Bool
  /-- c: bij de bekendmaking van het plafond is op die mogelijkheid en de gevolgen gewezen. -/
  gewaarschuwd : Bool
  deriving DecidableEq, Repr

@[artikel "4:28"]
def Art4_28_Begrotingsvoorbehoud.geldt (b : Art4_28_Begrotingsvoorbehoud) : Bool :=
  b.aanvraagVoorBegroting && b.verlagingUitBegroting && b.gewaarschuwd

/-- Art. 4:27 lid 2 en 4:28: werkt het plafond, of een verlaging daarvan, tegen een aanvraag? Een bekendmaking na het
begin van het tijdvak heeft geen gevolgen voor aanvragen van vóór die bekendmaking. -/
@[artikel "4:27" 2, artikel "4:28"]
def art4_27_werktTegenAanvraag (begin_ bekendgemaakt ingediend : Dag) (v : Art4_28_Begrotingsvoorbehoud) : Bool :=
  decide (bekendgemaakt < begin_) || decide (bekendgemaakt ≤ ingediend) || v.geldt

/-- Art. 4:25 lid 2: wat nog kan worden verleend zonder het plafond te overschrijden. Voor het meerdere moet de subsidie
worden geweigerd. -/
@[artikel "4:25" 2]
def art4_25_lid2_beschikbaar (plafond verleend gevraagd : Nat) : Nat := min gevraagd (plafond - verleend)

/-- Wie zich hieraan houdt, komt nooit boven het plafond uit. -/
theorem art4_25_lid2_nooitBovenPlafond (p v g : Nat) (h : v ≤ p) : v + art4_25_lid2_beschikbaar p v g ≤ p := by
  unfold art4_25_lid2_beschikbaar; omega

/-- Art. 4:25 lid 3: wordt pas later beslist (te laat, in bezwaar of beroep, of na een uitspraak), dan telt het
verleende bedrag op het moment waarop in eerste aanleg is of had moeten worden beslist. -/
@[artikel "4:25" 3]
def art4_25_lid3_beschikbaar (plafond verleendToen verleendNu gevraagd : Nat) (latereBeslissing : Bool) : Nat :=
  art4_25_lid2_beschikbaar plafond (if latereBeslissing then verleendToen else verleendNu) gevraagd

/-- Is het plafond intussen uitgeput, dan kan bezwaar toch nog tot subsidie leiden, ook als het plafond daardoor alsnog
wordt overschreden. -/
example : art4_25_lid3_beschikbaar 100000 90000 100000 10000 true = 10000 ∧
    art4_25_lid3_beschikbaar 100000 90000 100000 10000 false = 0 := by decide

end Wetgeving.Awb
