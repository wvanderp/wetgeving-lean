import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H05.Herstelsancties
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H06.MedeBetrekking

/-!
# Awb, afdeling 5.3.1 (art. 5:21–5:31c): uitvoering en kosten van bestuursdwang

Bron: BWBR0005537, toestand 2024-01-01_0, geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0005537/2024-02-09>

De eisen aan de last zelf staan in `Herstelsancties.lean`. Hier staan de bekendmaking, het betreden en meevoeren, de
kosten en de beschikkingen over de toepassing. Art. 5:22 en 5:26 zijn vervallen.
-/

namespace Wetgeving.Awb

open Wetgeving.Kalender (jarenLater)

/-- Art. 5:23: de afdeling geldt niet bij optreden ter onmiddellijke handhaving van de openbare orde. -/
@[artikel "5:23"]
def afdeling5_3_1_geldt (onmiddellijkeHandhavingOpenbareOrde : Bool) : Bool := !onmiddellijkeHandhavingOpenbareOrde

/-- Aan wie de last wordt bekendgemaakt (art. 5:24 lid 3). -/
@[artikel "5:24" 3]
inductive Art5_24_Geadresseerde where
  | overtreder
  /-- Rechthebbende op het gebruik van de zaak waarop de last betrekking heeft. -/
  | gebruiksgerechtigde
  | aanvrager
  deriving DecidableEq, Repr

/-- Art. 5:24 lid 3, ook van toepassing op het spoedbesluit van art. 5:31 lid 1: iedereen die er een heeft, kreeg de
last. Gebruiksgerechtigden en een aanvrager zijn er niet altijd. -/
@[artikel "5:24" 3, artikel "5:31" 1]
def art5_24_lid3_bekendgemaakt (bestaat gekregen : Art5_24_Geadresseerde → Bool) : Bool :=
  [Art5_24_Geadresseerde.overtreder, .gebruiksgerechtigde, .aanvrager].all fun g => !bestaat g || gekregen g

/-! ## Kosten (art. 5:25) -/

/-- De kosten van bestuursdwang, in euro (art. 5:25 lid 3–5). -/
@[artikel "5:25"]
structure Bestuursdwangkosten where
  /-- De toepassing zelf; nul als de overtreder alsnog heeft uitgevoerd. -/
  toepassing : Nat
  /-- Lid 3: voorbereiding na het einde van de uitvoeringstermijn. -/
  voorbereidingNaTermijn : Nat := 0
  /-- Lid 3: voorbereiding daarvóór; telt niet mee. -/
  voorbereidingBinnenTermijn : Nat := 0
  /-- Lid 5: schadevergoeding op grond van art. 5:27 lid 6. -/
  schadeBetreden : Nat := 0
  deriving DecidableEq, Repr

/-- Art. 5:25 lid 3–5: wat tot de kosten hoort. De voorbereiding telt ook als bestuursdwang door alsnog uitvoeren niet
nodig was (lid 4). -/
@[artikel "5:25" 3, artikel "5:25" 4, artikel "5:25" 5]
def Bestuursdwangkosten.totaal (k : Bestuursdwangkosten) : Nat :=
  k.toepassing + k.voorbereidingNaTermijn + k.schadeBetreden

/-- Art. 5:25: wat op de overtreder kan worden verhaald, met de grenzen van lid 1 en 2. -/
@[artikel "5:25"]
def Bestuursdwangkosten.verhaalbaar (k : Bestuursdwangkosten) (vermeld redelijkTenLaste : Nat) : Nat :=
  art5_25_verhaalbaar k.totaal vermeld redelijkTenLaste

/-- Kosten die het bestuursorgaan maakte toen de overtreder nog tijd had, komen nooit voor zijn rekening. -/
theorem art5_25_lid3_binnenTermijn (n v r : Nat) :
    Bestuursdwangkosten.verhaalbaar { toepassing := 0, voorbereidingBinnenTermijn := n } v r = 0 := by
  simp [Bestuursdwangkosten.verhaalbaar, Bestuursdwangkosten.totaal, art5_25_verhaalbaar]

/-- Art. 5:25 lid 6: de hoogte is op tijd vastgesteld: binnen vijf jaar na de toepassing. -/
@[artikel "5:25" 6]
def art5_25_lid6_tijdig (toegepast vastgesteld : Dag) : Bool := decide (vastgesteld ≤ jarenLater toegepast 5)

/-! ## Betreden (art. 5:27) -/

/-- Een plaats die voor bestuursdwang wordt betreden (art. 5:27). -/
@[artikel "5:27"]
structure Art5_27_Betreden where
  /-- Lid 1: aangewezen door het bestuursorgaan. -/
  aangewezen : Bool
  /-- Lid 1: redelijkerwijs voor de taak nodig. -/
  nodig : Bool
  woning : Bool := false
  toestemmingBewoner : Bool := false
  /-- Lid 2: een machtiging als bedoeld in art. 2 Algemene wet op het binnentreden. -/
  machtiging : Bool := false
  betrokkenBijOvertreding : Bool
  /-- Lid 4: tijdige aanzegging is wegens spoed niet mogelijk. -/
  spoed : Bool := false
  /-- Lid 3: uren tussen de schriftelijke aanzegging en het betreden. -/
  urenNaAanzegging : Option Nat := none
  /-- Lid 5: de aanzegging omschrijft hoe er wordt betreden. -/
  wijzeOmschreven : Bool := false
  deriving DecidableEq, Repr

/-- Art. 5:27 lid 1–5: de plaats mag worden betreden. -/
@[artikel "5:27" 1, artikel "5:27" 2, artikel "5:27" 3, artikel "5:27" 4, artikel "5:27" 5]
def Art5_27_Betreden.toegestaan (b : Art5_27_Betreden) : Bool :=
  b.aangewezen && b.nodig && (!b.woning || b.toestemmingBewoner || b.machtiging) &&
    art5_27_lid3_magBetreden b.betrokkenBijOvertreding b.spoed b.urenNaAanzegging &&
    (b.urenNaAanzegging.isNone || b.wijzeOmschreven)

/-- Art. 5:27 lid 6: vergoeding van schade door het betreden van een plaats die niet bij de overtreding is betrokken,
behalve wat redelijkerwijs voor de rechthebbende blijft. Het bestuursorgaan kan dit op de overtreder verhalen (art. 5:25
lid 5). -/
@[artikel "5:27" 6]
def art5_27_lid6_vergoeding (betrokkenBijOvertreding : Bool) (schade voorRechthebbende : Nat) : Nat :=
  if betrokkenBijOvertreding then 0 else schade - voorRechthebbende

/-! ## Meevoeren, opslaan en verkopen (art. 5:29 en 5:30) -/

/-- Het meevoeren en opslaan van zaken (art. 5:29 lid 1 en 2). -/
@[artikel "5:29"]
structure Art5_29_Meevoeren where
  /-- Lid 1: de toepassing van bestuursdwang vergt het. -/
  vereist_ : Bool
  /-- Lid 2: proces-verbaal opgemaakt. -/
  procesVerbaal : Bool
  /-- Lid 2: afschrift aan wie de zaken onder zijn beheer had. -/
  afschrift : Bool
  deriving DecidableEq, Repr

@[artikel "5:29" 1, artikel "5:29" 2]
def Art5_29_Meevoeren.inOrde (m : Art5_29_Meevoeren) : Bool := m.vereist_ && m.procesVerbaal && m.afschrift

/-- Wie de zaak terugvraagt (art. 5:29 lid 3–5). -/
@[artikel "5:29" 3, artikel "5:29" 4, artikel "5:29" 5]
inductive Art5_29_Rechthebbende where
  | ookOvertreder | nietOvertreder
  deriving DecidableEq, Repr

/-- Art. 5:29 lid 3–5: moet de zaak nu worden teruggegeven? De overtreder krijgt haar pas als de kosten van
bestuursdwang zijn voldaan. Is de rechthebbende een ander, dan mag het bestuursorgaan alleen op de bewaarkosten wachten.
Lid 4 maakt dat onderscheid niet zelf; de andere lezing laat het bestuursorgaan ook dan op alle kosten van art. 5:25
wachten. -/
@[artikel "5:29" 3, artikel "5:29" 4, artikel "5:29" 5]
def art5_29_teruggeven (r : Art5_29_Rechthebbende) (kostenVoldaan bewaarkostenVoldaan : Bool) : Bool :=
  match r with
  | .ookOvertreder => kostenVoldaan
  | .nietOvertreder => bewaarkostenVoldaan

/-- Art. 5:30 lid 4: wat de vroegere eigenaar krijgt: de opbrengst min de kosten van art. 5:25 en van de verkoop, als
hij er binnen drie jaar na de verkoop om vraagt. Daarna is het saldo voor het bestuursorgaan. -/
@[artikel "5:30" 4]
def art5_30_lid4_uitkering (verkocht gevraagd : Dag) (opbrengst kosten verkoopkosten : Nat) : Nat :=
  if gevraagd ≤ jarenLater verkocht 3 then opbrengst - kosten - verkoopkosten else 0

/-- Wat met een meegevoerde zaak kan gebeuren die niet is teruggegeven. -/
@[artikel "5:30"]
inductive Art5_30_Bestemming where
  /-- Lid 1. -/
  | verkopen
  /-- Lid 5: om niet overdragen aan een derde, of vernietigen. -/
  | wegschenkenOfVernietigen
  deriving DecidableEq, Repr

/-- Art. 5:30 lid 1–3 en 5: op dag `nu` mag dit. Voor weggeven of vernietigen gelden dezelfde termijnen; het kan alleen
als verkoop volgens het bestuursorgaan niet mogelijk is. -/
@[artikel "5:30" 1, artikel "5:30" 2, artikel "5:30" 3, artikel "5:30" 5]
def Art5_30_Bestemming.toegestaan (meegevoerd afschrift nu : Dag) (kostenOnevenredig gevaarlijkOfBederfelijk
    verkoopMogelijk : Bool) (b : Art5_30_Bestemming) : Bool :=
  art5_30_verkoopMogelijk meegevoerd afschrift nu kostenOnevenredig gevaarlijkOfBederfelijk &&
    (match b with | .verkopen => verkoopMogelijk | .wegschenkenOfVernietigen => !verkoopMogelijk)

/-! ## Beschikkingen over de toepassing (art. 5:31a–5:31c) -/

/-- Wie om toepassing vraagt (art. 5:31a lid 1). -/
@[artikel "5:31a" 1]
inductive Art5_31a_Verzoeker where
  /-- Hij heeft de last aangevraagd. -/
  | aanvragerLast
  /-- Een andere belanghebbende, die door de overtreding wordt benadeeld. -/
  | benadeeldeBelanghebbende
  | ander
  deriving DecidableEq, Repr

/-- Art. 5:31a lid 1 en 2: het verzoek kan worden gedaan, na het einde van de uitvoeringstermijn. -/
@[artikel "5:31a" 1, artikel "5:31a" 2]
def art5_31a_verzoekMogelijk (v : Art5_31a_Verzoeker) (eindeTermijn nu : Dag) : Bool :=
  v != .ander && decide (eindeTermijn < nu)

/-- Art. 5:31a lid 3 en 5:37 lid 3: de laatste dag om op het verzoek te beslissen, vier weken na ontvangst. De
beslissing is een beschikking. -/
@[artikel "5:31a" 3, artikel "5:37" 3]
def art5_31a_uitersteDag (ontvangen : Dag) : Option Dag := AlgemeneTermijnenwet.einddag ontvangen (.weken 4)

/-- Art. 5:31b: de beschikking over de toepassing vervalt voor zover de last is ingetrokken of vernietigd. Onderdelen
van de last zijn hier van een vrij te kiezen type; geeft de onderdelen waarvoor de beschikking overblijft. -/
@[artikel "5:31b"]
def art5_31b_blijftOver {Onderdeel : Type} [BEq Onderdeel] (beschikking wegGevallen : List Onderdeel) :
    List Onderdeel :=
  beschikking.filter fun o => !wegGevallen.contains o

/-- De beschikkingen die in een procedure over de last kunnen meelopen (art. 5:31c lid 1). -/
@[artikel "5:31c" 1]
inductive Art5_31c_Beschikking where
  | toepassing | kosten
  deriving DecidableEq, Repr

/-- Art. 5:31c lid 1, 2 en 4: wat er in de procedure over de last met deze beschikking gebeurt. -/
@[artikel "5:31c" 1, artikel "5:31c" 2, artikel "5:31c" 4]
def art5_31c_lot (_b : Art5_31c_Beschikking) : Procedure → Bool → Bool → Meelot := medeBetrekking

/-- Art. 5:31c lid 3: in beroep legt de belanghebbende zo mogelijk een afschrift over. -/
@[artikel "5:31c" 3]
def art5_31c_lid3_afschriftInOrde : Procedure → Bool → Bool → Bool := medeBetrekking_afschriftInOrde

end Wetgeving.Awb
