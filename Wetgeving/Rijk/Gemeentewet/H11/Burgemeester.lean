import Basis.Verwijzing
import Basis.Tijd
import Wetgeving.Rijk.Gemeentewet.H01.Gemeentebestuur
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H05.Herstelsancties

/-!
# Gemeentewet, hoofdstuk XI: de bevoegdheid van de burgemeester (art. 172, 174, 174a, 175, 177)

Bron: BWBR0005416, toestand 31 januari 2024 (`BWBR0005416_2024-01-31_1.xml` uit de
BWB-repository), geldend op de peildatum 9 februari 2024.
<https://wetten.overheid.nl/BWBR0005416/2024-02-09>

De APV gebruikt dit hoofdstuk op drie plaatsen:

* art. 174 lid 1 ("voor het publiek openstaande gebouwen en daarbij behorende erven")
  bepaalt in APV 2:10 lid 7, 2:33 en 3:2 of de burgemeester of het college bevoegd is;
* art. 174a levert de gesloten woningen en lokalen waarvan APV 2:41 lid 1 het betreden verbiedt;
* art. 172 is de grondslag voor de openbare-ordebevoegdheden die de toelichting bij
  hoofdstuk 2 noemt.

Open normen ("noodzakelijk te achten", "ernstig verstoord", "ernstige vrees") zijn
invoergegevens: de wet laat dat oordeel aan de burgemeester.
-/

namespace Wetgeving.Gemeentewet

/-! ## Art. 172: handhaving van de openbare orde -/

/-- Art. 172 lid 1: de burgemeester is belast met de handhaving van de openbare orde. -/
@[artikel "172" 1]
def art172_lid1_belast : Orgaan := .burgemeester

/-- Art. 172 lid 2: de burgemeester mag overtredingen van wettelijke voorschriften die
betrekking hebben op de openbare orde beletten of beëindigen (met de politie onder zijn
gezag). -/
@[artikel "172" 2]
def art172_lid2_grondVoorOptreden (overtredingWettelijkVoorschrift betreftOpenbareOrde : Bool) :
    Bool :=
  overtredingWettelijkVoorschrift && betreftOpenbareOrde

/-- Art. 172 lid 3: een bevel vereist een verstoring van de openbare orde of ernstige vrees
daarvoor, en het bevel moet noodzakelijk te achten zijn voor de handhaving ervan. -/
@[artikel "172" 3]
def art172_lid3_grondVoorBevel (verstoring ernstigeVrees noodzakelijk : Bool) : Bool :=
  (verstoring || ernstigeVrees) && noodzakelijk

/-- Zonder verstoring en zonder ernstige vrees is er geen bevel, hoe noodzakelijk ook. -/
theorem art172_lid3_vereistAanleiding (n : Bool) :
    art172_lid3_grondVoorBevel false false n = false := by
  cases n <;> rfl

/-! ## Art. 174: toezicht op samenkomsten, vermakelijkheden en publieke gebouwen -/

/-- Het voorwerp van toezicht uit art. 174 lid 1. Elk veld is een kwalificatie van de
concrete situatie. `erfBijPubliekGebouw` betekent: een erf dat behoort bij een voor het
publiek openstaand gebouw ("daarbij behorende erven"). Een los erf valt er niet onder. -/
@[artikel "174"]
structure Art174_Object where
  openbareSamenkomst : Bool := false
  openbareVermakelijkheid : Bool := false
  voorPubliekOpenstaandGebouw : Bool := false
  erfBijPubliekGebouw : Bool := false
  deriving DecidableEq, Repr

/-- Art. 174 lid 1, tweede deel: "de voor het publiek openstaande gebouwen en daarbij
behorende erven". Dit deel gebruiken APV 2:10 lid 7, 2:33 en 3:2. -/
@[artikel "174" 1]
def art174_lid1_publiekGebouwOfErf (o : Art174_Object) : Bool :=
  o.voorPubliekOpenstaandGebouw || o.erfBijPubliekGebouw

/-- Art. 174 lid 1: valt het object onder het toezicht van de burgemeester? -/
@[artikel "174" 1]
def art174_lid1_onderToezicht (o : Art174_Object) : Bool :=
  o.openbareSamenkomst || o.openbareVermakelijkheid || art174_lid1_publiekGebouwOfErf o

/-- Art. 174 lid 1: de burgemeester is met dat toezicht belast. -/
@[artikel "174" 1]
def art174_lid1_toezichthouder : Orgaan := .burgemeester

/-- Art. 174 lid 2: een bevel bij de uitoefening van het toezicht moet nodig zijn voor de
bescherming van veiligheid en gezondheid. Andere belangen (zoals de openbare orde) dragen
een bevel onder art. 174 niet; daarvoor is art. 172 lid 3 er. -/
@[artikel "174" 2]
def art174_lid2_grondVoorBevel (o : Art174_Object) (nodigVoorVeiligheidOfGezondheid : Bool) :
    Bool :=
  art174_lid1_onderToezicht o && nodigVoorVeiligheidOfGezondheid

/-- Art. 174 lid 3: de burgemeester voert verordeningen uit voor zover zij het toezicht van
lid 1 betreffen. Daarbuiten wijst art. 174 geen orgaan aan (`none`); dan geldt de
hoofdregel van art. 160 lid 1 onder b (het college), die hier niet is uitgewerkt. -/
@[artikel "174" 3]
def art174_lid3_uitvoerder (o : Art174_Object) : Option Orgaan :=
  if art174_lid1_onderToezicht o then some .burgemeester else none

/-- Een publiek gebouw of erf valt altijd onder het toezicht van lid 1. -/
theorem art174_publiekGebouwOfErf_onderToezicht (o : Art174_Object)
    (h : art174_lid1_publiekGebouwOfErf o = true) : art174_lid1_onderToezicht o = true := by
  simp [art174_lid1_onderToezicht, h]

/-- Voor een publiek gebouw of erf voert de burgemeester de verordening uit (lid 3). -/
theorem art174_lid3_publiekGebouwOfErf (o : Art174_Object)
    (h : art174_lid1_publiekGebouwOfErf o = true) :
    art174_lid3_uitvoerder o = some .burgemeester := by
  simp [art174_lid3_uitvoerder, art174_publiekGebouwOfErf_onderToezicht o h]

/-- Lid 3 wijst nooit de raad of het college aan. -/
theorem art174_lid3_alleenBurgemeester (o : Art174_Object) (g : Orgaan)
    (h : art174_lid3_uitvoerder o = some g) : g = .burgemeester := by
  unfold art174_lid3_uitvoerder at h
  split at h <;> simp_all

/-- Een erf dat niet bij een publiek gebouw hoort, buiten samenkomsten en vermakelijkheden,
valt buiten art. 174. -/
example : art174_lid3_uitvoerder {} = none := by decide

/-! ## Art. 174a: sluiting van woningen en niet-publieke lokalen -/

/-- De objecten die art. 174a lid 1 kan sluiten. Een voor het publiek toegankelijk lokaal
valt er niet onder (vergelijk art. 13b Opiumwet, dat ook die lokalen kent). -/
@[artikel "174a"]
inductive Art174a_Object where
  | woning
  | nietPubliekToegankelijkLokaal
  /-- Een erf dat bij zo'n woning of lokaal behoort. -/
  | erfBijWoningOfLokaal
  deriving DecidableEq, Repr

/-- De oorzaken in art. 174a lid 1 onder a, b en c. -/
@[artikel "174a"]
inductive Art174a_Oorzaak where
  /-- a: gedragingen in de woning of het lokaal of op het erf. -/
  | gedragingen
  /-- b: ernstig geweld of bedreiging daarmee, in of in de onmiddellijke nabijheid. -/
  | ernstigGeweldOfBedreiging
  /-- c: het aantreffen van een wapen als bedoeld in art. 2 Wet wapens en munitie. -/
  | wapen
  deriving DecidableEq, Repr

/-- De mate waarin de openbare orde rond het object wordt geraakt. -/
@[artikel "174a"]
inductive Art174a_Gevolg where
  | ernstigeVerstoring
  | ernstigeVreesVoorVerstoring
  deriving DecidableEq, Repr

/-- Art. 174a lid 1: onder a is een feitelijke ernstige verstoring nodig; onder b en c
volstaat ook ernstige vrees voor het ontstaan daarvan. -/
@[artikel "174a" 1]
def art174a_lid1_grond : Art174a_Oorzaak → Art174a_Gevolg → Bool
  | .gedragingen, .ernstigeVreesVoorVerstoring => false
  | _, _ => true

/-- Art. 174a lid 2: ook bij ernstige vrees is sluiting mogelijk, als de rechthebbende eerder
een woning, lokaal of erf zo heeft gebruikt dat het op grond van lid 1 onder a is gesloten,
en er aanwijzingen zijn dat hij dit object op dezelfde wijze zal gebruiken. -/
@[artikel "174a" 2]
def art174a_lid2_grond (ernstigeVrees eerderGeslotenOpGrondVanLid1a aanwijzingenZelfdeGebruik :
    Bool) : Bool :=
  ernstigeVrees && eerderGeslotenOpGrondVanLid1a && aanwijzingenZelfdeGebruik

/-- De grond waarop een sluitingsbesluit berust. -/
@[artikel "174a"]
inductive Art174a_Grond where
  | lid1 (oorzaak : Art174a_Oorzaak) (gevolg : Art174a_Gevolg)
  /-- Lid 2; het argument is de uitkomst van `art174a_lid2_grond`. -/
  | lid2 (voldaan : Bool)
  deriving DecidableEq, Repr

/-- Draagt de grond de sluitingsbevoegdheid van de burgemeester? -/
def Art174a_Grond.draagt : Art174a_Grond → Bool
  | .lid1 o g => art174a_lid1_grond o g
  | .lid2 v => v

/-- Lid 1 onder a met alleen vrees draagt geen sluiting; met een eerdere sluiting onder a en
aanwijzingen voor herhaling biedt lid 2 dan toch een grond. -/
example : (Art174a_Grond.lid1 .gedragingen .ernstigeVreesVoorVerstoring).draagt = false ∧
    (Art174a_Grond.lid2 (art174a_lid2_grond true true true)).draagt = true := by decide

/-- Een sluitingsbesluit van de burgemeester. Lid 3: het besluit bepaalt de duur; we leggen
die vast als de dagen `van ≤ d < tot` (interpretatiekeuze: de einddag is de eerste dag
waarop niet meer gesloten is). -/
@[artikel "174a"]
structure Art174a_Besluit where
  object : Art174a_Object
  grond : Art174a_Grond
  van : Dag
  tot : Dag
  deriving DecidableEq, Repr

/-- Art. 174a leden 1–3: het besluit berust op een geldige grond en heeft een duur. -/
@[artikel "174a"]
def Art174a_Besluit.rechtmatig (b : Art174a_Besluit) : Bool :=
  b.grond.draagt && decide (b.van < b.tot)

/-- Is het object op dag `d` krachtens art. 174a gesloten? Alleen een besluit met een
geldige grond telt; de vraag of de rechter het in stand laat valt buiten dit model. -/
def Art174a_Besluit.geslotenOp (b : Art174a_Besluit) (d : Dag) : Bool :=
  b.rechtmatig && decide (b.van ≤ d) && decide (d < b.tot)

/-- Art. 174a lid 3, tweede zin: bij ernstige vrees voor herhaling of voor het ontstaan van
de ernstige verstoring kan de burgemeester de sluiting verlengen tot een later tijdstip. -/
@[artikel "174a" 3]
def Art174a_Besluit.verleng (b : Art174a_Besluit) (ernstigeVreesHerhaling : Bool)
    (nieuwTot : Dag) : Option Art174a_Besluit :=
  if ernstigeVreesHerhaling && decide (b.tot < nieuwTot) then some { b with tot := nieuwTot }
  else none

/-- Een verlenging laat elke dag die al gesloten was gesloten. -/
theorem Art174a_Besluit.verleng_monotoon (b b' : Art174a_Besluit) (v : Bool) (t : Dag) (d : Dag)
    (h : b.verleng v t = some b') (hd : b.geslotenOp d = true) : b'.geslotenOp d = true := by
  unfold verleng at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq] at h
    subst h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    simp only [geslotenOp, rechtmatig, Bool.and_eq_true, decide_eq_true_eq] at hd ⊢
    obtain ⟨⟨⟨hg, hvt⟩, hvd⟩, hdt⟩ := hd
    have ht : b.tot < t := hc.2
    exact ⟨⟨⟨hg, Nat.lt_trans hvt ht⟩, hvd⟩, Nat.lt_trans hdt ht⟩
  · contradiction

/-- Art. 174a lid 4: bij de bekendmaking krijgen belanghebbenden een termijn om de verstoring
te beëindigen of te voorkomen, tenzij voorafgaande bekendmaking in spoedeisende gevallen
niet mogelijk is. -/
@[artikel "174a" 4]
def art174a_lid4_begunstigingstermijnVereist (spoedeisendEnVoorafgaandNietMogelijk : Bool) :
    Bool :=
  !spoedeisendEnVoorafgaandNietMogelijk

/-- Art. 174a lid 5 met art. 5:25 Awb: de kosten van de sluiting die de overtreder verschuldigd is, in euro.
De burgemeester kan ze invorderen bij dwangbevel. De last van art. 5:25 lid 2 Awb is hier het
sluitingsbesluit. -/
@[artikel "174a" 5]
def Art174a_Besluit.verhaalbareKosten (b : Art174a_Besluit) (werkelijk vermeld redelijkTenLaste : Nat) :
    Nat :=
  if b.rechtmatig then Awb.art5_25_verhaalbaar werkelijk vermeld redelijkTenLaste else 0

/-- Art. 174a lid 5 met art. 5:27 lid 3 en 4 Awb: om te sluiten mag deze plaats worden betreden. -/
@[artikel "174a" 5]
def Art174a_Besluit.magBetreden (b : Art174a_Besluit) (betrokkenBijOvertreding spoed : Bool)
    (urenNaAanzegging : Option Nat) : Bool :=
  b.rechtmatig && Awb.art5_27_lid3_magBetreden betrokkenBijOvertreding spoed urenNaAanzegging

/-- Art. 174a lid 5 met art. 5:28 Awb: de burgemeester mag de gesloten woning, het lokaal of het erf
verzegelen. -/
@[artikel "174a" 5]
def Art174a_Besluit.magVerzegelen (b : Art174a_Besluit) (o : Awb.Art5_28_Object) : Bool :=
  Awb.art5_28_magVerzegelen b.rechtmatig o

/-! ## Art. 175: noodbevel -/

/-- De omstandigheden van art. 175 lid 1. Ook art. 154a lid 2 onder a verwijst ernaar. -/
@[artikel "175"]
inductive Art175_Omstandigheid where
  | oproerigeBeweging
  | andereErnstigeWanordelijkheden
  | ramp
  deriving DecidableEq, Repr

/-- Art. 175 lid 1, eerste zin: de omstandigheid doet zich voor of er is ernstige vrees voor het
ontstaan ervan, en de burgemeester acht het bevel nodig ter handhaving van de openbare orde of
ter beperking van gevaar. -/
@[artikel "175" 1]
def art175_lid1_grondVoorBevel (omstandigheid : Option Art175_Omstandigheid)
    (ernstigeVreesVoorOmstandigheid nodigGeacht : Bool) : Bool :=
  (omstandigheid.isSome || ernstigeVreesVoorOmstandigheid) && nodigGeacht

/-- De rang van het voorschrift waarvan een noodbevel zou afwijken. -/
@[artikel "175"]
inductive Art175_Voorschrift where
  | grondwet
  | ander
  deriving DecidableEq, Repr

/-- Art. 175 lid 1, tweede zin: van andere dan bij de Grondwet gestelde voorschriften mag
worden afgeweken. -/
@[artikel "175" 1]
def art175_lid1_afwijkingToegestaan : Art175_Voorschrift → Bool
  | .grondwet => false
  | .ander => true

/-- Art. 175 lid 2: geen maatregelen van geweld zonder de nodige waarschuwing. -/
@[artikel "175" 2]
def art175_lid2_geweldToegestaan (waarschuwingGedaan : Bool) : Bool := waarschuwingGedaan

/-- Een noodbevel gaat verder dan een bevel onder art. 172 lid 3: het mag van wetten afwijken,
maar nooit van de Grondwet. -/
theorem art175_nietVanGrondwet : art175_lid1_afwijkingToegestaan .grondwet = false := rfl

/-- Zonder omstandigheid en zonder vrees geen noodbevel. -/
theorem art175_vereistAanleiding (n : Bool) : art175_lid1_grondVoorBevel none false n = false := by
  cases n <;> rfl

/-! ## Art. 177: machtiging van een ambtenaar van politie -/

/-- De grondslag van een besluit van de burgemeester, voor zover lid 2 die uitsluit. -/
@[artikel "177"]
inductive Art177_Grondslag where
  | art151b | art154a | art172 | art172a | art172b | art174_lid2
  /-- Art. 174a tot en met 176a. -/
  | art174aTotEnMet176a
  /-- Een andere grondslag, zoals een bevoegdheid uit een verordening. -/
  | overig
  deriving DecidableEq, Repr

/-- Art. 177: de burgemeester kan een in de gemeente dienstdoende ambtenaar van politie machtigen in zijn
naam besluiten te nemen (lid 1), maar niet voor besluiten ingevolge de artikelen van lid 2. -/
@[artikel "177"]
def art177_machtigingMogelijk (g : Art177_Grondslag) (ambtenaarVanPolitieInGemeente : Bool) : Bool :=
  ambtenaarVanPolitieInGemeente && g == .overig

/-- Een bevel op grond van art. 172 lid 3 kan de politie niet namens de burgemeester geven, een bevel uit
een verordening wel. -/
example : art177_machtigingMogelijk .art172 true = false ∧
    art177_machtigingMogelijk .overig true = true ∧
    art177_machtigingMogelijk .overig false = false := by decide

end Wetgeving.Gemeentewet
