import Basis.Verwijzing
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H1.Algemeen
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.Aanwijzing
import Wetgeving.Rijk.Opiumwet.H01.Middelen
import Wetgeving.Rijk.Politiewet2012.H01.Politie

/-!
# Hoofdstuk 2, afdeling 11 — Drugsoverlast (2:74–2:74c)

Of een middel onder de verboden valt, volgt uit lijst I en II van de Opiumwet. Voor 2:74b (de
burgemeester) en 2:74c (het college) is geen aanwijzingsbesluit van Nissewaard gevonden. Die besluiten zijn
invoer; zonder besluit gelden beide artikelen nergens.
-/

namespace Wetgeving.APVNissewaard2020.H2

open Wetgeving
open H5 (Aanwijzingsbesluit Locatie)

/-- "Middelen als bedoeld in de artikelen 2 of 3 van de Opiumwet of daarop gelijkende waar". -/
structure Drugswaar where
  waar : Opiumwet.Waar
  /-- De waar lijkt op een middel van de Opiumwet (een feit). -/
  gelijktOpMiddel : Bool := false
  deriving DecidableEq, Repr

/-- De waar is een middel van de Opiumwet of lijkt daarop. -/
def Drugswaar.valtOnder (w : Drugswaar) : Bool := Opiumwet.art2_3_middel w.waar || w.gelijktOpMiddel

/-- Hennep, voor voorbeelden. -/
def voorbeeldHennep : Drugswaar := { waar := { middel := Opiumwet.hennep } }

/-- Tabak, voor voorbeelden. -/
def voorbeeldTabak : Drugswaar := { waar := { middel := .substantie (.stof "tabak") } }

/-! ## APV 2:74 Drugshandel op straat -/

/-- De feiten van 2:74. -/
@[artikel "2:74"]
structure Art2_74_Situatie where
  plaats : H1.Plaats
  waar : Drugswaar
  /-- Hij houdt zich daar op met het kennelijke doel om de waar af te leveren, aan te bieden of te
  verwerven, daarbij te helpen of te bemiddelen, al dan niet tegen betaling. -/
  kennelijkHandelsdoel : Bool
  deriving DecidableEq, Repr

/-- APV 2:74. -/
@[artikel "2:74"]
def art2_74_overtreding (s : Art2_74_Situatie) : Bool :=
  decide (H1.art1_1_openbarePlaats s.plaats) && s.kennelijkHandelsdoel && s.waar.valtOnder

set_option maxRecDepth 8000 in
/-- De Opiumwet beslist: op straat hennep aanbieden is verboden, tabak aanbieden niet, tenzij de tabak
op een middel lijkt. -/
example :
    let p := H1.voorbeeldPlantsoen
    art2_74_overtreding ⟨p, voorbeeldHennep, true⟩ = true ∧
    art2_74_overtreding ⟨p, voorbeeldTabak, true⟩ = false ∧
    art2_74_overtreding ⟨p, { voorbeeldTabak with gelijktOpMiddel := true }, true⟩ = true ∧
    art2_74_overtreding ⟨{ p with grondwet := { gebouw := true } }, voorbeeldHennep, true⟩ = false := by
  decide +kernel

/-- **De APV loopt achter op de Opiumwet.** Een stof uit een stofgroep van lijst IA (art. 2a Opiumwet) valt niet onder "middelen
als bedoeld in de artikelen 2 of 3". Op straat verhandelen valt dan alleen onder 2:74 als de waar op zo'n middel lijkt, terwijl de
Opiumwet de verkoop zelf wel verbiedt. -/
theorem art2_74_stofgroep (s : Art2_74_Situatie) (h : Opiumwet.art2a_middel s.waar.waar = true) :
    (art2_74_overtreding s = true → s.waar.gelijktOpMiddel = true) ∧
      Opiumwet.art2a_verboden { waar := s.waar.waar, handeling := .verkopen } = true := by
  have h' : Opiumwet.art2_3_middel s.waar.waar = false := by
    simp [Opiumwet.art2a_middel] at h
    exact h.2
  constructor
  · simp [art2_74_overtreding, Drugswaar.valtOnder, h']
  · simp [Opiumwet.art2a_verboden, h]

/-! ## APV 2:74a Openlijk drugsgebruik -/

/-- De handelingen van 2:74a. -/
@[artikel "2:74a"]
inductive Art2_74a_Handeling where
  | gebruiken | toedienen | voorbereiden
  /-- Voorwerpen of stoffen voorhanden hebben voor dat gebruik. -/
  | voorhandenHebben
  deriving DecidableEq, Repr

/-- De feiten van 2:74a. -/
@[artikel "2:74a"]
structure Art2_74a_Situatie where
  plaats : H1.Plaats
  /-- Het gebouw waarin het gebeurt en of het voor publiek toegankelijk is. -/
  gebouw : Option (H1.Bouwsel × Bool) := none
  waar : Drugswaar
  /-- De handeling, als die er is. -/
  handeling : Option Art2_74a_Handeling

/-- APV 2:74a. -/
@[artikel "2:74a"]
def art2_74a_overtreding (s : Art2_74a_Situatie) : Bool :=
  (decide (H1.art1_1_weg s.plaats) || decide (H1.art1_1_openbarePlaats s.plaats) ||
      s.gebouw.any fun (b, toegankelijk) => decide (H1.art1_1_gebouw b) && toegankelijk) &&
    s.handeling.isSome && s.waar.valtOnder

set_option maxRecDepth 8000 in
/-- Een joint roken in een plantsoen is verboden, een sigaret niet, en thuis een joint roken ook niet. -/
example :
    let p := H1.voorbeeldPlantsoen
    art2_74a_overtreding { plaats := p, waar := voorbeeldHennep, handeling := some .gebruiken } = true ∧
    art2_74a_overtreding { plaats := p, waar := voorbeeldTabak, handeling := some .gebruiken } = false ∧
    art2_74a_overtreding { plaats := {}, waar := voorbeeldHennep, handeling := some .gebruiken }
      = false := by
  decide +kernel

/-! ## APV 2:74b Verzamelingen van personen in verband met drugs -/

/-- De feiten van 2:74b. -/
@[artikel "2:74b"]
structure Art2_74b_Situatie where
  plaats : H1.Plaats
  locatie : Locatie
  dag : Dag := voorbeelddag.nr
  /-- Het aantal personen in de verzameling. -/
  aantal : Nat
  /-- Lid 2: de verzameling houdt verband met openlijk gebruik van of handel in deze middelen; `none`:
  geen verband met drugs. -/
  verband : Option Opiumwet.Waar
  deriving DecidableEq, Repr

/-- APV 2:74b leden 1–2: een verzameling van meer dan vier personen, in verband met middelen van de
Opiumwet, op een openbare plaats die de burgemeester heeft aangewezen. Er is geen aanwijzing gevonden;
`besluiten` is invoer. "Daarop gelijkende waar" staat niet in 2:74b. -/
@[artikel "2:74b"]
def art2_74b_verboden (besluiten : List Aanwijzingsbesluit) (s : Art2_74b_Situatie) : Bool :=
  decide (H1.art1_1_openbarePlaats s.plaats) &&
    aangewezenDoor .burgemeester besluiten s.locatie s.dag && decide (4 < s.aantal) &&
    s.verband.any Opiumwet.art2_3_middel

/-- APV 2:74b lid 3: wie zich in zo'n verzameling bevindt, moet het bevel van een ambtenaar van politie
(Politiewet 2012 art. 2) opvolgen. Lid 2 beperkt alleen "het in het eerste lid gestelde verbod"; "een
verzameling als in het eerste lid bedoeld" lezen we als een verboden verzameling. -/
@[artikel "2:74b" 3]
def art2_74b_lid3_bevelPlicht (besluiten : List Aanwijzingsbesluit) (s : Art2_74b_Situatie)
    (bevelVan : Option Politiewet2012.Aanstelling) : Bool :=
  art2_74b_verboden besluiten s && bevelVan.any Politiewet2012.art2_ambtenaarVanPolitie

/-- APV 2:74b: deelnemen, of een bevel van de politie niet opvolgen. -/
@[artikel "2:74b"]
def art2_74b_overtreding (besluiten : List Aanwijzingsbesluit) (s : Art2_74b_Situatie)
    (bevelVan : Option Politiewet2012.Aanstelling := none) (opgevolgd : Bool := true) : Bool :=
  art2_74b_verboden besluiten s || (art2_74b_lid3_bevelPlicht besluiten s bevelVan && !opgevolgd)

/-- Een groep rond een dealer in stoffen van lijst IA valt nooit onder 2:74b: dat noemt alleen art. 2 en 3 Opiumwet en geen
"daarop gelijkende waar". -/
theorem art2_74b_stofgroep (besluiten : List Aanwijzingsbesluit) (s : Art2_74b_Situatie) (w : Opiumwet.Waar)
    (hv : s.verband = some w) (h : Opiumwet.art2a_middel w = true) : art2_74b_verboden besluiten s = false := by
  simp [Opiumwet.art2a_middel] at h
  simp [art2_74b_verboden, hv, h]

/-- Zonder aanwijzing van de burgemeester geldt 2:74b nergens. -/
theorem art2_74b_zonderBesluit (s : Art2_74b_Situatie) (b : Option Politiewet2012.Aanstelling)
    (o : Bool) : art2_74b_overtreding [] s b o = false := by
  simp [art2_74b_overtreding, art2_74b_lid3_bevelPlicht, art2_74b_verboden]

set_option maxRecDepth 8000 in
/-- Vijf personen rond een hennepdealer op een aangewezen plaats: verboden, vier niet. Een groep zonder
verband met drugs mag, en een besluit van het college telt niet. Alleen een politieambtenaar kan het bevel
van lid 3 geven. -/
example :
    let s : Art2_74b_Situatie := { plaats := H1.voorbeeldPlantsoen, locatie := "Raadhuislaan",
                                   aantal := 5, verband := some { middel := Opiumwet.hennep } }
    let b := voorbeeldAanwijzing
    art2_74b_verboden [b] s = true ∧
    art2_74b_verboden [b] { s with aantal := 4 } = false ∧
    art2_74b_verboden [b] { s with verband := none } = false ∧
    art2_74b_verboden [{ b with orgaan := .college }] s = false ∧
    art2_74b_lid3_bevelPlicht [b] s (some (.politie .politietaak)) = true ∧
    art2_74b_lid3_bevelPlicht [b] s (some .geen) = false := by
  decide +kernel

/-! ## APV 2:74c Verblijfsverbod drugsdealers -/

/-- De feiten waarop de burgemeester een bevel van 2:74c baseert. -/
@[artikel "2:74c"]
structure Art2_74c_Situatie where
  plaats : H1.Plaats
  gebied : Locatie
  /-- De dag waarop het bevel wordt gegeven. -/
  dag : Dag := voorbeelddag.nr
  /-- In het gebied is ernstige overlast door verslaafden of handelaren in harddrugs (open norm). -/
  ernstigeOverlast : Bool := true
  waar : Drugswaar
  /-- Het is aannemelijk dat hij zich daar ophoudt om de waar te verkopen of te koop aan te bieden. -/
  aannemelijkVerkoopdoel : Bool
  /-- Hij heeft antecedenten op het gebied van de verkoop van drugs of daarop gelijkende waar. -/
  antecedenten : Bool
  deriving DecidableEq, Repr

/-- APV 2:74c lid 1: het gedrag in een gebied dat het college heeft aangewezen. Er is geen aanwijzing
gevonden; `besluiten` is invoer. -/
@[artikel "2:74c" 1]
def art2_74c_gedraging (besluiten : List Aanwijzingsbesluit) (s : Art2_74c_Situatie) : Bool :=
  aangewezenDoor .college besluiten s.gebied s.dag && s.ernstigeOverlast &&
    decide (H1.art1_1_openbarePlaats s.plaats) && s.aannemelijkVerkoopdoel && s.waar.valtOnder &&
    s.antecedenten

/-- Een gegeven bevel: de dag en de eerste dag waarop hij terug mag. -/
@[artikel "2:74c"]
structure Art2_74c_Bevel where
  dag : Dag
  tot : Dag
  deriving DecidableEq, Repr

/-- APV 2:74c lid 1: het eerste bevel duurt precies drie maanden. -/
@[artikel "2:74c" 1]
def art2_74c_lid1_bevelMag (besluiten : List Aanwijzingsbesluit) (s : Art2_74c_Situatie)
    (tot : Dag) : Bool :=
  art2_74c_gedraging besluiten s && tot == Kalender.maandenLater s.dag 3

/-- APV 2:74c lid 2: binnen een jaar na een bevel van lid 1 opnieuw; ten hoogste zes maanden.
**Interpretatie:** lid 1 bevat geen bepaling die de betrokkene kan overtreden; "de in dat lid genoemde
bepalingen overtreedt" is het gedrag van lid 1. -/
@[artikel "2:74c" 2]
def art2_74c_lid2_bevelMag (besluiten : List Aanwijzingsbesluit) (s : Art2_74c_Situatie)
    (eerder : Art2_74c_Bevel) (tot : Dag) : Bool :=
  art2_74c_gedraging besluiten s && decide (eerder.dag < s.dag) &&
    decide (s.dag ≤ Kalender.jarenLater eerder.dag 1) && decide (s.dag < tot) &&
    decide (tot ≤ Kalender.maandenLater s.dag 6)

/-- APV 2:74c lid 3: wie een bevel heeft, mag tot het einde ervan niet in het gebied zijn.
`vertrokken`: hij is na het bevel onmiddellijk weggegaan. -/
@[artikel "2:74c" 3]
def art2_74c_lid3_overtreding (b : Art2_74c_Bevel) (vertrokken : Bool) (inGebied : List Dag) : Bool :=
  !vertrokken || inGebied.any fun d => decide (b.dag < d) && decide (d < b.tot)

/-- **Op de dag van het bevel zelf is hij niet meteen in overtreding, de volgende dag wel**, als het bevel dan nog loopt; wie niet weggaat, is
het altijd. -/
theorem art2_74c_lid3_dagErna (b : Art2_74c_Bevel) (h : b.dag + 1 < b.tot) (ds : List Dag) :
    art2_74c_lid3_overtreding b true [b.dag] = false ∧ art2_74c_lid3_overtreding b true [b.dag + 1] = true ∧
    art2_74c_lid3_overtreding b false ds = true := by
  simp [art2_74c_lid3_overtreding, h]

/-- Zonder aangewezen gebied kan de burgemeester geen verblijfsverbod van 2:74c geven. -/
theorem art2_74c_zonderBesluit (s : Art2_74c_Situatie) (e : Art2_74c_Bevel) (t : Dag) :
    art2_74c_lid1_bevelMag [] s t = false ∧ art2_74c_lid2_bevelMag [] s e t = false := by
  simp [art2_74c_lid1_bevelMag, art2_74c_lid2_bevelMag, art2_74c_gedraging]

set_option maxRecDepth 8000 in
/-- Een dealer met antecedenten krijgt op 9 februari 2024 een bevel tot 9 mei; een ander einde kan niet.
Bij herhaling op 9 februari 2025 kan een bevel tot uiterlijk 9 augustus, een dag later niet meer.
Een aanwijzing door de burgemeester telt niet: het college wijst het gebied aan. -/
example :
    let b : Aanwijzingsbesluit := { voorbeeldAanwijzing with orgaan := .college }
    let s : Art2_74c_Situatie :=
      { plaats := H1.voorbeeldPlantsoen, gebied := "Raadhuislaan", waar := voorbeeldHennep,
        aannemelijkVerkoopdoel := true, antecedenten := true }
    let e : Art2_74c_Bevel := ⟨voorbeelddag.nr, (⟨2024, 5, 9⟩ : Datum).nr⟩
    let s2 := { s with dag := (⟨2025, 2, 9⟩ : Datum).nr }
    art2_74c_lid1_bevelMag [b] s e.tot = true ∧
    art2_74c_lid1_bevelMag [b] s (e.tot - 1) = false ∧
    art2_74c_lid1_bevelMag [b] { s with antecedenten := false } e.tot = false ∧
    art2_74c_lid1_bevelMag [voorbeeldAanwijzing] s e.tot = false ∧
    art2_74c_lid2_bevelMag [b] s2 e (⟨2025, 8, 9⟩ : Datum).nr = true ∧
    art2_74c_lid2_bevelMag [b] s2 e (⟨2025, 8, 10⟩ : Datum).nr = false ∧
    art2_74c_lid2_bevelMag [b] { s2 with dag := s2.dag + 1 } e (⟨2025, 8, 9⟩ : Datum).nr = false ∧
    art2_74c_lid3_overtreding e true [e.tot - 1] = true ∧
    art2_74c_lid3_overtreding e true [e.tot] = false := by
  decide +kernel

end Wetgeving.APVNissewaard2020.H2
