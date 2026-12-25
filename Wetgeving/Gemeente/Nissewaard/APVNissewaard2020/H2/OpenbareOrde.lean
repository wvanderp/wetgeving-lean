import Basis.Verwijzing
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.Aanwijzing
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.Lokaal
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.Werkdagen
import Wetgeving.Rijk.Politiewet2012.H01.Politie
import Wetgeving.Rijk.WetOpenbareManifestaties.H02.Kennisgeving

/-!
# Hoofdstuk 2, afdeling 1 — Voorkomen of bestrijden van ongeregeldheden (2:1–2:9)

Brontekst: `bron/tekst/H2.md`, artikelen 2:1, 2:3, 2:6 en 2:9 (2:2, 2:4, 2:5, 2:7 en 2:8 zijn
vervallen).

Het interessantste artikel is **2:3** (kennisgeving van een betoging): ten minste 48 uur van
tevoren, met een weekendregel in lid 4. We bewijzen dat de letterlijke lezing van lid 4 **niet
monotoon** is: een latere betoging kan een vroegere uiterste kennisgevingstermijn hebben.

Weekdagen, feestdagen en werkdagen komen uit de Algemene termijnenwet, de soorten manifestaties uit
de Wet openbare manifestaties (Wom) en de ambtenaar van politie uit de Politiewet 2012.
-/

namespace Wetgeving.APVNissewaard2020.H2

open Wetgeving.APVNissewaard2020
open Wetgeving.WetOpenbareManifestaties (Manifestatie)
open Wetgeving.Politiewet2012 (Aanstelling)

/-! ## APV 2:1 Samenscholing en ongeregeldheden -/

/-- De feiten die 2:1 leden 1 en 3 gebruiken. De drie gedragingen zijn open normen ("onnodig",
"uitdagend"). -/
@[artikel "2:1"]
structure Art2_1_Situatie where
  plaats : H1.Plaats
  /-- Lid 1: deelnemen aan een samenscholing. -/
  samenscholing : Bool := false
  /-- Lid 1: onnodig opdringen. -/
  opdringen : Bool := false
  /-- Lid 1: door uitdagend gedrag aanleiding geven tot ongeregeldheden. -/
  uitdagend : Bool := false
  /-- Lid 3: de plaats is door het bevoegde bestuursorgaan afgezet. -/
  afgezet : Bool := false
  /-- Lid 4: ontheffing van de burgemeester van het verbod in lid 3. -/
  ontheffing : Bool := false
  /-- Lid 5: de manifestatie in de zin van de Wom waar het om gaat, als die er is. -/
  manifestatie : Option Manifestatie := none
  deriving DecidableEq, Repr

/-- APV 2:1 lid 5: betogingen, vergaderingen en godsdienstige en levensbeschouwelijke samenkomsten.
Dat zijn precies de drie soorten manifestatie van de Wom. -/
@[artikel "2:1" 5]
def art2_1_lid5_uitgezonderd (m : Option Manifestatie) : Bool := m.isSome

/-- APV 2:1 lid 1 (met lid 5): verboden gedrag op een openbare plaats. -/
@[artikel "2:1" 1]
def art2_1_lid1_verboden (s : Art2_1_Situatie) : Prop :=
  overtreding (H1.art1_1_openbarePlaats s.plaats ∧ (s.samenscholing ∨ s.opdringen ∨ s.uitdagend))
    (art2_1_lid5_uitgezonderd s.manifestatie)

/-- APV 2:1 lid 3 (met lid 4 en 5): zich bevinden op een afgezette openbare plaats, zonder
ontheffing. -/
@[artikel "2:1" 3]
def art2_1_lid3_verboden (s : Art2_1_Situatie) : Prop :=
  overtreding (H1.art1_1_openbarePlaats s.plaats ∧ s.afgezet)
    (s.ontheffing ∨ art2_1_lid5_uitgezonderd s.manifestatie)

instance : DecidablePred art2_1_lid1_verboden := fun s => by
  unfold art2_1_lid1_verboden; infer_instance
instance : DecidablePred art2_1_lid3_verboden := fun s => by
  unfold art2_1_lid3_verboden; infer_instance

/-- APV 2:1 lid 2 a–c: waarbij iemand aanwezig is. -/
@[artikel "2:1" 2]
inductive Art2_1_Aanleiding where
  /-- a: een voorval waardoor ongeregeldheden ontstaan of dreigen. -/
  | voorval
  /-- b: een gebeurtenis die een toeloop veroorzaakt waardoor ongeregeldheden ontstaan. -/
  | toeloop
  /-- c. -/
  | samenscholing
  deriving DecidableEq, Repr

/-- APV 2:1 lid 2: wie op een openbare plaats bij een voorval, toeloop of samenscholing aanwezig is,
moet het bevel van een ambtenaar van politie (Politiewet 2012 art. 2) opvolgen. `bevelVan`: de
aanstelling van wie het bevel geeft. -/
@[artikel "2:1" 2]
def art2_1_lid2_bevelPlicht (p : H1.Plaats) (aanleiding : Option Art2_1_Aanleiding)
    (bevelVan : Option Aanstelling) (m : Option Manifestatie) : Bool :=
  decide (H1.art1_1_openbarePlaats p) && aanleiding.isSome &&
    bevelVan.any Wetgeving.Politiewet2012.art2_ambtenaarVanPolitie && !art2_1_lid5_uitgezonderd m

/-- Een bevel van een politieambtenaar bij een samenscholing moet worden opgevolgd, dat van een
gemeentelijke handhaver zonder politieaanstelling niet, en bij een betoging geldt het artikel niet. -/
example :
    let p := H1.voorbeeldPlantsoen
    art2_1_lid2_bevelPlicht p (some .samenscholing) (some (.politie .politietaak)) none = true ∧
    art2_1_lid2_bevelPlicht p (some .samenscholing) (some .geen) none = false ∧
    art2_1_lid2_bevelPlicht p (some .samenscholing) (some (.politie .politietaak))
      (some .betoging) = false := by decide

/-- APV 2:1 lid 5: het artikel geldt niet voor manifestaties in de zin van de Wom. -/
theorem art2_1_lid5_wom (s : Art2_1_Situatie) (m : Manifestatie) (h : s.manifestatie = some m) :
    ¬ art2_1_lid1_verboden s ∧ ¬ art2_1_lid3_verboden s := by
  simp [art2_1_lid1_verboden, art2_1_lid3_verboden, art2_1_lid5_uitgezonderd, overtreding, h]

/-- APV 2:1 lid 4: de ontheffing werkt alleen voor lid 3, niet voor lid 1. Wie met ontheffing
een afgezette plaats betreedt en daar aan een samenscholing deelneemt, overtreedt lid 1 nog. -/
theorem art2_1_lid4_ontheffing_alleen_lid3 :
    ∃ s, s.ontheffing = true ∧ ¬ art2_1_lid3_verboden s ∧ art2_1_lid1_verboden s :=
  ⟨{ plaats := H1.voorbeeldPlantsoen, samenscholing := true, afgezet := true, ontheffing := true },
    rfl, by decide, by decide⟩

/-! ## APV 2:3 Kennisgeving betogingen op openbare plaatsen

**Interpretatie lid 4.** "Als het tijdstip van de schriftelijke kennisgeving valt op een
vrijdag na 12.00 uur, een zaterdag, een zondag of een algemeen erkende feestdag" kan niet het
werkelijke tijdstip van kennisgeving zijn (dan zou je terug in de tijd moeten). We lezen het
als: het **uiterste** tijdstip volgens lid 1 (48 uur vóór de betoging). Valt dat in het
genoemde venster, dan wordt de termijn "uiterlijk op de werkdag die aan de dag van dat
tijdstip voorafgaat vóór 12.00 uur", in minuten: uiterlijk 11.59 uur.

"Na 12.00 uur" lezen we strikt (12.00 uur zelf valt er niet onder). Feestdagen zijn die van art. 3
lid 1 van de Algemene termijnenwet. De "werkdag" telt volgens `Werkdagen.lean`; daar zijn ook Goede
Vrijdag en de gelijkgestelde dagen geen werkdag, hoewel lid 4 die niet als feestdag noemt.
-/

/-- APV 2:3 lid 1: minimaal 48 uren vóór de betoging (in minuten). -/
@[artikel "2:3" 1]
def art2_3_lid1_voorloop : Nat := 48 * 60

open Wetgeving.WetOpenbareManifestaties in
/-- APV 2:3 lid 1: kennisgeving voor een betoging of samenkomst op een openbare plaats.
Voor een reeks die onder Wom art. 3 lid 2 valt, dekt een geldige kennisgeving van die reeks
de afzonderlijke samenkomsten. -/
@[artikel "2:3" 1]
def art2_3_lid1_kennisgevingVereist (p : H1.Plaats) (soort : Manifestatie)
    (regelmatigOpVoorafBepaalbareTijdstippen kwalificerendGenootschap
    geldigeKennisgevingVoorReeks : Bool) : Bool :=
  let openbaar := decide (H1.art1_1_openbarePlaats p)
  (art4_lid1_bereik openbaar soort && decide (soort = .betoging)) ||
    (art3_lid1_bereik openbaar soort &&
      !(art3_lid2_eenmaligVoldoende openbaar soort regelmatigOpVoorafBepaalbareTijdstippen
        kwalificerendGenootschap && geldigeKennisgevingVoorReeks))

example :
    let p := H1.voorbeeldPlantsoen
    art2_3_lid1_kennisgevingVereist p .betoging true true true = true ∧
    art2_3_lid1_kennisgevingVereist p .vergadering false false false = false ∧
    art2_3_lid1_kennisgevingVereist p .godsdienstigeOfLevensbeschouwelijkeSamenkomst
      true true false = true ∧
    art2_3_lid1_kennisgevingVereist p .godsdienstigeOfLevensbeschouwelijkeSamenkomst
      true true true = false ∧
    art2_3_lid1_kennisgevingVereist {} .betoging false false false = false := by
  decide

/-- APV 2:3 lid 4: valt moment `k` in het "bijzondere" venster (vrijdag na 12.00 uur,
zaterdag, zondag of algemeen erkende feestdag)? -/
@[artikel "2:3" 4]
def art2_3_lid4_bijzonder (k : Moment) : Bool :=
  (k.weekdag == .vrijdag && hm 12 0 < k.minuut) || k.weekdag.isWeekend ||
    Wetgeving.AlgemeneTermijnenwet.isFeestdag k.dag

/-- APV 2:3 lid 1 en 4: het laatste moment (inclusief) waarop de kennisgeving voor een
betoging op moment `t` gedaan kan worden. `none` als er geen is (alleen aan het begin van de
jaartelling). -/
@[artikel "2:3"]
def art2_3_uitersteKennisgeving (t : Moment) : Option Moment :=
  if t.tijdstip < art2_3_lid1_voorloop then none
  else
    let k := Moment.vanTijdstip (t.tijdstip - art2_3_lid1_voorloop)
    if art2_3_lid4_bijzonder k then
      (Wetgeving.AlgemeneTermijnenwet.vorigeWerkdag k.dag).map fun d => ⟨d, hm 11 59, by decide⟩
    else some k

/-- Een kennisgeving op moment `s` voor een betoging op moment `t` is tijdig. -/
@[artikel "2:3"]
def art2_3_tijdig (t s : Moment) : Prop :=
  match art2_3_uitersteKennisgeving t with
  | some u => s.tijdstip ≤ u.tijdstip
  | none => False

instance (t s : Moment) : Decidable (art2_3_tijdig t s) := by
  unfold art2_3_tijdig; split <;> infer_instance

/-- APV 2:3 lid 2: de verplichte inhoud van een kennisgeving. Route en samenstelling
hoeven alleen "voor zover van toepassing". -/
@[artikel "2:3" 2]
structure Art2_3_Kennisgeving where
  naamEnAdres : Bool
  doel : Bool
  datumEnTijden : Bool
  plaats : Bool
  routeVanToepassing : Bool := false
  route : Bool := false
  samenstellingVanToepassing : Bool := false
  samenstelling : Bool := false
  maatregelen : Bool
  deriving DecidableEq, Repr

/-- APV 2:3 lid 2: de kennisgeving is volledig. -/
@[artikel "2:3" 2]
def art2_3_lid2_volledig (k : Art2_3_Kennisgeving) : Bool :=
  k.naamEnAdres && k.doel && k.datumEnTijden && k.plaats &&
  (!k.routeVanToepassing || k.route) && (!k.samenstellingVanToepassing || k.samenstelling) &&
  k.maatregelen

/-- De feiten van 2:3 lid 1. -/
@[artikel "2:3"]
structure Art2_3_Situatie where
  plaats : H1.Plaats
  soort : Wetgeving.WetOpenbareManifestaties.Manifestatie
  /-- Voor Wom art. 3 lid 2: een reeks samenkomsten. -/
  regelmatigOpVoorafBepaalbareTijdstippen : Bool := false
  kwalificerendGenootschap : Bool := false
  geldigeKennisgevingVoorReeks : Bool := false
  begin : Moment
  /-- Wanneer schriftelijk kennis is gegeven aan de burgemeester (`none`: niet). -/
  kennisgeving : Option Moment := none
  aankondiging : Option Moment := none
  /-- Lid 5: de burgemeester neemt de kennisgeving wegens bijzondere omstandigheden op verzoek buiten de
  termijn in behandeling. -/
  afwijkingLid5 : Bool := false

/-- APV 2:3 leden 1 en 5: is een kennisgeving vereist, dan is zij schriftelijk aan de burgemeester
gedaan, vóór de openbare aankondiging en op tijd. Een afwijking (lid 5) dekt alleen de termijn. -/
@[artikel "2:3" 1]
def art2_3_lid1_nageleefd (s : Art2_3_Situatie) : Bool :=
  !art2_3_lid1_kennisgevingVereist s.plaats s.soort s.regelmatigOpVoorafBepaalbareTijdstippen
      s.kwalificerendGenootschap s.geldigeKennisgevingVoorReeks ||
    s.kennisgeving.any fun k =>
      s.aankondiging.all (fun t => decide (k.tijdstip < t.tijdstip)) &&
        (decide (art2_3_tijdig s.begin k) || s.afwijkingLid5)

/-- Een betoging op maandag 12 februari 2024 om 10.00 uur: kennis geven op vrijdag 9 februari om 11.59
uur is op tijd, om 12.00 uur niet meer. Voor een vergadering is geen kennisgeving nodig. -/
example :
    let s : Art2_3_Situatie :=
      { plaats := H1.voorbeeldPlantsoen, soort := .betoging, begin := .op ⟨2024, 2, 12⟩ 10 0 }
    let om (u m : Nat) (h : hm u m < 1440 := by decide) : Option Moment := some (.op ⟨2024, 2, 9⟩ u m h)
    art2_3_lid1_nageleefd s = false ∧
    art2_3_lid1_nageleefd { s with kennisgeving := om 11 59 } = true ∧
    art2_3_lid1_nageleefd { s with kennisgeving := om 12 0 } = false ∧
    art2_3_lid1_nageleefd { s with kennisgeving := om 12 0, afwijkingLid5 := true } = true ∧
    art2_3_lid1_nageleefd { s with soort := .vergadering } = true := by
  decide +kernel

/-- APV 2:3 lid 3: het bewijs bevat het werkelijke tijdstip van kennisgeving. -/
@[artikel "2:3" 3]
def art2_3_lid3_nageleefd (kennisgeving : Moment) (bewijsOntvangen : Option Moment) : Prop :=
  bewijsOntvangen = some kennisgeving

/-! ### Stellingen over 2:3 -/

/-- APV 2:3 lid 4 maakt de termijn nooit **later** dan lid 1: de uiterste kennisgeving ligt
altijd ten minste 48 uur vóór de betoging. -/
theorem art2_3_lid4_nooit_later (t u : Moment)
    (h : art2_3_uitersteKennisgeving t = some u) :
    u.tijdstip + art2_3_lid1_voorloop ≤ t.tijdstip := by
  unfold art2_3_uitersteKennisgeving at h
  split at h
  · cases h
  · rename_i hlt
    generalize t.tijdstip = n at *
    simp only at h
    split at h
    · obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 h
      have hd := vorigeWerkdag_eerder _ _ hd
      have key : ∀ d n : Nat, ¬ n < 2880 → d < (n - 2880) / 1440 → d * 1440 + 719 + 2880 ≤ n := by
        omega
      exact key d n hlt hd
    · cases h
      rw [Moment.tijdstip_vanTijdstip]
      exact Nat.le_of_eq (Nat.sub_add_cancel (Nat.not_lt.1 hlt))

/-- Voor de voorbeelden: datum en kloktijd van de uiterste kennisgeving. -/
@[artikel "2:3"]
def art2_3_uiterlijk (t : Moment) : Option (Datum × Nat) :=
  (art2_3_uitersteKennisgeving t).map fun m => (m.datum, m.minuut)

/-- Een betoging op maandag 12 februari 2024 om 10.00 uur. 48 uur eerder is zaterdag 10.00 uur, dus
geldt lid 4: uiterlijk vrijdag 9 februari 11.59 uur. Voor woensdag 14 februari 15.00 uur geldt gewoon
maandag 15.00 uur. -/
example : art2_3_uiterlijk (.op ⟨2024, 2, 12⟩ 10 0) = some (⟨2024, 2, 9⟩, hm 11 59) ∧
    art2_3_uiterlijk (.op ⟨2024, 2, 14⟩ 15 0) = some (⟨2024, 2, 12⟩, hm 15 0) := by
  decide +kernel

/-- **Bevinding: lid 4 is niet monotoon.** Een betoging op zondag 11 februari 2024 om 11.00 uur moet
uiterlijk vrijdag 11.00 uur gemeld zijn (48 uur; vrijdag vóór 12.00 uur valt niet onder lid 4). Een
betoging **twee uur later**, om 13.00 uur, valt wel onder lid 4 ("vrijdag na 12.00 uur"),
en "de werkdag die aan die dag voorafgaat" is dan **donderdag**: uiterlijk donderdag 11.59 uur.
Wie vrijdag 11.00 uur meldt, is op tijd voor de vroege betoging en te laat voor de latere. -/
theorem art2_3_lid4_niet_monotoon :
    ∃ t₁ t₂ s : Moment, t₁.tijdstip < t₂.tijdstip ∧ art2_3_tijdig t₁ s ∧ ¬ art2_3_tijdig t₂ s :=
  ⟨.op ⟨2024, 2, 11⟩ 11 0, .op ⟨2024, 2, 11⟩ 13 0, .op ⟨2024, 2, 9⟩ 11 0,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Het sprongeffect is een volle dag: voor zondag 13.00 uur is de termijn donderdag 11.59 uur,
terwijl het voor zaterdag 13.00 uur (48 uur eerder: donderdag 13.00) gewoon donderdag
13.00 uur is. Een betoging een dag later moet dus eerder gemeld worden. -/
example : art2_3_uiterlijk (.op ⟨2024, 2, 11⟩ 13 0) = some (⟨2024, 2, 8⟩, hm 11 59) ∧
    art2_3_uiterlijk (.op ⟨2024, 2, 10⟩ 13 0) = some (⟨2024, 2, 8⟩, hm 13 0) := by
  decide +kernel

/-- Met een feestdag: 48 uur voor zaterdag 11 mei 2024 om 09.00 uur is Hemelvaartsdag. De
kennisgeving moet dan uiterlijk woensdag 8 mei 11.59 uur binnen zijn. -/
example : art2_3_uiterlijk (.op ⟨2024, 5, 11⟩ 9 0) = some (⟨2024, 5, 8⟩, hm 11 59) := by
  decide +kernel

/-! ## APV 2:6 Beperking verspreiden geschreven of gedrukte stukken of afbeeldingen -/

/-- APV 2:6: verspreiden of openlijk aanbieden op een door het college aangewezen openbare
plaats is verboden (lid 1), tenzij huis-aan-huis (lid 2) of met ontheffing (lid 3). Een
aanwijzingsbesluit van Nissewaard is niet gevonden; de besluiten van het college zijn daarom
invoer. -/
@[artikel "2:6"]
def art2_6_verboden (besluiten : List H5.Aanwijzingsbesluit) (p : H1.Plaats) (l : H5.Locatie)
    (d : Dag) (verspreiden huisAanHuis ontheffing : Bool) : Prop :=
  overtreding (H1.art1_1_openbarePlaats p ∧ aangewezenDoor .college besluiten l d ∧ verspreiden)
    (huisAanHuis ∨ ontheffing)

instance (b : List H5.Aanwijzingsbesluit) (p : H1.Plaats) (l : H5.Locatie) (d : Dag)
    (v h o : Bool) : Decidable (art2_6_verboden b p l d v h o) := by
  unfold art2_6_verboden; infer_instance

/-- Zonder aanwijzing door het college is 2:6 nergens van toepassing. -/
theorem art2_6_zonder_aanwijzing (p : H1.Plaats) (l : H5.Locatie) (d : Dag) (v h o : Bool) :
    ¬ art2_6_verboden [] p l d v h o := by
  simp [art2_6_verboden, overtreding, aangewezenDoor]

/-! ## APV 2:9 Vertoningen op openbare plaatsen

De aanwijzing is "in het belang van de openbare orde, de openbare veiligheid, de
volksgezondheid **en** het milieu". Letterlijk moet een aanwijzing dus alle vier belangen
dienen; bedoeld is vermoedelijk "of" (zoals in 1:8). Zie BEVINDINGEN_H2.md.
-/

/-- De vier belangen van 2:9 lid 1. -/
@[artikel "2:9"]
structure Art2_9_Belangen where
  openbareOrde : Bool
  openbareVeiligheid : Bool
  volksgezondheid : Bool
  milieu : Bool
  deriving DecidableEq, Repr

/-- APV 2:9 lid 1, letterlijke lezing: de aanwijzing dient alle vier belangen. -/
@[artikel "2:9" 1]
def art2_9_aanwijzingGrond_letterlijk (b : Art2_9_Belangen) : Bool :=
  b.openbareOrde && b.openbareVeiligheid && b.volksgezondheid && b.milieu

/-- APV 2:9 lid 1, vermoedelijk bedoelde lezing: één van de belangen volstaat. -/
@[artikel "2:9" 1]
def art2_9_aanwijzingGrond_ruim (b : Art2_9_Belangen) : Bool :=
  b.openbareOrde || b.openbareVeiligheid || b.volksgezondheid || b.milieu

/-- De letterlijke lezing is strikt strenger: een aanwijzing puur voor de openbare orde
(bijvoorbeeld tegen opdringerige straatfotografen) heeft letterlijk geen grondslag. -/
theorem art2_9_letterlijk_strenger :
    (∀ b, art2_9_aanwijzingGrond_letterlijk b = true → art2_9_aanwijzingGrond_ruim b = true) ∧
    ∃ b, art2_9_aanwijzingGrond_ruim b = true ∧ art2_9_aanwijzingGrond_letterlijk b = false := by
  refine ⟨?_, ⟨⟨true, false, false, false⟩, rfl, rfl⟩⟩
  intro ⟨a, b, c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- De twee lezingen van "en" in 2:9 lid 1. -/
@[artikel "2:9"]
inductive Art2_9_Lezing where
  | letterlijk | ruim
  deriving DecidableEq, Repr

/-- De grond voor een aanwijzing in deze lezing. -/
@[artikel "2:9"]
def art2_9_aanwijzingGrond : Art2_9_Lezing → Art2_9_Belangen → Bool
  | .letterlijk => art2_9_aanwijzingGrond_letterlijk
  | .ruim => art2_9_aanwijzingGrond_ruim

/-- Een aanwijzing van de burgemeester met de belangen die zij dient. -/
@[artikel "2:9"]
structure Art2_9_Aanwijzing where
  besluit : H5.Aanwijzingsbesluit
  belangen : Art2_9_Belangen
  deriving DecidableEq, Repr

/-- Wie optreedt als straatartiest, straatfotograaf, tekenaar, filmoperateur of gids (lid 1). -/
@[artikel "2:9"]
inductive Art2_9_Optreden where
  | straatartiest | straatfotograaf | tekenaar | filmoperateur | gids
  deriving DecidableEq, Repr

/-- APV 2:9: optreden op een door de burgemeester aangewezen openbare plaats zonder
ontheffing (lid 2). Alleen een aanwijzing in het belang van wat lid 1 noemt telt mee. Een
aanwijzingsbesluit van Nissewaard is niet gevonden; de besluiten zijn invoer. -/
@[artikel "2:9"]
def art2_9_verboden (lezing : Art2_9_Lezing) (besluiten : List Art2_9_Aanwijzing) (p : H1.Plaats) (l : H5.Locatie)
    (d : Dag) (_o : Art2_9_Optreden) (ontheffing : Bool) : Prop :=
  overtreding (H1.art1_1_openbarePlaats p ∧ aangewezenDoor .burgemeester
    ((besluiten.filter fun b => art2_9_aanwijzingGrond lezing b.belangen).map (·.besluit)) l d)
    ontheffing

/-- Zonder aanwijzing is optreden vrij. -/
theorem art2_9_zonder_aanwijzing (lz : Art2_9_Lezing) (p : H1.Plaats) (l : H5.Locatie) (d : Dag)
    (o : Art2_9_Optreden) (b : Bool) : ¬ art2_9_verboden lz [] p l d o b := by
  simp [art2_9_verboden, overtreding, aangewezenDoor]

/-- Een straatartiest op een plein dat alleen voor de openbare orde is aangewezen: verboden in de ruime
lezing, tenzij met ontheffing. In de letterlijke lezing moet de aanwijzing alle vier belangen dienen. -/
example :
    let a (lz : Art2_9_Lezing) (b : Art2_9_Belangen) := art2_9_verboden lz [⟨voorbeeldAanwijzing, b⟩]
      H1.voorbeeldPlantsoen "Raadhuislaan" voorbeelddag.nr .straatartiest
    a .ruim ⟨true, false, false, false⟩ false ∧ ¬ a .ruim ⟨true, false, false, false⟩ true ∧
    ¬ a .letterlijk ⟨true, false, false, false⟩ false ∧ a .letterlijk ⟨true, true, true, true⟩ false := by
  simp only [art2_9_verboden, overtreding]; decide +kernel

end Wetgeving.APVNissewaard2020.H2
