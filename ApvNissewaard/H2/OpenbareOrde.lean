import ApvNissewaard.H2.Lokaal
import wetgeving.WetOpenbareManifestaties.H02.Kennisgeving

/-!
# Hoofdstuk 2, afdeling 1 — Voorkomen of bestrijden van ongeregeldheden (2:1–2:9)

Brontekst: `bron/tekst/H2.md`, artikelen 2:1, 2:3, 2:6 en 2:9 (2:2, 2:4, 2:5, 2:7 en 2:8 zijn
vervallen).

Het interessantste artikel is **2:3** (kennisgeving van een betoging): ten minste 48 uur van
tevoren, met een weekendregel in lid 4. We bewijzen dat de letterlijke lezing van lid 4 **niet
monotoon** is: een latere betoging kan een vroegere uiterste kennisgevingstermijn hebben.
-/

namespace Apv.H2

open Apv

/-! ## APV 2:1 Samenscholing en ongeregeldheden -/

/-- De feiten die 2:1 gebruikt. -/
structure Art2_1_Situatie where
  plaats : Plaats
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
  /-- Lid 5: het gaat om een betoging, vergadering of samenkomst in de zin van de Wom. -/
  womManifestatie : Bool := false
  deriving DecidableEq, Repr

/-- APV 2:1 lid 1 (met lid 5): verboden gedrag op een openbare plaats. -/
def art2_1_lid1_verboden (s : Art2_1_Situatie) : Prop :=
  overtreding (s.plaats.openbaar ∧ (s.samenscholing ∨ s.opdringen ∨ s.uitdagend))
    s.womManifestatie

/-- APV 2:1 lid 3 (met lid 4 en 5): zich bevinden op een afgezette openbare plaats, zonder
ontheffing. -/
def art2_1_lid3_verboden (s : Art2_1_Situatie) : Prop :=
  overtreding (s.plaats.openbaar ∧ s.afgezet) (s.ontheffing ∨ s.womManifestatie)

instance : DecidablePred art2_1_lid1_verboden := fun s => by
  unfold art2_1_lid1_verboden; infer_instance
instance : DecidablePred art2_1_lid3_verboden := fun s => by
  unfold art2_1_lid3_verboden; infer_instance

/-- APV 2:1 lid 2: wie op een openbare plaats bij een voorval, toeloop of samenscholing
aanwezig is, moet een politiebevel tot doorlopen opvolgen. -/
def art2_1_lid2_bevelPlicht (openbaar voorval toeloop samenscholing
    politiebevel womManifestatie : Bool) : Bool :=
  openbaar && (voorval || toeloop || samenscholing) && politiebevel && !womManifestatie

/-- APV 2:1 lid 5: het artikel geldt niet voor manifestaties in de zin van de Wom. -/
theorem art2_1_lid5_wom (s : Art2_1_Situatie) (h : s.womManifestatie = true) :
    ¬ art2_1_lid1_verboden s ∧ ¬ art2_1_lid3_verboden s := by
  simp [art2_1_lid1_verboden, art2_1_lid3_verboden, overtreding, h]

/-- APV 2:1 lid 4: de ontheffing werkt alleen voor lid 3, niet voor lid 1. Wie met ontheffing
een afgezette plaats betreedt en daar aan een samenscholing deelneemt, overtreedt lid 1 nog. -/
theorem art2_1_lid4_ontheffing_alleen_lid3 :
    ∃ s, s.ontheffing = true ∧ ¬ art2_1_lid3_verboden s ∧ art2_1_lid1_verboden s :=
  ⟨{ plaats := {}, samenscholing := true, afgezet := true, ontheffing := true },
    rfl, by decide, by decide⟩

/-! ## APV 2:3 Kennisgeving betogingen op openbare plaatsen

**Interpretatie lid 4.** "Als het tijdstip van de schriftelijke kennisgeving valt op een
vrijdag na 12.00 uur, een zaterdag, een zondag of een algemeen erkende feestdag" kan niet het
werkelijke tijdstip van kennisgeving zijn (dan zou je terug in de tijd moeten). We lezen het
als: het **uiterste** tijdstip volgens lid 1 (48 uur vóór de betoging). Valt dat in het
genoemde venster, dan wordt de termijn "uiterlijk op de werkdag die aan de dag van dat
tijdstip voorafgaat vóór 12.00 uur", in minuten: uiterlijk 11.59 uur.

"Na 12.00 uur" lezen we strikt (12.00 uur zelf valt er niet onder).
-/

/-- APV 2:3 lid 1: minimaal 48 uren vóór de betoging (in minuten). -/
def art2_3_lid1_voorloop : Nat := 48 * 60

open Wetgeving.WetOpenbareManifestaties in
/-- APV 2:3 lid 1: kennisgeving voor een betoging of samenkomst op een openbare plaats.
Voor een reeks die onder Wom art. 3 lid 2 valt, dekt een geldige kennisgeving van die reeks
de afzonderlijke samenkomsten. -/
def art2_3_lid1_kennisgevingVereist (p : Plaats) (soort : Manifestatie)
    (regelmatigOpVoorafBepaalbareTijdstippen kwalificerendGenootschap
    geldigeKennisgevingVoorReeks : Bool) : Bool :=
  (art4_lid1_bereik p.openbaar soort && decide (soort = .betoging)) ||
    (art3_lid1_bereik p.openbaar soort &&
      !(art3_lid2_eenmaligVoldoende p.openbaar soort regelmatigOpVoorafBepaalbareTijdstippen
        kwalificerendGenootschap && geldigeKennisgevingVoorReeks))

example : art2_3_lid1_kennisgevingVereist {} .betoging true true true = true ∧
    art2_3_lid1_kennisgevingVereist {} .vergadering false false false = false ∧
    art2_3_lid1_kennisgevingVereist {} .godsdienstigeOfLevensbeschouwelijkeSamenkomst
      true true false = true ∧
    art2_3_lid1_kennisgevingVereist {} .godsdienstigeOfLevensbeschouwelijkeSamenkomst
      true true true = false := by
  decide

/-- APV 2:3 lid 4: valt tijdstip `k` in het "bijzondere" venster (vrijdag na 12.00 uur,
zaterdag, zondag of feestdag)? -/
def art2_3_lid4_bijzonder (f : Feestdagen) (k : Tijdstip) : Bool :=
  (weekdagIndex k.dag == 4 && 12 * 60 < k.minuut) || 5 ≤ weekdagIndex k.dag || f k.dag

/-- APV 2:3 lid 1 en 4: het laatste tijdstip (inclusief) waarop de kennisgeving voor een
betoging op tijdstip `t` gedaan kan worden. `none` als er geen is (de betoging ligt te dicht
bij het begin van de telling of er is geen voorafgaande werkdag). -/
def art2_3_uitersteKennisgeving (f : Feestdagen) (t : Tijdstip) : Option Tijdstip :=
  if t < art2_3_lid1_voorloop then none
  else
    let k := t - art2_3_lid1_voorloop
    if art2_3_lid4_bijzonder f k then (vorigeWerkdag f k.dag).map (fun d => op d 11 59)
    else some k

/-- Een kennisgeving op tijdstip `s` voor een betoging op tijdstip `t` is tijdig. -/
def art2_3_tijdig (f : Feestdagen) (t s : Tijdstip) : Prop :=
  match art2_3_uitersteKennisgeving f t with
  | some u => s ≤ u
  | none => False

instance (f : Feestdagen) (t s : Tijdstip) : Decidable (art2_3_tijdig f t s) := by
  unfold art2_3_tijdig; split <;> infer_instance

/-- APV 2:3 lid 2: de verplichte inhoud van een kennisgeving. Route en samenstelling
hoeven alleen "voor zover van toepassing". -/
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
def art2_3_lid2_volledig (k : Art2_3_Kennisgeving) : Bool :=
  k.naamEnAdres && k.doel && k.datumEnTijden && k.plaats &&
  (!k.routeVanToepassing || k.route) && (!k.samenstellingVanToepassing || k.samenstelling) &&
  k.maatregelen

/-- APV 2:3 leden 1 en 5: schriftelijke kennisgeving aan de burgemeester. Een afwijking
dekt de termijn, met behoud van de eis van kennisgeving vóór de openbare aankondiging. -/
def art2_3_lid1_nageleefd (f : Feestdagen) (betoging kennisgeving : Tijdstip)
    (aankondiging : Option Tijdstip) (schriftelijkAanBurgemeester
    afwijkingOpVerzoekWegensBijzondereOmstandigheden : Prop) : Prop :=
  schriftelijkAanBurgemeester ∧ (∀ t, aankondiging = some t → kennisgeving < t) ∧
    (art2_3_tijdig f betoging kennisgeving ∨ afwijkingOpVerzoekWegensBijzondereOmstandigheden)

/-- APV 2:3 lid 3: het bewijs bevat het werkelijke tijdstip van kennisgeving. -/
def art2_3_lid3_nageleefd (kennisgeving : Tijdstip) (bewijsOntvangen : Option Tijdstip) : Prop :=
  bewijsOntvangen = some kennisgeving

/-! ### Stellingen over 2:3 -/

/-- APV 2:3 lid 4 maakt de termijn nooit **later** dan lid 1: de uiterste kennisgeving ligt
altijd ten minste 48 uur vóór de betoging. -/
theorem art2_3_lid4_nooit_later (f : Feestdagen) (t u : Nat)
    (h : art2_3_uitersteKennisgeving f t = some u) : u + art2_3_lid1_voorloop ≤ t := by
  unfold art2_3_uitersteKennisgeving at h
  split at h
  · cases h
  · rename_i hlt
    simp only at h
    split at h
    · cases hw : vorigeWerkdag f (Tijdstip.dag (t - art2_3_lid1_voorloop)) 14 with
      | none => simp [hw] at h
      | some d =>
        simp [hw] at h
        have hd := vorigeWerkdag_lt f _ _ _ hw
        subst h
        simp only [Tijdstip.dag, op, dagBegin, hm, art2_3_lid1_voorloop] at *
        omega
    · simp only [Option.some.injEq] at h
      have h2 : t - art2_3_lid1_voorloop = u := h
      have h3 : ¬ t < art2_3_lid1_voorloop := hlt
      simp only [art2_3_lid1_voorloop] at *; omega

/-- Voorbeeld (zonder feestdagen): een betoging op maandag (dag 7) om 10.00 uur. 48 uur
eerder is zaterdag 10.00 uur, dus geldt lid 4: uiterlijk vrijdag (dag 4) 11.59 uur. -/
example : art2_3_uitersteKennisgeving geenFeestdagen (op 7 10 0) = some (op 4 11 59) := by
  decide

/-- Een betoging op woensdag (dag 2) 15.00 uur: gewoon maandag 15.00 uur. -/
example : art2_3_uitersteKennisgeving geenFeestdagen (op 2 15 0) = some (op 0 15 0) := by
  decide

/-- **Bevinding: lid 4 is niet monotoon.** Een betoging op zondag 11.00 uur moet uiterlijk
vrijdag 11.00 uur gemeld zijn (48 uur; vrijdag vóór 12.00 uur valt niet onder lid 4). Een
betoging **twee uur later**, zondag 13.00 uur, valt wel onder lid 4 ("vrijdag na 12.00 uur"),
en "de werkdag die aan die dag voorafgaat" is dan **donderdag**: uiterlijk donderdag 11.59 uur.
Wie vrijdag 11.00 uur meldt, is op tijd voor de vroege betoging en te laat voor de latere. -/
theorem art2_3_lid4_niet_monotoon :
    ∃ t₁ t₂ s, t₁ < t₂ ∧ art2_3_tijdig geenFeestdagen t₁ s ∧ ¬ art2_3_tijdig geenFeestdagen t₂ s :=
  ⟨op 6 11 0, op 6 13 0, op 4 11 0, by decide, by decide, by decide⟩

/-- Het sprongeffect is een volle dag: voor zondag 13.00 uur is de termijn donderdag 11.59 uur,
terwijl het voor zaterdag 13.00 uur (48 uur eerder: donderdag 13.00) gewoon donderdag
13.00 uur is. Een betoging een dag later moet dus eerder gemeld worden. -/
example : art2_3_uitersteKennisgeving geenFeestdagen (op 6 13 0) = some (op 3 11 59) ∧
    art2_3_uitersteKennisgeving geenFeestdagen (op 5 13 0) = some (op 3 13 0) := by
  decide

/-- Met een feestdag: is dinsdag (dag 1) een feestdag, dan moet voor een betoging op
donderdag (dag 3) 09.00 uur uiterlijk maandag (dag 0) 11.59 uur gemeld worden. -/
example : art2_3_uitersteKennisgeving (fun d => d == 1) (op 3 9 0) = some (op 0 11 59) := by
  decide

/-! ## APV 2:6 Beperking verspreiden geschreven of gedrukte stukken of afbeeldingen -/

/-- APV 2:6: verspreiden of openlijk aanbieden op een door het college aangewezen openbare
plaats is verboden (lid 1), tenzij huis-aan-huis (lid 2) of met ontheffing (lid 3). -/
def art2_6_verboden (aangewezen : Aanwijzing) (p : Plaats)
    (verspreiden huisAanHuis ontheffing : Bool) : Prop :=
  overtreding (p.openbaar ∧ aangewezen p ∧ verspreiden) (huisAanHuis ∨ ontheffing)

instance (a : Aanwijzing) (p : Plaats) (v h o : Bool) : Decidable (art2_6_verboden a p v h o) := by
  unfold art2_6_verboden; infer_instance

/-- Zonder aanwijzing door het college is 2:6 nergens van toepassing. -/
theorem art2_6_zonder_aanwijzing (p : Plaats) (v h o : Bool) :
    ¬ art2_6_verboden geenAanwijzing p v h o := by
  simp [art2_6_verboden, overtreding, geenAanwijzing]

/-! ## APV 2:9 Vertoningen op openbare plaatsen

De aanwijzing is "in het belang van de openbare orde, de openbare veiligheid, de
volksgezondheid **en** het milieu". Letterlijk moet een aanwijzing dus alle vier belangen
dienen; bedoeld is vermoedelijk "of" (zoals in 1:8). Zie BEVINDINGEN_H2.md.
-/

/-- De vier belangen van 2:9 lid 1. -/
structure Art2_9_Belangen where
  openbareOrde : Bool
  openbareVeiligheid : Bool
  volksgezondheid : Bool
  milieu : Bool
  deriving DecidableEq, Repr

/-- APV 2:9 lid 1, letterlijke lezing: de aanwijzing dient alle vier belangen. -/
def art2_9_aanwijzingGrond_letterlijk (b : Art2_9_Belangen) : Bool :=
  b.openbareOrde && b.openbareVeiligheid && b.volksgezondheid && b.milieu

/-- APV 2:9 lid 1, vermoedelijk bedoelde lezing: één van de belangen volstaat. -/
def art2_9_aanwijzingGrond_ruim (b : Art2_9_Belangen) : Bool :=
  b.openbareOrde || b.openbareVeiligheid || b.volksgezondheid || b.milieu

/-- De letterlijke lezing is strikt strenger: een aanwijzing puur voor de openbare orde
(bijvoorbeeld tegen opdringerige straatfotografen) heeft letterlijk geen grondslag. -/
theorem art2_9_letterlijk_strenger :
    (∀ b, art2_9_aanwijzingGrond_letterlijk b = true → art2_9_aanwijzingGrond_ruim b = true) ∧
    ∃ b, art2_9_aanwijzingGrond_ruim b = true ∧ art2_9_aanwijzingGrond_letterlijk b = false := by
  refine ⟨?_, ⟨⟨true, false, false, false⟩, rfl, rfl⟩⟩
  intro ⟨a, b, c, d⟩; cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Wie optreedt als straatartiest, straatfotograaf, tekenaar, filmoperateur of gids (lid 1). -/
inductive Art2_9_Optreden where
  | straatartiest | straatfotograaf | tekenaar | filmoperateur | gids
  deriving DecidableEq, Repr

/-- APV 2:9: optreden op een door de burgemeester aangewezen openbare plaats zonder
ontheffing (lid 2). -/
def art2_9_verboden (aangewezen : Aanwijzing) (p : Plaats) (_o : Art2_9_Optreden)
    (ontheffing : Bool) : Prop :=
  overtreding (p.openbaar ∧ aangewezen p) ontheffing

end Apv.H2
