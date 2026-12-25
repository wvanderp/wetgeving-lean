import Basis.Verwijzing
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H5.Afbakening
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H5.Evenement
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H1.Algemeen
import Wetgeving.Europa.Dienstenrichtlijn.H03.Vergunningstelsels
import Wetgeving.Gemeente.Nissewaard.NadereRegelsStandplaatsenNissewaard.H01.Standplaatsen

/-!
# Hoofdstuk 5, afdeling 4 — Standplaatsen (art. 5:17 – 5:20)

Brontekst: `bron/tekst/H5.md`. Art. 5:18a en 5:21 zijn vervallen.

Verwijzingen gecontroleerd:
* 5:17 lid 2 onder b → art. 2:24 (definitie evenement): bestaat en definieert "evenement". ✓
* 5:18 lid 4 → art. 1:8 (weigeringsgronden): bestaat, en spreekt over "vergunning of
  ontheffing". ✓
* 5:20 lid 1 → art. 5:18 lid 1 (vergunningplicht): bestaat. ✓
* 5:20 lid 2 → art. 5:18 lid 4 onder a (welstand): bestaat en is inderdaad een weigeringsgrond. ✓
-/

namespace Wetgeving.APVNissewaard2020.H5

open Wetgeving.APVNissewaard2020

/-! ## APV 5:17 Definitie -/

/-- APV 5:17 lid 1 en 2: is de activiteit een standplaats? "vanaf een vaste plaats op een
openbare en in de openlucht gelegen plaats te koop aanbieden, verkopen of afleveren van goederen
dan wel diensten, gebruikmakend van fysieke middelen", maar niet op een markt in de zin van de
Gemeentewet (lid 2 onder a) of op een evenement (lid 2 onder b). -/
@[artikel "5:17"]
def art5_17_standplaats (a : Verkoopactiviteit) : Bool :=
  a.aanbieden && a.vastePlaats && decide (a.ligging = .openbaarOpenLucht) && a.fysiekeMiddelen &&
    !a.opGemeentewetMarkt && !a.opEvenement

/-- Een voorbeeld-viskraam op het Nico de Regtplein in Heenvliet. -/
@[artikel "5:17"]
def art5_17_voorbeeldViskraam : Verkoopactiviteit :=
  { ambulanteHandel := true, ligging := .openbaarOpenLucht, vastePlaats := true
    fysiekeMiddelen := true, dag := voorbeelddag }

/-- Dezelfde kraam op het weekmarktterrein, op moment `t`. -/
@[artikel "5:17"]
def art5_17_viskraamOpMarkt (t : Moment) : Verkoopactiviteit :=
  { art5_17_voorbeeldViskraam with
    dag := t.datum
    gebeurtenis := some (marktZonderVermaak
      { collegemarkt := some (.weekmarkt .nicoDeRegtplein t {}) }) }

/-- **De markttijd beslist.** Op vrijdag 9 februari 2024 om 12.00 uur staat de kraam op de weekmarkt
en is hij geen standplaats. Om 15.00 uur is de markt afgelopen, en op donderdag is er geen markt:
dan is hij wel een standplaats. -/
theorem art5_17_weekmarkt :
    art5_17_standplaats (art5_17_viskraamOpMarkt (.op ⟨2024, 2, 9⟩ 12 0)) = false ∧
    art5_17_standplaats (art5_17_viskraamOpMarkt (.op ⟨2024, 2, 9⟩ 15 0)) = true ∧
    art5_17_standplaats (art5_17_viskraamOpMarkt (.op ⟨2024, 2, 8⟩ 12 0)) = true := by
  decide +kernel

/-- Een viskraam op een braderie is geen standplaats. Bij een gewone sportwedstrijd is hij dat wel,
want die is volgens 2:24 lid 1 onder g geen evenement. -/
example :
    let bij (g : H2.Art2_24_Activiteit) :=
      art5_17_standplaats { art5_17_voorbeeldViskraam with gebeurtenis := some g }
    bij { mede := some .braderie } = false ∧ bij { sportwedstrijd := true } = true := by
  decide +kernel

/-- Een standplaats ligt altijd in de open lucht, dus nooit in een gebouw. Een plaats op een
snuffelmarkt (5:22) is dus nooit een standplaats. -/
theorem art5_17_niet_in_gebouw (a : Verkoopactiviteit) (h : art5_17_standplaats a = true) :
    a.ligging ≠ .publiekGebouw := by
  simp only [art5_17_standplaats, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [h.1.1.1.2]; decide

/-! ## APV 5:18 Standplaatsvergunning en weigeringsgronden -/

/-- APV 5:18 leden 1, 2 en 5. Het college verleent vergunningen, stelt het formulier
vast en kan nadere regels over standplaatsen stellen. -/
@[artikel "5:18"]
def art5_18_bevoegdOrgaan : Bestuursorgaan := .college

/-- APV 5:18 lid 2. Een vastgesteld formulier is niet gevonden
(`NadereRegelsStandplaatsenNissewaard.formulier`), dus het is invoer. -/
@[artikel "5:18" 2]
def art5_18_lid2_aanvraagOpFormulier {Formulier : Type} [DecidableEq Formulier]
    (vastgesteld : Formulier) (ingediend : Option Formulier) : Bool :=
  ingediend == some vastgesteld

/-- APV 5:18 lid 1 met 5:20 lid 1: verboden zonder vergunning een standplaats in te nemen of te
hebben, tenzij het Rijk of de provincie voor de activiteit regels heeft gesteld in het
beperkingengebied van een weg of waterstaatswerk. -/
@[artikel "5:18" 1]
def art5_18_lid1_overtreding (a : Verkoopactiviteit) (neemtInOfHeeft vergunning : Bool)
    (b : Beperkingengebiedactiviteit) : Bool :=
  neemtInOfHeeft && art5_17_standplaats a && !vergunning && !b.regelsRijkOfProvincie

/-- APV 5:18 lid 4 onder b: de voorgenomen beperking. Bijzondere omstandigheden en noodzaak zijn
open normen; of de reden dwingend is en de beperking met het EU-recht strookt, bepaalt de
Dienstenrichtlijn. -/
@[artikel "5:18" 4]
structure Art5_18_Beperking where
  activiteit : Wetgeving.Dienstenrichtlijn.Activiteit
  bijzondereOmstandigheden : Bool
  noodzakelijk : Bool
  toets : Wetgeving.Dienstenrichtlijn.Toets
  deriving DecidableEq, Repr

/-- De feiten waarop de beslissing over een standplaatsvergunning rust. -/
@[artikel "5:18"]
structure Art5_18_Feiten where
  /-- De plaats, zoals plannen die aanduiden. -/
  locatie : Locatie
  dag : Dag
  /-- Lid 3 en 6: het deel van het omgevingsplan dat per perceel verschilt (oude plannen en
  voorbereidingsbesluiten). Het staat in het Omgevingsloket. -/
  plan : Wetgeving.OmgevingsplanNissewaard.LokaalDeel Locatie := {}
  /-- Lid 4 onder a: voldoet niet aan redelijke eisen van welstand (open norm). -/
  welstandOnvoldoende : Bool := false
  /-- Lid 4 onder b. -/
  beperking : Option Art5_18_Beperking := none
  /-- 5:20 lid 2: de constructie waarmee de standplaats wordt ingenomen. -/
  bouwsel : H1.Bouwsel := {}

/-- De standplaats als activiteit in het omgevingsplan. -/
def standplaatsActiviteit : Wetgeving.OmgevingsplanNissewaard.Activiteit :=
  { gebruik := .standplaats, feiten := { plaats := .openbareBuitenruimte } }

/-- APV 5:18 lid 3: strijd met een geldend bestemmingsplan, beheersverordening, exploitatieplan of
voorbereidingsbesluit. -/
@[artikel "5:18" 3]
def art5_18_lid3_grond (f : Art5_18_Feiten) : Bool :=
  Wetgeving.OmgevingsplanNissewaard.strijdMetOudPlan f.plan f.dag f.locatie standplaatsActiviteit

/-- APV 5:18 lid 6: strijd met het omgevingsplan. -/
@[artikel "5:18" 6]
def art5_18_lid6_grond (f : Art5_18_Feiten) : Bool :=
  Wetgeving.OmgevingsplanNissewaard.strijdMetOmgevingsplan f.plan f.dag f.locatie
    standplaatsActiviteit

/-- APV 5:18 lid 3 en lid 6: de **dwingende** weigeringsgronden ("wordt geweigerd",
"weigert"). -/
@[artikel "5:18" 3]
def art5_18_moetWeigeren (f : Art5_18_Feiten) : Bool := art5_18_lid3_grond f || art5_18_lid6_grond f

/-- APV 5:18 lid 4 onder a, met de afbakening van 5:20 lid 2: welstand is geen grond bij een
bouwwerk (APV 1:1, Omgevingswet). -/
@[artikel "5:18" 4]
def art5_18_lid4a_grond (f : Art5_18_Feiten) : Bool :=
  f.welstandOnvoldoende && !decide (H1.art1_1_bouwwerk f.bouwsel)

/-- APV 5:18 lid 4 onder b, met de Dienstenrichtlijn. -/
@[artikel "5:18" 4]
def art5_18_lid4b_grond (f : Art5_18_Feiten) : Bool :=
  f.beperking.any fun b => Wetgeving.Dienstenrichtlijn.beperkingNoodzakelijk b.activiteit
    b.bijzondereOmstandigheden b.noodzakelijk b.toets

/-- APV 5:18 leden 3, 4 en 6, met 1:8. -/
@[artikel "5:18"]
def art5_18_magWeigeren (f : Art5_18_Feiten) (a : Aanvraag) (o : H1.Art1_8_Oordeel) : Prop :=
  art5_18_moetWeigeren f = true ∨ art5_18_lid4a_grond f = true ∨ art5_18_lid4b_grond f = true ∨
    H1.Art1_8_Grond a o

/-- Wat geweigerd moet worden, mag ook geweigerd worden. -/
theorem art5_18_moet_dan_mag (f : Art5_18_Feiten) (a : Aanvraag) (o : H1.Art1_8_Oordeel)
    (h : art5_18_moetWeigeren f = true) : art5_18_magWeigeren f a o :=
  Or.inl h

/-- Zonder enige grond mag niet geweigerd worden (binnen 5:18 en 1:8). -/
theorem art5_18_geen_grond_geen_weigering (f : Art5_18_Feiten) (a : Aanvraag)
    (o : H1.Art1_8_Oordeel) (h1 : art5_18_moetWeigeren f = false)
    (h2 : art5_18_lid4a_grond f = false) (h3 : art5_18_lid4b_grond f = false)
    (h4 : ¬ H1.Art1_8_Grond a o) : ¬ art5_18_magWeigeren f a o := by
  simp [art5_18_magWeigeren, h1, h2, h3, h4]

/-- **Lid 3 is naast lid 6 overbodig** zolang de oude besluiten deel van het omgevingsplan zijn
(Invoeringswet Omgevingswet art. 4.6): strijd met een oud plan is dan strijd met het
omgevingsplan. -/
theorem art5_18_lid3_overbodig (f : Art5_18_Feiten)
    (hb : ∀ b ∈ f.plan.besluiten,
      Wetgeving.InvoeringswetOmgevingswet.art4_6_lid1_deelVanOmgevingsplan b.figuur = true) :
    art5_18_moetWeigeren f = art5_18_lid6_grond f := by
  cases h : art5_18_lid3_grond f with
  | false => simp [art5_18_moetWeigeren, h]
  | true =>
    have h6 : art5_18_lid6_grond f = true :=
      Wetgeving.OmgevingsplanNissewaard.art5_18_lid3_volgt_uit_lid6 _ _ _ _ hb h
    simp [art5_18_moetWeigeren, h, h6]

/-- Een (verzonnen) bestemmingsplan dat op het plein alleen een ander gebruik toelaat, dwingt tot
weigering; op een plaats buiten dat plan niet. -/
example :
    let plan : Wetgeving.OmgevingsplanNissewaard.LokaalDeel Locatie :=
      { besluiten := [⟨.bestemmingsplan,
          [⟨"verzonnen", (· == "plein"), .functie fun a => a.gebruik == .ander⟩], 0⟩] }
    art5_18_moetWeigeren { locatie := "plein", dag := voorbeelddag.nr, plan := plan } = true ∧
    art5_18_moetWeigeren { locatie := "elders", dag := voorbeelddag.nr, plan := plan } = false := by
  decide +kernel

/-- Een maximum om bestaande winkels te beschermen (geen dwingende reden) is geen grond, een maximum
voor de openbare orde wel, mits er geen lichter middel is. -/
example :
    let f (r : Wetgeving.Dienstenrichtlijn.Reden) (lichter : Bool) : Art5_18_Feiten :=
      { locatie := "plein", dag := voorbeelddag.nr
        beperking := some ⟨⟨true, false, true, none⟩, true, true, ⟨false, r, true, lichter⟩⟩ }
    art5_18_lid4b_grond (f .nietErkend false) = false ∧
    art5_18_lid4b_grond (f .openbareOrde false) = true ∧
    art5_18_lid4b_grond (f .openbareOrde true) = false := by decide

/-- APV 5:18 zwijgt over paragraaf 4.1.3.3 Awb. -/
@[artikel "5:18"]
def art5_18_fictie := fictieBijZwijgen

/-! ### APV 5:18 lid 5: de Nadere regels standplaatsen Nissewaard 2023 -/

/-- Een aanvraag in de termen van de nadere regels. -/
@[artikel "5:18"]
structure Art5_18_Aanvraag where
  /-- De locatie van bijlage 1; `none` als de plaats daar niet staat. -/
  locatie : Option Wetgeving.NadereRegelsStandplaatsenNissewaard.Locatie
  /-- Art. 2 lid 2: het college heeft wegens omstandigheden een andere locatie aangewezen. -/
  andersAangewezen : Bool := false
  gebruik : Wetgeving.NadereRegelsStandplaatsenNissewaard.Gebruik
  aanvrager : Wetgeving.NadereRegelsStandplaatsenNissewaard.Aanvrager
  weigering : Wetgeving.NadereRegelsStandplaatsenNissewaard.Weigeringsfeiten
  /-- Art. 12: het college past de hardheidsclausule toe. -/
  hardheidsclausule : Bool := false

/-- APV 5:18 lid 5: de aanvraag voldoet aan de geldende nadere regels. -/
@[artikel "5:18" 5]
def art5_18_lid5_voldoet (a : Art5_18_Aanvraag) (nu : Datum) : Bool :=
  Wetgeving.NadereRegelsStandplaatsenNissewaard.voldoetAanNadereRegels a.locatie
    a.andersAangewezen a.gebruik a.aanvrager a.weigering nu a.hardheidsclausule

/-- Een ondernemer vraagt een vaste standplaats aan, twee dagen per week, voor vijf jaar. -/
@[artikel "5:18"]
def art5_18_voorbeeldAanvraag
    (l : Option Wetgeving.NadereRegelsStandplaatsenNissewaard.Locatie) : Art5_18_Aanvraag :=
  { locatie := l, gebruik := { soort := .vast, duurMaanden := 60, dagenPerWeek := 2 }
    aanvrager := ⟨true, ⟨1980, 1, 1⟩, true, true⟩, weigering := ⟨false, none, false⟩ }

/-- **Bevinding:** op het Nico de Regtplein voldoet de aanvraag; op een plaats buiten bijlage 1
niet, terwijl 5:18 en 1:8 daar geen weigeringsgrond voor noemen. De nadere regels weigeren dus op
een grond die de APV zelf niet kent. -/
theorem art5_18_lid5_strenger_dan_apv :
    art5_18_lid5_voldoet (art5_18_voorbeeldAanvraag (some .nicoDeRegtplein)) voorbeelddag = true ∧
    art5_18_lid5_voldoet (art5_18_voorbeeldAanvraag none) voorbeelddag = false ∧
    art5_18_moetWeigeren { locatie := "elders", dag := voorbeelddag.nr } = false := by
  decide +kernel

/-! ## APV 5:19 Toestemming rechthebbende -/

/-- APV 5:19. De standplaats wordt of is op het betrokken perceel ingenomen. -/
@[artikel "5:19"]
def art5_19_overtreding {Persoon Perceel : Type} [DecidableEq Persoon] [DecidableEq Perceel]
    (a : Verkoopactiviteit) (rechten : List (H1.Zeggenschap Persoon Perceel))
    (persoon : Persoon) (perceel : Perceel) (vergunning staatToe : Bool) : Bool :=
  decide (H1.art1_1_rechthebbende rechten persoon perceel) &&
    staatToe && art5_17_standplaats a && !vergunning

/-! ## APV 5:20 Afbakeningsbepalingen -/

/-- APV 5:20 lid 1: art. 5:18 lid 1 geldt niet waar het Rijk of de provincie regels stelt. -/
theorem art5_20_lid1_beperkingengebied (a : Verkoopactiviteit) (v : Bool)
    (b : Beperkingengebiedactiviteit) (h : b.regelsRijkOfProvincie = true) :
    art5_18_lid1_overtreding a true v b = false := by
  simp [art5_18_lid1_overtreding, h]

/-- APV 5:20 lid 2: bij een bouwwerk is gebrekkige welstand geen weigeringsgrond. -/
theorem art5_20_lid2_welstand_niet_bij_bouwwerk (f : Art5_18_Feiten)
    (hb : H1.art1_1_bouwwerk f.bouwsel) : art5_18_lid4a_grond f = false := by
  simp [art5_18_lid4a_grond, hb]

/-- Een standplaats langs een provinciale weg (art. 3.177 lid 1 onder e van de verordening). -/
def voorbeeldStandplaatsProvincialeWeg : Beperkingengebiedactiviteit :=
  { provincialeWeg :=
      some { ligging := ⟨true, none, { weg := true }⟩, activiteit := .standplaats } }

/-- Een standplaats langs een weg van het waterschap. -/
def voorbeeldStandplaatsWaterschapsweg : Beperkingengebiedactiviteit :=
  { waterschapsweg := some ⟨true, .standplaats, false⟩ }

/-- Op een gewone gemeentelijke plaats en langs een waterschapsweg geldt de vergunningplicht van
5:18, langs een provinciale weg niet. **Bevinding:** ook het waterschap stelt regels voor de
standplaats, maar 5:20 lid 1 noemt zijn verordening niet; daar zijn dus twee toestemmingen nodig. -/
example :
    let overtreding := art5_18_lid1_overtreding art5_17_voorbeeldViskraam true false
    overtreding {} = true ∧ overtreding voorbeeldStandplaatsProvincialeWeg = false ∧
    overtreding voorbeeldStandplaatsWaterschapsweg = true ∧
    voorbeeldStandplaatsWaterschapsweg.waterschapsregels = true := by decide

/-- Asymmetrie 5:19 / 5:20 lid 1: langs een provinciale weg is er voor de standplaatshouder geen
vergunningplicht (5:18 lid 1 is uitgezonderd), maar de rechthebbende die het toestaat overtreedt
5:19 wel, want 5:20 lid 1 noemt 5:19 niet. -/
theorem art5_19_asymmetrie_beperkingengebied :
    art5_18_lid1_overtreding art5_17_voorbeeldViskraam true false
      voorbeeldStandplaatsProvincialeWeg = false ∧
    art5_19_overtreding art5_17_voorbeeldViskraam H1.voorbeeldPand 1 () false true = true := by
  decide

end Wetgeving.APVNissewaard2020.H5
