import ApvNissewaard.Basis.Besluit
import wetgeving.WetOpenbareManifestaties.H01.Begrippen
import wetgeving.Wegenverkeerswet1994.H01.Begrippen
import wetgeving.RVV1990.H01.Begrippen
import wetgeving.Omgevingswet.H05.Vergunning

/-!
# Hoofdstuk 1 — APV 1:1 Definities

Brontekst: `bron/tekst/H1.md`, artikel 1:1.

Bijna alle definities in 1:1 verwijzen naar een andere regeling (Wegenverkeerswet 1994,
RVV 1990, Wet openbare manifestaties, Omgevingswet, Besluit bouwwerken leefomgeving).
Zie `TODO.md` voor de bronnen en de nog uit te werken definities.

* De **feitelijke kenmerken** waar de externe definitie op steunt (staat open voor het publiek,
  is een gebouw, is een RVV-voertuig, …) zijn velden van een record. Wat de waarde is, bepaalt
  de werkelijkheid (en de externe wet), niet de APV.
* De **APV-begrippen** zijn predicaten op die records. Zo ligt vast hoe de begrippen uit de
  kenmerken volgen, en waar de APV zelf iets toevoegt (bijv. de uitzondering voor kleine wagens
  bij "voertuig").
* **Open normen** ("kleine wagens zoals …", "kennelijk beoogd … commercieel belang") zijn ook
  velden: het oordeel ligt bij het bestuursorgaan of de rechter.

Deze begrippen zijn beschikbaar via `ApvNissewaard.H1.Algemeen`.
-/

namespace Apv.H1

open Apv

/-! ## Plaatsen: openbare plaats, weg, openbaar water, bebouwde kom -/

/-- Feitelijke kenmerken van een plaats, zoals de definities in APV 1:1 die nodig hebben.
Standaard staat alles op `false`, zodat voorbeelden alleen de relevante kenmerken noemen. -/
structure Plaats where
  /-- Wom art. 1: de plaats staat krachtens bestemming of vast gebruik open voor het publiek. -/
  openVoorPubliek : Bool := false
  /-- Wom art. 1 lid 2: de kenmerken uit art. 6 lid 2 Grondwet (gebouw of besloten plaats). -/
  grondwet : Wetgeving.Grondwet.Art6_Plaats := {}
  /-- Wvw 1994 art. 1 lid 1 onder b: welk deel van een weg of pad de plaats is (weg of pad,
  brug of duiker, bijbehorend pad, berm of zijkant) en of die weg openstaat voor het openbaar
  verkeer. -/
  wegvak : Wetgeving.Wegenverkeerswet1994.Wegvak := {}
  /-- De plaats is (een) water. -/
  water : Bool := false
  /-- Voor het publiek bevaarbaar. -/
  bevaarbaarVoorPubliek : Bool := false
  /-- Op andere wijze voor het publiek toegankelijk. -/
  andersToegankelijkVoorPubliek : Bool := false
  /-- Valt binnen een bebouwde kom op de kaart in bijlage 1 van de APV. -/
  binnenKaartBijlage1 : Bool := false
  deriving DecidableEq, Repr

/-- APV 1:1, "openbare plaats": "hetgeen in artikel 1 van de Wet openbare manifestaties daaronder
wordt verstaan". Wom art. 1: een plaats die krachtens bestemming of vast gebruik openstaat voor
het publiek, met uitzondering van een gebouw of besloten plaats als bedoeld in
art. 6 lid 2 Grondwet. -/
def art1_1_openbarePlaats (p : Plaats) : Prop :=
  Wetgeving.WetOpenbareManifestaties.art1_openbarePlaats p.openVoorPubliek p.grondwet

/-- APV 1:1, "weg": "hetgeen daaronder wordt volstaan [lees: verstaan] in artikel 1, eerste lid,
onder b, van de Wegenverkeerswet 1994": alle voor het openbaar verkeer openstaande wegen of paden
(met bruggen, duikers, bermen en zijkanten). -/
def art1_1_weg (p : Plaats) : Prop :=
  Wetgeving.Wegenverkeerswet1994.art1_lid1_b_weg p.wegvak = true

/-- APV 1:1, "openbaar water": "wateren die voor het publiek bevaarbaar of op andere wijze
toegankelijk zijn". -/
def art1_1_openbaarWater (p : Plaats) : Prop :=
  p.water = true ∧ (p.bevaarbaarVoorPubliek = true ∨ p.andersToegankelijkVoorPubliek = true)

/-- APV 1:1, "bebouwde kom": "de bebouwde kommen weergegeven op de kaart in bijlage 1 bij deze
verordening". Dit is dus níet de bebouwde kom van het RVV (borden H1/H2). -/
def art1_1_bebouwdeKom (p : Plaats) : Prop :=
  p.binnenKaartBijlage1 = true

instance : DecidablePred art1_1_openbarePlaats := fun p => by
  unfold art1_1_openbarePlaats; infer_instance
instance : DecidablePred art1_1_weg := fun p => by
  unfold art1_1_weg; infer_instance
instance : DecidablePred art1_1_openbaarWater := fun p => by
  unfold art1_1_openbaarWater; infer_instance
instance : DecidablePred art1_1_bebouwdeKom := fun p => by
  unfold art1_1_bebouwdeKom; infer_instance

/-- APV 1:1 via Wom art. 1 lid 2: de uitzondering geldt ook bij openstelling voor het publiek. -/
theorem art1_1_grondwet_uitzondering_openbarePlaats (p : Plaats)
    (h : Wetgeving.Grondwet.art6_lid2_gebouwOfBeslotenPlaats p.grondwet = true) :
    ¬ art1_1_openbarePlaats p := by
  simp [art1_1_openbarePlaats, Wetgeving.WetOpenbareManifestaties.art1_openbarePlaats, h]

/-- APV 1:1 via Wom art. 1 lid 2 en art. 6 lid 2 Grondwet: een voor het publiek openstaand
gebouw (bijv. een winkelcentrum of stationshal) is geen openbare plaats. -/
example : ¬ art1_1_openbarePlaats { openVoorPubliek := true, grondwet := { gebouw := true } } := by
  decide

/-- Een vrij toegankelijke stationspassage kan voldoen aan de Wom-definitie. -/
example : art1_1_openbarePlaats { openVoorPubliek := true } := by decide

/-- Voorbeeld: een plantsoen. Openbare plaats, maar geen weg. -/
def voorbeeldPlantsoen : Plaats := { openVoorPubliek := true }

/-- APV 1:1: zonder verdere voorwaarden op de plaatskenmerken bewijst het model geen
insluiting in een van beide richtingen. Zie bevinding 16. -/
theorem art1_1_weg_en_openbarePlaats_onafhankelijk :
    (∃ p, art1_1_weg p ∧ ¬ art1_1_openbarePlaats p) ∧
    (∃ p, art1_1_openbarePlaats p ∧ ¬ art1_1_weg p) :=
  ⟨⟨{ wegvak := { onderdeel := some .wegOfPad, openVoorOpenbaarVerkeer := true } },
      by decide, by decide⟩,
    ⟨voorbeeldPlantsoen, by decide, by decide⟩⟩

/-- APV 1:1, "openbaar water": een sloot die niet bevaarbaar is en nergens toegankelijk is,
is geen openbaar water. Een publiek bevaarbare vaart wel. -/
example : ¬ art1_1_openbaarWater { water := true } := by decide
example : art1_1_openbaarWater { water := true, bevaarbaarVoorPubliek := true } := by decide

/-! ## Voertuigen: voertuig, motorvoertuig, bromfiets, parkeren -/

/-- Feitelijke kenmerken van een vervoermiddel. `rvv` bevat de kenmerken waar RVV 1990 art. 1
en Wvw 1994 art. 1 lid 1 op steunen (motor, wielen, snelheid, inrichting, massa);
`kleineWagen` is een open norm van de APV zelf ("kleine wagens zoals kruiwagens,
kinderwagens en rolstoelen"). -/
structure Vervoermiddel where
  /-- De kenmerken voor RVV 1990 art. 1 en Wvw 1994 art. 1 lid 1. -/
  rvv : Wetgeving.RVV1990.Voertuig := {}
  /-- APV 1:1 (open norm): valt onder "kleine wagens zoals kruiwagens, kinderwagens en
  rolstoelen". -/
  kleineWagen : Bool := false
  deriving DecidableEq, Repr

/-- Is het vervoermiddel een voertuig in de zin van RVV 1990 art. 1? -/
def Vervoermiddel.rvvVoertuig (v : Vervoermiddel) : Bool :=
  Wetgeving.RVV1990.art1_voertuig v.rvv

/-- APV 1:1, "voertuig": "hetgeen daaronder wordt verstaan in artikel 1 van het Reglement
verkeersregels en verkeerstekens 1990, met uitzondering van kleine wagens zoals kruiwagens,
kinderwagens en rolstoelen". -/
def art1_1_voertuig (v : Vervoermiddel) : Prop :=
  v.rvvVoertuig = true ∧ v.kleineWagen = false

/-- APV 1:1, "motorvoertuig": "hetgeen daaronder wordt verstaan in artikel 1 van het RVV 1990".
Anders dan bij "voertuig" geldt hier géén uitzondering voor kleine wagens. -/
def art1_1_motorvoertuig (v : Vervoermiddel) : Prop :=
  Wetgeving.RVV1990.art1_motorvoertuig v.rvv = true

/-- APV 1:1, "bromfiets": "hetgeen daaronder wordt verstaan in artikel 1, eerste lid, onder e,
van de Wegenverkeerswet 1994". De Wvw definieert het gehandicaptenvoertuig dat daar is
uitgezonderd niet; we nemen de definitie uit art. 1 RVV 1990. -/
def art1_1_bromfiets (v : Vervoermiddel) : Prop :=
  Wetgeving.Wegenverkeerswet1994.art1_lid1_e_bromfiets
    (Wetgeving.RVV1990.art1_gehandicaptenvoertuig v.rvv) v.rvv.wvw = true

/-- De APV-bromfiets valt samen met de bromfiets zoals het RVV die gebruikt. -/
theorem art1_1_bromfiets_iff_rvv (v : Vervoermiddel) :
    art1_1_bromfiets v ↔ Wetgeving.RVV1990.art1_bromfiets v.rvv = true := by
  simp [art1_1_bromfiets, Wetgeving.RVV1990.art1_gehandicaptenvoertuig_vastPunt]

/-- Samenhang tussen RVV 1990 art. 1 en Wvw 1994 art. 1 lid 1 onder e: elk motorvoertuig en elke
bromfiets is een RVV-voertuig; een bromfiets is geen motorvoertuig. Tot de externe definities
waren uitgewerkt was dit een aanname; nu volgt het uit `Vervoermiddel.altijdSamenhangend`. -/
def Vervoermiddel.samenhangend (v : Vervoermiddel) : Prop :=
  (art1_1_motorvoertuig v → v.rvvVoertuig = true) ∧
  (art1_1_bromfiets v → v.rvvVoertuig = true ∧ ¬ art1_1_motorvoertuig v)

/-- APV 1:1 met RVV 1990 art. 1 en Wvw 1994 art. 1: de samenhang geldt voor elk vervoermiddel
(bevinding 13). -/
theorem Vervoermiddel.altijdSamenhangend (v : Vervoermiddel) : v.samenhangend := by
  refine ⟨fun h => Wetgeving.RVV1990.art1_motorvoertuig_is_voertuig _ h, fun h => ?_⟩
  have hb := (art1_1_bromfiets_iff_rvv v).mp h
  exact ⟨Wetgeving.RVV1990.art1_bromfiets_is_voertuig _ hb,
    by simp [art1_1_motorvoertuig, Wetgeving.RVV1990.art1_bromfiets_geenMotorvoertuig _ hb]⟩

instance : DecidablePred art1_1_voertuig := fun v => by
  unfold art1_1_voertuig; infer_instance
instance : DecidablePred art1_1_motorvoertuig := fun v => by
  unfold art1_1_motorvoertuig; infer_instance
instance : DecidablePred art1_1_bromfiets := fun v => by
  unfold art1_1_bromfiets; infer_instance

/-- APV 1:1: elk APV-voertuig is een RVV-voertuig (het APV-begrip is smaller). -/
theorem art1_1_voertuig_is_rvvVoertuig (v : Vervoermiddel) (h : art1_1_voertuig v) :
    v.rvvVoertuig = true := h.1

/-- APV 1:1: een motorvoertuig dat geen kleine wagen is, is een voertuig. -/
theorem art1_1_motorvoertuig_is_voertuig (v : Vervoermiddel)
    (hm : art1_1_motorvoertuig v) (hk : v.kleineWagen = false) : art1_1_voertuig v :=
  ⟨(Vervoermiddel.altijdSamenhangend v).1 hm, hk⟩

/-- Een motorkruiwagen: een kruiwagen met een benzinemotor van 100 cm³, 6 km/h, op één wiel. Hij
valt buiten de bromfiets (die vraagt twee tot vier wielen, of onder d een elektromotor) en is
dus een RVV-motorvoertuig. -/
def voorbeeldMotorkruiwagen : Vervoermiddel :=
  { rvv :=
      { wagen := true
        wvw := { motor := some (.verbranding true 100 2000), wielen := 1,
                 constructiesnelheid := 6, euTypegoedkeuringVereist := true } }
    kleineWagen := true }

/-- APV 1:1: een motorvoertuig is **niet** altijd een voertuig. Een gemotoriseerde kleine wagen
(de motorkruiwagen) is een APV-motorvoertuig, maar door de uitzondering voor kleine wagens geen
APV-voertuig. Zie bevinding 3 in `BEVINDINGEN_H1.md`. -/
theorem art1_1_motorvoertuig_niet_altijd_voertuig :
    ∃ v : Vervoermiddel, art1_1_motorvoertuig v ∧ ¬ art1_1_voertuig v :=
  ⟨voorbeeldMotorkruiwagen, by decide, by decide⟩

/-- Een elektrische kruiwagen zonder Europese typegoedkeuringsplicht valt wel onder de
bromfiets van Wvw art. 1 lid 1 onder e, subonderdeel d (elektromotor, ten hoogste 25 km/h).
Hij is dan een APV-bromfiets maar geen APV-voertuig (bevinding 20). -/
theorem art1_1_elektrischeKruiwagen_bromfiets :
    ∃ v : Vervoermiddel, art1_1_bromfiets v ∧ ¬ art1_1_voertuig v ∧ ¬ art1_1_motorvoertuig v :=
  ⟨{ rvv :=
        { wagen := true,
          wvw := { motor := some (.elektro 500), wielen := 1, constructiesnelheid := 6 } },
     kleineWagen := true }, by decide, by decide, by decide⟩

/-- Het laten stilstaan van een vervoermiddel, voor het begrip "parkeren" (RVV 1990 art. 1,
`Wetgeving.RVV1990.Stilstand`, met een APV-vervoermiddel). -/
structure Stilstand where
  vervoermiddel : Vervoermiddel
  /-- Hoe lang het stilstaat (minuten). -/
  duur : Nat
  /-- Hoeveel minuten nodig zijn én daadwerkelijk worden gebruikt voor onmiddellijk
  in- of uitstappen of laden of lossen. -/
  nodigEnGebruiktVoorInUitstappenOfLaden : Nat
  deriving DecidableEq, Repr

/-- APV 1:1, "parkeren": "hetgeen daaronder wordt verstaan in artikel 1 van het RVV 1990":
het laten stilstaan van een voertuig buiten de tijd die nodig is en gebruikt wordt voor
onmiddellijk in- of uitstappen of laden of lossen.
Het gaat hier om een **RVV**-voertuig, niet om een APV-voertuig (zie de stelling hieronder). -/
def art1_1_parkeren (s : Stilstand) : Prop :=
  Wetgeving.RVV1990.art1_parkeren
    ⟨s.vervoermiddel.rvv, s.duur, s.nodigEnGebruiktVoorInUitstappenOfLaden⟩ = true

instance : DecidablePred art1_1_parkeren := fun s => by
  unfold art1_1_parkeren; infer_instance

/-- Voorbeeld: een auto die 2 minuten stilstaat om iemand te laten uitstappen (waarvoor 2 minuten
nodig is) parkeert niet; na 10 minuten wel. -/
example : ¬ art1_1_parkeren ⟨{ rvv := Wetgeving.RVV1990.voorbeeldAuto }, 2, 2⟩ := by
  decide
example : art1_1_parkeren ⟨{ rvv := Wetgeving.RVV1990.voorbeeldAuto }, 10, 2⟩ := by
  decide
/-- Wachten op een passagier kan al parkeren zijn, ook als het wachten kort duurt. -/
example : art1_1_parkeren ⟨{ rvv := Wetgeving.RVV1990.voorbeeldAuto }, 1, 0⟩ := by
  decide
/-- De Wvw-bromfiets (scooter) is een APV-bromfiets en een APV-voertuig, maar geen
motorvoertuig. -/
example : art1_1_bromfiets { rvv := Wetgeving.RVV1990.voorbeeldScooter } ∧
    art1_1_voertuig { rvv := Wetgeving.RVV1990.voorbeeldScooter } ∧
    ¬ art1_1_motorvoertuig { rvv := Wetgeving.RVV1990.voorbeeldScooter } := by decide

/-- APV 1:1: er kan "geparkeerd" worden met iets dat geen APV-voertuig is (bijv. een rolstoel,
als het RVV die als voertuig ziet). De begrippen "parkeren" en "voertuig" sluiten dus niet op
elkaar aan. Zie bevinding 4. De rolstoel is in het RVV een gehandicaptenvoertuig. -/
theorem art1_1_parkeren_zonder_voertuig :
    ∃ s : Stilstand, art1_1_parkeren s ∧ ¬ art1_1_voertuig s.vervoermiddel :=
  ⟨⟨{ rvv := Wetgeving.RVV1990.voorbeeldRolstoel, kleineWagen := true }, 60, 0⟩,
    by decide, by decide⟩

/-! ## Bouwwerk en gebouw -/

/-- Feitelijke kenmerken van een bouwsel (Omgevingswet bijlage A, Bbl bijlage I). -/
structure Bouwsel where
  /-- Omgevingswet, bijlage onder A: is een bouwwerk. -/
  owBouwwerk : Bool := false
  /-- Bbl bijlage I: is een gebouw. -/
  bblGebouw : Bool := false
  deriving DecidableEq, Repr

/-- APV 1:1, bouwwerk en gebouw: bepaal het Ow-kenmerk uit de constructie.
De kwalificatie als gebouw volgens het Bbl is invoer. -/
def Bouwsel.vanOmgevingswet (c : Wetgeving.Omgevingswet.Constructie) (bblGebouw : Bool) : Bouwsel :=
  ⟨Wetgeving.Omgevingswet.art1_1_bouwwerk c, bblGebouw⟩

/-- Bbl bijlage I definieert een gebouw als een bouwwerk (met een overdekte, omsloten ruimte).
Een aanname over de externe regelgeving. -/
def Bouwsel.samenhangend (b : Bouwsel) : Prop :=
  b.bblGebouw = true → b.owBouwwerk = true

instance (b : Bouwsel) : Decidable b.samenhangend := by
  unfold Bouwsel.samenhangend; infer_instance

/-- APV 1:1, "bouwwerk": "bouwwerk: hetgeen daaronder wordt verstaan in de bijlage, onder A,
bij de Omgevingswet". -/
def art1_1_bouwwerk (b : Bouwsel) : Prop := b.owBouwwerk = true

/-- APV 1:1, "gebouw": "hetgeen daaronder wordt verstaan in bijlage I bij het Besluit bouwwerken
leefomgeving". -/
def art1_1_gebouw (b : Bouwsel) : Prop := b.bblGebouw = true

instance : DecidablePred art1_1_bouwwerk := fun b => by
  unfold art1_1_bouwwerk; infer_instance
instance : DecidablePred art1_1_gebouw := fun b => by
  unfold art1_1_gebouw; infer_instance

/-- APV 1:1: elk gebouw is een bouwwerk (gegeven de samenhang van Ow en Bbl). -/
theorem art1_1_gebouw_is_bouwwerk (b : Bouwsel) (hs : b.samenhangend) (h : art1_1_gebouw b) :
    art1_1_bouwwerk b := hs h

/-- Een constructie die ter plaatse op de grond steunt kan een APV-bouwwerk zijn. -/
example : art1_1_bouwwerk (Bouwsel.vanOmgevingswet
    { constructieVanEnigeOmvang := true, vindtSteunInOfOpGrond := true,
      bedoeldOmTerPlaatseTeFunctioneren := true } false) := by decide

/-- De uitzondering voor een schip vereist zowel bestemming als feitelijk gebruik voor de vaart. -/
example :
    let c : Wetgeving.Omgevingswet.Constructie :=
      { constructieVanEnigeOmvang := true, verbondenMetGrond := true,
        bedoeldOmTerPlaatseTeFunctioneren := true, schipGebruiktVoorVerblijf := true,
        bestemdVoorVaart := true }
    art1_1_bouwwerk (Bouwsel.vanOmgevingswet c false) ∧
      ¬ art1_1_bouwwerk (Bouwsel.vanOmgevingswet { c with gebruiktVoorVaart := true } false) := by
  decide

/-- APV 1:1, "beperkingengebiedactiviteit": "hetgeen daaronder wordt verstaan in de bijlage,
onder A, bij de Omgevingswet". Gebruik `vanOmgevingswet` als de gebieden en ligging bekend zijn. -/
structure art1_1_Beperkingengebiedactiviteit (Activiteit : Type) where
  isBeperkingengebiedactiviteit : Activiteit → Prop

/-- APV 1:1: bepaal de kwalificatie aan de hand van de gebieden en de ligging van de activiteit. -/
def art1_1_Beperkingengebiedactiviteit.vanOmgevingswet {Activiteit Gebied : Type}
    (isBeperkingengebied : Gebied → Prop) (binnen : Activiteit → Gebied → Prop) :
    art1_1_Beperkingengebiedactiviteit Activiteit :=
  ⟨Wetgeving.Omgevingswet.art1_1_beperkingengebiedactiviteit isBeperkingengebied binnen⟩

/-! ## Bestuursorganen: college, bevoegd gezag -/

/-- APV 1:1, "college": "het college van burgemeester en wethouders". -/
def art1_1_college : Bestuursorgaan := .college

/-- Bestuursorganen die bevoegd gezag voor een omgevingsvergunning kunnen zijn. Dat is niet altijd
een gemeentelijk orgaan, dus `Bestuursorgaan` (alleen gemeentelijke organen) is te smal. -/
inductive Overheidsorgaan where
  | gemeentelijk (b : Bestuursorgaan)
  | gedeputeerdeStaten
  | minister
  | waterschapsbestuur
  deriving DecidableEq, Repr

/-- APV 1:1, "bevoegd gezag": "bestuursorgaan dat bevoegd is tot het nemen van een besluit ten
aanzien van een omgevingsvergunning als bedoeld in de Omgevingswet". Wie dat is, bepaalt de
Omgevingswet; hier een parameter per omgevingsvergunning. -/
structure art1_1_BevoegdGezag (Omgevingsvergunning : Type) where
  bevoegdGezag : Omgevingsvergunning → Overheidsorgaan

/-- APV 1:1 en Ow 5.8: bepaal het bevoegd gezag voor aanvragen die elk één activiteit
betreffen, gegeven de eventuele aanwijzing van een ander orgaan. -/
def art1_1_BevoegdGezag.voorEenActiviteit {Aanvraag : Type}
    (anderAangewezen : Aanvraag → Option Overheidsorgaan) : art1_1_BevoegdGezag Aanvraag :=
  ⟨fun a => Wetgeving.Omgevingswet.art5_8_bevoegdGezag (.gemeentelijk .college) (anderAangewezen a)⟩

/-! ## Rechthebbende -/

/-- De grondslag van zeggenschap over een zaak. -/
inductive Recht where
  /-- Een zakelijk recht: eigendom, erfpacht, opstal, vruchtgebruik, … -/
  | zakelijk
  /-- Een persoonlijk recht: huur, pacht, bruikleen, … -/
  | persoonlijk
  deriving DecidableEq, Repr

/-- Iemand heeft zeggenschap over een zaak, al dan niet krachtens een recht
(`krachtens = none`: alleen feitelijke zeggenschap, bijv. een kraker). -/
structure Zeggenschap (Persoon Zaak : Type) where
  persoon : Persoon
  zaak : Zaak
  krachtens : Option Recht
  deriving DecidableEq, Repr

/-- APV 1:1, "rechthebbende": "degene die over een zaak zeggenschap heeft krachtens een zakelijk
of persoonlijk recht". `zs` is de lijst van alle zeggenschapsverhoudingen. -/
def art1_1_rechthebbende {Persoon Zaak : Type} (zs : List (Zeggenschap Persoon Zaak))
    (p : Persoon) (z : Zaak) : Prop :=
  ∃ x ∈ zs, x.persoon = p ∧ x.zaak = z ∧ x.krachtens.isSome = true

instance {Persoon Zaak : Type} [DecidableEq Persoon] [DecidableEq Zaak]
    (zs : List (Zeggenschap Persoon Zaak)) (p : Persoon) (z : Zaak) :
    Decidable (art1_1_rechthebbende zs p z) := by
  unfold art1_1_rechthebbende; infer_instance

/-- Voorbeeld: een pand (zaak `()`) met eigenaar 1, huurder 2 en kraker 3. -/
def voorbeeldPand : List (Zeggenschap Nat Unit) :=
  [⟨1, (), some .zakelijk⟩, ⟨2, (), some .persoonlijk⟩, ⟨3, (), none⟩]

/-- APV 1:1: een zaak kan **meer dan één** rechthebbende hebben (eigenaar en huurder).
Artikelen die "toestemming van de rechthebbende" eisen (bijv. 2:42 lid 2) of een plicht op "de rechthebbende" leggen (2:21, 5:19) zeggen niet wiens
toestemming dan nodig is. Zie bevinding 5. -/
theorem art1_1_meerdere_rechthebbenden :
    ∃ p q, p ≠ q ∧ art1_1_rechthebbende voorbeeldPand p () ∧
      art1_1_rechthebbende voorbeeldPand q () :=
  ⟨1, 2, by decide, by decide, by decide⟩

/-- APV 1:1: feitelijke zeggenschap zonder recht maakt niemand rechthebbende. -/
example : ¬ art1_1_rechthebbende voorbeeldPand 3 () := by decide

/-- APV 1:1: wie zeggenschap heeft krachtens een recht, is rechthebbende. -/
theorem art1_1_recht_geeft_rechthebbende {Persoon Zaak : Type}
    (zs : List (Zeggenschap Persoon Zaak)) (p : Persoon) (z : Zaak) (r : Recht)
    (h : ⟨p, z, some r⟩ ∈ zs) : art1_1_rechthebbende zs p z :=
  ⟨_, h, rfl, rfl, rfl⟩

/-! ## Handelsreclame -/

/-- Waar een aanprijzing over gaat. -/
inductive Onderwerp where
  | goederen
  | diensten
  /-- Iets anders: een idee, een politieke partij, een goed doel, … -/
  | anders
  deriving DecidableEq, Repr

/-- Een aanprijzing. `kennelijkCommercieel` is een open norm ("waarmee kennelijk beoogd wordt
een commercieel belang te dienen"). -/
structure Aanprijzing where
  openbaar : Bool
  onderwerp : Onderwerp
  kennelijkCommercieel : Prop

/-- APV 1:1, "handelsreclame": "iedere openbare aanprijzing van goederen of diensten, waarmee
kennelijk beoogd wordt een commercieel belang te dienen". -/
def art1_1_handelsreclame (a : Aanprijzing) : Prop :=
  a.openbaar = true ∧ a.onderwerp ≠ .anders ∧ a.kennelijkCommercieel

instance (a : Aanprijzing) [Decidable a.kennelijkCommercieel] :
    Decidable (art1_1_handelsreclame a) := by
  unfold art1_1_handelsreclame; infer_instance

/-- APV 1:1: een verkiezingsaffiche is geen handelsreclame, wat het oordeel over het commercieel
belang ook is (het onderwerp is geen goed of dienst). -/
theorem art1_1_politiek_geen_handelsreclame (c : Prop) :
    ¬ art1_1_handelsreclame ⟨true, .anders, c⟩ := by
  intro ⟨_, h, _⟩; exact h rfl

/-- APV 1:1: een niet-openbare aanprijzing (bijv. een brief aan één klant) is geen
handelsreclame. -/
theorem art1_1_nietOpenbaar_geen_handelsreclame (o : Onderwerp) (c : Prop) :
    ¬ art1_1_handelsreclame ⟨false, o, c⟩ := by
  intro ⟨h, _, _⟩; cases h

/-- Een aanprijzing als uiting in de zin van art. 7 Grondwet, verspreid met middel `m`.
Interpretatiekeuze: het APV-begrip handelsreclame valt samen met "het maken van handelsreclame"
uit art. 7 lid 4 Grondwet; de toelichting bij APV 1:1 verwijst daarnaar. -/
def Aanprijzing.alsUiting (a : Aanprijzing) [Decidable a.kennelijkCommercieel]
    (m : Wetgeving.Grondwet.Art7_Middel) : Wetgeving.Grondwet.Art7_Uiting :=
  { middel := m, handelsreclame := decide (art1_1_handelsreclame a) }

/-- APV 1:1 met art. 7 lid 4 Grondwet: voor handelsreclame verbiedt art. 7 geen voorafgaand
verlof of toezicht. Daarom kan de APV handelsreclame aan een vergunning binden (bijv. 4:15) en
van de aanplakborden weren (2:42 lid 6). -/
theorem art1_1_handelsreclame_grondwet7_lid4 (a : Aanprijzing) [Decidable a.kennelijkCommercieel]
    (m : Wetgeving.Grondwet.Art7_Middel) (e : Wetgeving.Grondwet.Art7_VoorafgaandeEis)
    (h : art1_1_handelsreclame a) :
    Wetgeving.Grondwet.art7_voorafgaandeEisVerboden (a.alsUiting m) e = false :=
  Wetgeving.Grondwet.art7_lid4_handelsreclame _ _ (by simp [Aanprijzing.alsUiting, h])

end Apv.H1
