import Basis.Verwijzing
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.Basis.Besluit
import Wetgeving.Rijk.WetOpenbareManifestaties.H01.Begrippen
import Wetgeving.Rijk.Wegenverkeerswet1994.H01.Begrippen
import Wetgeving.Rijk.RVV1990.H01.Begrippen
import Wetgeving.Rijk.Omgevingsbesluit.H04.BevoegdGezag
import Wetgeving.Rijk.BesluitBouwwerkenLeefomgeving.H01.Begrippen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek5.Rechten
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.Bijlage1.BebouwdeKommen

/-!
# Hoofdstuk 1 — APV 1:1 Definities

Brontekst: `bron/tekst/H1.md`, artikel 1:1.

Bijna alle definities in 1:1 verwijzen naar een andere regeling (Wegenverkeerswet 1994,
RVV 1990, Wet openbare manifestaties, Omgevingswet, Besluit bouwwerken leefomgeving). Die
definities staan bij die regelingen; dit bestand past ze toe.

* De **feitelijke kenmerken** waar de externe definitie op steunt (staat open voor het publiek,
  is een gebouw, is een RVV-voertuig, …) zijn velden van een record. Wat de waarde is, bepaalt
  de werkelijkheid (en de externe wet), niet de APV.
* De **APV-begrippen** zijn predicaten op die records. Zo ligt vast hoe de begrippen uit de
  kenmerken volgen, en waar de APV zelf iets toevoegt (bijv. de uitzondering voor kleine wagens
  bij "voertuig").
* **Open normen** ("kleine wagens zoals …", "kennelijk beoogd … commercieel belang") zijn ook
  velden: het oordeel ligt bij het bestuursorgaan of de rechter.

Deze begrippen zijn beschikbaar via `Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H1.Algemeen`.
-/

namespace Wetgeving.APVNissewaard2020.H1

open Wetgeving.APVNissewaard2020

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
  /-- De ligging volgens de kaarten van bijlage 1 bij de APV: binnen welke komgrens, als dat zo
  is. Een van de kaart afgelezen feit. -/
  ligging : Wetgeving.APVNissewaard2020.Bijlage1.Ligging := {}
  deriving DecidableEq, Repr

/-- APV 1:1, "openbare plaats": "hetgeen in artikel 1 van de Wet openbare manifestaties daaronder
wordt verstaan". Wom art. 1: een plaats die krachtens bestemming of vast gebruik openstaat voor
het publiek, met uitzondering van een gebouw of besloten plaats als bedoeld in
art. 6 lid 2 Grondwet. -/
@[artikel "1:1"]
def art1_1_openbarePlaats (p : Plaats) : Prop :=
  Wetgeving.WetOpenbareManifestaties.art1_openbarePlaats p.openVoorPubliek p.grondwet

/-- APV 1:1, "weg": "hetgeen daaronder wordt volstaan [lees: verstaan] in artikel 1, eerste lid,
onder b, van de Wegenverkeerswet 1994": alle voor het openbaar verkeer openstaande wegen of paden
(met bruggen, duikers, bermen en zijkanten). -/
@[artikel "1:1"]
def art1_1_weg (p : Plaats) : Prop :=
  Wetgeving.Wegenverkeerswet1994.art1_lid1_b_weg p.wegvak = true

/-- APV 1:1, "openbaar water": "wateren die voor het publiek bevaarbaar of op andere wijze
toegankelijk zijn". -/
@[artikel "1:1"]
def art1_1_openbaarWater (p : Plaats) : Prop :=
  p.water = true ∧ (p.bevaarbaarVoorPubliek = true ∨ p.andersToegankelijkVoorPubliek = true)

/-- APV 1:1, "bebouwde kom": "de bebouwde kommen weergegeven op de kaart in bijlage 1 bij deze
verordening": de plaats ligt binnen een komgrens op een van de zeven kaarten. Dit is dus níet de
bebouwde kom van het RVV (borden H1/H2). -/
@[artikel "1:1"]
def art1_1_bebouwdeKom (p : Plaats) : Prop :=
  Wetgeving.APVNissewaard2020.Bijlage1.art1_1_binnenBebouwdeKom p.ligging = true

instance : DecidablePred art1_1_openbarePlaats := fun p => by
  unfold art1_1_openbarePlaats; infer_instance
instance : DecidablePred art1_1_weg := fun p => by
  unfold art1_1_weg; infer_instance
instance : DecidablePred art1_1_openbaarWater := fun p => by
  unfold art1_1_openbaarWater; infer_instance
instance : DecidablePred art1_1_bebouwdeKom := fun p => by
  unfold art1_1_bebouwdeKom; infer_instance

/-- De kaart beslist: een plaats in de kern Oudenhoorn of op het terrein Beerenplaat ligt binnen de
bebouwde kom, een plaats buiten elke komgrens niet. -/
example : art1_1_bebouwdeKom { ligging := ⟨some (.kern .oudenhoorn)⟩ } ∧
    art1_1_bebouwdeKom { ligging := ⟨some .beerenplaat⟩ } ∧
    ¬ art1_1_bebouwdeKom {} := by decide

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
@[artikel "1:1"]
def art1_1_voertuig (v : Vervoermiddel) : Prop :=
  v.rvvVoertuig = true ∧ v.kleineWagen = false

/-- APV 1:1, "motorvoertuig": "hetgeen daaronder wordt verstaan in artikel 1 van het RVV 1990".
Anders dan bij "voertuig" geldt hier géén uitzondering voor kleine wagens. -/
@[artikel "1:1"]
def art1_1_motorvoertuig (v : Vervoermiddel) : Prop :=
  Wetgeving.RVV1990.art1_motorvoertuig v.rvv = true

/-- APV 1:1, "bromfiets": "hetgeen daaronder wordt verstaan in artikel 1, eerste lid, onder e,
van de Wegenverkeerswet 1994". De Wvw definieert het gehandicaptenvoertuig dat daar is
uitgezonderd niet; we nemen de definitie uit art. 1 RVV 1990. -/
@[artikel "1:1"]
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
@[artikel "1:1"]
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

/-- Feitelijke kenmerken van een bouwsel: de constructie en de ruimte die zij vormt, zoals
bijlage A bij de Omgevingswet die gebruikt. -/
structure Bouwsel where
  constructie : Wetgeving.Omgevingswet.Constructie := {}
  ruimte : Wetgeving.Omgevingswet.Ruimte := {}

/-- APV 1:1, "bouwwerk": "bouwwerk: hetgeen daaronder wordt verstaan in de bijlage, onder A,
bij de Omgevingswet". -/
@[artikel "1:1"]
def art1_1_bouwwerk (b : Bouwsel) : Prop :=
  Wetgeving.Omgevingswet.art1_1_bouwwerk b.constructie = true

/-- APV 1:1, "gebouw": "hetgeen daaronder wordt verstaan in bijlage I bij het Besluit bouwwerken
leefomgeving". Bijlage I definieert "gebouw" zelf niet; de definitie van bijlage A bij de
Omgevingswet werkt daar door (bevinding 22). -/
@[artikel "1:1"]
def art1_1_gebouw (b : Bouwsel) : Prop :=
  Wetgeving.BesluitBouwwerkenLeefomgeving.bijlageI_gebouw b.constructie b.ruimte = true

instance : DecidablePred art1_1_bouwwerk := fun b => by
  unfold art1_1_bouwwerk; infer_instance
instance : DecidablePred art1_1_gebouw := fun b => by
  unfold art1_1_gebouw; infer_instance

/-- APV 1:1: elk gebouw is een bouwwerk. Dit volgt uit de Omgevingswet en het Bbl. -/
theorem art1_1_gebouw_is_bouwwerk (b : Bouwsel) (h : art1_1_gebouw b) : art1_1_bouwwerk b :=
  Wetgeving.BesluitBouwwerkenLeefomgeving.bijlageI_gebouw_is_bouwwerk _ _ h

/-- Een schuur: op de grond steunend, met een toegankelijke, overdekte en omsloten ruimte. -/
def voorbeeldSchuur : Bouwsel where
  constructie := { constructieVanEnigeOmvang := true, vindtSteunInOfOpGrond := true,
                   bedoeldOmTerPlaatseTeFunctioneren := true }
  ruimte := ⟨true, true, true⟩

/-- De schuur is een gebouw; een carport zonder wanden is alleen een bouwwerk. -/
example : art1_1_gebouw voorbeeldSchuur ∧
    ¬ art1_1_gebouw { voorbeeldSchuur with ruimte := ⟨true, true, false⟩ } ∧
    art1_1_bouwwerk { voorbeeldSchuur with ruimte := ⟨true, true, false⟩ } := by decide

/-- De uitzondering voor een schip vereist zowel bestemming als feitelijk gebruik voor de vaart. -/
example :
    let c : Wetgeving.Omgevingswet.Constructie :=
      { constructieVanEnigeOmvang := true, verbondenMetGrond := true,
        bedoeldOmTerPlaatseTeFunctioneren := true, schipGebruiktVoorVerblijf := true,
        bestemdVoorVaart := true }
    art1_1_bouwwerk { constructie := c } ∧
      ¬ art1_1_bouwwerk { constructie := { c with gebruiktVoorVaart := true } } := by
  decide

/-- APV 1:1, "beperkingengebiedactiviteit": "hetgeen daaronder wordt verstaan in de bijlage,
onder A, bij de Omgevingswet". `gebieden` zijn de aangewezen beperkingengebieden, `w` het werk
waar het artikel op ziet (bijvoorbeeld een weg) en `plaats` de plaats van de activiteit. -/
@[artikel "1:1"]
def art1_1_beperkingengebiedactiviteit {Locatie : Type}
    (gebieden : List (Wetgeving.Omgevingswet.Gebied Locatie)) (w : Wetgeving.Omgevingswet.Werk)
    (plaats : Locatie) : Prop :=
  Wetgeving.Omgevingswet.art1_1_beperkingengebiedactiviteitBij gebieden w plaats = true

instance {Locatie : Type} (gebieden : List (Wetgeving.Omgevingswet.Gebied Locatie))
    (w : Wetgeving.Omgevingswet.Werk) (plaats : Locatie) :
    Decidable (art1_1_beperkingengebiedactiviteit gebieden w plaats) := by
  unfold art1_1_beperkingengebiedactiviteit; infer_instance

/-- Een gebied tot 50 meter langs een rijksweg, met de afstand in meters als plaats: op 10 meter
wel, op 80 meter niet, en ook niet met betrekking tot een ander werk. -/
theorem art1_1_beperkingengebied_afstandEnWerk :
    let g : Wetgeving.Omgevingswet.Gebied Nat :=
      { werk := .weg, aangewezenDoor := .rijk, regelsVanwegeWerk := true, ligtIn := (· ≤ 50) }
    art1_1_beperkingengebiedactiviteit [g] .weg 10 ∧
    ¬ art1_1_beperkingengebiedactiviteit [g] .weg 80 ∧
    ¬ art1_1_beperkingengebiedactiviteit [g] .waterstaatswerk 10 := by decide

/-! ## Bestuursorganen: college, bevoegd gezag -/

/-- APV 1:1, "college": "het college van burgemeester en wethouders". -/
@[artikel "1:1"]
def art1_1_college : Bestuursorgaan := .college

/-- APV 1:1, "bevoegd gezag": "bestuursorgaan dat bevoegd is tot het nemen van een besluit ten
aanzien van een omgevingsvergunning als bedoeld in de Omgevingswet". Afdeling 5.1 Omgevingswet en
hoofdstuk 4 Omgevingsbesluit wijzen het aan op grond van de aangevraagde activiteiten. Het hoeft
geen gemeentelijk orgaan te zijn. `none`: lege aanvraag, of een combinatie die bij het
Omgevingsbesluit niet is uitgewerkt. -/
@[artikel "1:1"]
def art1_1_bevoegdGezag (aanvraag : List Wetgeving.Omgevingswet.Activiteit) :
    Option Wetgeving.Omgevingswet.Gezag :=
  Wetgeving.Omgevingsbesluit.art4_1_bevoegdGezag aanvraag

/-- Voor kappen (een gemeentelijke omgevingsplanactiviteit) is het college bevoegd gezag; hangt de
kap samen met een activiteit van provinciaal belang, dan zijn dat gedeputeerde staten. -/
theorem art1_1_bevoegdGezag_niet_altijd_college :
    art1_1_bevoegdGezag [.omgevingsplan .gemeente] = some .college ∧
    art1_1_bevoegdGezag [.omgevingsplan .gemeente, .omgevingsplan .provincie] =
      some .gedeputeerdeStaten := by decide

/-! ## Rechthebbende -/

/-- Iemand heeft feitelijk iets over een zaak te zeggen, al dan niet krachtens een recht.
`krachtens = none`: alleen feitelijke zeggenschap, bijv. een kraker. Of het recht op deze zaak kan
rusten en zeggenschap geeft, bepaalt het Burgerlijk Wetboek. -/
structure Zeggenschap (Persoon Zaak : Type) where
  persoon : Persoon
  zaak : Zaak
  /-- De kenmerken van de zaak voor art. 3:2 en 3:3 BW (grond, gebouw, roerend, …). -/
  object : Wetgeving.BurgerlijkWetboek.Object
  krachtens : Option Wetgeving.BurgerlijkWetboek.Recht
  deriving DecidableEq, Repr

/-- De rechtsgrond van de zeggenschap volgens het BW: zakelijk, persoonlijk of geen. -/
def Zeggenschap.rechtsgrond {Persoon Zaak : Type} (x : Zeggenschap Persoon Zaak) :
    Option Wetgeving.BurgerlijkWetboek.Rechtssoort :=
  x.krachtens.bind (Wetgeving.BurgerlijkWetboek.rechtsgrondVanZeggenschap · x.object)

/-- APV 1:1, "rechthebbende": "degene die over een zaak zeggenschap heeft krachtens een zakelijk
of persoonlijk recht". `zs` is de lijst van alle verhoudingen tot zaken. -/
@[artikel "1:1"]
def art1_1_rechthebbende {Persoon Zaak : Type} (zs : List (Zeggenschap Persoon Zaak))
    (p : Persoon) (z : Zaak) : Prop :=
  ∃ x ∈ zs, x.persoon = p ∧ x.zaak = z ∧ x.rechtsgrond.isSome = true

instance {Persoon Zaak : Type} [DecidableEq Persoon] [DecidableEq Zaak]
    (zs : List (Zeggenschap Persoon Zaak)) (p : Persoon) (z : Zaak) :
    Decidable (art1_1_rechthebbende zs p z) := by
  unfold art1_1_rechthebbende; infer_instance

/-- Voorbeeld: een pand (zaak `()`) met eigenaar 1, huurder 2, kraker 3 en hypotheekhouder 4. -/
def voorbeeldPand : List (Zeggenschap Nat Unit) :=
  let woning := Wetgeving.BurgerlijkWetboek.voorbeeldWoning
  [⟨1, (), woning, some .eigendom⟩, ⟨2, (), woning, some .huur⟩, ⟨3, (), woning, none⟩,
    ⟨4, (), woning, some .hypotheek⟩]

/-- APV 1:1: een zaak kan **meer dan één** rechthebbende hebben (eigenaar en huurder).
Artikelen die "toestemming van de rechthebbende" eisen (bijv. 2:42 lid 2) of een plicht op
"de rechthebbende" leggen (2:21, 5:19) zeggen niet wiens toestemming dan nodig is.
Zie bevinding 5. -/
theorem art1_1_meerdere_rechthebbenden :
    ∃ p q, p ≠ q ∧ art1_1_rechthebbende voorbeeldPand p () ∧
      art1_1_rechthebbende voorbeeldPand q () :=
  ⟨1, 2, by decide, by decide, by decide⟩

/-- APV 1:1: feitelijke zeggenschap zonder recht maakt niemand rechthebbende. -/
example : ¬ art1_1_rechthebbende voorbeeldPand 3 () := by decide

/-- APV 1:1 met art. 3:227 BW: de hypotheekhouder heeft een zakelijk recht, maar geen
zeggenschap, en is dus geen rechthebbende. -/
theorem art1_1_hypotheekhouder_geen_rechthebbende :
    ¬ art1_1_rechthebbende voorbeeldPand 4 () := by decide

/-- APV 1:1: wie een recht heeft dat volgens het BW zeggenschap over deze zaak geeft, is
rechthebbende. -/
theorem art1_1_recht_geeft_rechthebbende {Persoon Zaak : Type}
    (zs : List (Zeggenschap Persoon Zaak)) (p : Persoon) (z : Zaak)
    (o : Wetgeving.BurgerlijkWetboek.Object) (r : Wetgeving.BurgerlijkWetboek.Recht)
    (hr : (Wetgeving.BurgerlijkWetboek.rechtsgrondVanZeggenschap r o).isSome = true)
    (h : ⟨p, z, o, some r⟩ ∈ zs) : art1_1_rechthebbende zs p z :=
  ⟨_, h, rfl, rfl, hr⟩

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
@[artikel "1:1"]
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
verlof of toezicht. Daarom kan de APV handelsreclame van de aanplakborden weren (2:42 lid 6) en haar
verbieden als zij gevaar of hinder geeft (4:15). -/
theorem art1_1_handelsreclame_grondwet7_lid4 (a : Aanprijzing) [Decidable a.kennelijkCommercieel]
    (m : Wetgeving.Grondwet.Art7_Middel) (e : Wetgeving.Grondwet.Art7_VoorafgaandeEis)
    (h : art1_1_handelsreclame a) :
    Wetgeving.Grondwet.art7_voorafgaandeEisVerboden (a.alsUiting m) e = false :=
  Wetgeving.Grondwet.art7_lid4_handelsreclame _ _ (by simp [Aanprijzing.alsUiting, h])

end Wetgeving.APVNissewaard2020.H1
