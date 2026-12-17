import ApvNissewaard.Basis.Besluit
import wetgeving.WetOpenbareManifestaties.H01.Begrippen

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
  /-- Wom art. 1 lid 2: de plaats is een gebouw of besloten plaats als bedoeld in
  art. 6 lid 2 Grondwet. -/
  uitgezonderdVolgensGrondwet : Bool := false
  /-- Wvw 1994 art. 1 lid 1 onder b: een weg of pad, met inbegrip van de daarin liggende bruggen
  en duikers en de bijbehorende paden en bermen of zijkanten. -/
  wegOfPad : Bool := false
  /-- Wvw 1994 art. 1 lid 1 onder b: staat open voor het openbaar verkeer. -/
  openVoorOpenbaarVerkeer : Bool := false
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
  Wetgeving.WetOpenbareManifestaties.art1_openbarePlaats p.openVoorPubliek
    p.uitgezonderdVolgensGrondwet

/-- APV 1:1, "weg": "hetgeen daaronder wordt volstaan [lees: verstaan] in artikel 1, eerste lid,
onder b, van de Wegenverkeerswet 1994": alle voor het openbaar verkeer openstaande wegen of paden
(met bruggen, duikers, bermen en zijkanten). -/
def art1_1_weg (p : Plaats) : Prop :=
  p.wegOfPad = true ∧ p.openVoorOpenbaarVerkeer = true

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
    (h : p.uitgezonderdVolgensGrondwet = true) :
    ¬ art1_1_openbarePlaats p := by
  simp [art1_1_openbarePlaats, Wetgeving.WetOpenbareManifestaties.art1_openbarePlaats, h]

/-- Een vrij toegankelijke stationspassage kan voldoen aan de Wom-definitie. -/
example : art1_1_openbarePlaats { openVoorPubliek := true } := by decide

/-- Voorbeeld: een plantsoen. Openbare plaats, maar geen weg. -/
def voorbeeldPlantsoen : Plaats := { openVoorPubliek := true }

/-- APV 1:1: zonder verdere voorwaarden op de plaatskenmerken bewijst het model geen
insluiting in een van beide richtingen. Zie bevinding 16. -/
theorem art1_1_weg_en_openbarePlaats_onafhankelijk :
    (∃ p, art1_1_weg p ∧ ¬ art1_1_openbarePlaats p) ∧
    (∃ p, art1_1_openbarePlaats p ∧ ¬ art1_1_weg p) :=
  ⟨⟨{ wegOfPad := true, openVoorOpenbaarVerkeer := true }, by decide, by decide⟩,
    ⟨voorbeeldPlantsoen, by decide, by decide⟩⟩

/-- APV 1:1, "openbaar water": een sloot die niet bevaarbaar is en nergens toegankelijk is,
is geen openbaar water. Een publiek bevaarbare vaart wel. -/
example : ¬ art1_1_openbaarWater { water := true } := by decide
example : art1_1_openbaarWater { water := true, bevaarbaarVoorPubliek := true } := by decide

/-! ## Voertuigen: voertuig, motorvoertuig, bromfiets, parkeren -/

/-- Feitelijke kenmerken van een vervoermiddel. De eerste drie volgen uit de Wvw 1994 en het
RVV 1990; `kleineWagen` is een open norm van de APV zelf ("kleine wagens zoals kruiwagens,
kinderwagens en rolstoelen"). -/
structure Vervoermiddel where
  /-- RVV 1990 art. 1: is een voertuig in de zin van het RVV. -/
  rvvVoertuig : Bool := false
  /-- RVV 1990 art. 1: is een motorvoertuig in de zin van het RVV. -/
  rvvMotorvoertuig : Bool := false
  /-- Wvw 1994 art. 1 lid 1 onder e: is een bromfiets. -/
  wvwBromfiets : Bool := false
  /-- APV 1:1 (open norm): valt onder "kleine wagens zoals kruiwagens, kinderwagens en
  rolstoelen". -/
  kleineWagen : Bool := false
  deriving DecidableEq, Repr

/-- Samenhang tussen de kenmerken uit RVV 1990 art. 1 en Wvw 1994 art. 1 lid 1 onder e.
Beide categorieën tellen als RVV-voertuig; bromfietsen zijn uitgezonderd van motorvoertuigen. -/
def Vervoermiddel.samenhangend (v : Vervoermiddel) : Prop :=
  (v.rvvMotorvoertuig = true → v.rvvVoertuig = true) ∧
  (v.wvwBromfiets = true → v.rvvVoertuig = true ∧ v.rvvMotorvoertuig = false)

instance (v : Vervoermiddel) : Decidable v.samenhangend := by
  unfold Vervoermiddel.samenhangend; infer_instance

/-- APV 1:1, "voertuig": "hetgeen daaronder wordt verstaan in artikel 1 van het Reglement
verkeersregels en verkeerstekens 1990, met uitzondering van kleine wagens zoals kruiwagens,
kinderwagens en rolstoelen". -/
def art1_1_voertuig (v : Vervoermiddel) : Prop :=
  v.rvvVoertuig = true ∧ v.kleineWagen = false

/-- APV 1:1, "motorvoertuig": "hetgeen daaronder wordt verstaan in artikel 1 van het RVV 1990".
Anders dan bij "voertuig" geldt hier géén uitzondering voor kleine wagens. -/
def art1_1_motorvoertuig (v : Vervoermiddel) : Prop :=
  v.rvvMotorvoertuig = true

/-- APV 1:1, "bromfiets": "hetgeen daaronder wordt verstaan in artikel 1, eerste lid, onder e,
van de Wegenverkeerswet 1994". -/
def art1_1_bromfiets (v : Vervoermiddel) : Prop :=
  v.wvwBromfiets = true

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
theorem art1_1_motorvoertuig_is_voertuig (v : Vervoermiddel) (hs : v.samenhangend)
    (hm : art1_1_motorvoertuig v) (hk : v.kleineWagen = false) : art1_1_voertuig v :=
  ⟨hs.1 hm, hk⟩

/-- APV 1:1: een motorvoertuig is **niet** altijd een voertuig. Een gemotoriseerde kleine wagen
(denk aan een elektrische kruiwagen, als het RVV die als motorvoertuig ziet) is een
APV-motorvoertuig, maar door de uitzondering voor kleine wagens geen APV-voertuig.
Zie bevinding 3 in `BEVINDINGEN_H1.md`. -/
theorem art1_1_motorvoertuig_niet_altijd_voertuig :
    ∃ v : Vervoermiddel, v.samenhangend ∧ art1_1_motorvoertuig v ∧ ¬ art1_1_voertuig v :=
  ⟨{ rvvVoertuig := true, rvvMotorvoertuig := true, kleineWagen := true },
    by decide, by decide, by decide⟩

/-- Het laten stilstaan van een vervoermiddel, voor het begrip "parkeren". -/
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
  s.vervoermiddel.rvvVoertuig = true ∧ s.duur > s.nodigEnGebruiktVoorInUitstappenOfLaden

instance : DecidablePred art1_1_parkeren := fun s => by
  unfold art1_1_parkeren; infer_instance

/-- Voorbeeld: een auto die 2 minuten stilstaat om iemand te laten uitstappen (waarvoor 2 minuten
nodig is) parkeert niet; na 10 minuten wel. -/
example : ¬ art1_1_parkeren ⟨{ rvvVoertuig := true, rvvMotorvoertuig := true }, 2, 2⟩ := by
  decide
example : art1_1_parkeren ⟨{ rvvVoertuig := true, rvvMotorvoertuig := true }, 10, 2⟩ := by
  decide
/-- Wachten op een passagier kan al parkeren zijn, ook als het wachten kort duurt. -/
example : art1_1_parkeren ⟨{ rvvVoertuig := true, rvvMotorvoertuig := true }, 1, 0⟩ := by
  decide

/-- APV 1:1: er kan "geparkeerd" worden met iets dat geen APV-voertuig is (bijv. een rolstoel,
als het RVV die als voertuig ziet). De begrippen "parkeren" en "voertuig" sluiten dus niet op
elkaar aan. Zie bevinding 4. -/
theorem art1_1_parkeren_zonder_voertuig :
    ∃ s : Stilstand, art1_1_parkeren s ∧ ¬ art1_1_voertuig s.vervoermiddel :=
  ⟨⟨{ rvvVoertuig := true, kleineWagen := true }, 60, 0⟩, by decide, by decide⟩

/-! ## Bouwwerk en gebouw -/

/-- Feitelijke kenmerken van een bouwsel (Omgevingswet bijlage A, Bbl bijlage I). -/
structure Bouwsel where
  /-- Omgevingswet, bijlage onder A: is een bouwwerk. -/
  owBouwwerk : Bool := false
  /-- Bbl bijlage I: is een gebouw. -/
  bblGebouw : Bool := false
  deriving DecidableEq, Repr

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

/-- APV 1:1, "beperkingengebiedactiviteit": "hetgeen daaronder wordt verstaan in de bijlage,
onder A, bij de Omgevingswet". Puur een verwijzing; we leggen alleen vast dát het een
eigenschap van een activiteit is, gegeven door de Omgevingswet. -/
structure art1_1_Beperkingengebiedactiviteit (Activiteit : Type) where
  isBeperkingengebiedactiviteit : Activiteit → Prop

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

end Apv.H1
