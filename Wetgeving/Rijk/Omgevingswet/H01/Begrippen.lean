import Basis.Verwijzing
/-! Omgevingswet art. 1.1 en bijlage, onderdeel A, op de APV-peildatum 9 februari 2024. -/

namespace Wetgeving.Omgevingswet

/-- Bijlage A, bij art. 1.1: feiten over de constructie op de plaats van bestemming.
De beoordeling van onder meer de omvang en de bestemming is invoer. -/
structure Constructie where
  constructieVanEnigeOmvang : Bool := false
  verbondenMetGrond : Bool := false
  vindtSteunInOfOpGrond : Bool := false
  bedoeldOmTerPlaatseTeFunctioneren : Bool := false
  schipGebruiktVoorVerblijf : Bool := false
  bestemdVoorVaart : Bool := false
  gebruiktVoorVaart : Bool := false

/-- Art. 1.1 en bijlage A, bouwwerk: de grondverbinding of steun mag direct of indirect
zijn. Bouwwerkgebonden installaties gelden als deel van de constructie. -/
@[artikel "1.1"]
def art1_1_bouwwerk (c : Constructie) : Bool :=
  c.constructieVanEnigeOmvang && (c.verbondenMetGrond || c.vindtSteunInOfOpGrond) &&
    c.bedoeldOmTerPlaatseTeFunctioneren &&
    !(c.schipGebruiktVoorVerblijf && c.bestemdVoorVaart && c.gebruiktVoorVaart)

/-- Art. 1.1 en bijlage A, gebouw: "bouwwerk dat een voor mensen toegankelijke overdekte geheel of
gedeeltelijk met wanden omsloten ruimte vormt". De vier kenmerken zijn feiten. -/
@[artikel "1.1"]
structure Ruimte where
  toegankelijkVoorMensen : Bool := false
  overdekt : Bool := false
  /-- Geheel of gedeeltelijk met wanden omsloten. -/
  metWandenOmsloten : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1.1 en bijlage A, gebouw. -/
@[artikel "1.1"]
def art1_1_gebouw (c : Constructie) (r : Ruimte) : Bool :=
  art1_1_bouwwerk c && r.toegankelijkVoorMensen && r.overdekt && r.metWandenOmsloten

/-- Elk gebouw is een bouwwerk. -/
theorem art1_1_gebouw_is_bouwwerk (c : Constructie) (r : Ruimte) (h : art1_1_gebouw c r = true) :
    art1_1_bouwwerk c = true := by
  simp only [art1_1_gebouw, Bool.and_eq_true] at h
  exact h.1.1.1

/-- Art. 1.1 en bijlage A, beperkingengebied: aanwijzing bij of krachtens de wet en regels
vanwege mogelijke gevolgen van activiteiten voor een aanwezig werk of object. -/
@[artikel "1.1"]
def art1_1_beperkingengebied (wettelijkAangewezen regelsTerBeschermingVanWerkOfObject : Prop) : Prop :=
  wettelijkAangewezen ∧ regelsTerBeschermingVanWerkOfObject

/-- Art. 1.1 en bijlage A, beperkingengebiedactiviteit: een activiteit binnen een
beperkingengebied. De gebiedsaanwijzing en de ligging van de activiteit zijn invoer. -/
@[artikel "1.1"]
def art1_1_beperkingengebiedactiviteit {Activiteit Gebied : Type}
    (isBeperkingengebied : Gebied → Prop) (binnen : Activiteit → Gebied → Prop)
    (a : Activiteit) : Prop :=
  ∃ g, isBeperkingengebied g ∧ binnen a g

/-- Art. 1.1 en bijlage A, omgevingsplanactiviteit: een activiteit met een vergunningplicht
uit het plan of een activiteit in strijd met het plan. -/
@[artikel "1.1"]
def art1_1_omgevingsplanactiviteit (vergunningplichtVolgensPlan strijdigMetPlan : Prop) : Prop :=
  vergunningplichtVolgensPlan ∨ strijdigMetPlan

/-! ## Wegen, waterstaatswerken en hun beperkingengebieden -/

/-- Bijlage A, watersysteem en waterstaatswerk: de soorten waterstaatkundige objecten. -/
inductive WaterstaatkundigObject where
  /-- Samenhangend geheel van vrij aan het aardoppervlak voorkomend water, met bodem en oevers. -/
  | oppervlaktewaterlichaam
  /-- Als zodanig op de legger opgenomen gebied voor de berging van water. -/
  | bergingsgebied
  | waterkering
  | ondersteunendKunstwerk
  /-- Hoort wel bij een watersysteem, maar is geen waterstaatswerk. -/
  | grondwaterlichaam
  deriving DecidableEq, Repr

/-- Art. 1.1 en bijlage A, waterstaatswerk: "oppervlaktewaterlichaam, bergingsgebied,
waterkering of ondersteunend kunstwerk". -/
@[artikel "1.1"]
def art1_1_waterstaatswerk : WaterstaatkundigObject → Bool
  | .grondwaterlichaam => false
  | _ => true

/-- Feiten over een onderdeel van of bij een weg. -/
structure Wegonderdeel where
  /-- Het is de weg zelf (de wet omschrijft dat begrip niet verder). -/
  weg : Bool := false
  /-- Een kunstwerk dat in de weg ligt, zoals een brug of tunnel. -/
  kunstwerkInWeg : Bool := false
  /-- Hoort naar zijn aard bij de weg, zoals een berm of verlichting (open norm). -/
  hoortNaarAardBijWeg : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1.1 en bijlage A, weg: "weg met inbegrip van de daarin gelegen kunstwerken en wat
verder naar zijn aard daartoe behoort". -/
@[artikel "1.1"]
def art1_1_weg (o : Wegonderdeel) : Bool := o.weg || o.kunstwerkInWeg || o.hoortNaarAardBijWeg

/-- Werken en objecten waaromheen art. 5.1 lid 2 onder f beperkingengebieden kent. -/
inductive Werk where
  | weg | waterstaatswerk | luchthaven | hoofdspoorweg | lokaleSpoorweg | bijzondereSpoorweg
  | installatieInWaterstaatswerk
  /-- Een ander werk of object, zoals een molen. -/
  | ander
  deriving DecidableEq, Repr

/-- De overheid die een werk beheert of een regeling heeft vastgesteld. -/
inductive Overheid where
  | rijk | provincie | waterschap | gemeente
  deriving DecidableEq, Repr

/-- Een bij of krachtens de wet aangewezen gebied. `ligtIn` is de geometrische begrenzing. -/
structure Gebied (Locatie : Type) where
  werk : Werk
  /-- Wie het gebied heeft aangewezen: het Rijk (Omgevingsregeling), de provincie
  (omgevingsverordening), het waterschap (waterschapsverordening) of de gemeente. -/
  aangewezenDoor : Overheid
  /-- Er gelden regels over activiteiten vanwege het werk of object. -/
  regelsVanwegeWerk : Bool
  ligtIn : Locatie → Bool

/-- Bijlage A, beperkingengebied, voor een aangewezen gebied: een lege aanwijzing zonder
regels maakt nog geen beperkingengebied. -/
def Gebied.beperkingengebied {L : Type} (g : Gebied L) : Bool := g.regelsVanwegeWerk

/-- Bijlage A, beperkingengebiedactiviteit met betrekking tot een bepaald soort werk
(vergelijk art. 5.1 lid 2 onder f), berekend uit de aangewezen gebieden en de plaats. -/
@[artikel "1.1"]
def art1_1_beperkingengebiedactiviteitBij {L : Type} (gebieden : List (Gebied L)) (w : Werk)
    (plaats : L) : Bool :=
  gebieden.any fun g => g.beperkingengebied && g.werk == w && g.ligtIn plaats

/-- De berekende kwalificatie is die van `art1_1_beperkingengebiedactiviteit`. -/
theorem art1_1_beperkingengebiedactiviteitBij_iff {L : Type} (gebieden : List (Gebied L))
    (w : Werk) (plaats : L) :
    art1_1_beperkingengebiedactiviteitBij gebieden w plaats = true ↔
      art1_1_beperkingengebiedactiviteit
        (fun g => g ∈ gebieden ∧ g.werk = w ∧ g.beperkingengebied = true)
        (fun (p : L) g => g.ligtIn p = true) plaats := by
  simp only [art1_1_beperkingengebiedactiviteitBij, art1_1_beperkingengebiedactiviteit,
    List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨g, hg, ⟨hb, hw⟩, hl⟩; exact ⟨g, ⟨hg, hw, hb⟩, hl⟩
  · rintro ⟨g, ⟨hg, hw, hb⟩, hl⟩; exact ⟨g, hg, ⟨hb, hw⟩, hl⟩

/-! ## Houtopstanden -/

/-- Beplanting die onder ‘houtopstand’ kan vallen. -/
inductive Beplanting where
  | bomen | boomvormers | struiken | hakhout | griend | andere
  deriving DecidableEq, Repr

/-- Art. 1.1 en bijlage A, houtopstand: "zelfstandige eenheid van bomen, boomvormers, struiken,
hakhout of griend". Of er een zelfstandige eenheid is, is een oordeel over de feiten. -/
@[artikel "1.1"]
def art1_1_houtopstand (b : Beplanting) (zelfstandigeEenheid : Bool) : Bool :=
  zelfstandigeEenheid && b != .andere

/-- Art. 1.1 en bijlage A, vellen: "rooien of verrichten van andere handelingen die de dood of
ernstige beschadiging van een houtopstand tot gevolg kunnen hebben". Anders dan APV 4:10 lid 2
noemt de wet *ontsiering*, verplanten, knotten en kandelaberen niet. -/
@[artikel "1.1"]
def art1_1_vellen (rooien kanDoodOfErnstigBeschadigen : Bool) : Bool :=
  rooien || kanDoodOfErnstigBeschadigen

/-! ## Fysieke leefomgeving en algemene zorgplicht (afdeling 1.1 en 1.3) -/

/-- Art. 1.2 lid 2: wat de fysieke leefomgeving in ieder geval omvat. -/
@[artikel "1.2" 2]
inductive Leefomgevingsonderdeel where
  | bouwwerken | infrastructuur | watersystemen | water | bodem | lucht | landschappen | natuur
  | cultureelErfgoed | werelderfgoed
  deriving DecidableEq, Repr

/-- Art. 1.2 lid 3: waaruit in ieder geval gevolgen kunnen voortvloeien. -/
@[artikel "1.2" 3]
structure Art1_2_Feiten where
  /-- Onder a: onderdelen van de leefomgeving wijzigen of anders gebruiken. -/
  wijzigtOfGebruiktOnderdeel : Bool := false
  /-- Onder b. -/
  gebruiktNatuurlijkeHulpbronnen : Bool := false
  /-- Onder c: emissies, hinder of risico's. -/
  emissieHinderOfRisico : Bool := false
  /-- Onder d: een activiteit nalaten. -/
  nalaten : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1.2 lid 1 onder b en lid 3: de activiteit heeft in ieder geval gevolgen voor de
fysieke leefomgeving. -/
@[artikel "1.2" 1]
def art1_2_gevolgen (f : Art1_2_Feiten) : Bool :=
  f.wijzigtOfGebruiktOnderdeel || f.gebruiktNatuurlijkeHulpbronnen || f.emissieHinderOfRisico ||
    f.nalaten

/-- Feiten voor art. 1.7: een activiteit met nadelige gevolgen. -/
@[artikel "1.7"]
structure Art1_7_Feiten where
  /-- Weet of kan redelijkerwijs vermoeden dat de activiteit nadelige gevolgen kan hebben. -/
  weetOfVermoedtNadeligeGevolgen : Bool
  /-- Onder a: alle redelijke maatregelen om de gevolgen te voorkomen. -/
  voorkomt : Bool := false
  /-- Onder b: de onvermijdelijke gevolgen zoveel mogelijk beperkt of ongedaan gemaakt. -/
  beperkt : Bool := false
  /-- De gevolgen kunnen voldoende worden beperkt. -/
  voldoendeBeperkt : Bool := false
  /-- Onder c: de activiteit is achterwege gelaten voor zover dat redelijk is. -/
  achterwegeGelaten : Bool := false
  /-- Art. 1.8 lid 1: er gelden specifieke regels met het oog op de doelen van de wet, … -/
  specifiekeRegels : Bool := false
  /-- … en die worden nageleefd. -/
  specifiekeRegelsNageleefd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1.7 onder a–c met art. 1.8 lid 1: is de zorgplicht nagekomen? Wie specifieke regels
naleeft, voldoet in ieder geval. -/
@[artikel "1.7"]
def art1_7_nageleefd (f : Art1_7_Feiten) : Bool :=
  !f.weetOfVermoedtNadeligeGevolgen || (f.specifiekeRegels && f.specifiekeRegelsNageleefd) ||
    f.voorkomt || (f.beperkt && f.voldoendeBeperkt) || f.achterwegeGelaten

/-- Art. 1.7a met art. 1.8 lid 2: verbod op activiteiten met aanzienlijke nadelige gevolgen,
dat wijkt zodra er specifieke regels zijn. Of de gevolgen aanzienlijk zijn is een open norm,
die bij AMvB wordt begrensd. -/
@[artikel "1.7a"]
def art1_7a_verboden (aanzienlijkeNadeligeGevolgen specifiekeRegels : Bool) : Bool :=
  aanzienlijkeNadeligeGevolgen && !specifiekeRegels

/-- Art. 1.8: specifieke regels werken bij art. 1.7 alleen bevrijdend als zij worden nageleefd,
bij art. 1.7a al doordat zij er zijn. -/
theorem art1_8_verschil :
    art1_7_nageleefd { weetOfVermoedtNadeligeGevolgen := true, specifiekeRegels := true } = false ∧
    art1_7a_verboden true true = false := by decide

end Wetgeving.Omgevingswet
