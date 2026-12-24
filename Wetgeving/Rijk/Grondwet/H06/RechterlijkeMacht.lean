import Wetgeving.Rijk.Grondwet.H02.Ministers
import Wetgeving.Rijk.Grondwet.H04.Colleges
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek2.Strafbeschikking

/-!
# Grondwet, hoofdstuk 6 (art. 112–122): rechtspraak

Bron: BWBR0001840, toestand 22 februari 2023 (`BWBR0001840_2023-02-22_0.xml`), geldend op de peildatum
9 februari 2024. <https://wetten.overheid.nl/BWBR0001840/2024-02-09>

Art. 112 lid 1 staat in `Rechtspraak.lean`, de benoeming en het ontslag van rechters (art. 117 en 118 lid 1) in
`H04/Colleges.lean`, en het toetsingsverbod (art. 120) in `H05/Buitenland.lean`, naast art. 94.
-/

namespace Wetgeving.Grondwet

/-! ## Art. 112 lid 2, 113 en 115: wie berecht wat -/

/-- De soorten zaken. -/
@[artikel "112", artikel "113"]
inductive Zaak where
  /-- Burgerlijke rechten en schuldvorderingen (art. 112 lid 1). -/
  | burgerlijkRecht
  /-- Geschillen "die niet uit burgerlijke rechtsbetrekkingen zijn ontstaan" (art. 112 lid 2). -/
  | bestuursgeschil
  /-- Berechting van strafbare feiten (art. 113 lid 1). -/
  | strafbaarFeit
  /-- Tuchtrechtspraak door de overheid ingesteld (art. 113 lid 2). -/
  | overheidstuchtrecht
  deriving DecidableEq, Repr

/-- Wie een zaak kan behandelen. -/
@[artikel "112", artikel "113", artikel "115"]
inductive Instantie where
  | rechterlijkeMacht
  /-- Een gerecht dat niet tot de rechterlijke macht behoort. -/
  | anderGerecht
  /-- Een bestuursorgaan in administratief beroep (art. 115). -/
  | administratiefBeroep
  deriving DecidableEq, Repr

/-- Art. 112, 113 lid 1 en 2 en 115: mag deze instantie de zaak krijgen? `opgedragenBij` is de grondslag van de opdracht. Voor
burgerlijke zaken en strafbare feiten draagt de Grondwet het zelf op aan de rechterlijke macht. Lid 4 van art. 113 laat de wet
afwijken voor berechting buiten Nederland en oorlogsstrafrecht (`afwijkingLid4`).

Interpretatiekeuze: art. 115 zegt niet wie administratief beroep kan openstellen ("kan [...] worden opengesteld"). Hier is een
grondslag bij of krachtens de wet nodig. -/
@[artikel "112" 2, artikel "113" 1, artikel "113" 2, artikel "113" 4, artikel "115"]
def art112_113_115_mogelijk (z : Zaak) (i : Instantie) (opgedragenBij : Grondslag) (afwijkingLid4 : Bool := false) : Bool :=
  match z, i with
  | .burgerlijkRecht, i => i == .rechterlijkeMacht
  | .strafbaarFeit, .rechterlijkeMacht => true
  | .strafbaarFeit, _ => afwijkingLid4 && Wetsterm.regelen.toegestaan opgedragenBij
  | .bestuursgeschil, .administratiefBeroep => bijOfKrachtensDeWet opgedragenBij
  | .bestuursgeschil, _ => bijDeWet opgedragenBij
  | .overheidstuchtrecht, .administratiefBeroep => false
  | .overheidstuchtrecht, _ => Wetsterm.regelen.toegestaan opgedragenBij

/-- Administratief beroep kan alleen bij bestuursgeschillen worden opengesteld, niet in burgerlijke zaken of strafzaken. -/
theorem art115_alleenBestuur (z : Zaak) (g : Grondslag) (h : art112_113_115_mogelijk z .administratiefBeroep g = true) :
    z = .bestuursgeschil := by
  cases z <;> simp_all [art112_113_115_mogelijk]

/-- Voor een burgerlijk geschil kan ook de wetgever geen ander gerecht aanwijzen. -/
theorem art112_lid1_exclusief (i : Instantie) (g : Grondslag) (h : art112_113_115_mogelijk .burgerlijkRecht i g = true) :
    i = .rechterlijkeMacht := by
  cases i <;> simp_all [art112_113_115_mogelijk]

/-- Art. 112 lid 2: "De wet regelt de wijze van behandeling en de gevolgen van de beslissingen." -/
@[artikel "112" 2]
def art112_lid2_behandeling : Opdracht := ⟨.regelen, true⟩

vereist AlgemeneWetBestuursrecht art "8:1" voor art112_113_115_mogelijk omdat "beroep bij de bestuursrechter"

/-! ## Art. 113 lid 3 en 114: straffen -/

/-- Straffen, voor zover de Grondwet ze onderscheidt. -/
@[artikel "113" 3, artikel "114"]
inductive Strafsoort where
  | doodstraf
  | vrijheidsontneming
  /-- Geldboete, taakstraf, ontzetting en andere straffen. -/
  | andere
  deriving DecidableEq, Repr

/-- Art. 113 lid 3 en 4 en 114: kan deze straf worden opgelegd? "Een straf van vrijheidsontneming kan uitsluitend door de
rechterlijke macht worden opgelegd"; voor berechting buiten Nederland en oorlogsstrafrecht kan de wet afwijken. "De doodstraf kan
niet worden opgelegd", ook daar niet: art. 113 lid 4 ziet niet op art. 114. -/
@[artikel "113" 3, artikel "113" 4, artikel "114"]
def art113_114_magOpleggen (s : Strafsoort) (doorRechterlijkeMacht buitenlandOfOorlog wetWijktAf : Bool) : Bool :=
  match s with
  | .doodstraf => false
  | .vrijheidsontneming => doorRechterlijkeMacht || (buitenlandOfOorlog && wetWijktAf)
  | .andere => true

/-- Een bestuursorgaan of officier van justitie kan een boete opleggen, geen celstraf. -/
example : art113_114_magOpleggen .andere false false false = true ∧
    art113_114_magOpleggen .vrijheidsontneming false false true = false := by decide

/-- Tot welke strafsoort van art. 113 een sanctie uit de strafbeschikking hoort (art. 257a lid 2 Wetboek van Strafvordering). -/
@[artikel "113" 3]
def strafsoortVan : WetboekVanStrafvordering.Art257a_Sanctie → Strafsoort
  | .taakstraf _ | .geldboete _ | .onttrekkingAanHetVerkeer | .betalingTenBehoeveVanSlachtoffer _ | .rijontzegging _ => .andere

/-- **De strafbeschikking blijft binnen de Grondwet.** Alles wat de officier van justitie zelf kan opleggen, mag zonder rechter. -/
theorem art113_strafbeschikking (s : WetboekVanStrafvordering.Art257a_Sanctie) :
    art113_114_magOpleggen (strafsoortVan s) false false false = true := by cases s <;> rfl
vereist WetboekVanStrafrecht art "9" voor art113_114_magOpleggen omdat "de straffen: de doodstraf staat er niet bij"

/-! ## Art. 116 en 118 lid 2 en 3: inrichting en cassatie -/

/-- Art. 116 lid 1: "De wet wijst de gerechten aan die behoren tot de rechterlijke macht." Dat kan niet krachtens de wet. -/
@[artikel "116" 1]
def art116_lid1_aanwijzing : Opdracht := ⟨.wetZelf, true⟩

/-- Art. 116 lid 2 en 4: inrichting, samenstelling en bevoegdheid, en het toezicht op rechters. -/
@[artikel "116" 2]
def art116_lid2_inrichting : Opdracht := ⟨.regelen, true⟩

@[inherit_doc art116_lid2_inrichting, artikel "116" 4]
def art116_lid4_toezicht : Opdracht := ⟨.regelen, true⟩

/-- Art. 116 lid 4: het toezicht wordt uitgeoefend "door leden van de rechterlijke macht met rechtspraak belast", dus niet door
een minister. -/
@[artikel "116" 4]
def art116_lid4_toezichthouderGeldig (lidRechterlijkeMachtMetRechtspraakBelast : Bool) : Bool :=
  lidRechterlijkeMachtMetRechtspraakBelast

/-- Art. 116 lid 3: aan rechtspraak wordt "mede" deelgenomen door buitenstaanders, als de wet dat bepaalt. Er moet dus altijd een
lid van de rechterlijke macht bij zijn. -/
@[artikel "116" 3]
def art116_lid3_samenstellingGeldig (leden buitenstaanders : Nat) (bepaaldBij : Grondslag) : Bool :=
  decide (0 < leden) && (buitenstaanders == 0 || bijDeWet bepaaldBij)

/-- Een jury zonder rechter kan dus niet, een kamer met twee deskundige leden naast een rechter wel. -/
example : art116_lid3_samenstellingGeldig 0 12 .wet = false ∧ art116_lid3_samenstellingGeldig 1 2 .wet = true := by decide

vereist WetOpDeRechterlijkeOrganisatie art "2" voor art116_lid1_aanwijzing omdat "rechtbanken, gerechtshoven en Hoge Raad"
vereist WetOpDeRechterlijkeOrganisatie voor art116_lid2_inrichting omdat "inrichting en bevoegdheid"
vereist WetOpDeRechterlijkeOrganisatie art "13a" voor art116_lid4_toezicht omdat "klachten over rechters"

/-- Art. 118 lid 2: cassatie "in de gevallen en binnen de grenzen bij de wet bepaald [...] wegens schending van het recht". De
feiten komen niet meer aan de orde. -/
@[artikel "118" 2]
def art118_lid2_cassatie (gevalBepaaldBij : Grondslag) (wegensSchendingVanRecht : Bool) : Bool :=
  bijDeWet gevalBepaaldBij && wegensSchendingVanRecht

vereist WetOpDeRechterlijkeOrganisatie art "78" voor art118_lid2_cassatie omdat "wanneer cassatie openstaat"
vereist WetOpDeRechterlijkeOrganisatie art "79" voor art118_lid2_cassatie omdat "cassatiegronden"

/-- Art. 118 lid 3: "Bij de wet kunnen aan de Hoge Raad ook andere taken worden opgedragen." -/
@[artikel "118" 3]
def art118_lid3_andereTaken : Opdracht := ⟨.wetZelf, false⟩

/-! ## Art. 119: ambtsmisdrijven -/

/-- Wie voor de Hoge Raad terechtstaat. -/
@[artikel "119"]
inductive Ambtsdrager where
  | lidStatenGeneraal | minister | staatssecretaris
  | ander
  deriving DecidableEq, Repr

/-- Een verdenking. -/
@[artikel "119"]
structure Verdenking where
  /-- De betrekking waarin het feit is begaan. -/
  betrekking : Ambtsdrager
  ambtsmisdrijf : Bool
  /-- De verdachte is inmiddels afgetreden. -/
  afgetreden : Bool
  deriving DecidableEq, Repr

/-- Art. 119: "wegens ambtsmisdrijven in die betrekkingen gepleegd, ook na hun aftreden". -/
@[artikel "119"]
def art119_voorHogeRaad (v : Verdenking) : Bool := v.betrekking != .ander && v.ambtsmisdrijf

/-- Aftreden verandert de bevoegde rechter niet. -/
theorem art119_aftredenHelptNiet (v : Verdenking) (b : Bool) :
    art119_voorHogeRaad { v with afgetreden := b } = art119_voorHogeRaad v := rfl

/-- Wie een opdracht tot vervolging kan geven. -/
@[artikel "119"]
inductive Opdrachtgever where
  | koninklijkBesluit | tweedeKamer | eersteKamer | openbaarMinisterie
  deriving DecidableEq, Repr

/-- Art. 119: "bij koninklijk besluit of bij een besluit van de Tweede Kamer". Het openbaar ministerie beslist niet zelf. -/
@[artikel "119"]
def art119_opdracht : Opdrachtgever → Bool
  | .koninklijkBesluit | .tweedeKamer => true
  | _ => false

vereist WetMinisterieleVerantwoordelijkheid art "4" voor art119_opdracht omdat "de opdracht tot vervolging"
vereist WetOpDeRechterlijkeOrganisatie art "76" voor art119_voorHogeRaad omdat "de Hoge Raad als enige rechter"

/-! ## Art. 121 en 122: openbaarheid, gratie en amnestie -/

/-- Een rechtszaak. -/
@[artikel "121"]
structure Rechtsgang where
  terechtzittingOpenbaar : Bool
  vonnisGemotiveerd : Bool
  uitspraakOpenbaar : Bool
  /-- "de gevallen bij de wet bepaald" -/
  uitzonderingBepaaldBij : Grondslag := .geen
  deriving DecidableEq, Repr

/-- Art. 121: openbare terechtzitting en motivering, met wettelijke uitzonderingen. "De uitspraak geschiedt in het openbaar"
staat in een eigen zin, zonder uitzondering. -/
@[artikel "121"]
def art121_nageleefd (r : Rechtsgang) : Bool :=
  (bijDeWet r.uitzonderingBepaaldBij || (r.terechtzittingOpenbaar && r.vonnisGemotiveerd)) && r.uitspraakOpenbaar

/-- Ook na een zitting achter gesloten deuren moet de uitspraak openbaar zijn; de wet kan dat niet anders bepalen. -/
theorem art121_uitspraakAltijdOpenbaar (r : Rechtsgang) (h : art121_nageleefd r = true) : r.uitspraakOpenbaar = true := by
  simp only [art121_nageleefd, Bool.and_eq_true] at h
  exact h.2

vereist WetOpDeRechterlijkeOrganisatie art "4" voor art121_nageleefd omdat "openbaarheid van zittingen"

/-- Een gratieverlening. -/
@[artikel "122" 1]
structure Gratie where
  bijKoninklijkBesluit : Bool
  /-- Advies van een gerecht; de waarde zegt waarop de aanwijzing van dat gerecht berust. -/
  adviesGerecht : Grondslag
  volgensVoorschriften : Bool
  deriving DecidableEq, Repr

/-- Art. 122 lid 1: "bij koninklijk besluit na advies van een bij de wet aangewezen gerecht en met inachtneming van bij of
krachtens de wet te stellen voorschriften". Het advies is verplicht, maar bindt niet. -/
@[artikel "122" 1]
def art122_lid1_geldig (g : Gratie) : Bool := g.bijKoninklijkBesluit && bijDeWet g.adviesGerecht && g.volgensVoorschriften

/-- Art. 122 lid 2: amnestie wordt "bij of krachtens de wet" verleend, zonder advies van een rechter. -/
@[artikel "122" 2]
def art122_lid2_amnestie (g : Grondslag) : Bool := bijOfKrachtensDeWet g

vereist Gratiewet art "4" voor art122_lid1_geldig omdat "het advies van het gerecht"

end Wetgeving.Grondwet
