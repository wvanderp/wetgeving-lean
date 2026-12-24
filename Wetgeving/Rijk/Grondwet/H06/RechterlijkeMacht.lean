import Wetgeving.Rijk.Grondwet.H02.Ministers
import Wetgeving.Rijk.Grondwet.H04.Colleges
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek2.Strafbeschikking
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H02.HogeRaad
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H02.Klachten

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

/-- Art. 116 lid 1: de gerechten die de wet aanwijst (art. 2 Wet op de rechterlijke organisatie). -/
@[artikel "116" 1]
def art116_lid1_gerechten : List WetOpDeRechterlijkeOrganisatie.Gerecht := [.rechtbank, .gerechtshof, .hogeRaad]

/-- **Geen kamer zonder rechter.** Elke kamer uit de Wet op de rechterlijke organisatie voldoet aan art. 116 lid 3, ook de pachtkamer, waar twee deskundige leden
naast één rechter zitten: "mede" vraagt geen meerderheid van rechters. -/
@[artikel "116" 2, artikel "116" 3]
theorem art116_lid3_alleKamers (k : WetOpDeRechterlijkeOrganisatie.Kamer) :
    art116_lid3_samenstellingGeldig k.samenstelling.rechters k.samenstelling.anderen .wet = true := by
  have h := (WetOpDeRechterlijkeOrganisatie.kamer_oneven k).1
  simp only [art116_lid3_samenstellingGeldig, bijDeWet, Bool.or_true, Bool.and_true, decide_eq_true_eq]
  omega

/-- **Klachten over rechters voldoen aan art. 116 lid 4**: de Hoge Raad oordeelt, en al zijn leden zijn met rechtspraak belast. De procureur-generaal vordert
alleen (art. 13a Wet op de rechterlijke organisatie); hij is dat niet en zou zelf dus niet mogen oordelen. -/
@[artikel "116" 4]
theorem art116_lid4_klachten (b : WetOpDeRechterlijkeOrganisatie.Beklaagde) (a : WetOpDeRechterlijkeOrganisatie.Ambt)
    (h : a.gerecht = some .hogeRaad) :
    art116_lid4_toezichthouderGeldig a.metRechtspraakBelast = true ∧
    art116_lid4_toezichthouderGeldig b.vorderaar.metRechtspraakBelast = false := by
  refine ⟨?_, ?_⟩
  · simpa [art116_lid4_toezichthouderGeldig, h] using (WetOpDeRechterlijkeOrganisatie.gerecht_iff_rechtspraak a).symm
  · rcases b with g | z
    · rfl
    · cases z <;> rfl

/-- Art. 118 lid 2: cassatie "in de gevallen en binnen de grenzen bij de wet bepaald [...] wegens schending van het recht". De
feiten komen niet meer aan de orde. -/
@[artikel "118" 2]
def art118_lid2_cassatie (gevalBepaaldBij : Grondslag) (wegensSchendingVanRecht : Bool) : Bool :=
  bijDeWet gevalBepaaldBij && wegensSchendingVanRecht

/-- Is een cassatieklacht een klacht over "schending van het recht"? Gelezen: ja, ook een vormverzuim; alleen een klacht over de feiten niet. De Wet op de
rechterlijke organisatie noemt vormverzuim en rechtsschending naast elkaar (art. 79 lid 1). -/
@[artikel "118" 2]
def isRechtsklacht (k : WetOpDeRechterlijkeOrganisatie.Cassatieklacht) : Bool := k != .feiten

/-- **De wet blijft binnen de Grondwet**: elke cassatiegrond van art. 79 en 80 Wet op de rechterlijke organisatie is een rechtsklacht, in de gevallen die art. 78 opent. -/
@[artikel "118" 2]
theorem art118_cassatiegronden (k : WetOpDeRechterlijkeOrganisatie.Cassatieklacht) (z : WetOpDeRechterlijkeOrganisatie.Cassatiezaak) (b : Bool)
    (h : k.grond z b = true) : art118_lid2_cassatie .wet (isRechtsklacht k) = true := by
  cases k <;> first | rfl | (rw [WetOpDeRechterlijkeOrganisatie.feiten_nooit] at h; exact absurd h (by decide))

/-- Art. 118 lid 3: "Bij de wet kunnen aan de Hoge Raad ook andere taken worden opgedragen." -/
@[artikel "118" 3]
def art118_lid3_andereTaken : Opdracht := ⟨.wetZelf, false⟩

/-! ## Art. 119: ambtsmisdrijven -/

/-- Wie voor de Hoge Raad terechtstaat (ook art. 76 Wet op de rechterlijke organisatie). -/
@[artikel "119"]
abbrev Ambtsdrager := WetOpDeRechterlijkeOrganisatie.Ambtsdrager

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
/-- **De wet gaat verder dan de Grondwet.** Wat volgens art. 119 voor de Hoge Raad komt, komt er ook volgens art. 76 Wet op de rechterlijke organisatie; die wet
brengt er ook ambtsovertredingen en gewone feiten onder een verzwarende omstandigheid onder. -/
@[artikel "119"]
theorem art119_wetRuimer (v : Verdenking) (h : art119_voorHogeRaad v = true) :
    WetOpDeRechterlijkeOrganisatie.art76_bevoegd v.betrekking v.ambtsmisdrijf false = true := by
  simpa [art119_voorHogeRaad, WetOpDeRechterlijkeOrganisatie.art76_bevoegd] using h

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

/-- Een zitting volgens art. 4 Wet op de rechterlijke organisatie, bezien door de Grondwet. De gewichtige redenen van lid 2 zijn een geval "bij de wet bepaald". -/
@[artikel "121"]
def rechtsgangVan (z : WetOpDeRechterlijkeOrganisatie.Zitting) (gemotiveerd uitspraakOpenbaar : Bool) : Rechtsgang :=
  { terechtzittingOpenbaar := z.deuren == .openbaar, vonnisGemotiveerd := gemotiveerd, uitspraakOpenbaar := uitspraakOpenbaar
    uitzonderingBepaaldBij := if z.wetBepaaltAnders || z.gewichtigeRedenen then .wet else .geen }

/-- **Wie art. 4 en 5 Wet op de rechterlijke organisatie volgt, volgt ook de Grondwet.** -/
@[artikel "121"]
theorem art121_volgtUitWet (z : WetOpDeRechterlijkeOrganisatie.Zitting) (h : z.nietig = false) :
    art121_nageleefd (rechtsgangVan z true true) = true := by
  rcases z with ⟨d, w, g, f, r⟩
  cases d <;> cases w <;> cases g <;>
    simp_all [WetOpDeRechterlijkeOrganisatie.Zitting.nietig, WetOpDeRechterlijkeOrganisatie.Zitting.deurenToegestaan, rechtsgangVan,
      art121_nageleefd, bijDeWet]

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
