import Wetgeving.Rijk.BurgerlijkWetboek.Boek5.OnroerendeZaken

/-!
# Burgerlijk Wetboek Boek 5, titel 3: de grens langs water en duin (art. 5:29–5:36)

Bron: BWBR0005288, toestand 1 januari 2024. <https://wetten.overheid.nl/BWBR0005288/2024-01-01>

De grens schuift met de oeverlijn mee tot zij is vastgelegd, bij notariële akte of bij vonnis. `Grensvastlegging.vanaf` geeft de dag waarop dat werkt.
-/

namespace Wetgeving.BurgerlijkWetboek

open Kalender (jarenLater)

/-! ## De oeverlijn (art. 5:34) -/

/-- De waterstanden die de oeverlijn bepalen, in centimeters (art. 5:34). -/
@[artikel "5:34"]
structure Waterstand where
  normaal : Int
  /-- De normale hoogwaterstand, als het peil periodiek wisselt, zoals bij getij. -/
  normaalHoog : Option Int := none
  deriving DecidableEq, Repr

/-- Art. 5:34: ligt grond op deze hoogte aan de landzijde? Begroeiing met andere dan gewoonlijk in het water levende planten geeft de doorslag. -/
@[artikel "5:34"]
def Waterstand.landzijde (w : Waterstand) (hoogte : Int) (landplanten : Bool) : Bool := landplanten || decide (w.normaalHoog.getD w.normaal < hoogte)

/-- **Een kwelder die bij vloed onderloopt is toch land, een kaal wad op dezelfde hoogte niet.** -/
theorem art5_34_kwelder : let getij : Waterstand := { normaal := 0, normaalHoog := some 100 }
    getij.landzijde 80 true = true ∧ getij.landzijde 80 false = false ∧ Waterstand.landzijde { normaal := 0 } 80 false = true := by decide

/-! ## De vastlegging (art. 5:30–5:32) -/

/-- Hoe de grens is vastgelegd (art. 5:30 lid 1). -/
@[artikel "5:30" 1, artikel "5:31" 1, artikel "5:32" 1, artikel "5:32" 5]
inductive Grensvastlegging where
  /-- Art. 5:31: een notariële akte van de eigenaars van land en water. -/
  | akte (opgemaakt ingeschreven : Dag)
  /-- Art. 5:32: een vonnis. `vorderingIngeschreven`: de dag waarop de instelling van de vordering is ingeschreven; `allenGeroepen`: alle toen ingeschreven rechthebbenden en beslagleggers zijn tijdig in het geding geroepen. -/
  | vonnis (vorderingIngeschreven : Option Dag) (allenGeroepen toegewezen inKrachtVanGewijsde : Bool) (vonnisIngeschreven : Dag)
  deriving DecidableEq, Repr

/-- Art. 5:31 lid 1 en 5:32 lid 1 en 5: vanaf welke dag de grens vastligt. De akte moet binnen veertien dagen zijn ingeschreven. -/
@[artikel "5:30" 1, artikel "5:31" 1, artikel "5:32" 1, artikel "5:32" 5]
def Grensvastlegging.vanaf : Grensvastlegging → Option Dag
  | .akte op ingeschreven => if (AlgemeneTermijnenwet.einddag op (.dagen 14)).any (ingeschreven ≤ ·) then some ingeschreven else none
  | .vonnis vordering allen toegewezen gewijsde op => if vordering.isSome && allen && art3_27_inschrijfbaar toegewezen gewijsde then some op else none

/-- **Drie weken wachten met inschrijven, en de grens beweegt weer mee.** Akte van 2 maart 2026: inschrijven kan tot en met 16 maart. -/
theorem art5_31_veertienDagen : (Grensvastlegging.akte (Datum.nr ⟨2026, 3, 2⟩) (Datum.nr ⟨2026, 3, 16⟩)).vanaf = some (Datum.nr ⟨2026, 3, 16⟩) ∧
    (Grensvastlegging.akte (Datum.nr ⟨2026, 3, 2⟩) (Datum.nr ⟨2026, 3, 17⟩)).vanaf = none := by decide +kernel

/-- **Een vonnis legt de grens alleen vast als alles klopt**: de vordering ingeschreven, alle ingeschrevenen opgeroepen, toegewezen en onherroepelijk. -/
theorem art5_32_vereisten (v i : Dag) : (Grensvastlegging.vonnis (some v) true true true i).vanaf = some i ∧ (Grensvastlegging.vonnis none true true true i).vanaf = none ∧ (Grensvastlegging.vonnis (some v) false true true i).vanaf = none ∧
    (Grensvastlegging.vonnis (some v) true false true i).vanaf = none ∧ (Grensvastlegging.vonnis (some v) true true false i).vanaf = none := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Art. 5:30 lid 2: de vastlegging geldt ook als niet de werkelijke eigenaar partij was maar wie als eigenaar stond ingeschreven, tenzij de werkelijke eigenaar zich vóór de inschrijving verzette. -/
@[artikel "5:30" 2]
def art5_30_geldtVoorEigenaar (wasPartij ingeschrevenSchijneigenaarWasPartij verzetVoorInschrijving : Bool) : Bool := wasPartij || (ingeschrevenSchijneigenaarWasPartij && !verzetVoorInschrijving)

/-- **Wie zijn eigendom niet inschrijft, kan door een ander grond verliezen**, zelfs als de tegenpartij wist hoe het zat: art. 5:30 vraagt geen goede trouw, anders dan art. 3:24. -/
theorem art5_30_schijneigenaar : art5_30_geldtVoorEigenaar false true false = true ∧ art5_30_geldtVoorEigenaar false true true = false ∧
    art3_24_tegenwerpbaar .anderInschrijfbaar ⟨true, true, true⟩ = true := by decide

/-- Wie bij de vastlegging bij akte buiten stond (art. 5:31 lid 2 en 3). -/
@[artikel "5:31" 2, artikel "5:31" 3]
inductive OeverDerde where
  /-- Als rechthebbende of met een beslag ingeschreven. -/
  | ingeschrevenRechthebbendeOfBeslaglegger
  /-- Een ander met een recht op een van de erven. -/
  | anderRechthebbende
  | huurderOfPachter
  | buitenstaander
  deriving DecidableEq, Repr

/-- Art. 5:31 lid 3: wijkt de akte af van de oeverlijn van toen, dan mag deze derde de oeverlijn aanhouden. -/
@[artikel "5:31" 3]
def OeverDerde.magOeverlijnAanhouden (d : OeverDerde) (akteWijktAf : Bool) : Bool := akteWijktAf && d != .buitenstaander

/-- Art. 5:31 lid 2: de bewaarder mag deze derde de inschrijving melden; hij hoeft niet. -/
@[artikel "5:31" 2]
def OeverDerde.bewaarderMagMelden (d : OeverDerde) : Bool := d == .ingeschrevenRechthebbendeOfBeslaglegger

/-- **De pachter hoeft niet te accepteren dat de eigenaars zijn weiland weggeven, maar niemand vertelt het hem**: de bewaarder mag alleen ingeschrevenen inlichten, en pacht staat niet in het register (art. 3:17 lid 2). -/
theorem art5_31_pachter : OeverDerde.huurderOfPachter.magOeverlijnAanhouden true = true ∧ OeverDerde.huurderOfPachter.bewaarderMagMelden = false ∧
    InschrijfbaarFeit.persoonlijkRecht.inschrijfbaar false = false := by decide

/-- Een geding over de grens (art. 5:32 lid 2–4). -/
@[artikel "5:32" 2, artikel "5:32" 3, artikel "5:32" 4]
structure Grensgeding where
  /-- De plaats van de oeverlijn toen de vordering werd ingeschreven, als maat langs een meetlijn. -/
  oeverlijnBijInschrijving : Int
  oeverlijnBijVonnis : Int
  eiser : String
  /-- Nadere maatregelen die de rechter bij de betekening beval. -/
  maatregel : Betekeningsmaatregel := {}
  deriving DecidableEq, Repr

/-- Art. 5:32 lid 2 en 3: de grens en wie de kosten draagt. De oeverlijn van de inschrijving telt, en de eiser betaalt altijd. -/
@[artikel "5:32" 2, artikel "5:32" 3]
def Grensgeding.uitkomst (g : Grensgeding) : Int × String := (g.oeverlijnBijInschrijving, g.eiser)

/-- Art. 5:32 lid 4: de laatste dag voor verzet na betekening van het vonnis. Anders dan in art. 143 Rv hoeft die niet in persoon te gebeuren, tenzij de rechter meer beval en dat niet is gebeurd; dezelfde regel
als art. 3:29 lid 3. Dat geldt alleen bij betekening "aan de ingeschrevene". -/
@[artikel "5:32" 4]
def Grensgeding.verzetTot (g : Grensgeding) (ingeschreven inPersoon : Bool) (betekend : Dag) : Option Dag := art3_29_lid3_verzetTot g.maatregel ingeschreven inPersoon betekend

attribute [artikel "5:32" 4] rechtsmiddelIngeschrevenTot

/-- **Een procedure over de oever duurt lang, maar het water wint er niets mee**: de lijn van de inschrijving telt. De eiser betaalt ook als hij wint. En bij verzet telt voor een ingeschrevene de brief in de bus, tenzij een bevel van de rechter is genegeerd. -/
theorem art5_32_geding (g : Grensgeding) (nieuw : Int) (d : Dag) : Grensgeding.uitkomst { g with oeverlijnBijVonnis := nieuw } = g.uitkomst ∧
    (Grensgeding.verzetTot { g with maatregel := {} } true false d).isSome = true ∧ Grensgeding.verzetTot { g with maatregel := {} } true false d = Grensgeding.verzetTot { g with maatregel := {} } true true d ∧
    Grensgeding.verzetTot { g with maatregel := { bevolen := true } } true false d = none ∧ g.verzetTot false false d = none := ⟨rfl, (art3_29_brievenbus d false).1, rfl, rfl, rfl⟩

/-- **Wie in beroep gaat over de grens, moet dat binnen acht dagen laten inschrijven**, anders is het beroep niet-ontvankelijk. Ingesteld op maandag 2 maart 2026: tot en met 10 maart. Dat is korter dan de veertien dagen voor de akte. -/
theorem art5_32_achtDagen : rechtsmiddelIngeschrevenTot (Datum.nr ⟨2026, 3, 2⟩) = some (Datum.nr ⟨2026, 3, 10⟩) ∧
    (Grensvastlegging.akte (Datum.nr ⟨2026, 3, 2⟩) (Datum.nr ⟨2026, 3, 11⟩)).vanaf.isSome = true := by decide +kernel

/-! ## Schuift de grens mee? (art. 5:29 en 5:30) -/

/-- Waardoor de oeverlijn verschuift (art. 5:29). -/
@[artikel "5:29"]
inductive Oeververschuiving where
  /-- Aanslibbing, afkalving en dergelijke. -/
  | natuurlijk
  | opzettelijkeDrooglegging
  /-- `nogOverspoeld`: het land staat nog onder water; `droogleggingBegonnen`: men is begonnen het droog te leggen. -/
  | overstroming (begonnen : Dag) (nogOverspoeld droogleggingBegonnen : Bool)
  deriving DecidableEq, Repr

/-- Art. 5:29: is dit een verschuiving die de grens meeneemt? Een overstroming geldt als tijdelijk tot het land na tien jaar nog overspoeld is en de drooglegging niet is begonnen. Leeskeuze: eerder staat de tekst een beroep op blijvend
landverlies niet toe. -/
@[artikel "5:29"]
def Oeververschuiving.neemtGrensMee (o : Oeververschuiving) (op : Dag) : Bool := match o with
  | .natuurlijk => true
  | .opzettelijkeDrooglegging => false
  | .overstroming begonnen nog droog => nog && !droog && decide (jarenLater begonnen 10 ≤ op)

/-- Art. 5:29 en 5:30 lid 1: verplaatst de grens tussen land en water zich door deze verschuiving op dag `op`? Na de vastlegging niet meer. -/
@[artikel "5:29", artikel "5:30" 1]
def grensVerplaatst (v : Option Grensvastlegging) (o : Oeververschuiving) (op : Dag) : Bool := o.neemtGrensMee op && !(v.bind (·.vanaf)).any (· ≤ op)

/-- **Na tien jaar onder water is het land van de eigenaar van het water, tenzij iemand is begonnen te pompen.** Een polder aanleggen levert de aanlegger langs deze weg nooit grond op. -/
theorem art5_29_tienJaar : let v := Oeververschuiving.overstroming (Datum.nr ⟨2016, 3, 1⟩) true false
    grensVerplaatst none v (Datum.nr ⟨2026, 2, 28⟩) = false ∧ grensVerplaatst none v (Datum.nr ⟨2026, 3, 1⟩) = true ∧
    grensVerplaatst none (.overstroming (Datum.nr ⟨2016, 3, 1⟩) true true) (Datum.nr ⟨2026, 3, 1⟩) = false ∧ grensVerplaatst none .opzettelijkeDrooglegging (Datum.nr ⟨2026, 3, 1⟩) = false := by decide +kernel

/-- **Ligt de grens vast, dan kan de rivier doen wat zij wil.** Een te laat ingeschreven akte legt niets vast. -/
theorem art5_30_vast (g : Grensvastlegging) (d op : Dag) (o : Oeververschuiving) (h : g.vanaf = some d) (hd : d ≤ op) : grensVerplaatst (some g) o op = false ∧
    (g.vanaf = none → grensVerplaatst (some g) .natuurlijk op = true) := by simp [grensVerplaatst, h, hd]

/-! ## Na de vastlegging (art. 5:33) -/

/-- Wat er na de vastlegging met het water gebeurt (art. 5:33 lid 1–3). -/
@[artikel "5:33" 1, artikel "5:33" 2, artikel "5:33" 3]
inductive LatereVerschuiving where
  /-- Lid 1: een openbaar water overspoelt het erf; `functiesOmgevingswet`: dit gebruik past bij de functies die aan het water zijn toegekend. -/
  | landinwaarts (openbaarWater functiesOmgevingswet : Bool)
  /-- Lid 2 en 3: het water trekt zich terug van iemand die het voor enig doel mocht gebruiken, als eigenaar van het erf of met een erfdienstbaarheid daarop. -/
  | vanHetErfAf (mochtWaterGebruiken : Bool)
  deriving DecidableEq, Repr

@[artikel "5:33" 1, artikel "5:33" 2, artikel "5:33" 3]
inductive Verschuivingsgevolg where
  | geen
  /-- De eigenaar van het overspoelde erf moet het gebruik van het water dulden. -/
  | gebruikDulden
  /-- Hij kan een erfdienstbaarheid op de drooggevallen grond vorderen. -/
  | erfdienstbaarheidVorderen
  deriving DecidableEq, Repr

/-- Art. 5:33 lid 4: vanaf wanneer lid 1–3 gelden: bij een vonnis al vanaf de inschrijving van de vordering. -/
@[artikel "5:33" 4]
def Grensvastlegging.gevolgenVanaf : Grensvastlegging → Option Dag
  | .vonnis v allen t g op => (Grensvastlegging.vonnis v allen t g op).vanaf.bind fun _ => v
  | g => g.vanaf

@[artikel "5:33" 1, artikel "5:33" 2, artikel "5:33" 3, artikel "5:33" 4]
def LatereVerschuiving.gevolg (l : LatereVerschuiving) (g : Grensvastlegging) (op : Dag) : Verschuivingsgevolg :=
  if !g.gevolgenVanaf.any (· ≤ op) then .geen else match l with
    | .landinwaarts openbaar functies => if openbaar && functies then .gebruikDulden else .geen
    | .vanHetErfAf mocht => if mocht then .erfdienstbaarheidVorderen else .geen

vereist Omgevingswet art "4.2" lid 1 voor LatereVerschuiving.gevolg omdat "art. 5:33 lid 1: de functies die aan het water zijn toegekend"

/-- **Wie tijdens het geding zijn aanlegsteiger droog ziet vallen, houdt toch toegang tot het water**: het gevolg gaat in bij de inschrijving van de vordering, de grens zelf pas bij die van het vonnis. -/
theorem art5_33_tijdensGeding (v op i : Dag) (h1 : v ≤ op) (h2 : op < i) : let g := Grensvastlegging.vonnis (some v) true true true i
    (LatereVerschuiving.vanHetErfAf true).gevolg g op = .erfdienstbaarheidVorderen ∧ g.vanaf = some i ∧ grensVerplaatst (some g) .natuurlijk op = true := by
  simp [LatereVerschuiving.gevolg, Grensvastlegging.gevolgenVanaf, Grensvastlegging.vanaf, art3_27_inschrijfbaar, grensVerplaatst, Oeververschuiving.neemtGrensMee, h1, Nat.not_le.2 h2]

/-! ## Duinen (art. 5:35) -/

/-- Een verandering van het duin (art. 5:35). -/
@[artikel "5:35" 1, artikel "5:35" 2, artikel "5:35" 4]
inductive Duinverandering where
  /-- Lid 1: nieuw duin op het strand; `eenGeheel`: het is niet meer van het oude duin te onderscheiden. -/
  | nieuwDuin (eenGeheel : Bool)
  /-- Lid 2: duin dat strand is geworden. -/
  | duinWerdStrand
  /-- Lid 4: elke andere uitbreiding of afneming, zoals landinwaarts verstuiven. -/
  | anders
  deriving DecidableEq, Repr

/-- Art. 5:35: verandert de eigendom? Na vaststelling van de grens niet meer (lid 3, met art. 5:30–5:32). -/
@[artikel "5:35" 1, artikel "5:35" 2, artikel "5:35" 3, artikel "5:35" 4]
def Duinverandering.wijzigtEigendom (d : Duinverandering) (v : Option Grensvastlegging) (op : Dag) : Bool := !(v.bind (·.vanaf)).any (· ≤ op) && match d with
  | .nieuwDuin geheel => geheel
  | .duinWerdStrand => true
  | .anders => false

/-- **Zand dat aan zee aangroeit is van de duineigenaar, zand dat landinwaarts stuift maakt de buurman niets armer.** Een los duintje op het strand blijft van de eigenaar van het strand. -/
theorem art5_35_stuifzand (op : Dag) : (Duinverandering.nieuwDuin true).wijzigtEigendom none op = true ∧ (Duinverandering.nieuwDuin false).wijzigtEigendom none op = false ∧
    Duinverandering.anders.wijzigtEigendom none op = false ∧
    Duinverandering.duinWerdStrand.wijzigtEigendom (some (.vonnis (some op) true true true op)) op = false := by
  simp [Duinverandering.wijzigtEigendom, Grensvastlegging.vanaf, art3_27_inschrijfbaar]

/-! ## Een afscheiding als grens (art. 5:36) -/

/-- Wat twee erven scheidt (art. 5:36, 5:59 en 5:62). -/
@[artikel "5:36"]
inductive Afscheiding where
  /-- `steuntEenzijdig`: de muur steunt maar aan één kant een gebouw of werk. -/
  | muur (steuntEenzijdig : Bool)
  | hek
  | heg
  | greppel
  /-- Stromend water, sloot, gracht en dergelijke. -/
  | watergang (bevaarbaar : Bool)
  deriving DecidableEq, Repr

/-- Art. 5:36: wordt het midden van de afscheiding vermoed de grens te zijn? "Niet bevaarbaar" is gelezen als eis aan stromend water; het model maakt daarbij geen onderscheid met een sloot of gracht. -/
@[artikel "5:36"]
def Afscheiding.middenIsGrens : Afscheiding → Bool
  | .muur eenzijdig => !eenzijdig
  | .hek | .heg | .greppel => true
  | .watergang bevaarbaar => !bevaarbaar

/-- **De muur waar alleen de schuur van de buren op steunt, telt als hun muur.** Een sloot of heg deelt de grond door het midden. -/
theorem art5_36_schuur : (Afscheiding.muur true).middenIsGrens = false ∧ (Afscheiding.muur false).middenIsGrens = true ∧ Afscheiding.heg.middenIsGrens = true ∧
    (Afscheiding.watergang true).middenIsGrens = false := by decide

end Wetgeving.BurgerlijkWetboek
