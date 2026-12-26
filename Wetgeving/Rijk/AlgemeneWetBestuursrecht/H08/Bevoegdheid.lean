import Wetgeving.Rijk.AlgemeneWetBestuursrecht.Bijlagen.Bevoegdheidsregeling
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.Bijlagen.VerlaagdGriffierecht
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H06.Gelijkstelling
import Wetgeving.Rijk.WetOpDeRechterlijkeIndeling.H01.Arrondissementen

/-!
# Awb, afdeling 8.1.1 en art. 8:105: waartegen beroep openstaat en welke bestuursrechter bevoegd is

Bron: BWBR0005537, toestand 2026-12-17. Art. 8:2–8:9 en 8:105, art. 5:20 lid 4,
art. 5:32 lid 3 en bijlage 2, art. 8. Art. 8:1 staat in `H06/Gelijkstelling.lean`.
<https://wetten.overheid.nl/BWBR0005537/2026-12-17>
-/

namespace Wetgeving.Awb

open WetOpDeRechterlijkeIndeling

/-! ## Met een besluit gelijkgesteld (art. 8:2) -/

/-- Wat art. 8:2 met een besluit gelijkstelt. -/
@[artikel "8:2"]
inductive Art8_2_Gelijkgesteld where
  /-- Lid 1 onder a: een andere handeling van een bestuursorgaan die een ambtenaar als zodanig raakt, zijn nagelaten
  betrekkingen of zijn rechtverkrijgenden. -/
  | handelingJegensAmbtenaar
  /-- Lid 1 onder b: een andere publiekrechtelijke handeling van de Sociaal-Economische Raad. -/
  | handelingSer
  /-- Lid 2 onder a: schriftelijke weigering om een voorschrift of beleidsregel goed te keuren, of de intrekking of
  inwerkingtreding daarvan. -/
  | weigeringGoedkeuringRegel
  /-- Lid 2 onder b: schriftelijke weigering om de voorbereiding van een privaatrechtelijke rechtshandeling goed te
  keuren. -/
  | weigeringGoedkeuringPrivaatrechtelijk
  deriving DecidableEq, Repr

vereist Ambtenarenwet2017 art "3" voor Art8_2_Gelijkgesteld omdat "lid 1 onder a: de bedoelde hoedanigheid"

/-- Art. 8:1 met 8:2: beroep tegen een besluit, tegen wat art. 6:2 gelijkstelt en tegen wat art. 8:2 gelijkstelt. -/
@[artikel "8:2" 1, artikel "8:2" 2]
def art8_2_beroepMogelijk (belanghebbende : Prop) (a : Aangevochten) (g : Option Art8_2_Gelijkgesteld) : Prop :=
  belanghebbende ∧ (isBesluitOfGelijkgesteld a ∨ g.isSome)

/-! ## Geen beroep (art. 8:3–8:5) -/

/-- De inhoud van een besluit dat door zijn aard niet voor beroep vatbaar kan zijn (art. 8:3 en 8:4). -/
@[artikel "8:3", artikel "8:4"]
inductive Beroepsuitsluiting where
  /-- Art. 8:3 lid 1 onder a: een algemeen verbindend voorschrift. -/
  | voorschrift
  /-- Art. 8:3 lid 1 onder a: een beleidsregel. -/
  | beleidsregel
  /-- Art. 8:3 lid 1 onder b: intrekking of inwerkingtreding daarvan. -/
  | intrekkingOfInwerkingtredingRegel
  /-- Art. 8:3 lid 1 onder c: de goedkeuring van een besluit van a of b. -/
  | goedkeuringRegel
  /-- Art. 8:3 lid 2: de voorbereiding van een privaatrechtelijke rechtshandeling. -/
  | voorbereidingPrivaatrechtelijk
  /-- Art. 8:4 lid 1 onder a: een elektronisch bericht geweigerd (art. 2:15). -/
  | weigeringElektronisch
  /-- Art. 8:4 lid 1 onder b: een aanmaning (art. 4:112) of een dwangbevel. -/
  | aanmaningOfDwangbevel
  /-- Art. 8:4 lid 1 onder c: instemmen met rechtstreeks beroep, en verdagen of opschorten van de beslistermijn. -/
  | rechtstreeksBeroepOfUitstel
  /-- Art. 8:4 lid 1 onder d: schorsing of vernietiging van een besluit van een ander bestuursorgaan. -/
  | schorsingOfVernietiging
  /-- Art. 8:4 lid 1 onder e: beslissingen over coördinatie (art. 3:20 onder b, 3:21 lid 3 en 3:25 lid 1 onder h). -/
  | coordinatie
  /-- Art. 8:4 lid 1 onder f: vergoeding van schade wegens onrechtmatig bestuurshandelen. -/
  | schadevergoedingOnrechtmatig
  /-- Art. 8:4 lid 2 onder a: een bevoegdheid of verplichting voor buitengewone omstandigheden. -/
  | buitengewoneOmstandigheden
  /-- Art. 8:4 lid 2 onder b: een voorschrift ter beveiliging van militaire belangen. -/
  | militaireBelangen
  /-- Art. 8:4 lid 2 onder c: dienstplicht: keuring, werkelijke dienst, groot verlof of einde van de dienst.
  `verlengingOfKostwinner`: het gaat over verlenging van werkelijke dienst of kostwinnersvergoeding. -/
  | krijgsdienst (verlengingOfKostwinner : Bool)
  /-- Art. 8:4 lid 3 onder a: benoeming of aanstelling. `doorAmbtenaar`: het beroep is ingesteld door een ambtenaar als
  zodanig, zijn nagelaten betrekkingen of rechtverkrijgenden. -/
  | benoeming (doorAmbtenaar : Bool)
  /-- Art. 8:4 lid 3 onder b: het kennen of kunnen van een kandidaat of leerling, of de regels voor het examen. -/
  | examen
  /-- Art. 8:4 lid 3 onder c: de technische beoordeling van een voertuig, luchtvaartuig of meetmiddel. -/
  | technischeBeoordeling
  /-- Art. 8:4 lid 4 onder a: verkiezingen, opvolging, toelating en tijdelijk ontslag van gekozen leden. -/
  | verkiezing
  /-- Art. 8:4 lid 4 onder b: een ambtshandeling van een gerechtsdeurwaarder of notaris. -/
  | ambtshandelingDeurwaarderOfNotaris
  deriving DecidableEq, Repr

/-- Art. 8:3 en 8:4: geen beroep. Lid 2 onder c en lid 3 onder a van art. 8:4 hebben een uitzondering. -/
@[artikel "8:3" 1, artikel "8:3" 2, artikel "8:4" 1, artikel "8:4" 2, artikel "8:4" 3, artikel "8:4" 4]
def Beroepsuitsluiting.geenBeroep : Beroepsuitsluiting → Bool
  | .krijgsdienst verlengingOfKostwinner => !verlengingOfKostwinner
  | .benoeming doorAmbtenaar => !doorAmbtenaar
  | _ => true

/-- Art. 8:4 lid 2 begint met "Onverminderd hoofdstuk 2" van bijlage 2. Voor die uitsluitingen opent bijlage 2, art. 2–5
toch de weg naar een rechter. -/
@[artikel "8:4" 2]
def Beroepsuitsluiting.wijktVoorBijlage : Beroepsuitsluiting → Bool
  | .buitengewoneOmstandigheden | .militaireBelangen | .krijgsdienst _ => true
  | _ => false

/-- Een besluit waartegen iemand beroep wil instellen. -/
structure BeroepenBesluit where
  uitsluitingen : List Beroepsuitsluiting := []
  /-- De regeling waarop het besluit berust. Het opzoeken in de bijlagen gaat hiermee. -/
  grondslag : Besluitgrondslag
  /-- Art. 8:5 lid 2: de belanghebbende kan of kon administratief beroep instellen. -/
  administratiefBeroepOpenOfVerzuimd : Bool := false

/-- Staat het besluit in hoofdstuk 2 van bijlage 2 (art. 2–5)? -/
def BeroepenBesluit.inHoofdstuk2 (b : BeroepenBesluit) : Bool :=
  [bijlage2_art2, bijlage2_art3, bijlage2_art4, bijlage2_art5].any (b.grondslag.staatIn ·)

/-- Noemt hoofdstuk 2 van bijlage 2 dit besluit ook voor het geval dat het een algemeen verbindend voorschrift is? -/
def BeroepenBesluit.voorschriftInHoofdstuk2 (b : BeroepenBesluit) : Bool :=
  [bijlage2_art2, bijlage2_art3, bijlage2_art4, bijlage2_art5].any
    (·.any fun v => v.ookVoorschriften && v.omvat b.grondslag)

/-- Art. 8:3–8:5: tegen dit besluit staat beroep open. Art. 8:3 maakt zelf geen uitzondering voor bijlage 2. Zegt een
vermelding daar uitdrukkelijk dat zij ook voor algemeen verbindende voorschriften geldt, dan gaat die hier voor; anders
zouden die woorden niets betekenen. -/
@[artikel "8:3", artikel "8:4", artikel "8:5" 1, artikel "8:5" 2]
def BeroepenBesluit.vatbaar (b : BeroepenBesluit) : Bool :=
  b.uitsluitingen.all (fun u => !u.geenBeroep || (u.wijktVoorBijlage && b.inHoofdstuk2) ||
      (u == .voorschrift && b.voorschriftInHoofdstuk2)) &&
    !b.grondslag.staatIn bijlage2_art1 && !b.administratiefBeroepOpenOfVerzuimd

/-- Tegen een beleidsregel staat nooit beroep open, wat de bijlage ook zegt. Tegen een verordening alleen als een vermelding
in hoofdstuk 2 haar uitdrukkelijk insluit. -/
theorem art8_3_regel (b : BeroepenBesluit)
    (h : .beleidsregel ∈ b.uitsluitingen ∨ (.voorschrift ∈ b.uitsluitingen ∧ b.voorschriftInHoofdstuk2 = false)) :
    b.vatbaar = false := by
  have : b.uitsluitingen.all (fun u => !u.geenBeroep || (u.wijktVoorBijlage && b.inHoofdstuk2) ||
      (u == .voorschrift && b.voorschriftInHoofdstuk2)) = false := by
    rw [List.all_eq_false]
    rcases h with h | ⟨h, hv⟩
    · exact ⟨_, h, by simp [Beroepsuitsluiting.geenBeroep, Beroepsuitsluiting.wijktVoorBijlage]⟩
    · exact ⟨_, h, by simp [Beroepsuitsluiting.geenBeroep, Beroepsuitsluiting.wijktVoorBijlage, hv]⟩
  simp [BeroepenBesluit.vatbaar, this]

/-- **Tegen een luchthavenverkeer- of luchthavenindelingbesluit staat beroep open bij de Afdeling bestuursrechtspraak.** Art. 8.4 en
8.15 van de Wet luchtvaart staan nu in bijlage 2, art. 2, "ook voor zover het besluit kan worden aangemerkt als algemeen
verbindend voorschrift". In de toestand van 1 januari 2024 stond art. 8.15 lid 1 nog bij de besluiten zonder beroep. -/
theorem luchthavenbesluit_beroep :
    let g : Besluitgrondslag := ⟨"Wet luchtvaart", (·.ookVoorschriften)⟩
    ({ uitsluitingen := [.voorschrift], grondslag := g } : BeroepenBesluit).vatbaar = true ∧
      g.staatIn bijlage2_art2 = true := by decide +kernel

/-! ## De bevoegde bestuursrechter in eerste aanleg (art. 8:6) -/

/-- De bestuursrechters die de Awb noemt. -/
@[artikel "8:6", artikel "8:105"]
inductive Bestuursrechter where
  | rechtbank
  /-- Afdeling bestuursrechtspraak van de Raad van State. -/
  | afdelingBestuursrechtspraak
  | centraleRaadVanBeroep
  /-- College van Beroep voor het bedrijfsleven. -/
  | collegeBedrijfsleven
  | gerechtshof
  | hogeRaad
  deriving DecidableEq, Repr

/-- Hoofdstuk 2 van bijlage 2: de rechter die in plaats van de rechtbank oordeelt. Bij meer vermeldingen gaat de eerste
voor; de bijlage zelf regelt dat niet. -/
@[artikel "8:6" 1]
def bijlage2_hoofdstuk2 (g : Besluitgrondslag) : Option Bestuursrechter :=
  if g.staatIn bijlage2_art2 then some .afdelingBestuursrechtspraak
  else if g.staatIn bijlage2_art3 then some .centraleRaadVanBeroep
  else if g.staatIn bijlage2_art4 then some .collegeBedrijfsleven
  else if g.staatIn bijlage2_art5 then some .gerechtshof
  else none

/-- Art. 8:6 lid 1 en 2: de rechter in eerste aanleg. `anderVoorschrift`: een andere wet wijst een rechter aan.
`voorbehoudenAan`: de hogerberoepsrechter die op grond van art. 8:113 lid 2 bepaalde dat beroep tegen het nieuwe besluit
alleen bij hem kan. -/
@[artikel "8:6" 1, artikel "8:6" 2, artikel "8:113" 2]
def art8_6_bevoegd (g : Besluitgrondslag) (anderVoorschrift voorbehoudenAan : Option Bestuursrechter := none) :
    Bestuursrechter :=
  voorbehoudenAan <|> bijlage2_hoofdstuk2 g <|> anderVoorschrift |>.getD .rechtbank

/-- Een besluit op grond van een regeling die nergens in hoofdstuk 2 staat, gaat naar de rechtbank. -/
example : art8_6_bevoegd { regeling := "Alcoholwet" } = .rechtbank := by
  set_option maxRecDepth 8000 in decide

/-! ## Welke rechtbank (art. 8:7) -/

/-- Het arrondissement van een woonplaats of zetel. -/
abbrev Arrondissement := Rechtbank

/-- De gegevens die de relatieve bevoegdheid bepalen. -/
@[artikel "8:7"]
structure Forumfeiten where
  /-- Lid 1: een bestuursorgaan van een provincie, gemeente of waterschap, of een orgaan dat met toepassing van de Wet
  gemeenschappelijke regelingen is ingesteld. -/
  decentraal : Bool
  /-- Waar het bestuursorgaan zijn zetel heeft. -/
  zetel : Arrondissement
  /-- Waar de indiener woont; `none` als hij geen woonplaats in Nederland heeft. -/
  woonplaats : Option Arrondissement
  deriving DecidableEq, Repr

vereist WetGemeenschappelijkeRegelingen voor Forumfeiten omdat "lid 1: gemeenschappelijke organen en bestuursorganen"

/-- Art. 8:7 lid 1 en 2: bij decentrale organen telt de zetel. Bij andere organen telt de woonplaats van de indiener, en
de zetel alleen als hij geen woonplaats in Nederland heeft. -/
@[artikel "8:7" 1, artikel "8:7" 2]
def art8_7_rechtbank (f : Forumfeiten) : Rechtbank := if f.decentraal then f.zetel else f.woonplaats.getD f.zetel

/-- Art. 8:7 met art. 3–13 Wet op de rechterlijke indeling: de bevoegde rechtbank, van gemeente tot gemeente. `none`: een van de gemeenten komt daar
niet voor. -/
@[artikel "8:7" 1, artikel "8:7" 2]
def art8_7_vanGemeenten (decentraal : Bool) (zetel : Gemeente) (woonplaats : Option Gemeente) : Option Rechtbank :=
  match zetel.arrondissement, woonplaats with
  | some z, none => some (art8_7_rechtbank ⟨decentraal, z, none⟩)
  | some z, some w => w.arrondissement.map fun a => art8_7_rechtbank ⟨decentraal, z, some a⟩
  | none, _ => none

/-- Een inwoner van Nissewaard gaat tegen een besluit van de eigen gemeente en van een minister naar de rechtbank Rotterdam; tegen een besluit van de gemeente
Middelburg naar Zeeland-West-Brabant. -/
example : art8_7_vanGemeenten true ⟨"Nissewaard", .zuidHolland⟩ (some ⟨"Nissewaard", .zuidHolland⟩) = some .rotterdam ∧
    art8_7_vanGemeenten false ⟨"'s-Gravenhage", .zuidHolland⟩ (some ⟨"Nissewaard", .zuidHolland⟩) = some .rotterdam ∧
    art8_7_vanGemeenten true ⟨"Middelburg", .zeeland⟩ (some ⟨"Nissewaard", .zuidHolland⟩) = some .zeelandWestBrabant := by decide +kernel

/-- Bij een gemeente maakt het niet uit waar de indiener woont. -/
theorem art8_7_decentraal (f : Forumfeiten) (h : f.decentraal = true) (w : Option Arrondissement) :
    art8_7_rechtbank { f with woonplaats := w } = f.zetel := by simp [art8_7_rechtbank, h]

/-- De besluiten waarvoor bijlage 2, art. 8 rechtbanken aanwijst. -/
@[artikel "8"]
inductive Bijlage2_Art8 where
  /-- Lid 1: Overgangswet elektriciteitsproductiesector. -/
  | overgangswetElektriciteit
  /-- Lid 2: genoemde afdelingen van de Mijnbouwwet, en art. 26 Wet voorraadvorming aardolieproducten 2012. -/
  | mijnbouwOfVoorraad
  /-- Lid 3: Raad voor rechtsbijstand, gevestigd in dit arrondissement. -/
  | raadVoorRechtsbijstand (vestiging : Arrondissement)
  /-- Lid 4: art. 8:2 lid 2 Algemene douanewet, behalve landbouwrestituties. -/
  | douane
  /-- Lid 5: art. 18 lid 3 Wet strategische diensten. -/
  | strategischeDiensten
  /-- Lid 6 onder a: Kadaster, waar de onroerende zaak geheel of grotendeels ligt. -/
  | kadasterOnroerendeZaak (ligging : Arrondissement)
  /-- Lid 6 onder b: Kadaster, schip of luchtvaartuig: waar de Dienst is gevestigd. -/
  | kadasterSchipOfLuchtvaartuig (vestiging : Arrondissement)
  /-- Lid 7: art. 2.3 Jeugdwet, bij de kinderrechter van het gebied waar de gemeente ligt. -/
  | jeugdhulp (gemeente : Arrondissement)
  /-- Lid 8: Uitvoeringswet EFRO, waar de bevoegde autoriteit zetelt; `none` als die in het buitenland is. -/
  | efro (autoriteit : Option Arrondissement)
  /-- Lid 9: hoofdstuk V, afdeling 2 AWR, van een bestuursorgaan als bedoeld in art. 8:7 lid 2. `inFlevoland`: de
  woonplaats, of anders de zetel, ligt in de provincie Flevoland. -/
  | rijksbelastingen (inFlevoland : Bool)
  /-- Lid 10: art. 2 lid 3 en 15 lid 1 Tijdelijke wet Groningen. -/
  | groningen
  deriving DecidableEq, Repr

vereist AlgemeneWetInzakeRijksbelastingen art "26" voor Bijlage2_Art8
  omdat "lid 9: besluiten van hoofdstuk V, afdeling 2"
vereist WetOpDeRechtsbijstand voor Bijlage2_Art8 omdat "lid 3: de Raad voor rechtsbijstand"

/-- De rechtbanken uit deze lijst "in het ressort waarvan" een plaats ligt. Ressort is hier het gebied van een
gerechtshof, dat meer arrondissementen omvat. -/
def rechtbankenInRessort (lijst : List Rechtbank) (plaats : Arrondissement) : List Rechtbank :=
  lijst.filter fun r => r.ressort == plaats.ressort

/-- Bijlage 2, art. 8: de bevoegde rechtbank of rechtbanken. Bij lid 5 noemt de tekst nog "de rechtbank te Haarlem"; dat
is hier gelezen als de rechtbank Noord-Holland, want Haarlem ligt in dat arrondissement. -/
@[artikel "8" 1, artikel "8" 2, artikel "8" 3, artikel "8" 4, artikel "8" 5, artikel "8" 6, artikel "8" 7,
  artikel "8" 8, artikel "8" 9, artikel "8" 10]
def Bijlage2_Art8.rechtbanken (f : Forumfeiten) : Bijlage2_Art8 → List Rechtbank
  | .overgangswetElektriciteit => [.gelderland]
  | .mijnbouwOfVoorraad =>
    match f.woonplaats with
    | some w => rechtbankenInRessort [.noordNederland, .gelderland, .noordHolland, .denHaag, .zeelandWestBrabant] w
    | none => [f.zetel]
  | .raadVoorRechtsbijstand v => [v]
  | .douane | .strategischeDiensten => [.noordHolland]
  | .kadasterOnroerendeZaak a | .kadasterSchipOfLuchtvaartuig a | .jeugdhulp a => [a]
  | .efro a => a.toList
  | .rijksbelastingen inFlevoland =>
    let plaats := f.woonplaats.getD f.zetel
    if plaats.ressort == .arnhemLeeuwarden then
      (if plaats == .noordNederland || (plaats == .middenNederland && inFlevoland) then [.noordNederland]
       else [.gelderland])
    else rechtbankenInRessort [.noordHolland, .denHaag, .zeelandWestBrabant] plaats
  | .groningen => [.noordNederland]

/-- Bij rijksbelastingen is er altijd precies één rechtbank. -/
theorem bijlage2_art8_lid9_eenRechtbank (f : Forumfeiten) (b : Bool) :
    ((Bijlage2_Art8.rijksbelastingen b).rechtbanken f).length = 1 := by
  obtain ⟨d, z, w⟩ := f
  cases w with
  | none => cases z <;> cases b <;> rfl
  | some w => cases w <;> cases b <;> rfl

/-- Lid 2 verdeelt het ressort Arnhem-Leeuwarden niet, zoals lid 9 wel doet. Voor wie in Overijssel woont, zijn daardoor
twee rechtbanken aangewezen. -/
theorem bijlage2_art8_lid2_tweeRechtbanken (d : Bool) (z : Arrondissement) :
    Bijlage2_Art8.mijnbouwOfVoorraad.rechtbanken ⟨d, z, some .overijssel⟩ = [.noordNederland, .gelderland] := rfl

/-- Hoofdstuk 3 van bijlage 2 (art. 6–8): de rechtbanken die bij uitsluiting bevoegd zijn. -/
@[artikel "8:7" 3]
def bijlage2_hoofdstuk3 (g : Besluitgrondslag) (f : Forumfeiten) (bijzonder : Option Bijlage2_Art8) :
    List Rechtbank :=
  if g.staatIn bijlage2_art6 then [.denHaag]
  else if g.staatIn bijlage2_art7 then [.rotterdam]
  else (bijzonder.map (·.rechtbanken f)).getD []

/-- Art. 8:7: de bevoegde rechtbanken. `g` is bij een besluit over nadeelcompensatie (art. 4:126) de grondslag van het
schadeveroorzakende besluit; lid 3, tweede zin, geeft dan dezelfde rechtbank. -/
@[artikel "8:7" 1, artikel "8:7" 2, artikel "8:7" 3]
def art8_7_bevoegd (g : Besluitgrondslag) (f : Forumfeiten) (bijzonder : Option Bijlage2_Art8 := none) :
    List Rechtbank :=
  match bijlage2_hoofdstuk3 g f bijzonder with
  | [] => [art8_7_rechtbank f]
  | l => l

/-- Art. 8:7 lid 4 en 8:8 lid 5: is het gerechtshof in eerste aanleg bevoegd, dan geldt hetzelfde voor de ressorten. -/
@[artikel "8:7" 4]
def art8_7_lid4_gerechtshof (f : Forumfeiten) : Gerechtshof := (art8_7_rechtbank f).ressort

/-! ## Beroep bij meer dan één rechtbank (art. 8:8 en 8:9) -/

/-- Een beroep tegen hetzelfde besluit, met de rechtbank en de dag van instellen. -/
@[artikel "8:8" 1]
structure ParallelBeroep where
  rechtbank : Rechtbank
  ingesteld : Dag
  deriving DecidableEq, Repr

/-- Gaat beroep `a` voor op `b`: eerder ingesteld, of gelijktijdig en eerder genoemd in art. 1 Wet op de rechterlijke
indeling. -/
def ParallelBeroep.gaatVoor (a b : ParallelBeroep) : Bool :=
  decide (a.ingesteld < b.ingesteld) || (a.ingesteld == b.ingesteld && decide (a.rechtbank.plaats ≤ b.rechtbank.plaats))

/-- Art. 8:8 lid 1: de rechtbank die alle zaken verder behandelt. De andere verwijzen hun zaken met de stukken daarheen
(lid 2). `beroepen` bevat alleen beroepen bij bevoegde rechtbanken. -/
@[artikel "8:8" 1, artikel "8:8" 2, artikel "8:8" 5]
def art8_8_behandelt : List ParallelBeroep → Option Rechtbank
  | [] => none
  | b :: rest => some (rest.foldl (fun x y => if x.gaatVoor y then x else y) b).rechtbank

/-- Op dezelfde dag in Rotterdam en Amsterdam: Amsterdam staat als eerste in de wet. -/
example : art8_8_behandelt [⟨.rotterdam, 100⟩, ⟨.amsterdam, 100⟩] = some .amsterdam ∧
    art8_8_behandelt [⟨.rotterdam, 99⟩, ⟨.amsterdam, 100⟩] = some .rotterdam := by decide

/-- Art. 8:8 lid 3: het bestuursorgaan laat de rechtbanken onverwijld weten dat bij meer rechtbanken beroep loopt. -/
@[artikel "8:8" 3]
def art8_8_lid3_voldaan (rechtbanken : Nat) (onverwijldGemeld : Bool) : Bool :=
  decide (rechtbanken ≤ 1) || onverwijldGemeld

/-- Art. 8:8 lid 4: meer bezwaarschriften die als rechtstreeks beroep worden doorgezonden (art. 7:1a), gaan naar de
rechtbank die als eerste in art. 1 Wet op de rechterlijke indeling staat, dus alsof zij gelijktijdig zijn ingesteld. -/
@[artikel "8:8" 4]
def art8_8_lid4_doorzendenAan (bevoegd : List Rechtbank) : Option Rechtbank :=
  art8_8_behandelt (bevoegd.map fun r => ⟨r, 0⟩)

/-- Wat over de zaak bekend is voor het hoger beroep: hoofdstuk 4 van bijlage 2 (art. 9–12). -/
@[artikel "8:105" 1]
def bijlage2_hoofdstuk4 (g : Besluitgrondslag) : Option Bestuursrechter :=
  if g.staatIn bijlage2_art9 || g.staatIn bijlage2_art10 then some .centraleRaadVanBeroep
  else if g.staatIn bijlage2_art11 then some .collegeBedrijfsleven
  else if g.staatIn bijlage2_art12 then some .gerechtshof
  else none

/-- Art. 8:105: de hogerberoepsrechter: de Afdeling bestuursrechtspraak, tenzij de bijlage of een andere wet anders
bepaalt. Bij een verzoek om schadevergoeding telt de grondslag van het schadeveroorzakende besluit (lid 2). -/
@[artikel "8:105" 1, artikel "8:105" 2]
def art8_105_hogerberoepsrechter (g : Besluitgrondslag) (anderVoorschrift : Option Bestuursrechter := none) :
    Bestuursrechter :=
  bijlage2_hoofdstuk4 g <|> anderVoorschrift |>.getD .afdelingBestuursrechtspraak

/-- Art. 8:9: over een geschil tussen rechtbanken over art. 8:7 oordeelt de hogerberoepsrechter in zulke zaken, voor
zover die een van de drie genoemde colleges is. Voor een gerechtshof geeft art. 8:9 geen regel. -/
@[artikel "8:9"]
def art8_9_beslist (g : Besluitgrondslag) (anderVoorschrift : Option Bestuursrechter := none) :
    Option Bestuursrechter :=
  match art8_105_hogerberoepsrechter g anderVoorschrift with
  | .gerechtshof | .hogeRaad | .rechtbank => none
  | r => some r

/-! ## Een last ter handhaving van een regeling uit de bijlagen (art. 5:20 lid 4 en 5:32 lid 3) -/

/-- Staat deze grondslag in hoofdstuk 2, 3 of 4 van bijlage 2, of in bijlage 3? -/
def inBijlage2Of3 (g : Besluitgrondslag) : Bool :=
  [bijlage2_art2, bijlage2_art3, bijlage2_art4, bijlage2_art5, bijlage2_art6, bijlage2_art7, bijlage2_art9,
    bijlage2_art10, bijlage2_art11, bijlage2_art12, bijlage3_art2].any (g.staatIn ·)

/-- Art. 5:20 lid 4 en 5:32 lid 3: strekt de last tot handhaving van een regeling uit die bijlagen, dan telt hij daar
als een besluit op grond van die regeling. Zo volgen rechter en griffierecht de gehandhaafde regeling en niet de wet die
de bevoegdheid tot bestuursdwang geeft. `bijzonder`: de gehandhaafde regeling staat in art. 8 van bijlage 2. -/
@[artikel "5:20" 4, artikel "5:32" 3]
def lastGrondslag (eigen gehandhaafd : Besluitgrondslag) (bijzonder : Bool := false) : Besluitgrondslag :=
  if inBijlage2Of3 gehandhaafd || bijzonder then gehandhaafd else eigen

/-- Is de gehandhaafde regeling genoemd, dan is de rechter dezelfde als bij een besluit op grond van die regeling. -/
theorem lastGrondslag_zelfdeRechter (e g : Besluitgrondslag) (h : inBijlage2Of3 g = true) :
    art8_6_bevoegd (lastGrondslag e g) = art8_6_bevoegd g ∧
      art8_105_hogerberoepsrechter (lastGrondslag e g) = art8_105_hogerberoepsrechter g := by
  simp [lastGrondslag, h]

end Wetgeving.Awb
