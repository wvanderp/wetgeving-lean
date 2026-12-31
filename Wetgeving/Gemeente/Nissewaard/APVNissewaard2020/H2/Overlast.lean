import Basis.Verwijzing
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.Aanwijzing
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.Beperkingengebied
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.Lokaal
import Wetgeving.Gemeente.Nissewaard.AanplakbordenNissewaard.H01.Aanwijzing
import Wetgeving.Rijk.Alcoholwet.H01.Vergunning
import Wetgeving.Gemeente.Nissewaard.DrankgebruikNissewaard.H01.Aanwijzing
import Wetgeving.Rijk.Gemeentewet.H11.Burgemeester
import Wetgeving.Rijk.Opiumwet.H01.Sluiting
import Wetgeving.Rijk.Wegenverkeerswet1994.H02.Verkeersgedrag
import Wetgeving.Rijk.WetWapensEnMunitie.H06.Verboden
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek3.Overtredingen
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Opsporingsambtenaren
import Wetgeving.Gemeente.Nissewaard.WinkeltijdenNissewaard.H01.Sluitingstijd

/-!
# Hoofdstuk 2, afdeling 8 — maatregelen tegen overlast en baldadigheid (2:41–2:53)

Brontekst: `bron/tekst/H2.md`. Art. 2:41a is vervallen.

Per artikel staan de feiten in een structuur en beslist een functie `…_overtreding` of
`…_verboden`. Wat een andere regeling of een besluit bepaalt, rekent die regeling uit: de sluiting
(Gemeentewet en Opiumwet), de aanplakborden (aanwijzingsbesluit van 2018), de winkeltijden, de
strafbepalingen, de Alcoholwet, de gebieden met een drankverbod (aanwijzingsbesluit van 2022) en de Wet
wapens en munitie. Voor 2:48a en 2:52 is geen aanwijzingsbesluit gevonden; de besluiten zijn daar
invoer.

Open normen ("hinder", "redelijk doel", "in de nabijheid", "kennelijk") blijven feiten van de zaak.
-/

namespace Wetgeving.APVNissewaard2020.H2

open Wetgeving
open H5 (Aanwijzingsbesluit Locatie)

/-- Een dagelijks tijdvak: vanaf de eerste tot (niet met) de tweede minuut na middernacht. -/
abbrev Tijdvak := Nat × Nat

def Tijdvak.bevat (t : Tijdvak) (minuut : Nat) : Bool :=
  decide (t.1 ≤ minuut) && decide (minuut < t.2)

/-- Een fiets (Wvw-kenmerken; geen van de regelingen omschrijft het woord) of een bromfiets (1:1). -/
def fietsOfBromfiets (v : H1.Vervoermiddel) : Bool :=
  v.rvv.wvw.fiets || decide (H1.art1_1_bromfiets v)

/-! ## 2:41 Betreden gesloten woning of lokaal -/

/-- Het erf dat bij een pand hoort. -/
def erfVan : Opiumwet.Pand → Opiumwet.Pand
  | .woning => .erfBijWoning
  | .lokaal p => .erfBijLokaal p
  | erf => erf

/-- Wie een gesloten pand betreedt, betreedt het pand zelf of het erf dat erbij hoort. -/
def hoortBij (gesloten betreden : Opiumwet.Pand) : Bool :=
  betreden == gesloten || betreden == erfVan gesloten

/-- De feiten bij 2:41. De besluiten gaan over het pand waar het om gaat. -/
@[artikel "2:41"]
structure Art2_41_Situatie where
  /-- Wat iemand betreedt. -/
  betreedt : Opiumwet.Pand
  dag : Dag
  sluiting174a : Option Gemeentewet.Art174a_Besluit := none
  sluiting13b : Option Opiumwet.Sluitingsbesluit := none
  /-- Lid 3 (open norm): de aanwezigheid is wegens dringende reden noodzakelijk. -/
  dringendNoodzakelijk : Bool := false
  deriving DecidableEq, Repr

/-- Het object van art. 174a Gemeentewet omvat dit pand: een woning, een niet voor publiek
toegankelijk lokaal of het erf daarbij. -/
def omvat174a : Gemeentewet.Art174a_Object → Opiumwet.Pand → Bool
  | .woning, p => hoortBij .woning p
  | .nietPubliekToegankelijkLokaal, p => hoortBij (.lokaal false) p
  | .erfBijWoningOfLokaal, p => p == .erfBijWoning || p == .erfBijLokaal false

/-- APV 2:41 lid 1: het besluit van art. 174a Gemeentewet geldt op die dag voor dit pand. -/
@[artikel "2:41" 1]
def art2_41_lid1_gesloten (s : Art2_41_Situatie) : Bool :=
  s.sluiting174a.any fun b => b.geslotenOp s.dag && omvat174a b.object s.betreedt

/-- APV 2:41 lid 2: hetzelfde voor een besluit krachtens art. 13b Opiumwet. -/
@[artikel "2:41" 2]
def art2_41_lid2_gesloten (s : Art2_41_Situatie) : Bool :=
  s.sluiting13b.any fun b => b.geslotenOp s.dag && hoortBij b.feiten.pand s.betreedt

/-- APV 2:41 leden 1–3. -/
@[artikel "2:41"]
def art2_41_overtreding (s : Art2_41_Situatie) : Bool :=
  (art2_41_lid1_gesloten s || art2_41_lid2_gesloten s) && !s.dringendNoodzakelijk

/-- Na afloop van de sluitingsduur (art. 174a lid 3 Gemeentewet) is betreden niet meer verboden. -/
theorem art2_41_lid1_naAfloop (s : Art2_41_Situatie) (b : Gemeentewet.Art174a_Besluit)
    (hb : s.sluiting174a = some b) (h13b : s.sluiting13b = none) (h : b.tot ≤ s.dag) :
    art2_41_overtreding s = false := by
  have : ¬ s.dag < b.tot := Nat.not_lt.mpr h
  simp [art2_41_overtreding, art2_41_lid1_gesloten, art2_41_lid2_gesloten, hb, h13b,
    Gemeentewet.Art174a_Besluit.geslotenOp, this]

/-- Een voor publiek toegankelijk lokaal valt nooit onder lid 1, alleen onder lid 2. -/
theorem art2_41_lid1_nietPubliek (s : Art2_41_Situatie) (h : s.betreedt = .lokaal true) :
    art2_41_lid1_gesloten s = false := by
  unfold art2_41_lid1_gesloten
  cases s.sluiting174a with
  | none => rfl
  | some b => cases ho : b.object <;> simp [ho, h, omvat174a, hoortBij, erfVan]

/-- Een café is op grond van art. 13b Opiumwet gesloten van dag 100 tot dag 190. -/
def voorbeeldSluiting13b : Opiumwet.Sluitingsbesluit :=
  { feiten := { pand := .lokaal true, middelen := [({ middel := Opiumwet.hennep }, .verkocht)] }
    vanaf := 100, tot := some 190 }

/-- Het café en zijn erf mag men niet betreden, de woning ernaast wel. Na afloop vervalt het
verbod. -/
example :
    let s : Art2_41_Situatie :=
      { betreedt := .lokaal true, dag := 120, sluiting13b := some voorbeeldSluiting13b }
    art2_41_overtreding s = true ∧
    art2_41_overtreding { s with betreedt := .erfBijLokaal true } = true ∧
    art2_41_overtreding { s with betreedt := .woning } = false ∧
    art2_41_overtreding { s with dag := 190 } = false ∧
    art2_41_overtreding { s with dringendNoodzakelijk := true } = false := by decide

/-! ## 2:42 Plakken en kladden -/

/-- Waarop iemand krast, kladt of plakt. -/
inductive Plakplaats where
  /-- De openbare plaats zelf. -/
  | openbarePlaats
  /-- Een deel van een zaak, al dan niet zichtbaar vanaf de openbare plaats. -/
  | deelVanZaak (zichtbaar : Bool)
  deriving DecidableEq, Repr

/-- De handelingen van lid 1 en lid 2. Doen aanplakken of doen aanbrengen staat gelijk aan zelf
doen. -/
inductive Plakhandeling where
  | bekrassen
  | bekladden
  /-- Lid 2 a: een aanplakbiljet of ander geschrift, afbeelding of aanduiding. -/
  | geschriftAanbrengen
  /-- Lid 2 b: met kalk, teer of een kleur- of verfstof. -/
  | verfAanbrengen
  deriving DecidableEq, Repr

/-- Toestemming van iemand, met zijn recht op de zaak. -/
structure Plaktoestemming where
  recht : Option BurgerlijkWetboek.Recht
  schriftelijk : Bool := true
  deriving DecidableEq, Repr

/-- De feiten bij 2:42 leden 1–3. -/
@[artikel "2:42"]
structure Art2_42_Situatie where
  plaats : H1.Plaats
  waarop : Plakplaats
  /-- De kenmerken van de zaak voor art. 3:3 BW; bij de openbare plaats zelf de grond. -/
  zaak : BurgerlijkWetboek.Object
  handeling : Plakhandeling
  toestemmingen : List Plaktoestemming := []
  /-- Lid 3: er wordt gehandeld krachtens wettelijk voorschrift. De APV noemt geen regeling; elk
  voorschrift telt, dus dit is een feit van de zaak. -/
  wettelijkVoorschrift : Bool := false
  deriving DecidableEq, Repr

/-- APV 2:42 lid 1 en 2: de openbare plaats (1:1), of een vanaf die plaats zichtbaar deel van een
onroerende zaak (art. 3:3 BW). -/
def Art2_42_Situatie.bereik (s : Art2_42_Situatie) : Bool :=
  decide (H1.art1_1_openbarePlaats s.plaats) &&
    match s.waarop with
    | .openbarePlaats => true
    | .deelVanZaak zichtbaar => zichtbaar && BurgerlijkWetboek.art3_3_onroerend s.zaak

/-- APV 2:42 lid 1: bekrassen of bekladden, zonder uitzondering voor toestemming. -/
@[artikel "2:42" 1]
def art2_42_lid1_verboden (s : Art2_42_Situatie) : Bool :=
  s.bereik && (s.handeling == .bekrassen || s.handeling == .bekladden)

/-- APV 2:42 lid 2: schriftelijke toestemming van een rechthebbende (1:1). -/
@[artikel "2:42" 2]
def art2_42_lid2_toestemming (s : Art2_42_Situatie) : Bool :=
  s.toestemmingen.any fun t => t.schriftelijk && rechthebbendeOp t.recht s.zaak

/-- APV 2:42 leden 2 en 3. -/
@[artikel "2:42" 2]
def art2_42_lid2_verboden (s : Art2_42_Situatie) : Bool :=
  s.bereik && (s.handeling == .geschriftAanbrengen || s.handeling == .verfAanbrengen) &&
    !art2_42_lid2_toestemming s && !s.wettelijkVoorschrift

/-- APV 2:42 leden 1–3. -/
@[artikel "2:42"]
def art2_42_verboden (s : Art2_42_Situatie) : Bool :=
  art2_42_lid1_verboden s || art2_42_lid2_verboden s

/-- Een poster op een gevel aan de straat, zonder toestemming. -/
def voorbeeldPoster : Art2_42_Situatie :=
  { plaats := H1.voorbeeldPlantsoen, waarop := .deelVanZaak true
    zaak := BurgerlijkWetboek.voorbeeldWoning, handeling := .geschriftAanbrengen }

/-- De huurder kan toestemming geven, de hypotheekhouder niet, en mondeling is niet genoeg. Een losse
kraam is roerend en valt buiten het artikel. -/
example :
    let met (t : Plaktoestemming) := { voorbeeldPoster with toestemmingen := [t] }
    art2_42_verboden voorbeeldPoster = true ∧
    art2_42_verboden (met ⟨some .huur, true⟩) = false ∧
    art2_42_verboden (met ⟨some .hypotheek, true⟩) = true ∧
    art2_42_verboden (met ⟨some .huur, false⟩) = true ∧
    art2_42_verboden { voorbeeldPoster with zaak := BurgerlijkWetboek.voorbeeldKraam } = false := by
  decide

/-- **Een muurschildering mag met een briefje van de huurder, en anders niet** (lid 2 onder b). Bekladden valt onder lid 1, niet onder lid 2. -/
theorem art2_42_lid2_muurschildering :
    let verf := { voorbeeldPoster with handeling := .verfAanbrengen }
    art2_42_lid2_verboden verf = true ∧ art2_42_lid2_verboden { verf with toestemmingen := [⟨some .huur, true⟩] } = false ∧
    art2_42_lid2_verboden { verf with wettelijkVoorschrift := true } = false ∧
    art2_42_lid2_verboden { voorbeeldPoster with handeling := .bekladden } = false := by
  decide

/-- Toestemming helpt niet tegen lid 1: naar de letter mag ook de eigenaar zijn eigen gevel niet
bekladden. -/
theorem art2_42_lid1_ookMetToestemming (s : Art2_42_Situatie) (ts : List Plaktoestemming) :
    art2_42_lid1_verboden { s with toestemmingen := ts } = art2_42_lid1_verboden s := rfl

/-- APV 2:42 lid 4: de houder van de toestemming en de vordering die hij krijgt. -/
@[artikel "2:42" 4]
structure Art2_42_Vordering where
  /-- Functie van degene die vordert (art. 141 Sv). -/
  functie : WetboekVanStrafvordering.Art141_Functie
  /-- Aanstelling als buitengewoon opsporingsambtenaar (art. 142 Sv), voor dit feit. -/
  boa : Option (WetboekVanStrafvordering.Boa Unit) := none
  /-- De houder geeft de toestemming op de eerste vordering terstond ter inzage. -/
  terstondTerInzage : Bool

/-- APV 2:42 lid 4: niet nagekomen. Alleen een opsporingsambtenaar kan vorderen. -/
@[artikel "2:42" 4]
def art2_42_lid4_overtreding (v : Art2_42_Vordering) : Bool :=
  (WetboekVanStrafvordering.art141_opsporingsambtenaar v.functie ||
    v.boa.any (WetboekVanStrafvordering.art142_opsporingsbevoegd · ())) && !v.terstondTerInzage

/-- Een agent mag vorderen, administratief politiepersoneel niet. -/
example :
    art2_42_lid4_overtreding ⟨.officierVanJustitie, none, false⟩ = true ∧
    art2_42_lid4_overtreding ⟨.politie (.politie .technischAdministratiefAnders), none, false⟩ = false ∧
    art2_42_lid4_overtreding ⟨.geen, some ⟨some .akte, fun _ => true, true⟩, false⟩ = true := by
  decide

/-- Iemand brengt iets aan op een aanplakbord. -/
structure Bordgebruik where
  bord : AanplakbordenNissewaard.Bord
  dag : Datum
  /-- Waar de uiting over gaat (1:1, handelsreclame). -/
  onderwerp : H1.Onderwerp
  /-- 1:1 (open norm): er wordt kennelijk een commercieel belang beoogd. -/
  kennelijkCommercieel : Bool := false
  deriving DecidableEq, Repr

/-- APV 2:42 lid 5: het college wees dit bord aan (Aanwijzingsbesluit van 2018). -/
@[artikel "2:42" 5]
def art2_42_lid5_aangewezen (g : Bordgebruik) : Bool :=
  AanplakbordenNissewaard.art1_art2_aangewezen g.bord g.dag

/-- APV 2:42 lid 6: handelsreclame (1:1) op een aangewezen aanplakbord. Wat op een bord hangt, is een
openbare aanprijzing. -/
@[artikel "2:42" 6]
def art2_42_lid6_verboden (g : Bordgebruik) : Bool :=
  art2_42_lid5_aangewezen g &&
    decide (H1.art1_1_handelsreclame ⟨true, g.onderwerp, g.kennelijkCommercieel = true⟩)

/-- Een verkiezingsaffiche mag op een aangewezen bord, reclame voor een uitverkoop niet. Buiten de
verkiezingen is het bord in Zuidland niet aangewezen en geldt lid 6 daar niet; lid 2 geldt dan
wel. -/
example :
    let l := AanplakbordenNissewaard.Locatie.mk .zuidlandSimonshaven .zuidland "Ring"
      "aan de waterkant tegenover het restaurant"
    art2_42_lid6_verboden ⟨⟨l, true⟩, voorbeelddag, .goederen, true⟩ = true ∧
    art2_42_lid6_verboden ⟨⟨l, true⟩, voorbeelddag, .anders, true⟩ = false ∧
    art2_42_lid6_verboden ⟨⟨l, false⟩, voorbeelddag, .goederen, true⟩ = false := by decide

/-- Een nadere regel van het college. -/
@[artikel "2:42"]
structure Art2_42_NadereRegel where
  /-- Zij gaat over het aanbrengen van meningsuitingen en bekendmakingen. -/
  overAanbrengen : Bool
  betreftInhoud : Bool
  deriving DecidableEq, Repr

/-- APV 2:42 lid 7: nadere regels mogen niet over de inhoud gaan. -/
@[artikel "2:42" 7]
def art2_42_lid7_toegestaan (r : Art2_42_NadereRegel) : Bool := r.overAanbrengen && !r.betreftInhoud

/-- De nadere regel in art. 3 van het Aanwijzingsbesluit (niet over andere uitingen heen plakken)
blijft binnen lid 7. -/
theorem art2_42_lid7_aanwijzingsbesluit :
    art2_42_lid7_toegestaan ⟨true, AanplakbordenNissewaard.art3_betreftInhoud⟩ = true := rfl

/-- APV 2:42 lid 7 met art. 7 Grondwet: een nadere regel die lid 7 toelaat, is inhoudsneutraal.
Als voorafgaande eis verbiedt art. 7 (leden 2 en 3) haar dus niet voor andere middelen dan de
drukpers, en voor drukwerk is zij een toegestane verspreidingsregel zolang zij het aanbrengen
niet geheel onmogelijk maakt (art. 7 lid 1 en de rechtspraak over het verspreidingsrecht). -/
theorem art2_42_lid7_grondwet7 (r : Art2_42_NadereRegel) (h : art2_42_lid7_toegestaan r = true)
    (u : Grondwet.Art7_Uiting) (hu : u.middel ≠ .drukpers) :
    Grondwet.art7_voorafgaandeEisVerboden u ⟨r.betreftInhoud⟩ = false ∧
      ∀ onmogelijk, Grondwet.art7_lid1_verspreidingsregelToegestaan
        r.betreftInhoud onmogelijk = !onmogelijk := by
  have hb : r.betreftInhoud = false := by simp [art2_42_lid7_toegestaan] at h; exact h.2
  rw [hb]
  exact ⟨Grondwet.art7_lid3_inhoudsneutraal u hu,
    fun _ => by simp [Grondwet.art7_lid1_verspreidingsregelToegestaan]⟩

/-! ## 2:43 Vervoer plakgereedschap -/

/-- De materialen en gereedschappen van lid 1. "Erfgereedschap" is de tekst van de bron. -/
inductive Plakmateriaal where
  | aanplakbiljet | aanplakdoek | kalk | teer | kleurOfVerfstof | erfgereedschap
  | anders
  deriving DecidableEq, Repr

/-- De feiten bij 2:43: iemand vervoert iets of heeft het bij zich. -/
@[artikel "2:43"]
structure Art2_43_Situatie where
  plaats : H1.Plaats
  materiaal : Plakmateriaal
  /-- De handeling waarvoor het is gebruikt. Of 2:42 haar verbiedt, volgt uit 2:42. -/
  gebruiktVoor : Option Art2_42_Situatie := none
  /-- De handeling waarvoor het is bestemd. -/
  bestemdVoor : Option Art2_42_Situatie := none
  deriving DecidableEq, Repr

/-- APV 2:43 lid 2, letterlijk: de uitzondering geldt al als het materiaal niet is gebruikt **of** niet
is bestemd voor een handeling die 2:42 verbiedt. -/
@[artikel "2:43" 2]
def art2_43_lid2_uitgezonderd (s : Art2_43_Situatie) : Bool :=
  !s.gebruiktVoor.any art2_42_verboden || !s.bestemdVoor.any art2_42_verboden

/-- APV 2:43: op een openbare plaats of openbaar water (1:1). -/
@[artikel "2:43"]
def art2_43_overtreding (s : Art2_43_Situatie) : Bool :=
  (decide (H1.art1_1_openbarePlaats s.plaats) || decide (H1.art1_1_openbaarWater s.plaats)) &&
    s.materiaal != .anders && !art2_43_lid2_uitgezonderd s

/-- **Bevinding.** Wie met verf op weg is om te kladden, maar nog niets deed, valt door het woord "of"
buiten het verbod. -/
theorem art2_43_nogNietGebruikt (s : Art2_43_Situatie) (h : s.gebruiktVoor = none) :
    art2_43_overtreding s = false := by
  simp [art2_43_overtreding, art2_43_lid2_uitgezonderd, h]

/-- **Andersom net zo**: wie al heeft geplakt maar met de rest niets meer van plan is, valt door "of" ook buiten het verbod. -/
theorem art2_43_nietsMeerVanPlan (s : Art2_43_Situatie) (h : s.bestemdVoor = none) :
    art2_43_overtreding s = false := by
  simp [art2_43_overtreding, art2_43_lid2_uitgezonderd, h]

/-- Lijm en posters voor wildplakken, na een eerste poster en met meer op komst. Met toestemming voor
de volgende poster is het verbod weg. -/
example :
    let s : Art2_43_Situatie :=
      { plaats := H1.voorbeeldPlantsoen, materiaal := .aanplakbiljet
        gebruiktVoor := some voorbeeldPoster, bestemdVoor := some voorbeeldPoster }
    art2_43_overtreding s = true ∧
    art2_43_overtreding { s with
      bestemdVoor := some { voorbeeldPoster with toestemmingen := [⟨some .eigendom, true⟩] } } = false := by
  decide

/-! ## 2:44 Vervoer inbrekerswerktuigen -/

/-- De doelen van lid 2. -/
inductive Inbraakdoel where
  | onrechtmatigToegang
  | sluitingOpenenOfVerbreken
  | diefstalMetBraak
  | sporenVoorkomen
  deriving DecidableEq, Repr

/-- De feiten bij 2:44. -/
@[artikel "2:44"]
structure Art2_44_Situatie where
  plaats : H1.Plaats
  /-- Het is een inbrekerswerktuig (de APV omschrijft dat niet). -/
  inbrekerswerktuig : Bool := true
  gebruiktVoor : Option Inbraakdoel := none
  bestemdVoor : Option Inbraakdoel := none
  deriving DecidableEq, Repr

/-- APV 2:44, met de uitzondering letterlijk ("niet zijn gebruikt of niet zijn bestemd"). -/
@[artikel "2:44"]
def art2_44_overtreding (s : Art2_44_Situatie) : Bool :=
  decide (H1.art1_1_openbarePlaats s.plaats) && s.inbrekerswerktuig &&
    !(s.gebruiktVoor.isNone || s.bestemdVoor.isNone)

/-- **Bevinding.** Een koevoet die voor inbraak is bestemd maar nog niet is gebruikt, valt naar de
letter buiten het verbod. -/
example :
    let s : Art2_44_Situatie :=
      { plaats := H1.voorbeeldPlantsoen, bestemdVoor := some .diefstalMetBraak }
    art2_44_overtreding s = false ∧
    art2_44_overtreding { s with gebruiktVoor := some .sluitingOpenenOfVerbreken } = true := by decide

/-! ## 2:44a Vervoer geprepareerde voorwerpen -/

/-- Een winkel in de nabijheid, met de openingstijd die de winkelier kiest. -/
structure NabijeWinkel where
  winkel : WinkeltijdenNissewaard.Winkel Unit
  opening : Tijdvak

/-- De winkel is open: binnen de eigen openingstijd, voor zover zij dan volgens de Winkeltijdenwet en
de Verordening Winkeltijden open mag zijn. -/
def NabijeWinkel.open? (w : NabijeWinkel) (d : Dag) (minuut : Nat) : Bool :=
  w.opening.bevat minuut && !WinkeltijdenNissewaard.winkelGesloten w.winkel d minuut

/-- De feiten bij 2:44a. -/
@[artikel "2:44a"]
structure Art2_44a_Situatie where
  plaats : H1.Plaats
  dag : Dag
  minuut : Nat
  /-- De winkels "in de nabijheid" (open norm). -/
  winkels : List NabijeWinkel
  /-- Een tas of ander voorwerp, uitgerust om winkeldiefstal te vergemakkelijken. -/
  geprepareerd : Bool := true
  /-- Lid 2 (open norm): redelijkerwijs is aan te nemen dat het niet voor winkeldiefstal is
  bestemd. -/
  redelijkerwijsAndereBestemming : Bool := false

/-- APV 2:44a. -/
@[artikel "2:44a"]
def art2_44a_overtreding (s : Art2_44a_Situatie) : Bool :=
  decide (H1.art1_1_openbarePlaats s.plaats) && s.winkels.any (·.open? s.dag s.minuut) &&
    s.geprepareerd && !s.redelijkerwijsAndereBestemming

/-- Een winkel die tot 23.00 uur open wil zijn. Op vrijdag 9 februari 2024 geldt het verbod om 21.00
uur wel, om 22.30 uur niet: dan moet een gewone winkel dicht zijn. -/
example :
    let s (m : Nat) : Art2_44a_Situatie :=
      { plaats := H1.voorbeeldPlantsoen, dag := voorbeelddag.nr, minuut := m
        winkels := [⟨WinkeltijdenNissewaard.gewoneWinkel, (9 * 60, 23 * 60)⟩] }
    art2_44a_overtreding (s (21 * 60)) = true ∧ art2_44a_overtreding (s (22 * 60 + 30)) = false := by
  decide +kernel

/-! ## 2:45 Betreden van plantsoenen -/

/-- De terreinen van lid 1. -/
inductive Groen where
  | park | wandelplaats | plantsoen | groenstrook | grasperk
  | anders
  deriving DecidableEq, Repr

/-- Voor wie werkzaamheden worden verricht. -/
inductive Opdrachtgever where
  | bestuursorgaan | openbaarLichaam | ander
  deriving DecidableEq, Repr

/-- De feiten bij 2:45. -/
@[artikel "2:45"]
structure Art2_45_Situatie where
  terrein : Groen
  onderhoudDoorGemeente : Bool
  /-- Op een weg of pad dat in het terrein ligt. -/
  opWegOfPad : Bool
  dag : Datum
  ontheffing : Option Looptijd := none
  /-- Lid 2: er worden werkzaamheden verricht in opdracht van … -/
  werkVoor : Option Opdrachtgever := none
  deriving DecidableEq, Repr

/-- APV 2:45. "Of buiten de daarin gelegen wegen of paden" lezen we als beperking van het verbod: op de
paden mag men lopen. -/
@[artikel "2:45"]
def art2_45_overtreding (s : Art2_45_Situatie) : Bool :=
  s.terrein != .anders && s.onderhoudDoorGemeente && !s.opWegOfPad &&
    !s.ontheffing.any (·.geldtOp s.dag) &&
    !(s.werkVoor == some .bestuursorgaan || s.werkVoor == some .openbaarLichaam)

example :
    let s : Art2_45_Situatie := ⟨.plantsoen, true, false, voorbeelddag, none, none⟩
    art2_45_overtreding s = true ∧
    art2_45_overtreding { s with opWegOfPad := true } = false ∧
    art2_45_overtreding { s with werkVoor := some .openbaarLichaam } = false ∧
    art2_45_overtreding { s with werkVoor := some .ander } = true := by decide

/-! ## 2:46 Rijden over bermen -/

/-- De feiten bij 2:46. -/
@[artikel "2:46"]
structure Art2_46_Situatie where
  voertuig : H1.Vervoermiddel
  rubberbanden : Bool
  /-- Waar wordt gereden. Een glooiing telt als berm of zijkant als zij tot de weg behoort. -/
  plaats : H1.Plaats
  /-- Open norm: de omstandigheden vereisen het redelijkerwijs. -/
  redelijkerwijsVereist : Bool := false
  /-- Lid 2: de activiteit bij een weg of waterstaatswerk, volgens de regelingen die daarover
  gaan. -/
  activiteit : Beperkingengebiedactiviteit := {}
  deriving DecidableEq, Repr

/-- APV 2:46: een voertuig (1:1) zonder rubberbanden op de berm, glooiing of zijkant van een weg
(1:1). -/
@[artikel "2:46"]
def art2_46_overtreding (s : Art2_46_Situatie) : Bool :=
  decide (H1.art1_1_voertuig s.voertuig) && !s.rubberbanden &&
    decide (H1.art1_1_weg s.plaats) && s.plaats.wegvak.onderdeel == some .bermOfZijkant &&
    !s.redelijkerwijsVereist && !s.activiteit.regelsGesteld

/-- Een voertuig op rupsbanden in de berm: verboden langs een gemeentelijke weg. Bij een provinciale
weg regelt de omgevingsverordening het. Op de rijbaan geldt 2:46 niet. -/
example :
    let s : Art2_46_Situatie :=
      { voertuig := { rvv := RVV1990.voorbeeldAuto }, rubberbanden := false
        plaats := { wegvak := { onderdeel := some .bermOfZijkant, openVoorOpenbaarVerkeer := true } } }
    art2_46_overtreding s = true ∧
    art2_46_overtreding { s with activiteit := Beperkingengebiedactiviteit.voorbeeldProvincialeBerm }
      = false ∧
    art2_46_overtreding { s with
      plaats := { wegvak := { onderdeel := some .wegOfPad, openVoorOpenbaarVerkeer := true } } }
      = false := by decide

/-- **Langs een waterschapsweg geldt het bermverbod van de APV sinds 10 augustus 2026 niet meer.** Het waterschap beschermt zijn wegen nu met een eigen
zorgplicht (art. 1.8 Waterschapsverordening), en dan wijkt 2:46. Voor rijden over de berm heeft het waterschap verder geen regel. -/
theorem art2_46_waterschapsweg (s : Art2_46_Situatie) (w : Bool) :
    art2_46_overtreding { s with activiteit := { waterschapsweg := some ⟨true, .andere, w⟩ } } = false ∧
      WaterschapsverordeningHollandseDelta.art5_49_inhoudelijkeRegels ⟨true, .andere, w⟩ = false := by
  have : ({ waterschapsweg := some ⟨true, .andere, w⟩ } : Beperkingengebiedactiviteit).regelsGesteld = true := by cases w <;> decide
  exact ⟨by simp [art2_46_overtreding, this], by cases w <;> decide⟩

/-! ## 2:47 Hinderlijk gedrag op openbare plaatsen -/

/-- Lid 1 a: waarop iemand klimt of zich bevindt. -/
inductive Klimobject where
  | beeld | monument | overkapping | constructie | toiletgelegenheid
  | voertuig (v : H1.Vervoermiddel)
  | hekOmheiningOfAfsluiting
  | verkeersmeubilair
  /-- Straatmeubilair, dat voor dit gebruik bestemd kan zijn (een bank). -/
  | straatmeubilair (daarvoorBestemd : Bool)
  | anders
  deriving DecidableEq, Repr

/-- Het object valt onder lid 1 a; een voertuig alleen volgens 1:1. -/
def Klimobject.genoemd : Klimobject → Bool
  | .voertuig v => decide (H1.art1_1_voertuig v)
  | .straatmeubilair daarvoorBestemd => !daarvoorBestemd
  | .anders => false
  | _ => true

/-- Lid 1 c: wat als slaapplaats wordt gebruikt. -/
inductive Slaapplaats where
  | voertuig (v : H1.Vervoermiddel)
  | vaartuig | woonwagen | tent
  | andereBeschutting
  /-- In de open lucht, zonder beschutting. -/
  | zonderBeschutting
  deriving DecidableEq, Repr

/-- De slaapplaats valt onder lid 1 c; een voertuig alleen volgens 1:1. Slapen op een bank valt erbuiten. -/
def Slaapplaats.genoemd : Slaapplaats → Bool
  | .voertuig v => decide (H1.art1_1_voertuig v)
  | .zonderBeschutting => false
  | _ => true

/-- De feiten bij 2:47. De velden vanaf `baldadigheid` zijn de feiten van de strafbepalingen die lid 2
noemt. -/
@[artikel "2:47"]
structure Art2_47_Situatie where
  plaats : H1.Plaats
  /-- Lid 1 a. -/
  klimtOfBevindtZichOp : Option Klimobject := none
  /-- Lid 1 b (open norm): zich zo ophouden dat anderen onnodig overlast of hinder hebben. -/
  onnodigeHinder : Bool := false
  /-- Lid 1 c: waarin hij slaapt of overnacht, of waarin hij daartoe gelegenheid biedt. -/
  slaapplaats : Option Slaapplaats := none
  /-- Lid 1 c, eerste streepje: tussen zonsondergang en zonsopgang (een feit; de tijden staan niet in de APV). -/
  nacht : Bool := false
  /-- Lid 1 c onder 1° (open norm): overlast of hinder voor de omgeving. -/
  overlastOmgeving : Bool := false
  /-- Lid 1 c onder 2° (open norm): er is of dreigt gevaar voor de omgeving. -/
  gevaarOmgeving : Bool := false
  /-- Lid 1 c onder 3° (open norm): het woon- of leefklimaat wordt aangetast. -/
  leefklimaatAangetast : Bool := false
  /-- Art. 424 Sr: baldadigheid tegen personen of goederen. -/
  baldadigheid : Bool := false
  /-- Art. 424 Sr: daardoor kan gevaar of nadeel ontstaan. -/
  gevaarOfNadeel : Bool := false
  /-- Art. 426bis Sr: wederrechtelijk een ander belemmeren of lastigvallen. -/
  wederrechtelijk : Bool := false
  belemmertBeweging : Bool := false
  metAnderen : Bool := false
  blijftOpdringen : Bool := false
  blijftHinderlijkVolgen : Bool := false
  /-- Art. 431 Sr. -/
  burengerucht : WetboekVanStrafrecht.Art431_Feiten := ⟨false, false⟩
  /-- Art. 5 Wvw 1994: gevaar op de weg en hinder voor het verkeer. -/
  wegGevaar : Wegenverkeerswet1994.Art5_Mate := .geen
  wegHinder : Wegenverkeerswet1994.Art5_Mate := .geen
  deriving DecidableEq, Repr

/-- De feiten voor art. 424 Sr. Een openbare plaats is een voor het publiek toegankelijke plaats. -/
def Art2_47_Situatie.sr424 (s : Art2_47_Situatie) : WetboekVanStrafrecht.Art424_Feiten :=
  { openbareWegOfPubliekePlaats :=
      decide (H1.art1_1_openbarePlaats s.plaats) || decide (H1.art1_1_weg s.plaats)
    baldadigheid := s.baldadigheid, gevaarOfNadeelMogelijk := s.gevaarOfNadeel }

/-- De feiten voor art. 426bis Sr. "Openbare weg" lezen we als de weg van de Wvw 1994. -/
def Art2_47_Situatie.sr426bis (s : Art2_47_Situatie) : WetboekVanStrafrecht.Art426bis_Feiten :=
  { opOpenbareWeg := decide (H1.art1_1_weg s.plaats), wederrechtelijk := s.wederrechtelijk
    belemmertBeweging := s.belemmertBeweging, metAnderen := s.metAnderen
    blijftOpdringen := s.blijftOpdringen, blijftHinderlijkVolgen := s.blijftHinderlijkVolgen }

/-- APV 2:47 lid 2: art. 424, 426bis of 431 Sr of art. 5 Wvw 1994 voorziet in de situatie. -/
@[artikel "2:47" 2]
def art2_47_lid2_voorzien (s : Art2_47_Situatie) : Bool :=
  WetboekVanStrafrecht.art424_lid1_vervuld s.sr424 ||
    WetboekVanStrafrecht.art426bis_vervuld s.sr426bis ||
    WetboekVanStrafrecht.art431_vervuld s.burengerucht ||
    Wegenverkeerswet1994.art5_verboden
      { plaats := s.plaats.wegvak, gevaar := s.wegGevaar, hinderVoorHetVerkeer := s.wegHinder }

/-- APV 2:47 lid 1 onder a. -/
@[artikel "2:47" 1]
def art2_47_lid1a (s : Art2_47_Situatie) : Bool := s.klimtOfBevindtZichOp.any Klimobject.genoemd

/-- Het tweede streepje van lid 1 c geldt "in andere gevallen dan onder a". Onder a gaat over klimmen. -/
@[artikel "2:47" 1]
inductive Art2_47_Lezing where
  /-- "Onder a" is het klimmen van lid 1 a. -/
  | letterlijk
  /-- "Onder a" is het eerste streepje: tussen zonsondergang en zonsopgang. -/
  | bedoeld
  deriving DecidableEq, Repr

/-- APV 2:47 lid 1 onder c: slapen in een voertuig, tent of andere beschutting. 's Nachts altijd, overdag
alleen in een van de gevallen 1° tot en met 3°. **Interpretatie:** tussen die drie staat geen "en" of "of";
wij lezen dat één ervan genoeg is. Bij "en" zou overlast alleen overdag niet volstaan. -/
@[artikel "2:47" 1]
def art2_47_lid1c (l : Art2_47_Lezing) (s : Art2_47_Situatie) : Bool :=
  s.slaapplaats.any Slaapplaats.genoemd &&
    (s.nacht ||
      ((match l with | .letterlijk => !art2_47_lid1a s | .bedoeld => !s.nacht) &&
        (s.overlastOmgeving || s.gevaarOmgeving || s.leefklimaatAangetast)))

/-- APV 2:47. Lid 1 c staat hier in de bedoelde lezing; de uitkomst hangt daar niet van af
(`art2_47_lid1c_lezingen`). -/
@[artikel "2:47"]
def art2_47_overtreding (s : Art2_47_Situatie) : Bool :=
  decide (H1.art1_1_openbarePlaats s.plaats) &&
    (art2_47_lid1a s || s.onnodigeHinder || art2_47_lid1c .bedoeld s) && !art2_47_lid2_voorzien s

/-- **Bevinding.** De verwijzing "onder a" in lid 1 c klopt niet, maar dat maakt voor het verbod niets uit:
waar de lezingen verschillen, is lid 1 a al overtreden. -/
theorem art2_47_lid1c_lezingen (s : Art2_47_Situatie) (l : Art2_47_Lezing) :
    art2_47_overtreding s = (decide (H1.art1_1_openbarePlaats s.plaats) &&
      (art2_47_lid1a s || s.onnodigeHinder || art2_47_lid1c l s) && !art2_47_lid2_voorzien s) := by
  simp only [art2_47_overtreding, art2_47_lid1c]
  cases l <;> cases art2_47_lid1a s <;> cases s.nacht <;> simp

/-- 's Nachts slapen in een tent of voertuig op een openbare plaats is verboden, ook als niemand er last van
heeft. Overdag is er overlast, gevaar of aantasting van het leefklimaat nodig. -/
theorem art2_47_slapen (p : H1.Plaats) (h : H1.art1_1_openbarePlaats p) (sl : Slaapplaats)
    (hs : sl.genoemd = true) (nacht overlast : Bool) :
    art2_47_overtreding { plaats := p, slaapplaats := some sl, nacht := nacht, overlastOmgeving := overlast } =
      (nacht || overlast) := by
  have hv : art2_47_lid2_voorzien
      { plaats := p, slaapplaats := some sl, nacht := nacht, overlastOmgeving := overlast } = false := by
    simp [art2_47_lid2_voorzien, Art2_47_Situatie.sr424, Art2_47_Situatie.sr426bis,
      WetboekVanStrafrecht.art424_lid1_vervuld, WetboekVanStrafrecht.art426bis_vervuld,
      WetboekVanStrafrecht.art431_vervuld, Wegenverkeerswet1994.art5_verboden,
      Wegenverkeerswet1994.Art5_Mate.minstensMogelijk]
  simp only [art2_47_overtreding, hv, art2_47_lid1a, art2_47_lid1c]
  cases nacht <;> cases overlast <;> simp [h, hs]

/-- Nachtelijk rumoer dat de nachtrust kan verstoren is burengerucht (art. 431 Sr); 2:47 wijkt dan. -/
theorem art2_47_wijkt_voor_431 (s : Art2_47_Situatie) (h : s.burengerucht = ⟨true, true⟩) :
    art2_47_overtreding s = false := by
  simp [art2_47_overtreding, art2_47_lid2_voorzien, h, WetboekVanStrafrecht.art431_vervuld]

/-- Op een standbeeld klimmen is verboden; op een bank zitten niet. Baldadigheid met gevaar valt onder
art. 424 Sr. Slapen zonder beschutting valt buiten lid 1 c. Wie op de weg het verkeer hindert, valt onder
art. 5 Wvw. -/
example :
    let s : Art2_47_Situatie := { plaats := H1.voorbeeldPlantsoen, klimtOfBevindtZichOp := some .beeld }
    let weg : H1.Plaats :=
      { openVoorPubliek := true
        wegvak := { onderdeel := some .wegOfPad, openVoorOpenbaarVerkeer := true } }
    art2_47_overtreding s = true ∧
    art2_47_overtreding { s with klimtOfBevindtZichOp := some (.straatmeubilair true) } = false ∧
    art2_47_overtreding { s with baldadigheid := true, gevaarOfNadeel := true } = false ∧
    art2_47_overtreding { s with klimtOfBevindtZichOp := none, slaapplaats := some .zonderBeschutting, nacht := true }
      = false ∧
    art2_47_overtreding { plaats := weg, onnodigeHinder := true } = true ∧
    art2_47_overtreding { plaats := weg, onnodigeHinder := true, wegHinder := .mogelijk } = false := by
  decide

/-! ## 2:48 Verboden drankgebruik -/

/-- De feiten bij 2:48. -/
@[artikel "2:48"]
structure Art2_48_Situatie where
  leeftijd : Nat
  plaats : H1.Plaats
  /-- Het gebied van het aanwijzingsbesluit waarin de plaats ligt; `none`: in geen enkel gebied. -/
  gebied : Option DrankgebruikNissewaard.Gebied
  dag : Dag
  drank : Alcoholwet.Drank
  /-- Hij gebruikt de drank. -/
  gebruikt : Bool := false
  /-- Hij heeft een aangebroken fles, blikje en dergelijke met de drank bij zich. -/
  aangebrokenBijZich : Bool := false
  /-- Lid 2 a: het terras waar het gebeurt, met de hoofdruimte waarbij het hoort. -/
  terras : Option (Alcoholwet.Ruimte × Alcoholwet.Ruimte) := none
  /-- Lid 2 b: de ontheffing van art. 35 voor deze plaats. -/
  ontheffing35 : Option Alcoholwet.Art35_Ontheffing := none
  deriving DecidableEq, Repr

/-- APV 2:48 lid 2 a: een terras bij een horecabedrijf. De APV noemt de Drank- en Horecawet; die heet
sinds 1 juli 2021 Alcoholwet. -/
@[artikel "2:48" 2]
def art2_48_lid2a_terras (s : Art2_48_Situatie) : Bool :=
  s.terras.any fun (terras, hoofd) => Alcoholwet.terrasBijHorecabedrijf terras hoofd

/-- APV 2:48. Het college heeft de gebieden aangewezen in het Aanwijzingsbesluit gebieden verboden
drankgebruik Nissewaard 2022. -/
@[artikel "2:48"]
def art2_48_overtreding (s : Art2_48_Situatie) : Bool :=
  decide (18 ≤ s.leeftijd) && decide (H1.art1_1_openbarePlaats s.plaats) &&
    DrankgebruikNissewaard.art1_aangewezen s.gebied (Kalender.datumVan s.dag) &&
    Alcoholwet.art1_alcoholhoudend s.drank && (s.gebruikt || s.aangebrokenBijZich) &&
    !art2_48_lid2a_terras s && !Alcoholwet.art35_geldt s.ontheffing35 s.dag

/-- Buiten de aangewezen gebieden geldt het verbod niet. -/
theorem art2_48_buitenGebied (s : Art2_48_Situatie) (h : s.gebied = none) :
    art2_48_overtreding s = false := by
  simp [art2_48_overtreding, DrankgebruikNissewaard.art1_aangewezen, h]

/-- Bier op straat in het centrum van Spijkenisse is verboden vanaf achttien jaar; alcoholvrij bier
niet. Buiten de gebieden, voor 27 juli 2022, op een terras van een café of met een ontheffing van
art. 35 mag het. -/
example :
    let bier : Alcoholwet.Drank := { promille := 50 }
    let s : Art2_48_Situatie :=
      { leeftijd := 30, plaats := H1.voorbeeldPlantsoen, gebied := some .spijkenisseCentrum
        dag := voorbeelddag.nr, drank := bier, gebruikt := true }
    let cafe : Alcoholwet.Ruimte :=
      { besloten := true, verstrekkingen := [⟨bier, true, false, true, true⟩] }
    art2_48_overtreding s = true ∧
    art2_48_overtreding { s with gebied := none } = false ∧
    art2_48_overtreding { s with dag := (⟨2022, 7, 26⟩ : Datum).nr } = false ∧
    art2_48_overtreding { s with leeftijd := 17 } = false ∧
    art2_48_overtreding { s with drank := { promille := 0 } } = false ∧
    art2_48_overtreding { s with terras := some ({ besloten := false, terras := true }, cafe) }
      = false ∧
    art2_48_overtreding { s with
      ontheffing35 := some ⟨voorbeelddag.nr, voorbeelddag.nr, true, ⟨30, false⟩⟩ } = false := by
  decide +kernel

/-- Wie jonger is dan achttien, valt niet onder 2:48. -/
theorem art2_48_minderjarig (s : Art2_48_Situatie) (h : s.leeftijd < 18) :
    art2_48_overtreding s = false := by
  have : ¬ 18 ≤ s.leeftijd := by omega
  simp [art2_48_overtreding, this]

/-! ## 2:48a Verboden lachgasgebruik -/

/-- De gedragingen van lid 1 en 2. -/
inductive Lachgasgedraging where
  | gebruiken
  | voorbereidingen
  /-- Voorwerpen of stoffen ten behoeve van dat gebruik bij zich hebben. -/
  | bijZichHebben
  deriving DecidableEq, Repr

/-- De feiten bij 2:48a. -/
@[artikel "2:48a"]
structure Art2_48a_Situatie where
  plaats : H1.Plaats
  locatie : Locatie
  dag : Dag
  minuut : Nat
  gedraging : Lachgasgedraging
  /-- Het gaat om lachgas dat recreatief als roesmiddel wordt gebruikt, niet om bijvoorbeeld
  slagroompatronen voor de keuken. -/
  recreatief : Bool := true
  /-- Lid 1 (open norm): overlast, verstoring van de openbare orde, nadeel voor het woon- of
  leefklimaat of andere hinder. -/
  hinder : Bool := false
  deriving DecidableEq, Repr

/-- Een aanwijzingsbesluit van lid 2, met de tijden van lid 3. -/
structure Lachgasbesluit where
  aanwijzing : Aanwijzingsbesluit
  /-- Lid 3: `none` als het verbod de hele dag geldt. -/
  tijden : Option (List Tijdvak)
  deriving DecidableEq, Repr

/-- APV 2:48a lid 1. -/
@[artikel "2:48a" 1]
def art2_48a_lid1_verboden (s : Art2_48a_Situatie) : Bool :=
  decide (H1.art1_1_openbarePlaats s.plaats) && s.recreatief && s.hinder

/-- APV 2:48a leden 2 en 3. Er is geen aanwijzingsbesluit gevonden; `besluiten` is invoer. -/
@[artikel "2:48a" 2]
def art2_48a_lid2_verboden (besluiten : List Lachgasbesluit) (s : Art2_48a_Situatie) : Bool :=
  decide (H1.art1_1_openbarePlaats s.plaats) && s.recreatief &&
    besluiten.any fun b =>
      aangewezenDoor .college [b.aanwijzing] s.locatie s.dag &&
        b.tijden.all (·.any (·.bevat s.minuut))

/-- APV 2:48a. -/
@[artikel "2:48a"]
def art2_48a_overtreding (besluiten : List Lachgasbesluit) (s : Art2_48a_Situatie) : Bool :=
  art2_48a_lid1_verboden s || art2_48a_lid2_verboden besluiten s

/-- Zonder besluit blijft alleen lid 1 over: gebruik met hinder. -/
theorem art2_48a_zonderBesluit (s : Art2_48a_Situatie) :
    art2_48a_overtreding [] s = art2_48a_lid1_verboden s := by
  simp [art2_48a_overtreding, art2_48a_lid2_verboden]

/-- **Bevinding.** Lachgas staat sinds 1 januari 2023 op lijst II. Het aanwezig hebben is dus al
verboden op grond van art. 3 Opiumwet, ook zonder hinder en buiten een aangewezen gebied. -/
theorem art2_48a_ookOpiumwet :
    Opiumwet.art3_verboden { waar := { middel := Opiumwet.lachgas }, handeling := .aanwezigHebben } =
      true := by
  simp [Opiumwet.art3_verboden, Opiumwet.art3_middel, Opiumwet.lachgas_lijstII]

/-- Een (verzonnen) besluit voor de avond, van 18.00 tot 24.00 uur. -/
example :
    let b : Lachgasbesluit :=
      ⟨{ voorbeeldAanwijzing with orgaan := .college }, some [(18 * 60, 24 * 60)]⟩
    let s : Art2_48a_Situatie :=
      { plaats := H1.voorbeeldPlantsoen, locatie := "Raadhuislaan", dag := voorbeelddag.nr
        minuut := 20 * 60, gedraging := .gebruiken }
    art2_48a_overtreding [b] s = true ∧
    art2_48a_overtreding [b] { s with minuut := 12 * 60 } = false ∧
    art2_48a_overtreding [b] { s with minuut := 12 * 60, hinder := true } = true := by
  decide +kernel

/-! ## 2:49 Verboden gedrag bij of in gebouwen -/

/-- Lid 2: het soort gebouw. -/
inductive Gebouwsoort where
  /-- Flatgebouw, appartementsgebouw of soortgelijke meergezinswoning. -/
  | meergezinswoning
  | publiekToegankelijk
  | anders
  deriving DecidableEq, Repr

/-- De gedragingen van 2:49. -/
@[artikel "2:49"]
inductive Art2_49_Gedraging where
  /-- Lid 1 a: zich ophouden in een portiek of poort. -/
  | inPortiekOfPoort
  /-- Lid 1 b: zitten of liggen in, op of tegen een raamkozijn of drempel van dit bouwsel. -/
  | raamkozijnOfDrempel (gebouw : H1.Bouwsel)
  /-- Lid 2: zich bevinden in een ruimte voor gemeenschappelijk gebruik. -/
  | gemeenschappelijkeRuimte (gebouw : H1.Bouwsel) (soort : Gebouwsoort) (bewonerOfGebruiker : Bool)

/-- APV 2:49. Of een doel redelijk is, is een open norm. "Gebouw" volgt 1:1. -/
@[artikel "2:49"]
def art2_49_overtreding (g : Art2_49_Gedraging) (redelijkDoel : Bool) : Bool :=
  !redelijkDoel &&
    match g with
    | .inPortiekOfPoort => true
    | .raamkozijnOfDrempel b => decide (H1.art1_1_gebouw b)
    | .gemeenschappelijkeRuimte b soort bewonerOfGebruiker =>
        decide (H1.art1_1_gebouw b) && soort != .anders && !bewonerOfGebruiker

/-- In de hal van een flat hangen mag een bewoner wel en een ander niet. Een bewoner mag niet zonder
redelijk doel op de drempel zitten: lid 1 kent geen uitzondering voor bewoners. -/
example :
    let hal (bewoner : Bool) : Art2_49_Gedraging :=
      .gemeenschappelijkeRuimte H1.voorbeeldSchuur .meergezinswoning bewoner
    art2_49_overtreding (hal false) false = true ∧ art2_49_overtreding (hal true) false = false ∧
    art2_49_overtreding (hal false) true = false ∧
    art2_49_overtreding (.raamkozijnOfDrempel H1.voorbeeldSchuur) false = true := by decide

/-! ## 2:50 Hinderlijk gedrag in voor het publiek toegankelijke ruimten -/

/-- De ruimte. De genoemde soorten vallen "in elk geval" onder het artikel. -/
inductive PubliekeRuimte where
  | portaal | telefooncel | wachtlokaal | parkeergarage | rijwielstalling
  | andere (voorPubliekToegankelijk : Bool)
  deriving DecidableEq, Repr

def PubliekeRuimte.toegankelijk : PubliekeRuimte → Bool
  | .andere p => p
  | _ => true

/-- De feiten bij 2:50; alle vier zijn open normen of feiten van de zaak. -/
@[artikel "2:50"]
structure Art2_50_Situatie where
  ruimte : PubliekeRuimte
  /-- Hij houdt zich op een voor anderen hinderlijke wijze op. -/
  hinderlijkOphouden : Bool := false
  redelijkDoel : Bool := false
  verontreinigen : Bool := false
  /-- Gebruik voor een ander doel dan waarvoor de ruimte is bestemd. -/
  anderDoelDanBestemming : Bool := false
  deriving DecidableEq, Repr

/-- APV 2:50. Redelijk doel en hinder horen alleen bij het ophouden. -/
@[artikel "2:50"]
def art2_50_overtreding (s : Art2_50_Situatie) : Bool :=
  s.ruimte.toegankelijk &&
    ((s.hinderlijkOphouden && !s.redelijkDoel) || s.verontreinigen || s.anderDoelDanBestemming)

example :
    art2_50_overtreding { ruimte := .wachtlokaal, hinderlijkOphouden := true } = true ∧
    art2_50_overtreding { ruimte := .wachtlokaal, hinderlijkOphouden := true, redelijkDoel := true }
      = false ∧
    art2_50_overtreding { ruimte := .andere false, verontreinigen := true } = false := by decide

/-- **Een redelijk doel helpt alleen de hanger**, niet wie een portaal vervuilt of ergens anders voor gebruikt: die twee zijn elk op zichzelf
verboden (APV 2:50). -/
theorem art2_50_redelijkDoelAlleenVoorOphouden (r : PubliekeRuimte) (h : r.toegankelijk = true) (doel : Bool) :
    art2_50_overtreding { ruimte := r, verontreinigen := true, redelijkDoel := doel } = true ∧
    art2_50_overtreding { ruimte := r, anderDoelDanBestemming := true, redelijkDoel := doel } = true ∧
    art2_50_overtreding { ruimte := r, hinderlijkOphouden := true, redelijkDoel := doel } = !doel := by
  simp [art2_50_overtreding, h]

/-! ## 2:50a Messen en andere voorwerpen als wapen -/

/-- De feiten bij 2:50a. -/
@[artikel "2:50a"]
structure Art2_50a_Situatie where
  plaats : H1.Plaats
  /-- Lid 1: het gebouw waarin hij is, en of dat voor publiek toegankelijk is. -/
  gebouw : Option (H1.Bouwsel × Bool) := none
  voorwerp : WetWapensEnMunitie.Voorwerp
  /-- Een ander voorwerp dan een mes kan als wapen worden gebruikt. -/
  bruikbaarAlsWapen : Bool := false
  /-- Lid 1 (open norm): het gaat gepaard met overlast, verstoring van de openbare orde of andere
  hinder. -/
  hinder : Bool
  /-- Lid 2: zo ingepakt dat het niet voor dadelijk gebruik gereed is. -/
  ingepakt : Bool := false

/-- APV 2:50a leden 1–3. De Wet wapens en munitie voorziet erin als het voorwerp een wapen in de zin
van haar art. 2 is. -/
@[artikel "2:50a"]
def art2_50a_overtreding (s : Art2_50a_Situatie) : Bool :=
  (decide (H1.art1_1_openbarePlaats s.plaats) ||
      s.gebouw.any fun (b, toegankelijk) => decide (H1.art1_1_gebouw b) && toegankelijk) &&
    (s.voorwerp.mes?.isSome || s.voorwerp.aard == .werpmes || s.bruikbaarAlsWapen) && s.hinder &&
    !s.ingepakt && !WetWapensEnMunitie.voorwerp_voorziet s.voorwerp

/-- **Bevinding.** Is redelijkerwijs aan te nemen dat het voorwerp voor letsel of dreiging is bestemd,
dan is het een wapen van categorie IV en geldt 2:50a niet. -/
theorem art2_50a_wijkt_voor_wwm (s : Art2_50a_Situatie)
    (h : WetWapensEnMunitie.voorwerp_voorziet s.voorwerp = true) : art2_50a_overtreding s = false := by
  simp [art2_50a_overtreding, h]

/-- Zwaaien met een keukenmes valt onder 2:50a; is het voor dreiging bestemd, dan onder de Wet wapens
en munitie. Een boksbeugel valt altijd onder die wet. -/
example :
    let keukenmes : WetWapensEnMunitie.Voorwerp :=
      { aard := .mes { opening := .vast, opvouwbaar := false, lengteOpenMm := 200 } }
    let s : Art2_50a_Situatie :=
      { plaats := H1.voorbeeldPlantsoen, voorwerp := keukenmes, hinder := true }
    art2_50a_overtreding s = true ∧
    art2_50a_overtreding { s with ingepakt := true } = false ∧
    art2_50a_overtreding { s with
      voorwerp := { keukenmes with bestemdVoorLetselOfDreigen := true } } = false ∧
    art2_50a_overtreding { s with voorwerp := { aard := .boksbeugel }, bruikbaarAlsWapen := true }
      = false := by decide

/-! ## 2:51 Neerzetten van fietsen of bromfietsen -/

/-- Waar de fiets staat. -/
inductive Stalplaats where
  /-- Tegen een raam, raamkozijn, deur of de gevel van dit bouwsel. -/
  | tegenGevel (gebouw : H1.Bouwsel)
  | inIngangPortiek
  | elders

/-- De feiten bij 2:51. -/
@[artikel "2:51"]
structure Art2_51_Situatie where
  plaats : H1.Plaats
  vervoermiddel : H1.Vervoermiddel
  stalplaats : Stalplaats
  /-- In strijd met de uitdrukkelijk verklaarde wil van de gebruiker van het gebouw of portiek. -/
  tegenVerklaardeWil : Bool := false
  ingangVersperd : Bool := false

/-- APV 2:51. -/
@[artikel "2:51"]
def art2_51_overtreding (s : Art2_51_Situatie) : Bool :=
  decide (H1.art1_1_openbarePlaats s.plaats) && fietsOfBromfiets s.vervoermiddel &&
    (match s.stalplaats with
      | .tegenGevel b => decide (H1.art1_1_gebouw b)
      | .inIngangPortiek => true
      | .elders => false) &&
    (s.tegenVerklaardeWil || s.ingangVersperd)

/-- Een scooter tegen de gevel tegen de wil van de bewoner is verboden; een auto valt niet onder dit
artikel. -/
example :
    let s : Art2_51_Situatie :=
      { plaats := H1.voorbeeldPlantsoen, vervoermiddel := { rvv := RVV1990.voorbeeldScooter }
        stalplaats := .tegenGevel H1.voorbeeldSchuur, tegenVerklaardeWil := true }
    art2_51_overtreding s = true ∧
    art2_51_overtreding { s with tegenVerklaardeWil := false } = false ∧
    art2_51_overtreding { s with vervoermiddel := { rvv := RVV1990.voorbeeldAuto } } = false := by
  decide

/-! ## 2:52 Overlast van fiets of bromfiets op markt en kermisterrein -/

/-- Wat er op het terrein wordt gehouden. -/
inductive Publieksgebeurtenis where
  | markt | kermis | uitvoering | bijeenkomst | plechtigheid
  deriving DecidableEq, Repr

/-- Een besluit van college of burgemeester: het terrein en de uren. -/
structure Fietsverbodbesluit where
  aanwijzing : Aanwijzingsbesluit
  uren : List Tijdvak
  deriving DecidableEq, Repr

/-- De feiten bij 2:52. -/
@[artikel "2:52"]
structure Art2_52_Situatie where
  vervoermiddel : H1.Vervoermiddel
  locatie : Locatie
  dag : Dag
  minuut : Nat
  gebeurtenis : Option Publieksgebeurtenis
  trektPubliek : Bool := true
  /-- Het verbod is kenbaar aan de bezoekers van het terrein. -/
  kenbaar : Bool
  deriving DecidableEq, Repr

/-- APV 2:52. Er is geen aanwijzingsbesluit gevonden; `besluiten` is invoer. -/
@[artikel "2:52"]
def art2_52_overtreding (besluiten : List Fietsverbodbesluit) (s : Art2_52_Situatie) : Bool :=
  fietsOfBromfiets s.vervoermiddel && s.gebeurtenis.isSome && s.trektPubliek && s.kenbaar &&
    besluiten.any fun b =>
      (aangewezenDoor .college [b.aanwijzing] s.locatie s.dag ||
        aangewezenDoor .burgemeester [b.aanwijzing] s.locatie s.dag) &&
        b.uren.any (·.bevat s.minuut)

/-- Zonder besluit geldt het verbod nergens. -/
theorem art2_52_zonderBesluit (s : Art2_52_Situatie) : art2_52_overtreding [] s = false := by
  simp [art2_52_overtreding]

/-- Een (verzonnen) besluit van de burgemeester voor marktdagen van 8.00 tot 17.00 uur. -/
example :
    let b : Fietsverbodbesluit := ⟨voorbeeldAanwijzing, [(8 * 60, 17 * 60)]⟩
    let s : Art2_52_Situatie :=
      { vervoermiddel := { rvv := RVV1990.voorbeeldScooter }, locatie := "Raadhuislaan"
        dag := voorbeelddag.nr, minuut := 10 * 60, gebeurtenis := some .markt, kenbaar := true }
    art2_52_overtreding [b] s = true ∧
    art2_52_overtreding [b] { s with minuut := 18 * 60 } = false ∧
    art2_52_overtreding [b] { s with kenbaar := false } = false := by decide +kernel

/-! ## 2:53 Bespieden van personen -/

/-- Waar de bespiede persoon is. De APV omschrijft woonwagen en woonschip niet; "gebouw" volgt 1:1. -/
inductive Verblijf where
  | gebouw (b : H1.Bouwsel)
  | woonwagen
  | woonschip
  | elders

def Verblijf.genoemd : Verblijf → Bool
  | .gebouw b => decide (H1.art1_1_gebouw b)
  | .woonwagen | .woonschip => true
  | .elders => false

/-- De feiten bij 2:53. -/
@[artikel "2:53"]
structure Art2_53_Situatie where
  verblijf : Verblijf
  /-- Lid 1: zich in de nabijheid van de persoon ophouden (open norm). -/
  nabijPersoon : Bool := false
  /-- Lid 1: zich in de nabijheid van het gebouw, de woonwagen of het woonschip ophouden. -/
  nabijVerblijf : Bool := false
  /-- Lid 1 (open norm): met de kennelijke bedoeling de persoon te bespieden. -/
  kennelijkeBedoeling : Bool := false
  /-- Lid 2: hij bespiedt de persoon met een verrekijker of ander optisch instrument. -/
  bespiedtMetInstrument : Bool := false

/-- APV 2:53 leden 1 en 2. -/
@[artikel "2:53"]
def art2_53_overtreding (s : Art2_53_Situatie) : Bool :=
  ((s.nabijPersoon || (s.nabijVerblijf && s.verblijf.genoemd)) && s.kennelijkeBedoeling) ||
    (s.bespiedtMetInstrument && s.verblijf.genoemd)

/-- **Naast iemand staan is geen bespieden**: zonder de kennelijke bedoeling en zonder verrekijker is er geen overtreding, hoe dichtbij ook. -/
theorem art2_53_zonderBedoeling (s : Art2_53_Situatie) (hb : s.kennelijkeBedoeling = false) (hi : s.bespiedtMetInstrument = false) :
    art2_53_overtreding s = false := by
  simp [art2_53_overtreding, hb, hi]

/-- Met een verrekijker in een huis kijken is ook op afstand verboden; iemand op het strand bekijken
valt buiten lid 2. -/
example :
    art2_53_overtreding { verblijf := .gebouw H1.voorbeeldSchuur, bespiedtMetInstrument := true } = true ∧
    art2_53_overtreding { verblijf := .elders, bespiedtMetInstrument := true } = false ∧
    art2_53_overtreding { verblijf := .elders, nabijPersoon := true, kennelijkeBedoeling := true }
      = true := by decide

/-! ## 2:65 Bedelarij -/

/-- De feiten bij 2:65. -/
@[artikel "2:65"]
structure Art2_65_Situatie where
  plaats : H1.Plaats
  locatie : Locatie
  dag : Dag
  /-- Hij bedelt om geld of andere zaken. -/
  bedelt : Bool
  deriving DecidableEq, Repr

/-- Een aanwijzing van een gebied, met de grond die 2:65 vraagt. -/
@[artikel "2:65"]
structure Art2_65_Aanwijzing where
  besluit : Aanwijzingsbesluit
  /-- Ter voorkoming of beëindiging van overlast. -/
  tegenOverlast : Bool
  deriving DecidableEq, Repr

/-- APV 2:65: bedelen op een openbare plaats in een gebied dat het college tegen overlast heeft aangewezen.
Er is geen aanwijzingsbesluit gevonden; `besluiten` is invoer. -/
@[artikel "2:65"]
def art2_65_overtreding (besluiten : List Art2_65_Aanwijzing) (s : Art2_65_Situatie) : Bool :=
  s.bedelt && decide (H1.art1_1_openbarePlaats s.plaats) &&
    aangewezenDoor .college ((besluiten.filter (·.tegenOverlast)).map (·.besluit)) s.locatie s.dag

/-- Zolang het college niets heeft aangewezen, is bedelen in heel Nissewaard toegestaan. -/
theorem art2_65_zonderBesluit (s : Art2_65_Situatie) : art2_65_overtreding [] s = false := by
  simp [art2_65_overtreding]

/-- Een aanwijzing met een ander doel dan overlast tegengaan, bijvoorbeeld het aanzien van de binnenstad,
verbiedt niets. -/
theorem art2_65_andereGrond (bs : List Art2_65_Aanwijzing) (h : ∀ b ∈ bs, b.tegenOverlast = false)
    (s : Art2_65_Situatie) : art2_65_overtreding bs s = false := by
  have : bs.filter (·.tegenOverlast) = [] := by simpa using h
  simp [art2_65_overtreding, this]

/-- Een (verzonnen) aanwijzing van het college werkt alleen in dat gebied. Van de burgemeester telt zij niet. -/
example :
    let b : Art2_65_Aanwijzing := ⟨{ voorbeeldAanwijzing with orgaan := .college }, true⟩
    let s : Art2_65_Situatie := ⟨H1.voorbeeldPlantsoen, "Raadhuislaan", voorbeelddag.nr, true⟩
    art2_65_overtreding [b] s = true ∧ art2_65_overtreding [b] { s with locatie := "Elders" } = false ∧
    art2_65_overtreding [⟨voorbeeldAanwijzing, true⟩] s = false := by decide +kernel

end Wetgeving.APVNissewaard2020.H2
