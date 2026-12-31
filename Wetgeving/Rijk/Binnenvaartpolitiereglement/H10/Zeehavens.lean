import Basis.Verwijzing
import Wetgeving.Rijk.Binnenvaartpolitiereglement.H03.StilliggendEnBijzonder
import Wetgeving.Rijk.Binnenvaartpolitiereglement.H04.MarifoonRadarAis
import Wetgeving.Rijk.Binnenvaartpolitiereglement.H06.KunstwerkenSlechtZicht
import Wetgeving.Rijk.Binnenvaartpolitiereglement.H09.Rijksvaarwegen

/-!
# Binnenvaartpolitiereglement, hoofdstuk 10 en bijlagen 11 en 12: vaarwegen tussen zee en
zeehavens

Bron en keuzes: zie `H01/Begrippen`. Art. 10.07 en 10.07a zijn vervallen.
-/

namespace Wetgeving.Binnenvaartpolitiereglement

/-- Bijlage 11: de vaarwegen en havens van art. 10.01 lid 1 (en van art. 1.01 onder A.7 en 4.05
lid 9). Onder een haven valt ook een laad- of losplaats (art. 10.01 lid 2). -/
def bijlage11 : List String :=
  ["de vaarweg ten westen van de Noordzeesluizen te IJmuiden, het Noordzeekanaal en de zijkanalen daarvan met inbegrip van de Voorzaan noordwaarts tot aan de Zaansluizen en het IJ, alsmede de havens aan deze vaarwegen",
   "de Maasmond, de Nieuwe Waterweg, het Scheur, de Nieuwe Maas, het Beerkanaal, het Calandkanaal, het Hartelkanaal en het Yangtzekanaal, alsmede de havens aan deze vaarwegen",
   "de Noord, de Oude Maas, de Dordtsche Kil, daarop aansluitend de vaarweg naar het Industrie- en Havenschap Moerdijk, alsmede de havens aan deze vaarwegen en de haven van dat Industrie- en Havenschap",
   "de vaarweg tussen de zee en de haven van Den Helder, alsmede deze haven",
   "de vaarwegen tussen de zee en de havens aan de Waddenzee, alsmede deze havens, niet zijnde voorhavens van sluizen",
   "de havens van Termunten, van Delfzijl en van Scheveningen",
   "de zeehaven van de gemeente Eemsmond (Eemshaven)",
   "de havens en voorhavens die met de Westerschelde in open verbinding staan"]

theorem bijlage11_onderdelen :
    bijlage11[2]? = some "de Noord, de Oude Maas, de Dordtsche Kil, daarop aansluitend de vaarweg naar het Industrie- en Havenschap Moerdijk, alsmede de havens aan deze vaarwegen en de haven van dat Industrie- en Havenschap" := by
  decide

/-- Bijlage 12 onder 1: de lading van een zeegaand schip, als totaal bruto gewicht in kg per
onderdeel. -/
structure Bijlage12_Lading where
  /-- Onder a: klasse 1, gevarengroep 1.1 en 1.5. -/
  klasse1_1en1_5 : Nat := 0
  /-- Onder b: klasse 1, gevarengroep 1.2, 1.3, 1.4 en 1.6, en klasse 5.2 met etiket
  "ontplofbaar". -/
  klasse1_overigEn5_2 : Nat := 0
  /-- Onder c: klasse 2 met etiket "giftig". -/
  klasse2Giftig : Nat := 0
  deriving DecidableEq, Repr

/-- Bijlage 12: de lading valt onder art. 10.04. Onder 1: meer dan 100 kg (a) of 1000 kg (b, c)
"in totaal". Onder 2 en 3: bij een tankschip alle klassen, ook de gassen die tijdens het vervoer
zijn ontstaan en nog in de tanks zitten. -/
def bijlage12_gevaarlijk (tankschipMetGevaarlijkeStof : Bool) (l : Bijlage12_Lading) : Bool :=
  tankschipMetGevaarlijkeStof || decide (100 < l.klasse1_1en1_5) ||
    decide (1000 < l.klasse1_overigEn5_2) || decide (1000 < l.klasse2Giftig)

/-- Bevinding: de drempels gelden per onderdeel. Een schip met 900 kg uit onderdeel b en 900 kg
uit onderdeel c (samen 1800 kg) valt er niet onder; 1100 kg uit onderdeel b wel. -/
theorem bijlage12_perOnderdeel :
    bijlage12_gevaarlijk false { klasse1_overigEn5_2 := 900, klasse2Giftig := 900 } = false ∧
      bijlage12_gevaarlijk false { klasse1_overigEn5_2 := 1100 } = true := by decide

/-! ## Art. 10.02–10.06: bovenmaatse schepen, tekens en seinen -/

/-- Art. 10.02 lid 2: wat de voorschriften voor bovenmaatse zeegaande schepen kunnen betreffen. -/
@[artikel "10.02" 2]
inductive Art10_02_Onderwerp where
  | afmetingen | bouwUitrustingVermogenManoeuvreerbaarheid | maximumsnelheid | weersomstandigheden
  | route
  deriving DecidableEq, Repr

/-- Art. 10.03: een varend bovenmaats zeegaand schip voert naast de tekens van art. 3.08 drie rode
rondom lichten boven elkaar of een zwarte cilinder. -/
@[artikel "10.03"]
def art10_03 : Tekens :=
  { nacht := List.replicate 3 (rondom .rood .helder), dag := [⟨.cilinder, .zwart⟩] }

/-- Art. 10.04: een zeegaand schip met gevaarlijke stoffen van bijlage 12 voert een rood helder
rondom licht of de seinvlag B, op ten minste 6 m. -/
@[artikel "10.04"]
def art10_04 : Tekens := { nacht := [rondom .rood .helder], dag := [⟨.seinvlagB, .rood⟩] }

@[artikel "10.04" 2]
def art10_04_lid2_minHoogte : Cm := 600

/-- Art. 10.05: een zeegaand schip mag de vlaggeseinen A, B, G, H, P, Q en Z geven. -/
@[artikel "10.05"]
def art10_05_vlaggeseinen : List Char := ['A', 'B', 'G', 'H', 'P', 'Q', 'Z']

/-- **Het aantal rode lichten boven elkaar zegt wat er aan de hand is**: één is gevaarlijke lading (10.04), twee een schip dat niet kan manoeuvreren (3.18) en drie
een bovenmaats zeeschip (10.03). -/
theorem art10_rodeLichten :
    art10_04.aantalLichten .rood = 1 ∧ (art3_18 false .vast).aantalLichten .rood = 2 ∧ art10_03.aantalLichten .rood = 3 := by decide

/-- Het rode licht van art. 10.04 hangt altijd hoger dan de minimumhoogte van het toplicht (3.08), hoe lang het schip ook is. -/
theorem art10_04_bovenToplicht (lengte : Cm) : art3_08_minHoogteToplicht lengte < art10_04_lid2_minHoogte := by
  unfold art3_08_minHoogteToplicht art10_04_lid2_minHoogte; split <;> decide

/-- **De seinvlaggen A en B hebben op een zeeschip een vaste betekenis.** Art. 10.05 laat ze toe, maar A is ook het teken voor duikers (3.38) en B dat voor gevaarlijke lading
(10.04). -/
theorem art10_05_vasteBetekenis :
    'A' ∈ art10_05_vlaggeseinen ∧ art3_38.dag.map (·.vorm) = [.seinvlagA] ∧ 'B' ∈ art10_05_vlaggeseinen ∧ art10_04.dag.map (·.vorm) = [.seinvlagB] := by decide

/-- Art. 10.06: een zeegaand motorschip hoeft het gele lichtsein bij geluidsseinen niet te tonen
(lid 1); het mag in plaats daarvan de seinen van afdeling A aanvullen met een wit lichtsein (lid
2), herhaald (lid 3), maar niet bij klokslagen (lid 4) en niet samen met het gele. -/
@[artikel "10.06"]
inductive Lichtsein where
  | geel | wit | geen
  deriving DecidableEq, Repr

@[artikel "10.06"]
def art10_06_toegestaan (zeegaand : Bool) (s : Geluidssein) (l : Lichtsein) : Bool :=
  if !zeegaand then l != .wit
  else match l with
    | .wit => s.afdeling == .A && s != .noodsein && s != .stilliggendGevaarlijk
    | _ => true

/-! ## Art. 10.08–10.11: voorrang, afstanden en marifoon -/

/-- Art. 10.08 lid 1: in afwijking van hoofdstuk 6 verleent elk schip voorrang aan een bovenmaats
zeegaand schip. Lid 4: bovenmaatse schepen onderling volgen hoofdstuk 6 (zonder 6.04a, lid 3). -/
@[artikel "10.08" 1]
def art10_08 (aBovenmaats bBovenmaats : Bool) (hoofdstuk6 : Uitkomst) : Uitkomst :=
  if aBovenmaats && !bBovenmaats then .tweedeVerleent
  else if bBovenmaats && !aBovenmaats then .eersteVerleent
  else hoofdstuk6

/-- Op de Oude Maas verleent een klein schip dat de stuurboordszijde volgt toch voorrang aan een
bovenmaats zeeschip dat dat niet doet. -/
example : art10_08 false true
    (art6_04 { groot := false, aandrijving := .motor, stuurboordzijde := true }
      { groot := true, aandrijving := .motor }) = .eersteVerleent := rfl

/-- **Voor een bovenmaats zeeschip wijkt iedereen, ook een snel schip en wie volgens hoofdstuk 6 voorrang had.** Twee bovenmaatse schepen volgen onderling gewoon hoofdstuk 6
(10.08 lid 1 en 4). -/
theorem art10_08_bovenmaats (a b : Vaartuig) (u : Uitkomst) :
    (art1_01_A8_bovenmaats a = false → art1_01_A8_bovenmaats b = true → art10_08 (art1_01_A8_bovenmaats a) (art1_01_A8_bovenmaats b) u = .eersteVerleent) ∧
      (art1_01_A8_bovenmaats a = art1_01_A8_bovenmaats b → art10_08 (art1_01_A8_bovenmaats a) (art1_01_A8_bovenmaats b) u = u) := by
  cases art1_01_A8_bovenmaats a <;> cases art1_01_A8_bovenmaats b <;> simp [art10_08]

/-- Art. 10.08 lid 2: art. 6.09 lid 2 (voorbijlopen vergemakkelijken) geldt niet voor een schip
met de tekens van 10.03; lid 3: art. 6.04a niet als een van beide die tekens voert. Zie
`art6_09_lid2_moetVergemakkelijken` en `art6_04a_magVerlangen`. -/
theorem art10_08_lid2 : art6_09_lid2_moetVergemakkelijken true true true = false := rfl

/-- Art. 10.09: buiten voorbijlopen en voorbijvaren niet binnen 50 m van een schip met de tekens
van art. 10.04. -/
@[artikel "10.09"]
def art10_09_overtreding (afstand : Meter) (voorbijlopenOfVaren : Bool) : Bool :=
  decide (afstand < 50) && !voorbijlopenOfVaren

/-- **Een zeeschip met gevaarlijke lading krijgt dezelfde ruimte als een binnenschip met twee blauwe kegels** (10.09 naast 6.18 lid 2). -/
theorem art10_09_alsTweeKegels (afstand : Meter) (v : Bool) :
    art10_09_overtreding afstand v = art6_18_lid2_overtreding GevaarlijkeStof.schadelijk.aantalBlauw afstand v := by
  simp [art10_09_overtreding, art6_18_lid2_overtreding, GevaarlijkeStof.aantalBlauw]

/-- Art. 10.10 lid 1–3: ligplaats nemen binnen 50 m, als het andere schip (lid 1) of het eigen schip (lid 2) de tekens van art. 10.04 voert. Lid 3: de
bevoegde autoriteit kan afwijkingen toestaan. -/
@[artikel "10.10"]
def art10_10_overtreding (tekenAnder tekenEigen : Bool) (afstand : Meter) (afwijkingToegestaan : Bool) : Bool :=
  (tekenAnder || tekenEigen) && decide (afstand < 50) && !afwijkingToegestaan

/-- **De 50 m geldt voor beide schepen, en een afwijking ook.** Tot 2025 stond de afwijking in lid 2 en het verbod voor het schip met de tekens in lid 3,
zodat onduidelijk was of de afwijking ook daarvoor gold. De leden zijn omgewisseld om dat duidelijk te maken (Stb. 2024, 443). -/
theorem art10_10_beideKanten (a b afw : Bool) (m : Meter) :
    art10_10_overtreding a b m afw = art10_10_overtreding b a m afw ∧ art10_10_overtreding a b m true = false := by
  cases a <;> cases b <;> simp [art10_10_overtreding]

/-- Art. 10.11: een zeegaand groot schip mag, in afwijking van art. 4.05 lid 1, een marifoon
hebben die is toegelaten voor de band 156–174 MHz. -/
@[artikel "10.11"]
def art10_11_marifoonToegestaan (zeegaandGroot conformRegionaleRegeling band156_174 : Bool) :
    Bool :=
  conformRegionaleRegeling || (zeegaandGroot && band156_174)

/-- **Een zeeschip mag zijn eigen marifoon houden en op deze vaarwegen Engels spreken** (10.11 en 4.05 lid 9). Een binnenschip met dezelfde marifoon mag dat niet, en
Nederlands helpt bij communicatieproblemen op rijksvaarwegen geen van beide. -/
theorem art10_11_zeeschip :
    art10_11_marifoonToegestaan true false true = true ∧ art10_11_marifoonToegestaan false false true = false ∧
      art4_05_lid9_taalToegestaan true true true .engels = true ∧ art4_05_lid9_taalToegestaan true true false .engels = false ∧
      art4_05_lid9_taalToegestaan true true true .nederlands = false := by decide

end Wetgeving.Binnenvaartpolitiereglement
