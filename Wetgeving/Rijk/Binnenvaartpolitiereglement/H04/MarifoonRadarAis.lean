import Basis.Verwijzing
import Wetgeving.Rijk.Binnenvaartpolitiereglement.H01.AlgemeneBepalingen

/-!
# Binnenvaartpolitiereglement, art. 4.05–4.07, hoofdstuk 4A en bijlage 4: marifoon, radar, AIS

Bron en keuzes: zie `H01/Begrippen`. Hoofdstuk 4A (art. 4A.01 en 4A.02) is vervallen; de inhoud
staat in art. 4.05 en 4.06.

De vaarwegen van bijlage 9 en 11 staan in `H09` en `H10`; hier is "op een vaarweg van bijlage 9"
invoer.
-/

namespace Wetgeving.Binnenvaartpolitiereglement

/-! ## Art. 4.05: marifoon -/

/-- Feiten bij art. 4.05. -/
@[artikel "4.05"]
structure Art4_05_Feiten where
  varend : Bool
  groot : Bool
  /-- Aantal goed functionerende marifoons geschikt voor schip-schip, nautische informatie en
  verbinding met de diensten. -/
  marifoons : Nat
  /-- Op een vaarweg van bijlage 9. -/
  bijlage9 : Bool
  /-- Lid 4: luistert uit op het schip-schipkanaal (of het blokkanaal). -/
  uitluisterenSchipSchip : Bool
  /-- Lid 4: luistert tegelijk uit op het kanaal voor nautische informatie. -/
  uitluisterenNautisch : Bool
  /-- Lid 5: in een duwstel of gekoppeld samenstel geldt lid 3 en 4 alleen voor het schip met
  de schipper van het samenstel. -/
  ookSchipperVanSamenstel : Bool := true
  /-- Lid 7: ontheffing voor gebieden zonder doorgaande scheepvaart. -/
  ontheffingLid7 : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4.05 lid 3: een varend groot schip heeft een goed functionerende marifoon, op een vaarweg
van bijlage 9 twee. Lid 5 en 7: uitzonderingen. -/
@[artikel "4.05" 3]
def art4_05_lid3_nageleefd (f : Art4_05_Feiten) : Bool :=
  !(f.varend && f.groot && f.ookSchipperVanSamenstel && !f.ontheffingLid7) ||
    decide ((if f.bijlage9 then 2 else 1) ≤ f.marifoons)

/-- Art. 4.05 lid 4 en 8: uitluisteren. Een varend groot schip luistert uit, op een vaarweg van
bijlage 9 tegelijk op beide kanalen. Een klein schip met één marifoon luistert ook uit (eerste en
tweede volzin), met meer dan één marifoon ook gelijktijdig (derde volzin). -/
@[artikel "4.05" 4]
def art4_05_lid4_nageleefd (f : Art4_05_Feiten) : Bool :=
  let plicht := f.varend && f.ookSchipperVanSamenstel && !f.ontheffingLid7 &&
    (f.groot || decide (0 < f.marifoons))
  let dubbel := f.bijlage9 && (f.groot || decide (1 < f.marifoons))
  !plicht || (f.uitluisterenSchipSchip && (!dubbel || f.uitluisterenNautisch))

/-- **Een klein schip hoeft geen marifoon, maar wie er een heeft, moet luisteren** (4.05 lid 3, 4 en 8). Zonder ontheffing is een groot schip zonder marifoon altijd in overtreding. -/
theorem art4_05_kleinSchip (f : Art4_05_Feiten) :
    (f.groot = false → art4_05_lid3_nageleefd f = true ∧ (f.marifoons = 0 → art4_05_lid4_nageleefd f = true)) ∧
      (f.varend = true → f.groot = true → f.ookSchipperVanSamenstel = true → f.ontheffingLid7 = false → f.marifoons = 0 →
        art4_05_lid3_nageleefd f = false) := by
  refine ⟨fun h => ⟨by simp [art4_05_lid3_nageleefd, h], fun h0 => by simp [art4_05_lid4_nageleefd, h, h0]⟩, fun h1 h2 h3 h4 h5 => ?_⟩
  simp only [art4_05_lid3_nageleefd, h1, h2, h3, h4, h5]
  split <;> decide

/-- Art. 4.05 lid 4: het schip-schipkanaal is kanaal 10, tenzij een ander kanaal als blokkanaal
is aangewezen. -/
@[artikel "4.05" 4]
def art4_05_lid4_schipSchipKanaal (blokkanaal : Option Nat) : Nat := blokkanaal.getD 10

/-- Art. 4.05 lid 9: bij communicatieproblemen op rijksvaarwegen wordt Duits gebruikt; op de
vaarwegen van bijlage 11 mag ook Engels. -/
@[artikel "4.05" 9]
inductive Taal where
  | nederlands | duits | engels
  deriving DecidableEq, Repr

@[artikel "4.05" 9]
def art4_05_lid9_taalToegestaan (rijksvaarweg communicatieprobleem bijlage11 : Bool) (t : Taal) :
    Bool :=
  if rijksvaarweg && communicatieprobleem then t == .duits || (bijlage11 && t == .engels)
  else true

/-- Bevinding: lid 8 legt de uitluisterplicht op elk klein schip met een marifoon, ook als het
stilligt. Lid 4, waarnaar lid 8 verwijst, spreekt van "een varend groot schip"; het model leest
lid 8 als: voor een varend klein schip. -/
example : art4_05_lid4_nageleefd
    { varend := true, groot := false, marifoons := 1, bijlage9 := false,
      uitluisterenSchipSchip := false, uitluisterenNautisch := false } = false := rfl

/-! ## Art. 4.06: radar -/

/-- Feiten bij art. 4.06. -/
@[artikel "4.06"]
structure Art4_06_Feiten where
  /-- Lid 1 onder a: goedgekeurde radarinstallatie (of Inland ECDIS in navigatiemodus) en
  bochtaanwijzer, goed functionerend. Lid 3 en 4: een alternatief op aangewezen vaarwegen. -/
  goedgekeurdeRadarEnBochtaanwijzer : Bool
  /-- Lid 1 onder b: een persoon met een radarpatent of een specifieke radarvergunning aan boord. -/
  radarkwalificatie : Option Radarkwalificatie
  /-- Lid 1 onder b, tweede volzin: bij goed zicht om te oefenen. -/
  oefenenBijGoedZicht : Bool := false
  /-- Lid 2: (een klein schip) een goed functionerende marifoon voor de aangewezen kanalen. -/
  marifoon : Bool
  /-- Lid 5: ontheffing voor een niet-vrijvarende veerpont van lid 1 onder b. -/
  ontheffingVeerpont : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4.06 lid 1 en 2: een schip mag radar gebruiken. -/
@[artikel "4.06"]
def art4_06_radarToegestaan (v : Vaartuig) (f : Art4_06_Feiten) : Bool :=
  f.goedgekeurdeRadarEnBochtaanwijzer &&
    (f.radarkwalificatie.isSome || f.oefenenBijGoedZicht || f.ontheffingVeerpont) &&
    (!art1_01_A4_kleinSchip v || f.marifoon)

/-- **Bevinding: met een specifieke radarvergunning mag een snel schip zijn radar gebruiken, maar er niet mee varen.** Art. 4.06 en 6.32 noemen die
vergunning sinds 2025 naast het radarpatent, art. 1.09 lid 3 niet. Letterlijk moet de schipper van een snel schip dus het oude patent hebben, terwijl
art. 4.06 lid 8 hem verplicht radar te gebruiken. Waarschijnlijk is art. 1.09 bij de wijziging vergeten. -/
theorem art1_09_lid3_vergunningVergeten (f : Art4_06_Feiten) (tweede : Option Snelschipper) (snel : Bool)
    (ha : f.goedgekeurdeRadarEnBochtaanwijzer = true) :
    art4_06_radarToegestaan voorbeeldPassagiersspeedboot { f with radarkwalificatie := some .specifiekeVergunning } = true ∧
      art1_09_lid3_nageleefd voorbeeldPassagiersspeedboot ⟨true, some .specifiekeVergunning⟩ tweede snel = false := by
  have hk : art1_01_A4_kleinSchip voorbeeldPassagiersspeedboot = false := by decide
  have hs : art1_01_A5_snelSchip voorbeeldPassagiersspeedboot = true := by decide
  have hp : (Radarkwalificatie.specifiekeVergunning == .radarpatent) = false := by decide
  simp [art4_06_radarToegestaan, art1_09_lid3_nageleefd, art1_09_lid3_bevoegd, ha, hk, hs, hp]

/-- Art. 4.06 lid 7: een schip langer dan 110 m vaart alleen met radar en bochtaanwijzer volgens
lid 1. Lid 8: een snel schip gebruikt tijdens de vaart radar. -/
@[artikel "4.06" 7]
def art4_06_lid7_8_nageleefd (v : Vaartuig) (radarAanBoordVolgensLid1 radarInGebruik : Bool) :
    Bool :=
  (!decide (11000 < v.lengte) || radarAanBoordVolgensLid1) &&
    (!art1_01_A5_snelSchip v || radarInGebruik)

/-- **Radar aan boord hebben is niet genoeg voor een snel schip**: het moet hem gebruiken (lid 8). Een langer schip dan 110 m hoeft hem alleen te hebben (lid 7). -/
theorem art4_06_lid7_8_verschil :
    art4_06_lid7_8_nageleefd voorbeeldPassagiersspeedboot true false = false ∧
      art4_06_lid7_8_nageleefd { lengte := 11001, voortbeweging := .motor } true false = true ∧
      art4_06_lid7_8_nageleefd { lengte := 11001, voortbeweging := .motor } false false = false ∧
      art4_06_lid7_8_nageleefd { lengte := 11000, voortbeweging := .motor } false false = true := by decide

/-! ## Art. 4.07 en bijlage 4: Inland AIS -/

/-- Feiten bij art. 4.07. -/
@[artikel "4.07"]
structure Art4_07_Feiten where
  klasse : CemtKlasse
  /-- Lid 1 onder a: een schip van een duwstel of gekoppeld samenstel dat niet hoofdzakelijk voor
  de voortbeweging zorgt. -/
  nietVoortbewegendInSamenstel : Bool := false
  politieMetRadar : Bool := false
  /-- Lid 1 onder b, 2°: een Certificaat van Onderzoek of een certificaat dat volgens het Reglement onderzoek schepen op de Rijn als gelijkwaardig is
  erkend. -/
  certificaatVanOnderzoek : Bool := false
  /-- Lid 1 onder c: een duwbak of drijvend werktuig zonder eigen mechanische voortbeweging. -/
  zonderEigenVoortbeweging : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4.07 lid 1: het schip moet een goed functionerend Inland AIS-apparaat hebben. -/
@[artikel "4.07" 1]
def art4_07_lid1_aisPlicht (v : Vaartuig) (f : Art4_07_Feiten) : Bool :=
  f.klasse.tenMinste .I && !f.nietVoortbewegendInSamenstel && !f.zonderEigenVoortbeweging &&
    (!art1_01_A4_kleinSchip v || f.politieMetRadar || f.certificaatVanOnderzoek)

/-- Een plezierjacht van 12 m op een CEMT-klasse IV-vaarweg heeft geen AIS-plicht; een
binnenvaartschip van 110 m wel. -/
example : art4_07_lid1_aisPlicht { lengte := 1200, voortbeweging := .motor } { klasse := .IV } =
    false := rfl
example : art4_07_lid1_aisPlicht { lengte := 11000, voortbeweging := .motor } { klasse := .IV } =
    true := rfl

/-- Art. 4.07 lid 2: het apparaat staat permanent aan, met actuele gegevens, behalve: a. in door
de bevoegde autoriteit uitgezonderde, bouwkundig gescheiden wateren; b. bij politieschepen als
uitzenden de opdracht in gevaar kan brengen; c. stilliggend langs een vaarweg van klasse II of
lager. Schepen onder lid 1 onder a schakelen het apparaat uit zolang zij deel van het samenstel
zijn. -/
@[artikel "4.07" 2]
def art4_07_lid2_moetAan (f : Art4_07_Feiten) (uitzonderingWateren politieopdracht stilliggend :
    Bool) : Bool :=
  !f.nietVoortbewegendInSamenstel && !uitzonderingWateren && !(f.politieMetRadar && politieopdracht) &&
    !(stilliggend && !f.klasse.tenMinste .III)

/-- **Wie AIS moet hebben, moet het ook aan hebben**: buiten de uitzonderingen van lid 2 is een verplicht apparaat nooit uit. -/
theorem art4_07_lid1_2 (v : Vaartuig) (f : Art4_07_Feiten) (h : art4_07_lid1_aisPlicht v f = true) : art4_07_lid2_moetAan f false false false = true := by
  simp only [art4_07_lid1_aisPlicht, Bool.and_eq_true, Bool.not_eq_true'] at h
  simp [art4_07_lid2_moetAan, h.1.1.2]

/-- Bevinding: lid 2, laatste volzin, verwijst naar "het eerste lid, derde volzin, onderdeel a".
Lid 1 heeft twee volzinnen; de uitzonderingen a–c staan in de tweede. -/
theorem art4_07_lid2_uitschakelen :
    art4_07_lid2_moetAan { klasse := .Va, nietVoortbewegendInSamenstel := true } false false false =
      false := rfl

/-- Art. 4.07 lid 3 onder a–l: de gegevens die worden uitgezonden. -/
@[artikel "4.07" 3]
inductive AisGegeven where
  | userIdentifier | naam | scheepsOfSamensteltype | eniOfImo | lengte | breedte | positie
  | snelheidOverGrond | koersOverGrond | tijd | vaarstatus | referentiepunt
  deriving DecidableEq, Repr

@[artikel "4.07" 3]
def art4_07_lid3 : List AisGegeven :=
  [.userIdentifier, .naam, .scheepsOfSamensteltype, .eniOfImo, .lengte, .breedte, .positie,
   .snelheidOverGrond, .koersOverGrond, .tijd, .vaarstatus, .referentiepunt]

/-- Art. 4.07 lid 4: de gegevens die de schipper bij een wijziging onmiddellijk bijwerkt. -/
@[artikel "4.07" 4]
def art4_07_lid4 : List AisGegeven := [.lengte, .breedte, .scheepsOfSamensteltype, .vaarstatus,
  .referentiepunt]

/-- Wat de schipper moet bijwerken, wordt ook uitgezonden. -/
theorem art4_07_lid4_deelVanLid3 : art4_07_lid4.all art4_07_lid3.contains = true := by decide

/-- Art. 4.07 lid 6: een klein schip zonder ENI hoeft onderdeel d niet uit te zenden. -/
@[artikel "4.07" 6]
def art4_07_teZenden (klein heeftEni : Bool) : List AisGegeven :=
  if klein && !heeftEni then art4_07_lid3.filter (· != .eniOfImo) else art4_07_lid3

/-- Art. 4.07 lid 5 en 8: het type AIS-apparaat. -/
@[artikel "4.07" 5]
inductive AisType where
  | inland | klasseA | klasseB
  deriving DecidableEq, Repr

/-- Art. 4.07 lid 5 en 8: welk apparaat is toegestaan. Een klein schip dat AIS gebruikt: Inland,
klasse A of klasse B (met de genoemde normen, sinds 2025 met Richtlijn 2014/53/EU in plaats van 1999/5/EG). Een groot schip met AIS-plicht: Inland; op de
vaarwegen van bijlage 4 onder 3 ook klasse A. -/
@[artikel "4.07"]
def art4_07_typeToegestaan (klein bijlage4Vaarweg : Bool) : AisType → Bool
  | .inland => true
  | .klasseA => klein || bijlage4Vaarweg
  | .klasseB => klein

/-- **Een klein schip mag met goedkopere apparatuur toe en laat hooguit zijn nummer weg** (lid 5 en 6): naam en positie zendt het altijd uit. Klasse B is voor grote schepen nergens
genoeg (lid 8). -/
theorem art4_07_kleinSchip (eni vaarweg : Bool) :
    art4_07_typeToegestaan true vaarweg .klasseB = true ∧ art4_07_typeToegestaan false vaarweg .klasseB = false ∧
      (AisGegeven.eniOfImo ∈ art4_07_teZenden true eni ↔ eni = true) ∧ AisGegeven.positie ∈ art4_07_teZenden true eni ∧
      AisGegeven.naam ∈ art4_07_teZenden true eni ∧ art4_07_teZenden false eni = art4_07_lid3 := by cases eni <;> cases vaarweg <;> decide

/-- Art. 4.07 lid 7: een varend klein schip dat AIS gebruikt, heeft ook een werkende marifoon voor
schip-schip, ingeschakeld voor ontvangst. -/
@[artikel "4.07" 7]
def art4_07_lid7_nageleefd (kleinVarendMetAis marifoonOntvangst : Bool) : Bool :=
  !kleinVarendMetAis || marifoonOntvangst

/-- Bijlage 4 onder 1: de navigatiestatus. Waarden 9–13 zijn gereserveerd. -/
inductive Navigatiestatus where
  | onderwegOpMotor | voorAnker | nietManoeuvreerbaar | beperktManoeuvreerbaar
  | beperktDoorDiepgang | afgemeerd | aanDeGrond | vissen | onderZeil | aisSart | nietGedefinieerd
  deriving DecidableEq, Repr

def Navigatiestatus.code : Navigatiestatus → Nat
  | .onderwegOpMotor => 0 | .voorAnker => 1 | .nietManoeuvreerbaar => 2
  | .beperktManoeuvreerbaar => 3 | .beperktDoorDiepgang => 4 | .afgemeerd => 5
  | .aanDeGrond => 6 | .vissen => 7 | .onderZeil => 8 | .aisSart => 14 | .nietGedefinieerd => 15

/-- De navigatiestatus bij de toestand van art. 1.01 onder D. -/
def Navigatiestatus.vanToestand (onderZeil : Bool) : Toestand → Navigatiestatus
  | .varend => if onderZeil then .onderZeil else .onderwegOpMotor
  | .tenAnker => .voorAnker
  | .gemeerd => .afgemeerd
  | .vastgevaren => .aanDeGrond

/-- Bijlage 4 onder 2: het referentiepunt met de antenne-afstanden A (naar de boeg), B, C en D,
in hele meters. A + B is de lengte, C + D de breedte. -/
structure Referentiepunt where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  deriving DecidableEq, Repr

/-- Bijlage 4 onder 3 onder a–i: de vaarwegen waar een klasse A-apparaat mag. -/
def bijlage4_klasseA : List String :=
  ["Den Helder en Waddenzee", "Termunten, Delfzijl, Eemsmond, Scheveningen, Stellendam en Schelde-Rijnkanaal",
   "IJmuiden, Noordzeekanaal en IJ", "IJsselmeer, Markermeer en IJmeer",
   "Maasmond, Nieuwe Waterweg, Scheur, Nieuwe Maas, Beerkanaal, Hartelkanaal, Yangtzekanaal en Calandkanaal",
   "Noord, Oude Maas, Beneden Merwede, Dordtsche Kil, Hollands Diep en Moerdijk", "Oosterschelde",
   "Kanaal door Zuid-Beveland", "Westerschelde-havens"]

end Wetgeving.Binnenvaartpolitiereglement
