import Wetgeving.Rijk.Bekendmakingswet.H01.Beschikbaarheid
import Basis.Verwijzing
import Wetgeving.Rijk.Gemeentewet.H08.AlgemeneBepalingen
import Wetgeving.Rijk.Gemeentewet.H11.Burgemeester
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Straffen
import Wetgeving.Rijk.WetOpenbareManifestaties.H01.Begrippen
import Wetgeving.Rijk.WetWapensEnMunitie.H11a.Opsporing
import Wetgeving.Rijk.WetPolitiegegevens.H02.DagelijksePolitietaak
import Wetgeving.Rijk.Politiewet2012.H02.Gezag
import Wetgeving.Rijk.WetTijdelijkHuisverbod.H01.Huisverbod
import Wetgeving.Rijk.Wegenverkeerswet1994.H11.Aansprakelijkheid
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H08.VoorlopigeVoorziening
import Wetgeving.Rijk.BesluitBestuurlijkeBoeteOverlast.H01.Boete

/-!
# Gemeentewet, Titel III hoofdstuk IX: de bevoegdheid van de raad

Art. 147, 149, 149a, 151b, 151c, 151d, 154, 154a, 154b en 156.

Bron: BWBR0005416, toestand 1 oktober 2026 (`BWBR0005416_2026-10-01_0.xml`). <https://wetten.overheid.nl/BWBR0005416/2026-10-01>

De APV gebruikt dit hoofdstuk zo:

* art. 147 en 149 zijn de grondslag van de APV zelf (aanhef; toelichting bij 4:7, 5:25 en 6:1);
* art. 149a draagt APV 6:3 (binnentreden van woningen zonder toestemming);
* art. 151b, 151c, 151d en 154a dragen APV 2:76, 2:77, 2:79 en 2:75;
* art. 154 begrenst de strafmaxima van APV 6:1;
* art. 154b en 156 noemt de toelichting bij hoofdstuk 6 en 5:25.

Keuzes:
* Open normen ("in het belang van de gemeente nodig", "strikt noodzakelijk", "noodzakelijk",
  "redelijkerwijs niet op een andere geschikte wijze") zijn invoer (README, conventie 3).
* Een duur in maanden wordt met art. 88 Sr omgerekend: een maand is dertig dagen.
* Art. 151c lid 9: de vier weken gelden voor de beelden. De andere gegevens van het toezicht volgen art. 8
  Wet politiegegevens. "Vernietigd" lezen we zo dat beelden die voor de opsporing nodig zijn, daarvoor
  langer mogen worden gebruikt.
* Art. 151d lid 3: de verwijzing naar art. 9 Wet tijdelijk huisverbod geeft dezelfde bovengrens als de
  laatste zin van het lid zelf, vier weken na het opleggen.
-/

namespace Wetgeving.Gemeentewet

open WetboekVanStrafrecht (Strafbedreiging Boetecategorie BijkomendeStraf Duur Feitsoort)

/-! ## Art. 147: wie stelt verordeningen vast -/

/-- Art. 147 lid 1: de raad stelt verordeningen vast, tenzij de bevoegdheid bij de wet of door
de raad krachtens de wet aan het college of de burgemeester is toegekend. -/
@[artikel "147" 1]
def art147_lid1_vaststeller (toegekendAan : Option Orgaan) : Orgaan :=
  toegekendAan.getD .raad

/-- Art. 147 leden 2 en 3: de overige autonome bevoegdheden (art. 108 lid 1) berusten bij de
raad; de overige bevoegdheden in medebewind (art. 108 lid 2) bij het college, tenzij bij of
krachtens de wet aan de raad of de burgemeester toegekend. -/
@[artikel "147"]
def art147_overigeBevoegdheid (b : Art108_Bevoegdheid) (toegekendAan : Option Orgaan) : Orgaan :=
  match b with
  | .autonomie => .raad
  | .medebewind => toegekendAan.getD .college

/-- Zonder toekenning is de raad de regelgever. -/
theorem art147_lid1_raad : art147_lid1_vaststeller none = .raad := rfl

/-! ## Art. 149: de verordenende bevoegdheid -/

/-- Art. 149: de raad maakt de verordeningen die hij in het belang van de gemeente nodig
oordeelt; art. 121 begrenst dat: niet in strijd met hogere regelgeving. -/
@[artikel "149"]
def art149_raadMagVerordenen (nodigGeoordeeldInBelangVanGemeente inStrijdMetHogereRegeling : Bool) :
    Bool :=
  nodigGeoordeeldInBelangVanGemeente &&
    art121_verordeningToegestaan true inStrijdMetHogereRegeling

/-! ## Art. 149a: binnentreden van woningen -/

/-- De belangen van art. 149a: "handhaving van de openbare orde of veiligheid of … bescherming
van het leven of de gezondheid van personen". -/
@[artikel "149a"]
inductive Art149a_Belang where
  | openbareOrde
  | veiligheid
  | levenOfGezondheid
  deriving DecidableEq, Repr

/-- Art. 149a: de raad kan bij verordening de bevoegdheid verlenen een woning zonder
toestemming van de bewoner binnen te treden, voor toezichthouders of opsporingsambtenaren bij
een voorschrift dat tot een van de belangen strekt, als het toezicht of de opsporing dat
vereist. -/
@[artikel "149a"]
def art149a_verleenbaar (strektTot : Art149a_Belang → Bool) (toezichtOfOpsporingVereistHet : Bool) :
    Bool :=
  (strektTot .openbareOrde || strektTot .veiligheid || strektTot .levenOfGezondheid) &&
    toezichtOfOpsporingVereistHet

/-- Een voorschrift dat alleen een ander belang dient (bijvoorbeeld het uiterlijk aanzien),
kan geen binnentredingsbevoegdheid dragen. -/
theorem art149a_anderBelang (v : Bool) : art149a_verleenbaar (fun _ => false) v = false := rfl

/-! ## Art. 151b: veiligheidsrisicogebied -/

/-- Een aanwijzing als veiligheidsrisicogebied. De velden zijn de vereisten van leden 1–4;
de duur is het halfopen interval `van ≤ d < tot`. -/
@[artikel "151b"]
structure Art151b_Aanwijzing where
  /-- Lid 1: de raad heeft de bevoegdheid bij verordening verleend (APV 2:76). -/
  verleendBijVerordening : Bool
  /-- Lid 1: verstoring van de openbare orde door de aanwezigheid van wapens. -/
  verstoringDoorWapens : Bool
  /-- Lid 1: ernstige vrees voor het ontstaan daarvan. -/
  ernstigeVrees : Bool
  /-- Lid 2: wie deelnam aan het overleg van art. 13 lid 1 Politiewet 2012 dat aan de aanwijzing
  voorafging. -/
  overleg : List Politiewet2012.Art13_Deelnemer
  /-- Lid 3: duur en gebied zijn niet ruimer dan strikt noodzakelijk (open norm). -/
  striktNoodzakelijk : Bool
  /-- Lid 4: de beslissing is op schrift, omschrijft het gebied en vermeldt de duur. -/
  opSchriftMetGebiedEnDuur : Bool
  van : Dag
  tot : Dag
  deriving DecidableEq, Repr

/-- Art. 151b lid 1: de grond voor een aanwijzing. -/
@[artikel "151b" 1]
def Art151b_Aanwijzing.grond (a : Art151b_Aanwijzing) : Bool :=
  a.verstoringDoorWapens || a.ernstigeVrees

/-- Art. 151b leden 1–4: de aanwijzing is rechtmatig, voor een bepaalde (niet-lege) duur. -/
@[artikel "151b"]
def Art151b_Aanwijzing.rechtmatig (a : Art151b_Aanwijzing) : Bool :=
  a.verleendBijVerordening && a.grond && Politiewet2012.art13_driehoeksoverleg a.overleg &&
    a.striktNoodzakelijk && a.opSchriftMetGebiedEnDuur && decide (a.van < a.tot)

/-- Art. 151b lid 1, tweede zin: de bevoegdheden van de officier van justitie uit art. 50 lid 3, 51 lid 3
en 52 lid 3 Wet wapens en munitie. -/
@[artikel "151b" 1]
def art151b_lid1_officierBevoegdheden : List WetWapensEnMunitie.Onderzoek :=
  [.verpakking, .vervoermiddel, .kleding]

/-- Art. 151b lid 1: op dag `d` mag de officier van justitie die bevoegdheden toepassen. -/
@[artikel "151b" 1]
def Art151b_Aanwijzing.officierBevoegdOp (a : Art151b_Aanwijzing) (d : Dag) : Bool :=
  a.rechtmatig && decide (a.van ≤ d) && decide (d < a.tot)

/-- Art. 151b lid 1 met art. 50–52 Wet wapens en munitie: op dag `d` is dit bevel van de officier van
justitie geldig voor een plek in het gebied (`inGebied`). -/
@[artikel "151b" 1]
def Art151b_Aanwijzing.bevelGeldigOp (a : Art151b_Aanwijzing) (b : WetWapensEnMunitie.Bevel) (d : Dag)
    (inGebied : Bool) : Bool :=
  art151b_lid1_officierBevoegdheden.contains b.onderzoek &&
    b.geldig (a.officierBevoegdOp d && inGebied)

/-- Buiten de duur van de aanwijzing of buiten het gebied is geen enkel bevel tot preventief fouilleren
geldig. -/
theorem art151b_lid1_geenBevelBuitenGebied (a : Art151b_Aanwijzing) (b : WetWapensEnMunitie.Bevel)
    (d : Dag) (g : Bool) (h : (a.officierBevoegdOp d && g) = false) : a.bevelGeldigOp b d g = false := by
  simp [Art151b_Aanwijzing.bevelGeldigOp, WetWapensEnMunitie.Bevel.geldig, h]

/-- Art. 151b lid 6: zodra de grond geweken is, moet de burgemeester de aanwijzing intrekken,
en (lid 5) de raad en de officier daarvan op de hoogte brengen. -/
@[artikel "151b" 6]
def art151b_lid6_intrekkingVerplicht (grondGeweken : Bool) : Bool := grondGeweken

/-- Zonder overleg met de officier in de driehoek geen rechtmatige aanwijzing. -/
theorem art151b_lid2_overlegVereist (a : Art151b_Aanwijzing)
    (h : a.overleg.contains .officierVanJustitie = false) : a.rechtmatig = false := by
  have : Politiewet2012.art13_driehoeksoverleg a.overleg = false := by
    simp only [Politiewet2012.art13_driehoeksoverleg, List.all_cons, h, Bool.false_and, Bool.and_false]
  simp [Art151b_Aanwijzing.rechtmatig, this]

/-! ## Art. 151c: cameratoezicht -/

/-- De plaatsen waarop art. 151c lid 1 en 7 betrekking hebben. -/
@[artikel "151c"]
inductive Art151c_Plaats where
  /-- Een openbare plaats als bedoeld in art. 1 Wet openbare manifestaties. -/
  | openbarePlaatsWom
  /-- Een andere voor een ieder toegankelijke plaats die bij verordening is aangewezen. -/
  | aangewezenToegankelijkePlaats
  /-- Elke andere plaats. -/
  | andere
  deriving DecidableEq, Repr

/-- Kwalificatie van een plaats volgens art. 151c lid 1: eerst Wom art. 1 (open voor het
publiek, geen gebouw of besloten plaats), anders een bij verordening aangewezen plaats die voor
een ieder toegankelijk is. -/
@[artikel "151c"]
def art151c_plaats (openVoorPubliek : Bool) (p : Grondwet.Art6_Plaats)
    (voorIederToegankelijk bijVerordeningAangewezen : Bool) : Art151c_Plaats :=
  if WetOpenbareManifestaties.art1_openbarePlaats openVoorPubliek p then .openbarePlaatsWom
  else if voorIederToegankelijk && bijVerordeningAangewezen then .aangewezenToegankelijkePlaats
  else .andere

/-- Art. 151c lid 7: met de camera's worden alleen beelden gemaakt van de plaatsen van lid 1. -/
@[artikel "151c" 7]
def art151c_lid7_beeldenToegestaan : Art151c_Plaats → Bool
  | .andere => false
  | _ => true

/-- Een gebouw dat de verordening niet aanwijst, mag niet in beeld worden gebracht, ook al is
het voor het publiek toegankelijk. -/
theorem art151c_gebouwNietAangewezen (o t : Bool) (p : Grondwet.Art6_Plaats) (hp : p.gebouw = true) :
    art151c_lid7_beeldenToegestaan (art151c_plaats o p t false) = false := by
  have : ¬ WetOpenbareManifestaties.art1_openbarePlaats o p :=
    WetOpenbareManifestaties.art1_gebouw_geenOpenbarePlaats o p hp
  simp [art151c_plaats, this, art151c_lid7_beeldenToegestaan]

/-- Een besluit tot cameratoezicht (lid 1–6). -/
@[artikel "151c"]
structure Art151c_Besluit where
  /-- Lid 1: de raad heeft de bevoegdheid bij verordening verleend (APV 2:77). -/
  verleendBijVerordening : Bool
  /-- Lid 1: noodzakelijk in het belang van de handhaving van de openbare orde (open norm). -/
  noodzakelijk : Bool
  /-- Lid 2 onder a: het gebied, als de plaatsen die ertoe behoren. -/
  gebied : List Art151c_Plaats
  /-- Lid 2 onder b: de duur, als halfopen interval. -/
  van : Dag
  tot : Dag
  /-- Lid 6: de camera's zijn duidelijk kenbaar voor wie het gebied betreedt. -/
  kenbaar : Bool
  deriving DecidableEq, Repr

/-- Art. 151c leden 1, 2, 6 en 7: het besluit is rechtmatig. -/
@[artikel "151c"]
def Art151c_Besluit.rechtmatig (b : Art151c_Besluit) : Bool :=
  b.verleendBijVerordening && b.noodzakelijk && !b.gebied.isEmpty &&
    b.gebied.all art151c_lid7_beeldenToegestaan && decide (b.van < b.tot) && b.kenbaar

/-- Art. 151c lid 3: de periode waarin de camera's daadwerkelijk worden gebruikt. -/
@[artikel "151c" 3]
structure Art151c_Periode where
  van : Dag
  tot : Dag
  /-- Wie deelnam aan het overleg van art. 13 lid 1 Politiewet 2012 dat aan de vaststelling voorafging. -/
  overleg : List Politiewet2012.Art13_Deelnemer
  /-- De beelden worden in elk geval in deze periode rechtstreeks bekeken. -/
  rechtstreeksBekeken : Bool
  deriving DecidableEq, Repr

/-- Art. 151c lid 1–3, 6 en 7: op dag `d` mogen de camera's daadwerkelijk worden gebruikt. Het besluit is
rechtmatig, en de dag valt binnen de duur daarvan en binnen een periode die na het driehoeksoverleg is
vastgesteld. -/
@[artikel "151c"]
def Art151c_Besluit.magGebruikenOp (b : Art151c_Besluit) (p : Art151c_Periode) (d : Dag) : Bool :=
  b.rechtmatig && Politiewet2012.art13_driehoeksoverleg p.overleg && p.rechtstreeksBekeken &&
    decide (b.van ≤ d) && decide (d < b.tot) && decide (p.van ≤ d) && decide (d < p.tot)

/-- Art. 151c lid 9: de vastgelegde beelden worden na ten hoogste vier weken vernietigd. -/
@[artikel "151c" 9]
def art151c_lid9_bewaartermijnDagen : Nat := weken 4

/-- Art. 151c lid 8 en 9: wat bij het cameratoezicht wordt verwerkt. -/
@[artikel "151c" 9]
inductive Art151c_Gegeven where
  | beeld
  /-- Een ander gegeven, zoals een verslag van wat op de beelden te zien was. -/
  | ander
  deriving DecidableEq, Repr

/-- Art. 151c lid 9: mag een gegeven van datum `gemaakt` op datum `op` nog worden bewaard? Beelden ten
hoogste vier weken, in afwijking van art. 8 Wet politiegegevens; langer alleen voor de opsporing van een
strafbaar feit waarvoor concrete aanleiding bestaat. Voor andere gegevens geldt art. 8 lid 6 van die wet:
zolang noodzakelijk, en ten hoogste vijf jaar. -/
@[artikel "151c" 9]
def art151c_lid9_bewarenToegestaan (g : Art151c_Gegeven) (gemaakt op : Datum)
    (noodzakelijkPolitietaak concreteAanleidingOpsporing : Bool) : Bool :=
  concreteAanleidingOpsporing || match g with
    | .beeld => decide (op.nr ≤ gemaakt.nr + art151c_lid9_bewaartermijnDagen)
    | .ander => WetPolitiegegevens.art8_lid6_aanwezig gemaakt op noodzakelijkPolitietaak

/-- Zonder aanleiding tot opsporing is dag 29 te laat voor een beeld, maar niet voor een ander gegeven dat
de politie nog nodig heeft. -/
example : art151c_lid9_bewarenToegestaan .beeld ⟨2024, 1, 12⟩ ⟨2024, 2, 9⟩ true false = true ∧
    art151c_lid9_bewarenToegestaan .beeld ⟨2024, 1, 11⟩ ⟨2024, 2, 9⟩ true false = false ∧
    art151c_lid9_bewarenToegestaan .beeld ⟨2024, 1, 11⟩ ⟨2024, 2, 9⟩ true true = true ∧
    art151c_lid9_bewarenToegestaan .ander ⟨2024, 1, 11⟩ ⟨2024, 2, 9⟩ true false = true := by decide

/-- Art. 151c lid 4: wie de camera's bedient: "de onder zijn gezag staande politie", dus geen gemeentelijke toezichthouder of
beveiliger. -/
@[artikel "151c" 4]
inductive Art151c_Uitvoerder where
  | politie (onderGezagBurgemeester : Bool)
  | ander
  deriving DecidableEq, Repr

@[inherit_doc Art151c_Uitvoerder, artikel "151c" 4]
def Art151c_Uitvoerder.toegestaan : Art151c_Uitvoerder → Bool
  | .politie g => g
  | .ander => false

/-- Art. 151c lid 10: waarover bij of krachtens AMvB regels kunnen worden gesteld: a de camera's en hulpmiddelen, b de personen en
c de ruimten. -/
@[artikel "151c" 10]
inductive Art151c_Lid10_Onderwerp where
  | apparatuur | personen | ruimten
  deriving DecidableEq, Repr

/-- Art. 151c lid 5: zodra de inzet niet langer noodzakelijk is, trekt de burgemeester het
besluit in. -/
@[artikel "151c" 5]
def art151c_lid5_intrekkingVerplicht (nogNoodzakelijk : Bool) : Bool := !nogNoodzakelijk

/-! ## Art. 151d: woonoverlast -/

/-- Art. 151d lid 1: tot wie de zorgplicht zich richt: wie een woning of bijbehorend erf gebruikt, of
haar tegen betaling in gebruik geeft. In de tekst die sinds 1 januari 2021 geldt (Stb. 2020, 460) maakt
het niet uit of de feitelijke gebruiker als ingezetene is ingeschreven. -/
@[artikel "151d" 1]
def art151d_lid1_gebruikerOfVerhuurder (gebruikt geeftTegenBetalingInGebruik : Bool) : Bool :=
  gebruikt || geeftTegenBetalingInGebruik

/-- Art. 151d lid 1: de zorgplicht die de raad bij verordening kan opleggen aan wie een woning
of erf gebruikt of tegen betaling in gebruik geeft. Overtreding: door gedragingen in of vanuit
de woning of het erf, of in de onmiddellijke nabijheid, ontstaat ernstige en herhaaldelijke
hinder voor omwonenden. -/
@[artikel "151d" 1]
def art151d_lid1_overtreding (gebruikerOfVerhuurder gedragingInVanuitOfNabij ernstig
    herhaaldelijk voorOmwonenden : Bool) : Bool :=
  gebruikerOfVerhuurder && gedragingInVanuitOfNabij && ernstig && herhaaldelijk && voorOmwonenden

/-- Art. 151d lid 2, eerste zin: de last onder bestuursdwang wegens overtreding van de
zorgplicht legt de burgemeester op. -/
@[artikel "151d" 2]
def art151d_lid2_orgaan : Orgaan := .burgemeester

/-- Art. 151d lid 2 is een bijzondere regel: ook als het college de verordening uitvoert (en
art. 125 lid 2 dus het college zou aanwijzen), is de burgemeester bevoegd. -/
theorem art151d_lid2_bijzonder :
    art125_bestuursdwangOrgaan .college = .college ∧ art151d_lid2_orgaan = .burgemeester :=
  ⟨rfl, rfl⟩

/-- Art. 151d lid 2, tweede zin: alleen als de hinder redelijkerwijs niet op een andere
geschikte wijze kan worden tegengegaan, en met inachtneming van de verordening. -/
@[artikel "151d" 2]
def art151d_lid2_lastToegestaan (overtreding nietOpAndereGeschikteWijze volgtVerordening : Bool) :
    Bool :=
  overtreding && nietOpAndereGeschikteWijze && volgtVerordening

/-- Art. 151d lid 3: het aanwezigheidsverbod geldt tien dagen. -/
@[artikel "151d" 3]
def art151d_lid3_verbodDagen : Nat := 10

/-- Art. 151d lid 3: bij ernstige vrees voor verdere overtreding verlengbaar tot ten hoogste
vier weken. -/
@[artikel "151d" 3]
def art151d_lid3_maximumDagen : Nat := weken 4

/-- Art. 151d lid 3 met art. 2 lid 1, 9 lid 1 en 13 Wet tijdelijk huisverbod: een toegestane looptijd van
het aanwezigheidsverbod in dagen. -/
@[artikel "151d" 3]
def art151d_lid3_looptijdToegestaan (dagen : Nat) (verlengdWegensErnstigeVrees : Bool) : Bool :=
  WetTijdelijkHuisverbod.looptijdToegestaan dagen verlengdWegensErnstigeVrees

/-- De looptijden van lid 3 zelf zijn dezelfde als die van de Wet tijdelijk huisverbod. -/
theorem art151d_lid3_zelfdeLooptijd :
    art151d_lid3_verbodDagen = WetTijdelijkHuisverbod.art2_lid1_dagen ∧
    art151d_lid3_maximumDagen = WetTijdelijkHuisverbod.art9_lid1_maximumDagen := ⟨rfl, rfl⟩

/-- Art. 151d lid 3: een verbod duurt nooit langer dan 28 dagen. -/
theorem art151d_lid3_hoogstens28 (n : Nat) (v : Bool) (h : art151d_lid3_looptijdToegestaan n v = true) :
    n ≤ 28 := WetTijdelijkHuisverbod.looptijd_hoogstens28 n v h

/-- Art. 151d lid 3: een verbod om aanwezig te zijn in of bij de woning of op of bij het erf. -/
@[artikel "151d" 3]
structure Art151d_Verbod where
  dagen : Nat := 10
  verlengdWegensErnstigeVrees : Bool := false
  opgelegd : Datum
  /-- Geboortedatum van degene aan wie het wordt opgelegd. -/
  geboren : Datum
  meerderjarigVerklaard : Bool := false
  /-- Wat het verbod bevat. Onder c (contactpersonen) is niet van toepassing. -/
  inhoud : WetTijdelijkHuisverbod.Art2_Lid4_Inhoud := ⟨true, true, false⟩
  deriving DecidableEq, Repr

/-- Art. 151d lid 3 met art. 2 lid 2 en lid 4 onder a en b, en art. 9 Wet tijdelijk huisverbod: het verbod
is toegestaan. -/
@[artikel "151d" 3]
def Art151d_Verbod.toegestaan (v : Art151d_Verbod) : Bool :=
  art151d_lid3_looptijdToegestaan v.dagen v.verlengdWegensErnstigeVrees &&
    WetTijdelijkHuisverbod.art2_lid2_meerderjarig v.geboren v.opgelegd v.meerderjarigVerklaard &&
    v.inhoud.a_b

/-- Art. 151d lid 3 met art. 13 Wet tijdelijk huisverbod: de dag waarop het verbod eindigt, ook als dat in
een weekend is. -/
@[artikel "151d" 3]
def Art151d_Verbod.einde (v : Art151d_Verbod) : Dag :=
  WetTijdelijkHuisverbod.einde v.opgelegd.nr v.dagen v.verlengdWegensErnstigeVrees

/-- Art. 151d lid 3 met art. 5 Wet tijdelijk huisverbod: de burgemeester meldt de raad voor rechtsbijstand dat
een raadsman nodig is. -/
@[artikel "151d" 3]
def art151d_lid3_raadsmanMelden (heeftRaadsman wenstDesgevraagd : Bool) : Bool :=
  WetTijdelijkHuisverbod.art5_lid1_meldenAanRaad heeftRaadsman wenstDesgevraagd

/-- Art. 151d lid 3 met art. 6 Wet tijdelijk huisverbod: de behandeling van een verzoek om voorlopige
voorziening tegen het verbod. -/
@[artikel "151d" 3]
def art151d_lid3_voorziening : Awb.Voorzieningregime := WetTijdelijkHuisverbod.art6_regime

/-- Art. 151d lid 3 met art. 8 lid 1 onder a en b Wet tijdelijk huisverbod: wie een afschrift van de uitspraak
krijgt. Onderdeel c (Veilig Thuis) is niet van toepassing. -/
@[artikel "151d" 3]
def art151d_lid3_afschrift (o : WetTijdelijkHuisverbod.Art8_Ontvanger) : Bool :=
  o != .veiligThuis && WetTijdelijkHuisverbod.art8_lid1_ontvangt false o

/-- Tegen een aanwezigheidsverbod is een voorlopige voorziening gratis. -/
example : art151d_lid3_voorziening.verschuldigd .natuurlijk = 0 := by decide

/-- Een minderjarige kan geen aanwezigheidsverbod krijgen. -/
theorem art151d_lid3_nietAanMinderjarige (v : Art151d_Verbod)
    (m : BurgerlijkWetboek.art1_233_minderjarig v.geboren v.opgelegd v.meerderjarigVerklaard = true) :
    v.toegestaan = false := by
  simp [Art151d_Verbod.toegestaan, WetTijdelijkHuisverbod.art2_lid2_meerderjarig, m]

/-! ## Art. 154: strafbaarstelling -/

/-- Art. 154 lid 1: het hoogste wat de raad mag stellen: hechtenis van ten hoogste drie
maanden of geldboete van de tweede categorie. -/
@[artikel "154" 1]
def art154_lid1_maximum : Strafbedreiging where
  hechtenis := some (.maanden 3)
  geldboete := .categorie .tweede

/-- Art. 154 lid 1: blijft de strafbedreiging binnen het maximum? Bijkomend is alleen
openbaarmaking van de rechterlijke uitspraak toegestaan ("geen andere … straf"). Gevangenisstraf is een andere en zwaardere straf dan hechtenis. Een vast
bedrag (art. 23 lid 6 Sr) mag niet boven de tweede categorie uitkomen. Een maand is dertig dagen (art. 88 Sr). -/
@[artikel "154" 1]
def art154_lid1_toegestaan (s : Strafbedreiging) (bijkomend : List BijkomendeStraf := []) : Bool :=
  s.gevangenisstraf.isNone && (match s.hechtenis with
    | none => true
    | some d => decide (d.inDagen ≤ WetboekVanStrafrecht.maand 3)) &&
  (match s.geldboete with
    | .categorie c => decide (c.nummer ≤ 2)
    | .bedrag e => decide (e ≤ WetboekVanStrafrecht.art23_lid4_bedrag .tweede)
    | .geen => true) &&
  bijkomend.all (· == .openbaarmakingUitspraak)

/-- Het maximum zelf is toegestaan. -/
theorem art154_lid1_maximumToegestaan : art154_lid1_toegestaan art154_lid1_maximum = true := by
  decide

/-- **Een gemeente kan niet met de gevangenis dreigen**, hoe kort ook: art. 154 noemt alleen hechtenis en geldboete. -/
theorem art154_lid1_geenGevangenisstraf (s : Strafbedreiging) (g : WetboekVanStrafrecht.Gevangenisstraf) (l : List BijkomendeStraf) :
    art154_lid1_toegestaan { s with gevangenisstraf := some g } l = false := by simp [art154_lid1_toegestaan]

/-- Hechtenis van vier maanden of een boete van de derde categorie gaat te ver. -/
example : art154_lid1_toegestaan { hechtenis := some (.maanden 4) } = false ∧
    art154_lid1_toegestaan { geldboete := .categorie .derde } = false ∧
    art154_lid1_toegestaan { hechtenis := some (.dagen 90) } [.openbaarmakingUitspraak] = true ∧
    art154_lid1_toegestaan {} [.verbeurdverklaring] = false := by decide

/-- Art. 154 lid 2: bij overtreding van voorschriften over het plaatsen of laten staan van motorrijtuigen op
parkeerterreinen of weggedeelten van art. 225 kan de eigenaar of houder worden gestraft, met
overeenkomstige toepassing van art. 181 en 182 Wegenverkeerswet 1994. Lid 1 van die artikelen vraagt een
overtreding van de Wegenverkeerswet; daarvoor komt hier de gemeentelijke overtreding in de plaats. -/
@[artikel "154" 2]
def art154_lid2_eigenaarStrafbaar (parkeervoorschriftArt225 krachtensLid1Strafbaar : Bool)
    (z : Wegenverkeerswet1994.Eigenaarzaak) (a : Wegenverkeerswet1994.Afdoening) : Bool :=
  parkeervoorschriftArt225 &&
    Wegenverkeerswet1994.art181_182_strafbaar { z with strafbareOvertreding := krachtensLid1Strafbaar } a

/-- Buiten art. 225 is de eigenaar van een geparkeerde auto niet aansprakelijk voor de onbekende
bestuurder. -/
theorem art154_lid2_alleenArt225 (s : Bool) (z : Wegenverkeerswet1994.Eigenaarzaak)
    (a : Wegenverkeerswet1994.Afdoening) : art154_lid2_eigenaarStrafbaar false s z a = false := rfl

/-- Art. 154 lid 3: de feiten zijn overtredingen. -/
@[artikel "154" 3]
def art154_lid3_feitsoort : Feitsoort := .overtreding

/-! ## Art. 154a: bestuurlijke ophouding -/

/-- Een beslissing tot bestuurlijke ophouding. -/
@[artikel "154a"]
structure Art154a_Ophouding where
  /-- Lid 1: de raad heeft de bevoegdheid bij verordening verleend (APV 2:75). -/
  verleendBijVerordening : Bool
  /-- Lid 2 onder a: het voorschrift is door de raad daartoe aangewezen en strekt tot
  handhaving van de openbare orde of beperking van gevaar in omstandigheden van art. 175. -/
  voorschriftAangewezen : Bool
  /-- Lid 2 onder a: de personen leven het voorschrift groepsgewijs niet na. -/
  groepsgewijsNietNageleefd : Bool
  /-- Lid 2 onder b: noodzakelijk ter voorkoming van voortzetting of herhaling, en naleving kan
  niet op andere geschikte wijze worden verzekerd (open normen). -/
  noodzakelijkEnSubsidiair : Bool
  /-- Lid 3: op schrift, vooraf of (bij spoed) alsnog zo spoedig mogelijk. -/
  opSchrift : Bool
  /-- Lid 4: de beschikking vermeldt het voorschrift. -/
  vermeldtVoorschrift : Bool
  /-- Lid 5: de groep heeft gelegenheid gehad alsnog na te leven. -/
  gelegenheidTotNaleving : Bool
  /-- Lid 7: de duur van de ophouding in minuten. -/
  duurMinuten : Nat
  deriving DecidableEq, Repr

/-- Art. 154a lid 7: ten hoogste twaalf uren. -/
@[artikel "154a" 7]
def art154a_lid7_maximumMinuten : Nat := 12 * 60

/-- Art. 154a leden 1–5 en 7: de ophouding is rechtmatig. -/
@[artikel "154a"]
def Art154a_Ophouding.rechtmatig (o : Art154a_Ophouding) : Bool :=
  o.verleendBijVerordening && o.voorschriftAangewezen && o.groepsgewijsNietNageleefd &&
    o.noodzakelijkEnSubsidiair && o.opSchrift && o.vermeldtVoorschrift &&
    o.gelegenheidTotNaleving && decide (o.duurMinuten ≤ art154a_lid7_maximumMinuten)

/-- Een rechtmatige ophouding duurt nooit langer dan twaalf uur. -/
theorem art154a_lid7_hoogstensTwaalfUur (o : Art154a_Ophouding) (h : o.rechtmatig = true) :
    o.duurMinuten ≤ 720 := by
  simp only [Art154a_Ophouding.rechtmatig, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

/-- Art. 154a lid 10 onder a–c: de behandeling van een verzoek om voorlopige voorziening tegen de ophouding, in
afwijking van art. 8:82 lid 1, 8:83 lid 1 en 8:84 lid 1 Awb. -/
@[artikel "154a" 10]
def art154a_lid10_regime : Awb.Voorzieningregime where
  griffierecht := false
  horen := .zoMogelijkTijdensOphouding
  uitspraak := .onmiddellijkNaHoren none

/-- Art. 154a lid 10, aanhef, met art. 8:81 Awb: een voorziening tegen de beschikking tot ophouding is
mogelijk. -/
@[artikel "154a" 10]
def art154a_lid10_kanTreffen (hoofdzaak : Option Awb.Hoofdzaak) (v : Awb.Verzoeker)
    (onverwijldeSpoed : Bool) : Bool :=
  Awb.art8_81_kanTreffen hoofdzaak v onverwijldeSpoed

/-- Art. 154a lid 12: ook de anderen die op grond van dezelfde beschikking zijn opgehouden kunnen vrijkomen, als
een verzoek wordt toegewezen omdat de beschikking naar voorlopig oordeel onrechtmatig is. -/
@[artikel "154a" 12]
def art154a_lid12_allenVrij (u : Awb.Voorzieninguitspraak) (beschikkingOnrechtmatig : Bool) : Bool :=
  beschikkingOnrechtmatig && match u with
    | .toewijzing _ => true
    | _ => false

/-- Anders dan bij een huisverbod kan de rechter de uitspraak over een ophouding nooit uitstellen. -/
theorem art154a_lid10_geenUitstel (uren : Nat) (b s : Bool) :
    art154a_lid10_regime.uitspraak.opTijd uren b s = (uren == 0) := by
  simp [art154a_lid10_regime, Awb.Uitspraakmoment.opTijd]

/-- De zorg voor de opgehouden personen (art. 154a lid 6, 8 en 9). -/
@[artikel "154a" 6, artikel "154a" 8, artikel "154a" 9]
structure Art154a_Uitvoering where
  /-- Lid 6: er is zo spoedig mogelijk een verslag opgesteld. -/
  verslag : Bool
  /-- Lid 8: de plaats is geschikt voor de opvang. -/
  plaatsGeschikt : Bool
  /-- Lid 9: ieder kon zijn gegevens laten vastleggen als bewijs van de ophouding. -/
  gegevensVastgelegd : Bool
  /-- Lid 9: "voor zover mogelijk". -/
  vastleggenMogelijk : Bool
  deriving DecidableEq, Repr

@[inherit_doc Art154a_Uitvoering, artikel "154a" 6, artikel "154a" 8, artikel "154a" 9]
def Art154a_Uitvoering.zorgvuldig (u : Art154a_Uitvoering) : Bool :=
  u.verslag && u.plaatsGeschikt && (!u.vastleggenMogelijk || u.gegevensVastgelegd)

/-- Art. 154a lid 11 en 13: de rechter let, in de voorlopige voorziening en in beroep, ook op de uitvoering jegens de verzoeker. Een
rechtmatige beschikking die slecht is uitgevoerd, houdt dus geen stand. -/
@[artikel "154a" 11, artikel "154a" 13]
def art154a_lid11_rechtmatig (o : Art154a_Ophouding) (u : Art154a_Uitvoering) : Bool := o.rechtmatig && u.zorgvuldig

/-- Art. 154a lid 12 en 13: alle opgehouden personen vrijlaten kan alleen de voorzieningenrechter. Lid 13 verklaart voor het beroep
alleen lid 11 van toepassing. -/
@[artikel "154a" 12, artikel "154a" 13]
def art154a_lid13_vrijlatingAllen (inVoorlopigeVoorziening : Bool) : Bool := inVoorlopigeVoorziening

/-! ## Art. 154b: bestuurlijke boete overlast in de openbare ruimte -/

/-- Art. 154b lid 4: het college legt de boete op, de burgemeester als de boete dient tot
handhaving van regels die hij uitvoert. Dat is dezelfde verdeling als bij bestuursdwang
(art. 125 leden 2 en 3). -/
@[artikel "154b" 4]
def art154b_lid4_orgaan (uitvoerderVanDeRegels : Orgaan) : Orgaan :=
  art125_bestuursdwangOrgaan uitvoerderVanDeRegels

/-- Art. 154b lid 6: het maximum per gedraging, in euro: de eerste categorie voor een natuurlijk
persoon, € 2250 voor een rechtspersoon. -/
@[artikel "154b" 6]
def art154b_lid6_maximum (rechtspersoon : Bool) : Nat :=
  if rechtspersoon then 2250 else WetboekVanStrafrecht.art23_lid4_bedrag .eerste

/-- Art. 154b lid 1: het voorschrift waarvan de overtreding met een bestuurlijke boete wordt bestraft. -/
@[artikel "154b" 1]
inductive Art154b_Voorschrift where
  /-- a: over gedragingen die tot overlast in de openbare ruimte kunnen leiden; `uitgezonderd`: het
  onderwerp van art. 2 van het besluit, als het voorschrift daarop betrekking heeft. -/
  | overlast (uitgezonderd : Option BesluitBestuurlijkeBoeteOverlast.Art2_Uitgezonderd)
  /-- b: gesteld op grond van art. 10.23–10.26 en 10.28 Wet milieubeheer; `onderwerp`: dat van art. 3 van
  het besluit. -/
  | afval (onderwerp : Option BesluitBestuurlijkeBoeteOverlast.Art3_Afvalvoorschrift)
  deriving DecidableEq, Repr

/-- Art. 154b lid 1: voor overtreding kan de raad een bestuurlijke boete invoeren. -/
@[artikel "154b" 1]
def art154b_lid1_beboetbaar (v : Art154b_Voorschrift) (strafbaarGesteld : Bool) : Bool :=
  strafbaarGesteld && match v with
    | .overlast u => !BesluitBestuurlijkeBoeteOverlast.art2_uitgezonderd u
    | .afval o => o.isSome

/-- Art. 154b lid 6: de hoogte van de boete. Het bedrag van het besluit gaat voor; staat het voorschrift daar
niet in (`nummer`), of is de overtreder een rechtspersoon, dan geldt het bedrag van de raad, tot het
maximum. `none`: er is geen geldig bedrag. -/
@[artikel "154b" 6]
def art154b_lid6_bedrag (nummer : Option BesluitBestuurlijkeBoeteOverlast.Nummer)
    (bedragRaad : Option Nat) (rechtspersoon : Bool) : Option Nat :=
  match nummer.bind (BesluitBestuurlijkeBoeteOverlast.art4_bedrag · rechtspersoon) with
  | some b => some b
  | none => bedragRaad.filter fun b => decide (b ≤ art154b_lid6_maximum rechtspersoon)

/-- Alle bedragen van het besluit blijven onder het maximum voor natuurlijke personen. -/
theorem art154b_lid6_besluitBinnenMaximum :
    BesluitBestuurlijkeBoeteOverlast.bijlage.all
      (fun r => decide (r.boete ≤ art154b_lid6_maximum false)) = true := by decide +kernel

/-- Wildplassen kost € 170, wat de raad ook bepaalt. Voor een rechtspersoon telt wel het bedrag van de raad.
Samenscholing kan niet met een bestuurlijke boete worden bestraft. -/
example : art154b_lid6_bedrag (some (.a 18 0)) (some 200) false = some 170 ∧
    art154b_lid6_bedrag (some (.a 30 0)) (some 1000) true = some 1000 ∧
    art154b_lid6_bedrag none (some 600) false = none ∧
    art154b_lid1_beboetbaar (.overlast (some .samenscholingen)) true = false := by decide +kernel

/-- Art. 154b lid 7: geen boete onder de twaalf jaar; gehalveerd onder de zestien jaar. De
leeftijd is die ten tijde van de overtreding. -/
@[artikel "154b" 7]
def art154b_lid7_boete (leeftijd bedrag : Nat) : Option Nat :=
  if leeftijd < 12 then none
  else if leeftijd < 16 then some (bedrag / 2)
  else some bedrag

/-- Art. 154b lid 3: een intrekkingsbesluit treedt niet eerder in werking dan twaalf maanden
na bekendmaking. -/
@[artikel "154b" 3]
def art154b_lid3_wachttijdMaanden : Nat := 12

/-- Op de peildatum ligt het maximum voor een rechtspersoon boven de eerste categorie
(€ 2250 tegen € 550). -/
theorem art154b_lid6_rechtspersoonHoger : art154b_lid6_maximum false < art154b_lid6_maximum true := by
  decide

/-! ## Art. 156: overdracht van bevoegdheden -/

/-- Art. 156 lid 1: aan wie de raad bevoegdheden kan overdragen. De burgemeester hoort er
niet bij. -/
@[artikel "156" 1]
inductive Art156_Ontvanger where
  | college
  | bestuurscommissie
  deriving DecidableEq, Repr

/-- De bevoegdheden waarover art. 156 leden 2 en 3 iets zeggen. -/
@[artikel "156"]
inductive Art156_Bevoegdheid where
  /-- Lid 2 onder a–d, f en g: rekenkamer, onderzoek, begroting, jaarrekening, financiële
  verordeningen (art. 212, 213, 213a) en aanwijzing van accountants. -/
  | financieelOfControle
  /-- Lid 2 onder e: het stellen van straf op overtreding van gemeentelijke verordeningen. -/
  | strafstelling
  /-- Lid 2 onder h: heffing van belastingen; `uitgezonderd` voor de daar genoemde heffingen
  (art. 225, precario, rioolheffing, art. 229, andere wetten, art. 15.33 Wm). -/
  | belastingheffing (uitgezonderd : Bool)
  /-- Lid 3: vaststellen van een verordening die door strafbepaling of bestuursdwang wordt
  gehandhaafd; `nadereRegels`: alleen nadere regels over in de verordening aangewezen
  onderwerpen. -/
  | gehandhaafdeVerordening (nadereRegels : Bool)
  | overig
  deriving DecidableEq, Repr

/-- Art. 156: kan de raad de bevoegdheid overdragen? Ook in andere gevallen niet als de aard
van de bevoegdheid zich ertegen verzet (lid 1, open norm). -/
@[artikel "156"]
def art156_overdraagbaar (b : Art156_Bevoegdheid) (aardVerzetZich : Bool) : Bool :=
  !aardVerzetZich &&
    match b with
    | .financieelOfControle => false
    | .strafstelling => false
    | .belastingheffing u => u
    | .gehandhaafdeVerordening n => n
    | .overig => true

/-- Art. 156 lid 2 onder a–h: wat de raad "in ieder geval niet" kan overdragen, met het artikel dat de bevoegdheid geeft. -/
@[artikel "156" 2]
def art156_lid2_onderdelen : List (Char × List String × Art156_Bevoegdheid) :=
  [('a', ["81a"], .financieelOfControle), ('b', ["155a", "155g"], .financieelOfControle), ('c', ["189"], .financieelOfControle),
    ('d', ["198"], .financieelOfControle), ('e', ["154"], .strafstelling), ('f', ["212", "213", "213a"], .financieelOfControle),
    ('g', ["213"], .financieelOfControle), ('h', ["216"], .belastingheffing false)]

/-- Geen van de onderdelen is overdraagbaar, ook niet als de aard van de bevoegdheid zich er niet tegen verzet. -/
theorem art156_lid2_nooit : art156_lid2_onderdelen.all (fun o => !art156_overdraagbaar o.2.2 false) = true := by decide

/-- Art. 156 lid 2 onder h: de heffingen die de raad wel aan een ander orgaan kan overlaten. -/
@[artikel "156" 2]
inductive Art156_Heffing where
  /-- Art. 225. -/
  | parkeerbelasting
  | precariobelasting
  /-- Art. 228a. -/
  | rioolheffing
  /-- Art. 229. -/
  | rechten
  | krachtensAndereWet
  /-- Art. 15.33 Wet milieubeheer. -/
  | afvalstoffenheffing
  /-- Elke andere belasting, zoals de onroerendezaakbelastingen. -/
  | overige
  deriving DecidableEq, Repr

@[inherit_doc Art156_Heffing, artikel "156" 2]
def Art156_Heffing.overdraagbaar (h : Art156_Heffing) : Bool := art156_overdraagbaar (.belastingheffing (h != .overige)) false

vereist WetMilieubeheer art "15.33" voor Art156_Heffing omdat "de afvalstoffenheffing"

/-- Art. 156 lid 4 en 165 lid 2: een overdrachtsbesluit wordt bekendgemaakt en beschikbaar gehouden als een verordening. -/
@[artikel "156" 4, artikel "165" 2]
def overdrachtBekendgemaakt (b : Bekendmakingswet.Beschikbaarstelling) : Bool := b.voldoet

/-- Een overdracht die alleen als losse pdf te vinden is, voldoet niet. -/
theorem overdracht_geconsolideerd (b : Bekendmakingswet.Beschikbaarstelling) (h : overdrachtBekendgemaakt b = true) : b.uitgezonderd = true ∨ b.geconsolideerd = true := by
  simp only [overdrachtBekendgemaakt, Bekendmakingswet.Beschikbaarstelling.voldoet, Bool.or_eq_true, Bool.and_eq_true] at h
  exact h.imp id (·.1.1.1)

/-- Art. 156 lid 2 onder e met art. 154 lid 1: de raad stelt zelf de straf, ook op
verordeningen van organen waaraan hij verordenende bevoegdheid heeft overgedragen. -/
theorem art156_strafstellingBijRaad (v : Bool) : art156_overdraagbaar .strafstelling v = false := by
  cases v <;> rfl

/-- Art. 156 lid 3: een gehandhaafde verordening zelf gaat niet over, alleen nadere regels. -/
theorem art156_lid3_alleenNadereRegels (v : Bool) :
    art156_overdraagbaar (.gehandhaafdeVerordening false) v = false := by
  cases v <;> rfl

end Wetgeving.Gemeentewet
