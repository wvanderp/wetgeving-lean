import Wetgeving.Rijk.WetOpDeRechterlijkeIndeling.H01.Gerechten
import Wetgeving.Rijk.WetOpDeRechterlijkeOrganisatie.H01.Begrippen
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek1.Uitdrukkingen

/-!
# Wetboek van Strafvordering, Boek 1, titel I: strafvordering in het algemeen (art. 1–20)

Bron: BWBR0001903, toestand 2024-01-01_0, geldend op 9 februari 2024.

Art. 11 bestaat in de officiële tekst nog als nummer, met als enige inhoud "Vervallen". Art. 21–25 staan in
`Boek1/Raadkamer.lean`.
-/

namespace Wetgeving.WetboekVanStrafvordering

open Wetgeving.WetOpDeRechterlijkeIndeling (Rechtbank Gerechtshof)

/-- Art. 1: strafvordering heeft alleen plaats op de wijze bij de wet voorzien. -/
@[artikel "1"]
def art1_strafvorderingToegestaan (bijWetVoorzien : Bool) : Bool := bijWetVoorzien

/-! ## Art. 2–6: welke rechtbank -/

/-- Waarom een rechtbank bevoegd is (art. 2 lid 1), in de volgorde van de wet. -/
@[artikel "2" 1]
inductive Bevoegdheidsgrond where
  | plaatsFeit
  | woonOfVerblijfplaats
  | plaatsVerdachte
  | laatsteWoonplaats
  | andereVervolging
  /-- Feit op zee, of aan boord van een vaartuig dat buitengaats wordt gebracht. -/
  | territorialeZee
  | landelijkParket
  | functioneelParket
  deriving DecidableEq, Repr

/-- De plaats in de rangschikking van art. 2 lid 1. -/
@[artikel "2" 1]
def Bevoegdheidsgrond.rang (g : Bevoegdheidsgrond) : Nat := g.ctorIdx

/-- Waar de feiten en de verdachte naar verwijzen (art. 2 en 4). -/
structure Zaakligging where
  /-- Bij een feit aan boord van een Nederlands (lucht)vaartuig buiten het rechtsgebied van een rechtbank: de plaats waar de
  eigenaar woont, het bedrijf zetelt of het vaartuig teboekstaat (art. 4). -/
  pleegplaatsen : List Rechtbank := []
  woonplaatsen : List Rechtbank := []
  bevindtZich : List Rechtbank := []
  laatsteWoonplaats : List Rechtbank := []
  andereVervolging : List Rechtbank := []
  /-- Het feit is op zee buiten een rechtsgebied begaan, of op een vaartuig dat buitengaats wordt gebracht. -/
  opZee : Bool := false
  landelijkParket : Bool := false
  /-- Het functioneel parket vervolgt een feit dat bij algemene maatregel van bestuur is aangewezen. -/
  functioneelParketAangewezen : Bool := false
  deriving DecidableEq, Repr

/-- De vier rechtbanken voor zaken van het landelijk en functioneel parket en het Europees Openbaar Ministerie. -/
@[artikel "2" 1, artikel "2" 3]
def concentratierechtbanken : List Rechtbank := [.amsterdam, .oostBrabant, .overijssel, .rotterdam]

/-- Art. 2 lid 1: de bevoegde rechtbanken per grond. Welke rechtsgebieden aan de territoriale zee grenzen, volgt uit de Wet op
de rechterlijke indeling en is invoer. -/
@[artikel "2" 1, artikel "4"]
def Zaakligging.bevoegdOp (z : Zaakligging) (aanZee : Rechtbank → Bool) (r : Rechtbank) : Bevoegdheidsgrond → Bool
  | .plaatsFeit => z.pleegplaatsen.contains r
  | .woonOfVerblijfplaats => z.woonplaatsen.contains r
  | .plaatsVerdachte => z.bevindtZich.contains r
  | .laatsteWoonplaats => z.laatsteWoonplaats.contains r
  | .andereVervolging => z.andereVervolging.contains r
  | .territorialeZee => z.opZee && (aanZee r || r == .amsterdam)
  | .landelijkParket => z.landelijkParket && concentratierechtbanken.contains r
  | .functioneelParket => z.functioneelParketAangewezen && concentratierechtbanken.contains r

def alleRechtbanken : List Rechtbank :=
  [.amsterdam, .denHaag, .gelderland, .limburg, .middenNederland, .noordHolland, .noordNederland, .oostBrabant, .overijssel,
    .rotterdam, .zeelandWestBrabant]

def alleBevoegdheidsgronden : List Bevoegdheidsgrond :=
  [.plaatsFeit, .woonOfVerblijfplaats, .plaatsVerdachte, .laatsteWoonplaats, .andereVervolging, .territorialeZee,
    .landelijkParket, .functioneelParket]

/-- Bijzondere competentie die lid 1 opzijzet (art. 2, de twee derde leden). -/
@[artikel "2" 3, artikel "2" 4]
inductive BijzondereCompetentie where
  | geen
  /-- Vervolging op grond van Verordening (EU) 2017/1939 (Europees Openbaar Ministerie). -/
  | europeesOpenbaarMinisterie
  /-- Geweldgebruik door een ambtenaar met geweldsbevoegdheid; ook een vreemde ambtenaar die hier rechtmatig optreedt (lid 4). -/
  | geweldgebruikAmbtenaar
  deriving DecidableEq, Repr

/-- Art. 2–5: is deze rechtbank bevoegd? Wijzen art. 2 en 4 niemand aan, dan is het Amsterdam (art. 5). -/
@[artikel "2", artikel "5"]
def Zaakligging.bevoegd (z : Zaakligging) (aanZee : Rechtbank → Bool) (b : BijzondereCompetentie) (r : Rechtbank) : Bool :=
  match b with
  | .geweldgebruikAmbtenaar => r == .middenNederland
  | .europeesOpenbaarMinisterie => concentratierechtbanken.contains r
  | .geen =>
    alleBevoegdheidsgronden.any (z.bevoegdOp aanZee r) ||
      (r == .amsterdam && !alleRechtbanken.any fun s => alleBevoegdheidsgronden.any (z.bevoegdOp aanZee s))

vereist Politiewet2012 art "7" voor Zaakligging.bevoegd omdat "lid 3 en 4: de bevoegdheid geweld te gebruiken"

/-- Er is altijd een bevoegde rechtbank: art. 5 vangt elk geval op dat art. 2 en 4 openlaten. -/
theorem art5_altijdBevoegd (z : Zaakligging) (zee : Rechtbank → Bool) (b : BijzondereCompetentie) :
    ∃ r, z.bevoegd zee b r = true := by
  cases b with
  | geweldgebruikAmbtenaar => exact ⟨.middenNederland, rfl⟩
  | europeesOpenbaarMinisterie => exact ⟨.amsterdam, rfl⟩
  | geen =>
    cases h : alleRechtbanken.any fun s => alleBevoegdheidsgronden.any (z.bevoegdOp zee s) with
    | false => exact ⟨.amsterdam, by simp only [Zaakligging.bevoegd, h]; simp⟩
    | true =>
      obtain ⟨r, _, hr⟩ := List.any_eq_true.mp h
      exact ⟨r, by simp only [Zaakligging.bevoegd, hr, Bool.true_or]⟩

/-- Een vervolging die bij een rechtbank is ingesteld. -/
structure Aanhangig where
  rechtbank : Rechtbank
  grond : Bevoegdheidsgrond
  ingesteld : Dag
  deriving DecidableEq, Repr

/-- Art. 2 lid 2: gaat `a` voor op `b`? Eerst de rangschikking, dan de vroegste vervolging. -/
@[artikel "2" 2]
def Aanhangig.gaatVoor (a b : Aanhangig) : Bool :=
  decide (a.grond.rang < b.grond.rang) || (a.grond.rang == b.grond.rang && decide (a.ingesteld ≤ b.ingesteld))

/-- Art. 2 lid 2: bij gelijktijdige vervolging blijft één rechtbank bevoegd. -/
@[artikel "2" 2]
def art2_lid2_blijftBevoegd : List Aanhangig → Option Aanhangig
  | [] => none
  | a :: l => match art2_lid2_blijftBevoegd l with
    | none => some a
    | some b => if a.gaatVoor b then some a else some b

/-- Geen andere vervolging staat hoger in de rangschikking dan die welke overblijft. -/
theorem art2_lid2_hoogsteRang (l : List Aanhangig) (w : Aanhangig) (h : art2_lid2_blijftBevoegd l = some w) :
    ∀ a ∈ l, w.grond.rang ≤ a.grond.rang := by
  induction l generalizing w with
  | nil => simp
  | cons a l ih =>
    intro x hx
    unfold art2_lid2_blijftBevoegd at h
    cases hb : art2_lid2_blijftBevoegd l with
    | none =>
      cases l with
      | nil => simp_all
      | cons b l => exfalso; revert hb; unfold art2_lid2_blijftBevoegd; split <;> (try split) <;> simp
    | some b =>
      rw [hb] at h
      have ihb := ih b hb
      by_cases g : a.gaatVoor b = true
      · simp only [g, ite_true, Option.some.injEq] at h
        subst h
        have hab : a.grond.rang ≤ b.grond.rang := by
          simp only [Aanhangig.gaatVoor, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at g
          omega
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Nat.le_refl _
        · exact Nat.le_trans hab (ihb x hx)
      · simp only [g, Bool.false_eq_true, ite_false, Option.some.injEq] at h
        subst h
        have hba : b.grond.rang ≤ a.grond.rang := by
          simp only [Aanhangig.gaatVoor, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at g
          omega
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hba
        · exact ihb x hx

/-- **De pleegplaats wint, ook van een eerdere vervolging elders.** Een zaak die in januari bij de rechtbank van de woonplaats
begon, wijkt voor een vervolging die in maart bij de rechtbank van de pleegplaats begint. -/
example : (art2_lid2_blijftBevoegd [⟨.limburg, .woonOfVerblijfplaats, 10⟩, ⟨.rotterdam, .plaatsFeit, 70⟩]).map (·.rechtbank) =
    some .rotterdam := by decide

/-- Een verdachte bij deelneming (art. 6). -/
structure Deelnemer where
  /-- Vervolgd als dader; anders als medeplichtige. -/
  dader : Bool
  rechtbank : Rechtbank
  aangevangen : Dag
  deriving DecidableEq, Repr

/-- Art. 6 lid 1 en 3: is een rechtbank bevoegd voor één deelnemer, dan ook voor de anderen. Verschillende feiten met zoveel
verband dat één behandeling gewenst is, gelden als deelneming. -/
@[artikel "6" 1, artikel "6" 3]
def art6_bevoegd (bevoegdVoorEen zelfdeFeit samenhangVergtEenBehandeling : Bool) : Bool :=
  bevoegdVoorEen && (zelfdeFeit || samenhangVergtEenBehandeling)

/-- Art. 6 lid 2: lopen er zaken bij verschillende rechtbanken, dan blijft die van de daders bevoegd; worden zij niet bij
hetzelfde gerecht vervolgd, dan die waar de vervolging tegen een van hen het eerst begon. -/
@[artikel "6" 2]
def art6_lid2_blijftBevoegd (l : List Deelnemer) : Option Rechtbank :=
  let daders := l.filter (·.dader)
  (daders.foldl (fun b d => match b with
    | none => some d
    | some (e : Deelnemer) => if d.aangevangen < e.aangevangen then some d else some e) none).map (·.rechtbank)

/-! ## Art. 7–10: wie vervolgt -/

/-- Het gerecht dat van een feit kennisneemt (art. 2 Wet op de rechterlijke organisatie). -/
abbrev Gerecht := WetOpDeRechterlijkeOrganisatie.Gerecht

/-- De onderdelen van het openbaar ministerie die vervolgen (art. 7 en 9). -/
@[artikel "7", artikel "9"]
inductive Vervolger where
  | arrondissementsparket
  | landelijkParket
  | functioneelParket
  | parketCVOM
  | advocaatGeneraal
  | procureurGeneraalHogeRaad
  deriving DecidableEq, Repr

/-- Waardoor een zaak bij een bijzonder parket hoort (art. 9 lid 2–4). -/
structure Parkettoedeling where
  /-- Lid 2 en 4: aangewezen bij algemene maatregel van bestuur. -/
  aangewezenLandelijk : Bool := false
  aangewezenCVOM : Bool := false
  /-- Lid 3: de opsporing is taak van een bijzondere opsporingsdienst (art. 3 Wet op de bijzondere opsporingsdiensten). -/
  bijzondereOpsporingsdienst : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7 en 9: wie is met de vervolging belast? Het arrondissementsparket is het voor elk feit waarvan de rechtbank in het
arrondissement kennisneemt, ook als een ander parket het mede is. -/
@[artikel "7", artikel "9" 1, artikel "9" 2, artikel "9" 3, artikel "9" 4, artikel "9" 5]
def art9_belast (g : Gerecht) (t : Parkettoedeling) : Vervolger → Bool
  | .procureurGeneraalHogeRaad => g == .hogeRaad
  | .advocaatGeneraal => g == .gerechtshof
  | .arrondissementsparket => g == .rechtbank
  | .landelijkParket => g == .rechtbank && t.aangewezenLandelijk
  | .functioneelParket => g == .rechtbank && t.bijzondereOpsporingsdienst
  | .parketCVOM => g == .rechtbank && t.aangewezenCVOM

/-- Art. 8: het College van procureurs-generaal waakt over de vervolging bij rechtbanken en gerechtshoven en geeft de hoofden
van de parketten bevelen; over de vervolging bij de Hoge Raad gaat het niet. -/
@[artikel "8"]
def art8_collegeWaakt (g : Gerecht) : Bool := g != .hogeRaad

/-- Hoe de officier buiten zijn eigen rechtsgebied te werk gaat (art. 10). -/
@[artikel "10"]
inductive BuitenEigenGebied where
  /-- Lid 1: zelf verrichten of doen verrichten, met tijdig bericht aan de ambtgenoot. -/
  | zelfVerrichten (ambtgenootTijdigIngelicht : Bool)
  /-- Lid 2: overdragen aan de officier ter plaatse. -/
  | overdragen (dringendNoodzakelijk : Bool)
  /-- Lid 3: een onderzoek door een rechterlijke instantie bijwonen dat daar plaatsvindt. -/
  | bijwonen
  deriving DecidableEq, Repr

/-- Art. 10: mag het zo, voor een officier die tot het onderzoek of het bijwonen bevoegd is? Zelf doen is de regel,
overdragen vergt dringende noodzaak. -/
@[artikel "10" 1, artikel "10" 2, artikel "10" 3]
def BuitenEigenGebied.toegestaan : BuitenEigenGebied → Bool
  | .zelfVerrichten ingelicht => ingelicht
  | .overdragen noodzaak => noodzaak
  | .bijwonen => true

/-! ## Art. 12–13a: beklag over niet vervolgen -/

/-- Wat er met de vervolging is gebeurd (art. 12 lid 1, 12k en 12l). -/
@[artikel "12" 1]
inductive Vervolgingsbeslissing where
  | nietVervolgd
  | nietVoortgezet
  /-- Aan de verdachte is een kennisgeving van niet verdere vervolging betekend; `bekend`: de dag waarop de belanghebbende haar
  bleek te kennen (art. 12l lid 2). -/
  | kennisgevingNietVerder (bekend : Option Dag)
  /-- Een strafbeschikking; `bekend`: de dag waarop de belanghebbende haar kende, `volledigUitgevoerd` (art. 12k). -/
  | strafbeschikking (bekend : Option Dag) (volledigUitgevoerd : Bool)
  /-- De verdachte is buiten vervolging gesteld, of de beschikking dat de zaak is geëindigd, is betekend (art. 12l lid 1). -/
  | buitenVervolgingOfGeeindigd
  /-- Er is een onherroepelijke einduitspraak als bedoeld in art. 482a (art. 12 lid 3). -/
  | onherroepelijkeEinduitspraak
  | gewoonVervolgd
  deriving DecidableEq, Repr

/-- Art. 12k lid 1 en 12l lid 2: de laatste dag voor beklag, drie maanden van dertig dagen na bekendheid. -/
@[artikel "12k" 1, artikel "12l" 2]
def art12k_laatsteDag (bekend : Dag) : Dag := uitersteDag bekend (art136_maand 3)

/-- Art. 12 lid 1 en 3, 12k en 12l: staat beklag op dag `op` nog open? Zonder strafbeschikking of betekende kennisgeving is er
geen termijn. -/
@[artikel "12" 1, artikel "12" 3, artikel "12k" 1, artikel "12k" 2, artikel "12l" 1, artikel "12l" 2]
def Vervolgingsbeslissing.beklagOpen (op : Dag) : Vervolgingsbeslissing → Bool
  | .nietVervolgd | .nietVoortgezet => true
  | .kennisgevingNietVerder bekend => bekend.all fun d => decide (op ≤ art12k_laatsteDag d)
  | .strafbeschikking bekend uitgevoerd => !uitgevoerd || bekend.all fun d => decide (op ≤ art12k_laatsteDag d)
  | .buitenVervolgingOfGeeindigd | .onherroepelijkeEinduitspraak | .gewoonVervolgd => false

/-- Lezing van art. 12k lid 2: "niet volledig ten uitvoer wordt gelegd" geldt zolang de strafbeschikking niet volledig is
uitgevoerd. De andere lezing wacht tot vaststaat dat volledige uitvoering uitblijft; dan is `volledigUitgevoerd` tot dat moment
waar. In de gekozen lezing begint de driemaandentermijn pas te knellen als alles is betaald. -/
theorem art12k_openstaandeStrafbeschikking (op : Dag) (b : Option Dag) :
    (Vervolgingsbeslissing.strafbeschikking b false).beklagOpen op = true := rfl

/-- **Wie niet weet, mist geen termijn.** Zolang de belanghebbende de strafbeschikking niet kent, blijft beklag open. -/
theorem art12k_onbekend (op : Dag) (u : Bool) : (Vervolgingsbeslissing.strafbeschikking none u).beklagOpen op = true := by
  cases u <;> rfl

/-- Wie kan klagen (art. 12 lid 1 en 2). -/
@[artikel "12" 1, artikel "12" 2]
inductive Klager where
  | rechtstreeksBelanghebbende
  /-- Lid 2: een rechtspersoon met een belang dat uit zijn doelstelling én feitelijke werkzaamheden blijkt en rechtstreeks
  wordt getroffen. -/
  | rechtspersoon (doelstelling feitelijkeWerkzaamheden rechtstreeksGetroffen : Bool)
  | ander
  deriving DecidableEq, Repr

@[artikel "12" 1, artikel "12" 2]
def Klager.belanghebbend : Klager → Bool
  | .rechtstreeksBelanghebbende => true
  | .rechtspersoon doel werk getroffen => doel && werk && getroffen
  | .ander => false

/-- Wie de beslissing nam waarover wordt geklaagd (art. 12 lid 1). -/
@[artikel "12" 1]
inductive HerkomstBeslissing where
  | arrondissement (r : Rechtbank)
  | landelijkOfFunctioneelParket
  /-- Naar aanleiding van geweldgebruik door een ambtenaar met geweldsbevoegdheid. -/
  | geweldgebruikAmbtenaar
  /-- Parket centrale verwerking; `woonplaatsKlager`: het arrondissement waar de klager woont of verblijft. -/
  | centraleVerwerking (woonplaatsKlager : Option Rechtbank)
  deriving DecidableEq, Repr

/-- Art. 12 lid 1: het bevoegde gerechtshof. -/
@[artikel "12" 1]
def HerkomstBeslissing.gerechtshof : HerkomstBeslissing → Gerechtshof
  | .arrondissement r => r.ressort
  | .landelijkOfFunctioneelParket => .denHaag
  | .geweldgebruikAmbtenaar => .arnhemLeeuwarden
  | .centraleVerwerking (some r) => r.ressort
  | .centraleVerwerking none => .arnhemLeeuwarden

/-- **Beklag en berechting gaan bij geweldgebruik naar hetzelfde ressort.** Midden-Nederland (art. 2 lid 3) valt onder
Arnhem-Leeuwarden. -/
theorem art12_geweldZelfdeRessort (z : Zaakligging) (zee : Rechtbank → Bool) (r : Rechtbank)
    (h : z.bevoegd zee .geweldgebruikAmbtenaar r = true) :
    r.ressort = HerkomstBeslissing.geweldgebruikAmbtenaar.gerechtshof := by
  simp only [Zaakligging.bevoegd, beq_iff_eq] at h; subst h; rfl

/-- Een klaagschrift bij het gerechtshof (art. 12–12j). -/
structure Beklag where
  klager : Klager
  beslissing : Vervolgingsbeslissing
  ingediend : Dag
  /-- Art. 12b: dit hof is niet bevoegd; `anderCollege`: een ander hof of de Hoge Raad wel. -/
  hofBevoegd : Bool := true
  anderCollege : Bool := false
  /-- Art. 12i lid 1: het hof vindt dat vervolging had moeten plaatshebben. -/
  vervolgingHadGemoeten : Bool
  /-- Art. 12i lid 2: gronden aan het algemeen belang ontleend. -/
  weigeringAlgemeenBelang : Bool := false
  /-- Art. 12e lid 2: de persoon wiens vervolging wordt verlangd is gehoord of behoorlijk opgeroepen. -/
  beklaagdeOpgeroepen : Bool := true
  deriving DecidableEq, Repr

/-- De beslissing op het beklag. -/
inductive Beklaguitkomst where
  | onbevoegd (verwezen : Bool)
  | nietOntvankelijk
  | afgewezen
  | bevelVervolging
  /-- Er kan nog geen bevel worden gegeven: eerst moet de beklaagde worden opgeroepen (art. 12e lid 2). -/
  | eerstOproepen
  deriving DecidableEq, Repr

/-- Art. 12 lid 1–3: is de klager ontvankelijk? -/
@[artikel "12" 1, artikel "12" 2, artikel "12" 3]
def Beklag.ontvankelijk (b : Beklag) : Bool := b.klager.belanghebbend && b.beslissing.beklagOpen b.ingediend

/-- Art. 12b, 12e en 12i: de beslissing. Is het hof onbevoegd, dan verwijst het naar het college dat het wel bevoegd acht. -/
@[artikel "12b", artikel "12e" 2, artikel "12i" 1, artikel "12i" 2, artikel "12i" 4]
def Beklag.uitkomst (b : Beklag) : Beklaguitkomst :=
  if !b.hofBevoegd then .onbevoegd b.anderCollege
  else if !b.ontvankelijk then .nietOntvankelijk
  else if !b.vervolgingHadGemoeten || b.weigeringAlgemeenBelang then .afgewezen
  else if !b.beklaagdeOpgeroepen then .eerstOproepen
  else .bevelVervolging

/-- Zonder oproeping van de beklaagde komt er nooit een bevel tot vervolging. -/
theorem Beklag.bevelNaOproeping (b : Beklag) (h : b.uitkomst = .bevelVervolging) :
    b.beklaagdeOpgeroepen = true ∧ b.ontvankelijk = true := by
  unfold Beklag.uitkomst at h
  cases h1 : b.beklaagdeOpgeroepen <;> cases h2 : b.ontvankelijk <;> simp_all <;> repeat split at h <;> simp_all

/-- Art. 12 lid 4: het klaagschrift kan op papier, of elektronisch met een aangewezen voorziening. -/
@[artikel "12" 4]
def art12_lid4_indienen (opPapier viaAangewezenVoorziening : Bool) : Bool := opPapier || viaAangewezenVoorziening

/-- Art. 12i lid 1, slot, en lid 3: wat er na het bevel mag. Vervolgen met een strafbeschikking alleen als het hof dat bepaalt;
het hof kan gelasten dat de officier onderzoek door de rechter-commissaris vordert (art. 181) of dagvaardt. -/
@[artikel "12i" 1, artikel "12i" 3]
def art12i_strafbeschikkingToegestaan (hofStaatToe : Bool) : Bool := hofStaatToe

/-- Art. 12a en 12h: de griffier bevestigt de ontvangst schriftelijk, de advocaat-generaal krijgt opdracht tot een schriftelijk
verslag; één lid van het hof kan klager en beklaagde horen. -/
@[artikel "12a" 1, artikel "12a" 2, artikel "12h"]
structure Beklagvoorbereiding where
  ontvangstBevestigd : Bool
  verslagOpgedragen : Bool
  /-- Art. 12h: het horen is aan één lid opgedragen (toegestaan). -/
  gehoordDoorEenLid : Bool := false
  deriving DecidableEq, Repr

@[artikel "12a" 1, artikel "12a" 2]
def Beklagvoorbereiding.volledig (v : Beklagvoorbereiding) : Bool := v.ontvangstBevestigd && v.verslagOpgedragen

/-- Waarom het hof de klager niet hoeft op te roepen (art. 12c en 12d). -/
@[artikel "12c", artikel "12d"]
structure Oproepsituatie where
  /-- Art. 12b: het hof is onbevoegd. -/
  onbevoegd : Bool := false
  /-- Art. 12c: kennelijk niet-ontvankelijk of kennelijk ongegrond. -/
  kennelijk : Bool := false
  /-- Art. 12d lid 2: al eerder beklag over hetzelfde feit, zonder nieuwe omstandigheden. -/
  eerderBeklag : Bool := false
  nieuweOmstandigheden : Bool := false
  /-- Het rangnummer van de klager in het klaagschrift, vanaf 1. -/
  plaatsInKlaagschrift : Nat := 1
  aantalKlagers : Nat := 1
  deriving DecidableEq, Repr

/-- Art. 12c en 12d: moet deze klager worden opgeroepen? Bij meer dan twee klagers volstaan de eerste twee (lid 3). -/
@[artikel "12c", artikel "12d" 1, artikel "12d" 2, artikel "12d" 3]
def Oproepsituatie.oproepen (s : Oproepsituatie) : Bool :=
  !s.onbevoegd && !s.kennelijk && !(s.eerderBeklag && !s.nieuweOmstandigheden) &&
    (decide (s.aantalKlagers ≤ 2) || decide (s.plaatsInKlaagschrift ≤ 2))

/-- Art. 12e lid 1: het hof kan de beklaagde oproepen; de oproeping bevat het klaagschrift of een aanduiding van het feit. -/
@[artikel "12e" 1]
def art12e_oproepingVolledig (afschriftKlaagschrift aanduidingFeit : Bool) : Bool := afschriftKlaagschrift || aanduidingFeit

/-- Wie de klager of beklaagde in raadkamer vertegenwoordigt (art. 12f lid 1). -/
@[artikel "12f" 1]
inductive Vertegenwoordiger where
  | advocaat (verklaartGevolmachtigd : Bool)
  | ander (bijzondereSchriftelijkeVolmacht : Bool)
  deriving DecidableEq, Repr

/-- Art. 12f lid 1: mag deze vertegenwoordiger optreden? Een advocaat volstaat met een verklaring. -/
@[artikel "12f" 1]
def Vertegenwoordiger.toegelaten : Vertegenwoordiger → Bool
  | .advocaat verklaart => verklaart
  | .ander volmacht => volmacht

/-- Een belang dat inzage of afschrift kan beperken (art. 12f lid 2 en 3; art. 32 lid 2 gebruikt dezelfde woorden). -/
@[artikel "12f" 2, artikel "12f" 3, artikel "32" 2]
inductive Beperkingsbelang where
  | persoonlijkeLevenssfeer
  | opsporingOfVervolging
  | zwaarwichtigAlgemeenBelang
  deriving DecidableEq, Repr

/-- Art. 12f lid 2–4: krijgen klager en beklaagde een stuk te zien, en krijgen zij afschrift? De voorzitter kan inzage of alleen
afschrift weigeren; een weigering van afschrift wordt schriftelijk meegedeeld. -/
@[artikel "12f" 2, artikel "12f" 3, artikel "12f" 4]
def art12f_inzageEnAfschrift (verzocht : Bool) (geenInzage geenAfschrift : Option Beperkingsbelang) : Bool × Bool :=
  (verzocht && geenInzage.isNone, verzocht && geenInzage.isNone && geenAfschrift.isNone)

/-- Art. 12g: de beklaagde hoeft niet te antwoorden, en hoort dat vóór het verhoor; het staat in het proces-verbaal. -/
@[artikel "12g"]
def art12g_verhoorCorrect (meegedeeldVooraf inProcesverbaal : Bool) : Bool := meegedeeldVooraf && inProcesverbaal

/-- Art. 12j: de leden die over het beklag oordeelden, berechten de zaak "bij voorkeur" niet. Overtreding heeft dus geen
gevolg; vergelijk art. 21 lid 4, waar nietigheid op staat. -/
@[artikel "12j"]
def art12j_berechtingGeldig (_lidOordeeldeOverBeklag : Bool) : Bool := true

/-- Art. 13: beklag over het niet indienen van een verzoekschrift als bedoeld in art. 510 (aanwijzing van een ander gerecht
voor een rechterlijk ambtenaar). Het hof kan de indiening bevelen of dat om het algemeen belang weigeren; art. 12a–12l gelden
voor de behandeling. -/
@[artikel "13" 1, artikel "13" 2, artikel "13" 3]
def art13_bevelIndiening (belanghebbende nietIngediend indieningGeboden weigeringAlgemeenBelang : Bool) : Bool :=
  belanghebbende && nietIngediend && indieningGeboden && !weigeringAlgemeenBelang

/-- Art. 13a: betreft het beklag een feit waarvan de Hoge Raad in eerste aanleg kennisneemt, dan treden de Hoge Raad en zijn
procureur-generaal in de plaats van het hof en de advocaat-generaal. -/
@[artikel "13a"]
def art13a_beklagrechter (inEersteAanleg : Gerecht) : Gerecht := if inEersteAanleg == .hogeRaad then .hogeRaad else .gerechtshof

/-- De artikelen die art. 13a op de Hoge Raad toepast: "artikel 12-12j". Art. 12k en 12l, met de termijnen, zijn niet
genoemd. -/
@[artikel "13a"]
def art13a_geldt (artikel : String) : Bool :=
  ["12", "12a", "12b", "12c", "12d", "12e", "12f", "12g", "12h", "12i", "12j"].contains artikel

/-- **Bij de Hoge Raad geldt de beklagtermijn niet.** Art. 13 lid 3 verklaart art. 12a tot en met 12l van toepassing, art. 13a
stopt bij 12j. -/
theorem art13a_zonderTermijn : art13a_geldt "12j" = true ∧ art13a_geldt "12k" = false ∧ art13a_geldt "12l" = false := by decide

/-! ## Art. 14–20: schorsing van de vervolging -/

/-- Waarom de rechter de vervolging schorst (art. 14, 14a en 16). -/
@[artikel "14", artikel "14a", artikel "16"]
inductive Schorsingsgrond where
  /-- Art. 14: het oordeel hangt af van een geschilpunt van burgerlijk recht. -/
  | burgerlijkGeschil
  /-- Art. 14a: minderjarige verdachte, met een gelijktijdige procedure over gezag, voogdij of ondertoezichtstelling. -/
  | gezagsprocedure
  /-- Art. 16: de verdachte kan door een stoornis de strekking van de vervolging niet begrijpen. -/
  | nietBegrijpen
  deriving DecidableEq, Repr

/-- Art. 14, 14a en 16: is schorsing verplicht? Alleen als de verdachte de vervolging niet kan begrijpen. -/
@[artikel "14" 1, artikel "14a", artikel "16" 1]
def Schorsingsgrond.verplicht (g : Schorsingsgrond) : Bool := g == .nietBegrijpen

/-- Hoe een schorsing eindigt. -/
inductive Schorsingseinde where
  | bepaaldeTijdVerstreken | opgeheven | beslissingOnherroepelijk | hersteld
  deriving DecidableEq, Repr

/-- Art. 14 lid 2, 14a en 16 lid 2: waardoor de schorsing eindigt. Die van art. 14 loopt voor bepaalde tijd, kan telkens
worden verlengd en altijd worden opgeheven. -/
@[artikel "14" 2, artikel "14a", artikel "16" 2]
def Schorsingsgrond.eindigtDoor : Schorsingsgrond → Schorsingseinde → Bool
  | .burgerlijkGeschil, .bepaaldeTijdVerstreken | .burgerlijkGeschil, .opgeheven => true
  | .gezagsprocedure, .beslissingOnherroepelijk => true
  | .nietBegrijpen, .hersteld => true
  | _, _ => false

/-- **Een schorsing omdat de verdachte de vervolging niet begrijpt, eindigt nooit door tijdsverloop.** Zonder herstel duurt zij
voort. Of de verjaring intussen loopt, regelt dit wetboek niet; art. 73 Sr schorst haar alleen bij een prejudicieel geschil. -/
theorem art16_alleenHerstel (e : Schorsingseinde) (h : Schorsingsgrond.nietBegrijpen.eindigtDoor e = true) : e = .hersteld := by
  cases e <;> simp_all [Schorsingsgrond.eindigtDoor]

/-- Art. 15: wanneer de verdachte schorsing wegens een burgerlijk geschil nog kan verzoeken. Na de kennisgeving van verdere
vervolging of de dagvaarding alleen in het bezwaarschrift of op de terechtzitting. -/
@[artikel "15"]
def art15_verzoekMogelijk (naKennisgevingOfDagvaarding inBezwaarschrift opTerechtzitting : Bool) : Bool :=
  !naKennisgevingOfDagvaarding || inBezwaarschrift || opTerechtzitting

/-- Art. 17: tijdens de schorsing kan de rechter spoedeisende maatregelen bevelen, en bepalen dat de schorsing de voorlopige
hechtenis niet raakt. -/
@[artikel "17" 1, artikel "17" 2]
def art17_kanDoorgaan (spoedeisendeMaatregel voorlopigeHechtenisUitgezonderd : Bool) : Bool :=
  spoedeisendeMaatregel || voorlopigeHechtenisUitgezonderd

/-- Art. 19 lid 1: wie tot een beslissing over schorsing aanleiding kan geven. -/
@[artikel "19" 1]
inductive Schorsingsinitiatief where
  | ambtshalve | vorderingOM | verzoekVerdachteOfRaadsman
  deriving DecidableEq, Repr

/-- Een beschikking over schorsing (art. 19 lid 2 en 20). -/
structure Schorsingsbeschikking where
  gegeven : Dag
  /-- Art. 19 lid 2: onverwijld aan de verdachte betekend. -/
  betekend : Option Dag
  /-- De hoofdzaak is vatbaar voor hoger beroep. -/
  hoofdzaakAppellabel : Bool
  inHogerBeroepGegeven : Bool := false
  deriving DecidableEq, Repr

/-- Art. 20 lid 1: het rechtsmiddel: `true` is hoger beroep, `false` beroep in cassatie. -/
@[artikel "20" 1]
def Schorsingsbeschikking.hogerBeroep (b : Schorsingsbeschikking) : Bool := b.hoofdzaakAppellabel && !b.inHogerBeroepGegeven

/-- Art. 20 lid 1: de laatste dag: veertien dagen, voor het openbaar ministerie na de beschikking, voor de verdachte na de
betekening (`none`: nog niet begonnen). -/
@[artikel "19" 2, artikel "20" 1, artikel "20" 2]
def Schorsingsbeschikking.laatsteDag (b : Schorsingsbeschikking) (openbaarMinisterie : Bool) : Option Dag :=
  if openbaarMinisterie then some (uitersteDag b.gegeven 14) else b.betekend.map (uitersteDag · 14)

/-- Zonder betekening begint de termijn voor de verdachte niet. -/
theorem art20_zonderBetekening (d : Dag) (a h : Bool) :
    (⟨d, none, a, h⟩ : Schorsingsbeschikking).laatsteDag false = none := rfl

end Wetgeving.WetboekVanStrafvordering
