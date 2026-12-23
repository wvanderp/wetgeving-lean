import Basis.Verwijzing
import Wetgeving.Rijk.Gemeentewet.H08.AlgemeneBepalingen
import Wetgeving.Rijk.Gemeentewet.H11.Burgemeester
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Straffen
import Wetgeving.Rijk.WetOpenbareManifestaties.H01.Begrippen

/-!
# Gemeentewet, Titel III hoofdstuk IX: de bevoegdheid van de raad

Art. 147, 149, 149a, 151b, 151c, 151d, 154, 154a, 154b en 156.

Bron: BWBR0005416, toestand 31 januari 2024 (`BWBR0005416_2024-01-31_1.xml`), geldend op de
peildatum 9 februari 2024. <https://wetten.overheid.nl/BWBR0005416/2024-02-09>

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
  /-- Lid 2: overleg met de officier van justitie in de driehoek (art. 13 Politiewet 2012). -/
  overlegOfficier : Bool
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
  a.verleendBijVerordening && a.grond && a.overlegOfficier && a.striktNoodzakelijk &&
    a.opSchriftMetGebiedEnDuur && decide (a.van < a.tot)

/-- Art. 151b lid 1, tweede zin: de bevoegdheden van de officier van justitie uit de Wet wapens
en munitie, als (artikel, lid). -/
@[artikel "151b" 1]
def art151b_lid1_officierBevoegdheden : List (Nat × Nat) := [(50, 3), (51, 3), (52, 3)]

/-- Art. 151b lid 1: op dag `d` mag de officier van justitie die bevoegdheden toepassen. -/
@[artikel "151b" 1]
def Art151b_Aanwijzing.officierBevoegdOp (a : Art151b_Aanwijzing) (d : Dag) : Bool :=
  a.rechtmatig && decide (a.van ≤ d) && decide (d < a.tot)

/-- Art. 151b lid 6: zodra de grond geweken is, moet de burgemeester de aanwijzing intrekken,
en (lid 5) de raad en de officier daarvan op de hoogte brengen. -/
@[artikel "151b" 6]
def art151b_lid6_intrekkingVerplicht (grondGeweken : Bool) : Bool := grondGeweken

/-- Zonder overleg met de officier geen rechtmatige aanwijzing. -/
theorem art151b_lid2_overlegVereist (a : Art151b_Aanwijzing) (h : a.overlegOfficier = false) :
    a.rechtmatig = false := by
  simp [Art151b_Aanwijzing.rechtmatig, h]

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

/-- Art. 151c lid 9: de vastgelegde beelden worden na ten hoogste vier weken vernietigd. -/
@[artikel "151c" 9]
def art151c_lid9_bewaartermijnDagen : Nat := weken 4

/-- Art. 151c lid 9: mag een opname `dagen` dagen na het maken nog bewaard worden? Langer dan
vier weken alleen voor de opsporing van een strafbaar feit waarvoor concrete aanleiding
bestaat. -/
@[artikel "151c" 9]
def art151c_lid9_bewarenToegestaan (dagen : Nat) (concreteAanleidingOpsporing : Bool) : Bool :=
  decide (dagen ≤ art151c_lid9_bewaartermijnDagen) || concreteAanleidingOpsporing

/-- Zonder aanleiding tot opsporing is dag 29 te laat. -/
example : art151c_lid9_bewarenToegestaan 28 false = true ∧
    art151c_lid9_bewarenToegestaan 29 false = false := by decide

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

/-- Art. 151d lid 3: een toegestane looptijd van het aanwezigheidsverbod in dagen. -/
@[artikel "151d" 3]
def art151d_lid3_looptijdToegestaan (dagen : Nat) (verlengdWegensErnstigeVrees : Bool) : Bool :=
  if verlengdWegensErnstigeVrees then
    decide (art151d_lid3_verbodDagen ≤ dagen) && decide (dagen ≤ art151d_lid3_maximumDagen)
  else decide (dagen = art151d_lid3_verbodDagen)

/-- Art. 151d lid 3: een verbod duurt nooit langer dan 28 dagen. -/
theorem art151d_lid3_hoogstens28 (n : Nat) (v : Bool) (h : art151d_lid3_looptijdToegestaan n v = true) :
    n ≤ 28 := by
  cases v
  · have : n = 10 := of_decide_eq_true h
    omega
  · simp only [art151d_lid3_looptijdToegestaan, ite_true, Bool.and_eq_true] at h
    have : n ≤ weken 4 := of_decide_eq_true h.2
    simp only [weken] at this
    omega

/-! ## Art. 154: strafbaarstelling -/

/-- Art. 88 Sr: "Onder maand wordt verstaan een tijd van dertig dagen." -/
@[artikel "88"]
def duurInDagen : Duur → Nat
  | .dagen n => n
  | .maanden n => 30 * n

/-- Art. 154 lid 1: het hoogste wat de raad mag stellen: hechtenis van ten hoogste drie
maanden of geldboete van de tweede categorie. -/
@[artikel "154" 1]
def art154_lid1_maximum : Strafbedreiging where
  hechtenis := some (.maanden 3)
  geldboete := .categorie .tweede

/-- Art. 154 lid 1: blijft de strafbedreiging binnen het maximum? Bijkomend is alleen
openbaarmaking van de rechterlijke uitspraak toegestaan ("geen andere … straf"). Een vast
bedrag (art. 23 lid 6 Sr) mag niet boven de tweede categorie uitkomen. -/
@[artikel "154" 1]
def art154_lid1_toegestaan (s : Strafbedreiging) (bijkomend : List BijkomendeStraf := []) : Bool :=
  (match s.hechtenis with
    | none => true
    | some d => decide (duurInDagen d ≤ 90)) &&
  (match s.geldboete with
    | .categorie c => decide (c.nummer ≤ 2)
    | .bedrag e => decide (e ≤ WetboekVanStrafrecht.art23_lid4_bedrag .tweede)
    | .geen => true) &&
  bijkomend.all (· == .openbaarmakingUitspraak)

/-- Het maximum zelf is toegestaan. -/
theorem art154_lid1_maximumToegestaan : art154_lid1_toegestaan art154_lid1_maximum = true := by
  decide

/-- Hechtenis van vier maanden of een boete van de derde categorie gaat te ver. -/
example : art154_lid1_toegestaan { hechtenis := some (.maanden 4) } = false ∧
    art154_lid1_toegestaan { geldboete := .categorie .derde } = false ∧
    art154_lid1_toegestaan { hechtenis := some (.dagen 90) } [.openbaarmakingUitspraak] = true ∧
    art154_lid1_toegestaan {} [.verbeurdverklaring] = false := by decide

/-- Art. 154 lid 2: bij parkeerovertredingen op terreinen of weggedeelten van art. 225 zijn
art. 181 en 182 Wegenverkeerswet 1994 van overeenkomstige toepassing. -/
@[artikel "154" 2]
def art154_lid2_wvwArtikelen : List Nat := [181, 182]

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
(€ 2250 tegen € 515). -/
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

/-- Art. 156 lid 2 onder e met art. 154 lid 1: de raad stelt zelf de straf, ook op
verordeningen van organen waaraan hij verordenende bevoegdheid heeft overgedragen. -/
theorem art156_strafstellingBijRaad (v : Bool) : art156_overdraagbaar .strafstelling v = false := by
  cases v <;> rfl

/-- Art. 156 lid 3: een gehandhaafde verordening zelf gaat niet over, alleen nadere regels. -/
theorem art156_lid3_alleenNadereRegels (v : Bool) :
    art156_overdraagbaar (.gehandhaafdeVerordening false) v = false := by
  cases v <;> rfl

/-! ## Nodig uit andere regelingen -/

vereist WetWapensEnMunitie art "50" lid 3 voor art151b_lid1_officierBevoegdheden
  omdat "lid 1: de officier van justitie kan deze bevoegdheid toepassen"
vereist WetWapensEnMunitie art "51" lid 3 voor art151b_lid1_officierBevoegdheden
  omdat "lid 1: de officier van justitie kan deze bevoegdheid toepassen"
vereist WetWapensEnMunitie art "52" lid 3 voor art151b_lid1_officierBevoegdheden
  omdat "lid 1: de officier van justitie kan deze bevoegdheid toepassen"
vereist Politiewet2012 art "13" lid 1 voor Art151b_Aanwijzing.rechtmatig
  omdat "lid 2: aanwijzing pas na het overleg van dat artikel"
vereist Politiewet2012 art "13" lid 1 voor Art151c_Besluit.rechtmatig
  omdat "lid 3: periode van cameratoezicht pas na het overleg van dat artikel"
vereist WetPolitiegegevens art "8" voor art151c_lid9_bewarenToegestaan
  omdat "lid 9 wijkt af van de bewaartermijn van dat artikel"
vereist WetTijdelijkHuisverbod art "2" voor art151d_lid3_looptijdToegestaan
  omdat "lid 3: van overeenkomstige toepassing op het huisverbod"
vereist WetTijdelijkHuisverbod art "5" voor art151d_lid3_looptijdToegestaan
  omdat "lid 3: van overeenkomstige toepassing op het huisverbod"
vereist WetTijdelijkHuisverbod art "6" voor art151d_lid3_looptijdToegestaan
  omdat "lid 3: van overeenkomstige toepassing op het huisverbod"
vereist WetTijdelijkHuisverbod art "8" voor art151d_lid3_looptijdToegestaan
  omdat "lid 3: van overeenkomstige toepassing op het huisverbod"
vereist WetTijdelijkHuisverbod art "9" voor art151d_lid3_looptijdToegestaan
  omdat "lid 3: van overeenkomstige toepassing op het huisverbod"
vereist WetTijdelijkHuisverbod art "13" voor art151d_lid3_looptijdToegestaan
  omdat "lid 3: van overeenkomstige toepassing op het huisverbod"
vereist Wegenverkeerswet1994 art "181" voor art154_lid2_wvwArtikelen
  omdat "lid 2: van overeenkomstige toepassing bij parkeerovertredingen"
vereist Wegenverkeerswet1994 art "182" voor art154_lid2_wvwArtikelen
  omdat "lid 2: van overeenkomstige toepassing bij parkeerovertredingen"
vereist AlgemeneWetBestuursrecht art "8:81" voor Art154a_Ophouding.rechtmatig
  omdat "lid 10: voorlopige voorziening tegen de ophouding"
vereist AlgemeneWetBestuursrecht art "8:82" voor Art154a_Ophouding.rechtmatig
  omdat "lid 10: voorlopige voorziening tegen de ophouding"
vereist AlgemeneWetBestuursrecht art "8:83" voor Art154a_Ophouding.rechtmatig
  omdat "lid 10: voorlopige voorziening tegen de ophouding"
vereist AlgemeneWetBestuursrecht art "8:84" voor Art154a_Ophouding.rechtmatig
  omdat "lid 10: voorlopige voorziening tegen de ophouding"
vereist BesluitBestuurlijkeBoeteOverlast voor art154b_lid6_maximum
  omdat "lid 1 en 6: uitgezonderde voorschriften, categorieën en hoogte van de boete"

end Wetgeving.Gemeentewet
