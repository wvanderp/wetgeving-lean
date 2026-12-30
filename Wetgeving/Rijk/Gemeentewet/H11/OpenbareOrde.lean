import Wetgeving.Rijk.Gemeentewet.H02.Vergadering
import Wetgeving.Rijk.Gemeentewet.H09.Raad
import Wetgeving.Rijk.Gemeentewet.H10.Uitoefening
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek4.Gedragsaanwijzing

/-!
# Gemeentewet, hoofdstuk XI: zorgplicht, bevelen, noodverordening en overdracht (art. 170–172b, 174a lid 5, 174b, 176, 176a en 178–180)

Bron: BWBR0005416, toestand 1 oktober 2026.
<https://wetten.overheid.nl/BWBR0005416/2026-10-01>

Art. 172 lid 1–3, 174, 174a, 175 en 177 staan in `H11/Burgemeester.lean`.
-/

namespace Wetgeving.Gemeentewet

/-! ## Art. 170 en 171: zorgplicht en vertegenwoordiging -/

/-- Waarop de burgemeester toeziet (art. 170 lid 1), en wat hij bevordert (lid 2 en 3). -/
@[artikel "170" 1, artikel "170" 2, artikel "170" 3]
inductive Zorgplicht where
  /-- a: tijdige voorbereiding, vaststelling, uitvoering en evaluatie van beleid -/ | tijdigBeleid
  /-- b -/ | samenwerking
  /-- c -/ | burgerparticipatie
  /-- d -/ | bezwaarschriften
  /-- e -/ | klachten
  /-- Lid 2 -/ | integriteit
  /-- Lid 3 -/ | overigeBehartiging
  deriving DecidableEq, Repr

/-- Art. 170: "ziet toe op" of alleen "bevordert"? Een bevoegdheid om zelf te beslissen geeft het artikel in geen van beide gevallen. -/
@[artikel "170" 1, artikel "170" 2, artikel "170" 3]
def Zorgplicht.zietToe : Zorgplicht → Bool
  | .integriteit | .overigeBehartiging => false
  | _ => true

/-- Art. 171: wie de gemeente in en buiten rechte vertegenwoordigt: de burgemeester, of wie hij aanwijst. Het besluit om te procederen
of te contracteren neemt het college (art. 160 lid 1 onder d en e). -/
@[artikel "171" 1, artikel "171" 2]
def art171_vertegenwoordiger {P : Type} (burgemeester : P) (aangewezen : Option P) : P := aangewezen.getD burgemeester

/-- Een overeenkomst komt goed tot stand als college en vertegenwoordiger allebei hun rol vervulden. -/
@[artikel "171" 1]
def rechtshandelingVolledig (besluitCollege ondertekendDoorVertegenwoordiger : Bool) : Bool :=
  art160_lid1_orgaan .d == .college && besluitCollege && ondertekendDoorVertegenwoordiger

/-! ## Art. 172 lid 4: aanwijzingen van de commissaris -/

/-- Art. 172 lid 4: de commissaris geeft burgemeesters aanwijzingen bij een ordeverstoring van meer dan plaatselijke betekenis, of
ernstige vrees daarvoor. Overleg en schrift gelden "zoveel mogelijk". -/
@[artikel "172" 4]
def art172_lid4_aanwijzing (meerDanPlaatselijk verstoringOfErnstigeVrees noodzakelijk : Bool) : Bool :=
  meerDanPlaatselijk && verstoringOfErnstigeVrees && noodzakelijk

/-! ## Art. 172a: het gebiedsverbod, groepsverbod en de meldplicht -/

/-- Wie een bevel kan krijgen (art. 172a lid 1 en 2). -/
@[artikel "172a" 1, artikel "172a" 2]
inductive Overlastgever where
  /-- Lid 1: verstoorde de orde alleen of in een groep, of had bij een groep een leidende rol. -/
  | verstoorder (ernstig herhaaldelijk : Bool)
  /-- Lid 2: kreeg een sanctie van een private organisatie, zoals een stadionverbod van de KNVB. -/
  | privateSanctie
  deriving DecidableEq, Repr

/-- Wat het bevel inhoudt (art. 172a lid 1 onder a–c). -/
@[artikel "172a" 1]
inductive Bevelsinhoud where
  /-- a: een object of gebied mijden. -/
  | gebiedsverbod
  /-- b: niet zonder redelijk doel met meer dan drie anderen in een groep zijn. -/
  | groepsverbod
  /-- c: zich op bepaalde tijden melden. -/
  | meldplicht
  deriving DecidableEq, Repr

/-- Hoe lang het bevel geldt (art. 172a lid 6). -/
@[artikel "172a" 6]
inductive Bevelsduur where
  /-- a: een periode, met verlengingen, in maanden. -/
  | periode (eerste : Nat) (verlengingen : List Nat)
  /-- b: losse dagen; `dagen` zijn de dagen waarop het geldt. -/
  | verspreid (dagen : List Dag)
  deriving DecidableEq, Repr

/-- Art. 172a lid 6: is de duur toegestaan? Onder a drie maanden en hoogstens drie verlengingen van drie maanden; onder b hoogstens
negentig dagen binnen vierentwintig maanden vanaf de eerste. -/
@[artikel "172a" 6]
def Bevelsduur.toegestaan : Bevelsduur → Bool
  | .periode e v => decide (e ≤ 3) && decide (v.length ≤ 3) && v.all (fun m => decide (m ≤ 3))
  | .verspreid [] => false
  | .verspreid (d :: l) => decide ((d :: l).length ≤ 90) && l.all fun x => decide (d ≤ x) && decide (x < Kalender.maandenLater d 24)

/-- Een aaneengesloten bevel duurt met alle verlengingen nooit langer dan een jaar. -/
theorem Bevelsduur.periodeHoogstensJaar (e : Nat) (v : List Nat) (h : (Bevelsduur.periode e v).toegestaan = true) :
    e + v.sum ≤ 12 := by
  simp only [toegestaan, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  match v, h2, h3 with
  | [], _, _ => simp; omega
  | [a], _, h3 => simp at h3 ⊢; omega
  | [a, b], _, h3 => simp at h3 ⊢; omega
  | [a, b, c], _, h3 => simp at h3 ⊢; omega
  | _ :: _ :: _ :: _ :: _, h2, _ => simp at h2

/-- Een bevel aan een overlastgever (art. 172a). -/
@[artikel "172a"]
structure Ordebevel where
  aan : Overlastgever
  inhoud : Bevelsinhoud
  duur : Bevelsduur
  /-- Lid 1 en 2: ernstige vrees dat hij de orde (verder) verstoort. -/
  ernstigeVrees : Bool
  /-- Lid 5: wat de officier van justitie hem voor hetzelfde gebied al beval in een gedragsaanwijzing (art. 509hh lid 2 Wetboek van
  Strafvordering). Alleen een gebiedsverbod (onder a) staat een bevel in de weg. -/
  gedragsaanwijzing : List WetboekVanStrafvordering.Overlastbevel := []
  /-- Lid 4: hij moet zich melden in een andere gemeente; dan of de burgemeester daar tijdig is ingelicht. -/
  meldenElders : Option Bool := none
  deriving DecidableEq, Repr

/-- Art. 172a lid 1–6: het bevel is rechtmatig. Verstoorde iemand de orde niet ernstig, dan is herhaling nodig. Een gedragsaanwijzing voor
hetzelfde gebied sluit een gebieds- en groepsverbod uit, maar geen meldplicht. Interpretatiekeuze: lid 5 spreekt van "een bevel als
bedoeld in het eerste lid" en geldt daarom niet voor een bevel op grond van lid 2. -/
@[artikel "172a" 1, artikel "172a" 2, artikel "172a" 4, artikel "172a" 5, artikel "172a" 6]
def Ordebevel.rechtmatig (b : Ordebevel) : Bool :=
  b.ernstigeVrees && b.duur.toegestaan && b.meldenElders.all id && match b.aan with
    | .verstoorder e h => (e || h) && (!b.gedragsaanwijzing.contains .gebiedsverbod || b.inhoud == .meldplicht)
    | .privateSanctie => true


example : ({ aan := .verstoorder false false, inhoud := .gebiedsverbod, duur := .periode 3 [], ernstigeVrees := true } :
      Ordebevel).rechtmatig = false ∧
    ({ aan := .verstoorder true false, inhoud := .gebiedsverbod, duur := .periode 3 [3, 3, 3], ernstigeVrees := true } :
      Ordebevel).rechtmatig = true ∧
    ({  aan := .verstoorder true false, inhoud := .gebiedsverbod, duur := .periode 3 [], ernstigeVrees := true,
        gedragsaanwijzing := [.gebiedsverbod] } : Ordebevel).rechtmatig = false := by decide

/-- Een verzoek van een andere burgemeester (art. 172a lid 3). -/
@[artikel "172a" 3]
structure Bevelsverzoek where
  /-- De burgemeester die het bevel geeft, vreest ernstig dat de persoon ook daar de orde verstoort. -/
  vreesVoorAndereGemeente : Bool
  noemtObjectenOfGebieden : Bool
  noemtTijden : Bool
  /-- Het afschrift is aan de andere burgemeester gestuurd. -/
  afschrift : Bool
  deriving DecidableEq, Repr

/-- Art. 172a lid 3: het bevel geldt ook namens de andere burgemeester. -/
@[artikel "172a" 3]
def Ordebevel.ookNamens (b : Ordebevel) (v : Bevelsverzoek) : Bool :=
  b.rechtmatig && v.vreesVoorAndereGemeente && v.noemtObjectenOfGebieden && v.noemtTijden && v.afschrift

/-- Wat er na het bevel kan veranderen (art. 172a lid 7–9 en 172b lid 4). -/
@[artikel "172a" 7, artikel "172a" 8, artikel "172a" 9, artikel "172b" 4]
inductive Bevelswijziging where
  /-- Lid 7. -/
  | tenNadele
  /-- Lid 8: tijdelijke ontheffing op aanvraag. -/
  | ontheffing
  /-- Lid 9. -/
  | tenGunste
  /-- Lid 9: het bevel is niet langer nodig. -/
  | intrekking
  deriving DecidableEq, Repr

/-- Art. 172a lid 7–9: moet of kan de burgemeester dit doen, gegeven nieuwe feiten? Alleen wat de betrokkene helpt, is verplicht. -/
@[artikel "172a" 7, artikel "172a" 8, artikel "172a" 9, artikel "172b" 4]
def Bevelswijziging.regel (nieuweFeiten : Bool) : Bevelswijziging → Option Bool
  | .tenNadele => if nieuweFeiten then some false else none
  | .ontheffing => some false
  | .tenGunste => if nieuweFeiten then some true else none
  | .intrekking => some true

/-! ## Art. 172b: bevel aan ouders -/

/-- Een bevel aan wie het gezag heeft over een kind (art. 172b). -/
@[artikel "172b"]
structure Gezagsbevel where
  geboren : Datum
  gegeven : Datum
  herhaaldelijkInGroep : Bool
  ernstigeVrees : Bool
  maanden : Nat
  /-- Lid 1 onder b: het tijdvak, in uren op de klok; `none` bij een gebiedsverbod (onder a). -/
  tijdvak : Option (Nat × Nat) := none
  /-- Lid 3: andere meerderjarigen die het kind mogen begeleiden. -/
  andereBegeleiders : Nat := 0
  deriving DecidableEq, Repr

/-- Hoeveel uur na 20 uur 's avonds dit uur op de klok valt, of `none` als het niet tussen 20 uur en 6 uur ligt. Middernacht is 0 of 24. -/
def urenNaAcht (uur : Nat) : Option Nat :=
  if 20 ≤ uur ∧ uur ≤ 24 then some (uur - 20) else if uur ≤ 6 then some (uur + 4) else none

/-- Art. 172b lid 1 onder b: ligt het hele tijdvak tussen 20 uur en 6 uur? Begin en einde liggen in de nacht, en het begin komt eerst. -/
@[artikel "172b" 1]
def avondklokInOrde (van tot : Nat) : Bool :=
  match urenNaAcht van, urenNaAcht tot with
  | some v, some t => decide (v < t)
  | _, _ => false

/-- Art. 172b lid 1–3: het bevel is rechtmatig: het kind is onder de twaalf, verstoorde herhaaldelijk in een groep de orde, het bevel
duurt hoogstens drie maanden, en een avondklok ligt tussen 20 uur en 6 uur. Verlengen kan niet: lid 4 noemt art. 172a lid 6 niet. -/
@[artikel "172b" 1, artikel "172b" 2, artikel "172b" 3]
def Gezagsbevel.rechtmatig (b : Gezagsbevel) : Bool :=
  !Datum.leeftijdBereikt b.geboren b.gegeven 12 && b.herhaaldelijkInGroep && b.ernstigeVrees && decide (b.maanden ≤ 3) &&
    b.tijdvak.all (fun (v, t) => avondklokInOrde v t) && decide (b.andereBegeleiders ≤ 2)

/-- Vanaf twaalf jaar richt het bevel zich niet meer tot de ouders; dan is alleen art. 172a mogelijk. -/
theorem Gezagsbevel.nietVanafTwaalf (b : Gezagsbevel) (h : Datum.leeftijdBereikt b.geboren b.gegeven 12 = true) :
    b.rechtmatig = false := by simp [rechtmatig, h]

/-! ## Art. 174a lid 5 en 174b -/

/-- Art. 174a lid 5: het bedrag waarvoor de burgemeester een dwangbevel kan geven: de verhaalbare kosten die nog niet zijn betaald. -/
@[artikel "174a" 5]
def Art174a_Besluit.dwangbevel (b : Art174a_Besluit) (werkelijk vermeld redelijkTenLaste betaald : Nat) : Nat :=
  b.verhaalbareKosten werkelijk vermeld redelijkTenLaste - betaald

/-- Een aanwijzing van een veiligheidsrisicogebied bij spoed (art. 174b). -/
@[artikel "174b"]
structure Spoedaanwijzing where
  verstoringDoorWapensOfVrees : Bool
  /-- Lid 1: de situatie is onvoorzien en spoedeisend. -/
  onvoorzienEnSpoedeisend : Bool
  /-- Lid 2: overleg met de officier van justitie; het driehoeksoverleg hoeft niet. -/
  overlegOfficier : Bool
  uren : Nat
  /-- Lid 5 met art. 151b lid 3. -/
  striktNoodzakelijk : Bool
  /-- Lid 3: mondeling gegeven; dan of zij zo spoedig mogelijk op schrift is gesteld en bekendgemaakt. -/
  mondelingAlsnogOpSchrift : Option Bool := none
  /-- Lid 4. -/
  raadIngelicht : Bool
  deriving DecidableEq, Repr

/-- Art. 174b lid 1–5: de aanwijzing is rechtmatig. Een verordening van de raad is niet nodig, anders dan bij art. 151b. -/
@[artikel "174b" 1, artikel "174b" 2, artikel "174b" 3, artikel "174b" 4, artikel "174b" 5]
def Spoedaanwijzing.rechtmatig (a : Spoedaanwijzing) : Bool :=
  a.verstoringDoorWapensOfVrees && a.onvoorzienEnSpoedeisend && a.overlegOfficier && decide (a.uren ≤ 12) && a.striktNoodzakelijk &&
    a.mondelingAlsnogOpSchrift.all id && a.raadIngelicht

/-- Art. 174b lid 1, tweede zin: het bevel van de officier in dat gebied: dezelfde bevoegdheden als bij art. 151b. -/
@[artikel "174b" 1]
def Spoedaanwijzing.bevelGeldig (a : Spoedaanwijzing) (b : WetWapensEnMunitie.Bevel) (urenNaAanwijzing : Nat) (inGebied : Bool) : Bool :=
  art151b_lid1_officierBevoegdheden.contains b.onderzoek &&
    b.geldig (a.rechtmatig && decide (urenNaAanwijzing < a.uren) && inGebied)

/-- Na twaalf uur is zonder verordening geen fouilleeractie meer mogelijk. -/
theorem Spoedaanwijzing.hoogstensTwaalfUur (a : Spoedaanwijzing) (b : WetWapensEnMunitie.Bevel) (u : Nat) (g : Bool)
    (h : 12 ≤ u) : a.bevelGeldig b u g = false := by
  have : (a.rechtmatig && decide (u < a.uren)) = false := by
    cases hr : a.rechtmatig
    · rfl
    · simp only [rechtmatig, Bool.and_eq_true, decide_eq_true_eq] at hr
      have := hr.1.1.1.2
      simp only [Bool.true_and, decide_eq_false_iff_not]; omega
  simp [bevelGeldig, this, WetWapensEnMunitie.Bevel.geldig]

/-! ## Art. 176: noodverordening -/

/-- Een vergadering van de raad waarin de noodverordening aan de orde is. Tijden in uren vanaf een vast begin. -/
@[artikel "176" 3]
structure Bekrachtigingsvergadering where
  uur : Nat
  zitting : Nat
  aanwezig : Nat
  bekrachtigd : Bool
  deriving DecidableEq, Repr

/-- Een noodverordening (art. 176). -/
@[artikel "176"]
structure Noodverordening where
  /-- Lid 1: een omstandigheid van art. 175 doet zich voor. Ernstige vrees alleen is, anders dan bij het noodbevel, niet genoeg. -/
  omstandigheid : Option Art175_Omstandigheid
  nodig : Bool
  /-- Lid 1: bekendgemaakt op een wijze die de burgemeester bepaalt. -/
  bekendgemaakt : Nat
  /-- Lid 1: bekendgemaakt door plaatsing in het gemeenteblad. -/
  inGemeenteblad : Bool := false
  /-- Lid 1, laatste zin: het uur van de mededeling in het gemeenteblad. -/
  mededeling : Option Nat := none
  vergaderingen : List Bekrachtigingsvergadering := []
  /-- Lid 4: het uur van het beroep bij de commissaris. -/
  beroep : Option Nat := none
  /-- Lid 4: het uur van de beslissing, en of de voorschriften in stand blijven. -/
  beslissing : Option (Nat × Bool) := none
  /-- Lid 6: het uur waarop de commissaris de werking opschortte. -/
  opgeschort : Option Nat := none
  /-- Lid 7: het uur van intrekking. -/
  ingetrokken : Option Nat := none
  deriving DecidableEq, Repr

/-- Art. 176 lid 3: de eerstvolgende vergadering die door meer dan de helft van de zitting hebbende leden is bezocht (art. 20 lid 1). Een
slecht bezochte vergadering telt niet. -/
@[artikel "176" 3]
def Noodverordening.beslissendeVergadering (n : Noodverordening) : Option Bekrachtigingsvergadering :=
  n.vergaderingen.find? fun v => art20_quorum v.zitting v.aanwezig

/-- Art. 176 lid 3 en 4: tot welk uur de verordening geldt, los van opschorting en intrekking; `none`: zonder einde. Bij weigering door de
raad nog vierentwintig uur, en bij beroep tot de beslissing van de commissaris. -/
@[artikel "176" 3, artikel "176" 4]
def Noodverordening.einde (n : Noodverordening) : Option Nat :=
  match n.beslissendeVergadering with
  | none => none
  | some v =>
    if v.bekrachtigd then none
    else match n.beroep.filter (fun b => decide (v.uur ≤ b) && decide (b ≤ v.uur + 24)) with
      | none => some (v.uur + 24)
      | some _ => match n.beslissing with
        | some (u, false) => some u
        | _ => none

/-- Art. 176 lid 1, 3, 4, 6 en 7: geldt de noodverordening op dit uur? Opschorting door de commissaris werkt onmiddellijk, maar alleen
zolang de raad niet bekrachtigd heeft. -/
@[artikel "176" 1, artikel "176" 3, artikel "176" 4, artikel "176" 6, artikel "176" 7]
def Noodverordening.geldt (n : Noodverordening) (uur : Nat) : Bool :=
  n.omstandigheid.isSome && n.nodig && decide (n.bekendgemaakt ≤ uur) && n.einde.all (fun e => decide (uur ≤ e)) &&
    !n.ingetrokken.any (· ≤ uur) &&
    !n.opgeschort.any (fun o => decide (o ≤ uur) && !n.beslissendeVergadering.any fun v => v.bekrachtigd && decide (v.uur ≤ uur))

/-- Art. 176 lid 1, laatste zin: na bekendmaking op een andere manier volgt "zo spoedig mogelijk" een mededeling in het gemeenteblad. Of
zij snel genoeg kwam, is een open norm. -/
@[artikel "176" 1]
def Noodverordening.gemeentebladInOrde (n : Noodverordening) (spoedigGenoeg : Bool) : Bool :=
  n.inGemeenteblad || (n.mededeling.any (n.bekendgemaakt ≤ ·) && spoedigGenoeg)

/-- De mededeling is geen voorwaarde om te gelden: de noodverordening werkt al vanaf de bekendmaking. -/
theorem Noodverordening.geldtZonderMededeling (n : Noodverordening) (uur : Nat) (m : Option Nat) :
    { n with mededeling := m }.geldt uur = n.geldt uur := rfl

/-- Art. 176 lid 4: het laatste uur voor de beslissing van de commissaris: twee dagen na het beroep. -/
@[artikel "176" 4]
def art176_lid4_beslisuur (beroep : Nat) : Nat := beroep + 48

/-- Zegt de raad nee op uur 100, dan geldt de verordening nog tot uur 124; met beroep loopt zij door. Een vergadering met te weinig leden
verandert niets. -/
example : let n : Noodverordening := {
      omstandigheid := some .ramp, nodig := true, bekendgemaakt := 0
      vergaderingen := [⟨50, 37, 18, false⟩, ⟨100, 37, 30, false⟩] }
    n.geldt 60 = true ∧ n.geldt 124 = true ∧ n.geldt 125 = false ∧ { n with beroep := some 110 }.geldt 130 = true ∧
    { n with beroep := some 110, beslissing := some (140, false) }.geldt 141 = false := by decide

/-- Een noodverordening waarover de raad niet beslist, blijft gelden. -/
theorem Noodverordening.zonderRaadGeenEinde (n : Noodverordening) (h : n.vergaderingen = []) : n.einde = none := by
  simp [einde, beslissendeVergadering, h]

/-- Art. 176 lid 1, tweede zin: ook hier mag niet van de Grondwet worden afgeweken. -/
@[artikel "176" 1]
def art176_lid1_afwijkingToegestaan (v : Art175_Voorschrift) : Bool := art175_lid1_afwijkingToegestaan v

/-- Art. 176 lid 2 en 7: wie bericht krijgt van de voorschriften en hun intrekking: raad, commissaris en hoofd van het parket. -/
@[artikel "176" 2, artikel "176" 7]
def art176_lid2_ingelicht (raad commissaris hoofdParket : Bool) : Bool := raad && commissaris && hoofdParket

/-- Art. 176 lid 5: hoofdstuk 6 en afdeling 7.3 Awb gelden niet voor dit beroep. Zo is de termijn vierentwintig uur in plaats van zes
weken, en een verschoonbare overschrijding (art. 6:11 Awb) bestaat niet. -/
@[artikel "176" 5]
def art176_lid5_awbGeldt (hoofdstuk6 afdeling7_3 : Bool) : Bool := !hoofdstuk6 && !afdeling7_3

/-! ## Art. 176a: ophouding bij een noodtoestand -/

/-- Art. 176a: ophouding wegens het groepsgewijs niet naleven van een noodbevel of noodverordening. De eisen van art. 154a lid 3 en
verder gelden, maar een verordening van de raad is niet nodig: `o.verleendBijVerordening` doet er niet toe.
Lid 3 verwijst naar art. 154a "derde tot en met veertiende lid"; art. 154a heeft er dertien. -/
@[artikel "176a" 1, artikel "176a" 2, artikel "176a" 3]
def art176a_rechtmatig (o : Art154a_Ophouding) (onderdeelAangewezen : Bool) : Bool :=
  { o with verleendBijVerordening := true, voorschriftAangewezen := onderdeelAangewezen }.rechtmatig

/-- Ook hier is twaalf uur het maximum. -/
theorem art176a_hoogstensTwaalfUur (o : Art154a_Ophouding) (a : Bool) (h : art176a_rechtmatig o a = true) :
    o.duurMinuten ≤ 720 :=
  art154a_lid7_hoogstensTwaalfUur { o with verleendBijVerordening := true, voorschriftAangewezen := a } h

/-! ## Art. 178–180: overdracht en verantwoording -/

/-- Een bevoegdheid van de burgemeester, voor zover art. 177 lid 2 en 178 lid 2 onderscheid maken. -/
@[artikel "177" 2, artikel "178" 2]
inductive Burgemeestersbevoegdheid where
  | art151b | art151c | art151d | art154a | art172 | art172a | art172b
  /-- Art. 174 lid 1 en 3: toezicht en uitvoering van verordeningen. -/
  | art174_lid1_lid3
  | art174_lid2 | art174a | art174b | art175 | art176 | art176a | overig
  deriving DecidableEq, Repr

/-- Art. 178 lid 2: wat "in ieder geval" niet kan worden overgedragen: art. 151b, 154a en 172 tot en met 176a. -/
@[artikel "178" 2]
def Burgemeestersbevoegdheid.overdraagbaar : Burgemeestersbevoegdheid → Bool
  | .art151c | .art151d | .overig => true
  | _ => false

/-- Art. 177 lid 2: waarvoor de politie geen machtiging kan krijgen. -/
@[artikel "177" 2]
def Burgemeestersbevoegdheid.politieMachtigbaar : Burgemeestersbevoegdheid → Bool
  | .art151c | .art151d | .art174_lid1_lid3 | .overig => true
  | _ => false

/-- Het enige verschil: het toezicht van art. 174 mag de politie namens de burgemeester uitoefenen, een bestuurscommissie niet. -/
theorem Burgemeestersbevoegdheid.verschil (b : Burgemeestersbevoegdheid) :
    b.overdraagbaar ≠ b.politieMachtigbaar ↔ b = .art174_lid1_lid3 := by cases b <;> decide

/-- Art. 178 lid 1–4: mag de burgemeester overdragen? Alleen aan een eigen bestuurscommissie, na voorhang bij de raad. -/
@[artikel "178" 1, artikel "178" 2, artikel "178" 3, artikel "178" 4]
def Overdracht.doorBurgemeester (o : Overdracht) (b : Burgemeestersbevoegdheid) (beschikbaar : Bekendmakingswet.Beschikbaarstelling) : Bool :=
  o.eigenCommissie && !o.aardVerzetZich && o.voorgehangen && b.overdraagbaar && overdrachtBekendgemaakt beschikbaar

/-- Art. 179: na overdracht gelden dezelfde regels over bevoegdheid, uitoefening en toezicht. Art. 157 lid 2 en 167 lid 2 zonderen regels
over vergaderingen uit; art. 179 niet, want de burgemeester vergadert niet. -/
@[artikel "179"]
def art179_gaatMee (bevoegdheidUitoefeningOfToezicht : Bool) : Bool := bevoegdheidUitoefeningOfToezicht

end Wetgeving.Gemeentewet
