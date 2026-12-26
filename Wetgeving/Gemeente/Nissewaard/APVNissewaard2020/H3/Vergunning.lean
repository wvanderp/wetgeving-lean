import Basis.Verwijzing
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H3.Uitoefening
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H1.Algemeen
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.Regeling
import Wetgeving.Rijk.AlgemeneWetInzakeRijksbelastingen.H09.Strafbeschikking
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.CurateleEnGezag
import Wetgeving.Rijk.Handelsregisterwet2007.H02.Inschrijving
import Wetgeving.Gemeente.Nissewaard.OmgevingsplanNissewaard.H22.Plan
import Wetgeving.Rijk.Omgevingswet.H16.VoorbereidingOmgevingsplan
import Wetgeving.Rijk.Opiumwet.H01.Middelen
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.Onderzoek.Hoofdstuk3
import Bronnen.VerklaringBetalingsgedrag.H01.Verklaring
import Wetgeving.Rijk.Vreemdelingenwet2000.H08.Strafbepaling
import Wetgeving.Rijk.WetBibob.H01.Weigering
import Wetgeving.Rijk.WetEconomischeDelicten.H01.Delicten
import Wetgeving.Rijk.WetOpDeIdentificatieplicht.H01.Documenten
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.GeweldZedenMensenhandel
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek3.Rechtsmiddelen
import Wetgeving.Rijk.WetboekVanStrafvordering.Boek6.Tenuitvoerlegging

/-!
# Hoofdstuk 3, afdeling 2 — Vergunning seksbedrijf (3:3 t/m 3:11)

Brontekst: `bron/tekst/H3.md`.

Wat hier staat:
* 3:3 vergunningplicht, beslistermijn (≤ 24 weken), niet overdraagbaar, hoogstens twee keer
  verlengen;
* 3:4 aanwijzing van gebieden;
* 3:5 maxima en het verbod op een vergunning voor raamprostitutie;
* 3:6 de aanvraag (welke gegevens wanneer nodig zijn);
* 3:7 weigeringsgronden, met de leeftijdsgrens, de vijfjaarstermijn (lid 3 en 4) en de
  gelijkstellingen van lid 2;
* 3:8 inhoud van de vergunning; 3:8a sluiting; 3:9 intrekking; 3:10 melding; 3:11 verlenging.

Open normen ("redelijkerwijs moet worden aangenomen", "slecht levensgedrag", "gevaar voor de
openbare orde") zijn velden van een oordeel-structuur: het bestuursorgaan stelt ze vast. Ze zijn
`Bool`, zodat een concrete situatie met `decide` doorgerekend kan worden.

Wat een andere regeling bepaalt (onherroepelijkheid, curatele, verblijfsrecht, strijd met het
omgevingsplan, de Algemene termijnenwet), rekent die regeling zelf uit op grond van de feiten.

"Vijf jaar" is vijf kalenderjaren (`Kalender.jarenLater`).
-/

namespace Wetgeving.APVNissewaard2020.H3

open Wetgeving

open Wetgeving.APVNissewaard2020

/-! ## APV 3:3 Vergunning -/

/-- De gegevens die volgens APV 3:8 lid 1 in de vergunning staan (onder a t/m i). Personen en
adressen zijn nummers. -/
@[artikel "3:8"]
structure art3_8_Gegevens where
  /-- a. de (naam van de) exploitant -/
  exploitant : Nat
  /-- b. indien van toepassing, de beheerder -/
  beheerder : Option Nat
  /-- c. voor welke activiteit de vergunning is verleend -/
  activiteit : Activiteit
  /-- d. het adres waar het seksbedrijf wordt uitgeoefend -/
  adres : Nat
  /-- e. het vaste telefoonnummer voor advertenties -/
  telefoon : Nat
  /-- f. indien van toepassing, het adres van de seksinrichting waarvoor de vergunning mede is
  verleend. Eén adres: 3:3 lid 5 ("mede voor één seksinrichting"). -/
  inrichting : Option Nat
  /-- g. de voorschriften en beperkingen -/
  voorschriften : List Nat
  /-- h. indien van toepassing, de geldigheidsduur (einddatum) -/
  geldigTot : Option Dag
  /-- i. het nummer van de vergunning -/
  nummer : Nat
  deriving DecidableEq, Repr

/-- Een verleende vergunning (APV 3:3 lid 5 t/m 8, 3:8 lid 1). -/
@[artikel "3:3"]
structure art3_3_Vergunning where
  gegevens : art3_8_Gegevens
  verleend : Dag
  /-- 3:3 lid 6: "De vergunning wordt voor bepaalde tijd verleend". -/
  geldigTot : Dag
  /-- 3:8 lid 1 onder h vermeldt de geldigheidsduur. Door 3:3 lid 6 is die er altijd. -/
  duurVermeld : gegevens.geldigTot = some geldigTot
  /-- Hoe vaak de vergunning al verlengd is. -/
  verlengingen : Nat
  /-- 3:3 lid 8: "De vergunning kan ten hoogste tweemaal worden verlengd." -/
  hoogstensTwee : verlengingen ≤ 2
  /-- De dag met ingang waarvan de vergunning is ingetrokken (3:9), als dat is gebeurd. -/
  ingetrokken : Option Dag := none
  /-- De schorsingen (3:9 lid 2): de eerste dag en de eerste dag erna. -/
  geschorst : List (Dag × Option Dag) := []
  /-- Het gebouw of erf waarvoor is verleend; dat bepaalt het bevoegde orgaan (3:2). Een
  seksinrichting in een gebouw staat open voor het publiek, maar een seksinrichting kan ook een
  voer- of vaartuig zijn. -/
  object : Gemeentewet.Art174_Object
  /-- Het orgaan dat, of namens wie iemand, de vergunning verleende. -/
  namens : Bestuursorgaan
  /-- De gemandateerde die besliste, en of het besluit eerst moest worden voorgelegd. `none`: het
  orgaan zelf. -/
  gemandateerde : Option (Wetgeving.APVNissewaard2020.Onderzoek.Hoofdstuk3.Gemandateerde × Bool) := none

/-- Verleend door het in 3:2 bevoegde orgaan, of namens dat orgaan volgens het Mandaatbesluit
gemeente Nissewaard 2021. -/
def art3_3_Vergunning.bevoegdVerleend (v : art3_3_Vergunning) : Bool :=
  v.namens == art3_2_bevoegdBestuursorgaan v.object &&
    v.gemandateerde.all fun (g, voorleggen) =>
      Wetgeving.APVNissewaard2020.Onderzoek.Hoofdstuk3.mandaatApv g false voorleggen

/-- 3:11 lid 2. Het dossier levert de aanvraagdatum en de datum van het eventuele besluit. -/
@[artikel "3:11" 2]
def art3_11_lid2_verlengdeWerking (v : art3_3_Vergunning) (aanvraag besluit : Option Dag)
    (t : Dag) : Bool :=
  aanvraag.any (fun a => decide (a + weken 12 ≤ v.geldigTot)) &&
    !besluit.any (fun b => decide (b ≤ t))

/-- De vergunning is op dag `t` niet ingetrokken en niet geschorst. -/
def art3_3_Vergunning.ongeschorstEnNietIngetrokken (v : art3_3_Vergunning) (t : Dag) : Bool :=
  !v.ingetrokken.any (fun d => decide (d ≤ t)) &&
    !v.geschorst.any fun (van, tot) => decide (van ≤ t) && tot.all fun e => decide (t < e)

/-- De vergunning is op dag `t` van kracht: verleend, niet verlopen (of met verlengde werking) en niet
ingetrokken of geschorst. Ook een vergunning van een onbevoegd orgaan is verleend en van kracht, tot zij
wordt ingetrokken (3:9 lid 1 onder b). -/
def art3_3_Vergunning.vanKracht (v : art3_3_Vergunning) (t : Dag)
    (aanvraag besluit : Option Dag := none) : Bool :=
  decide (v.verleend ≤ t) &&
    (decide (t < v.geldigTot) || art3_11_lid2_verlengdeWerking v aanvraag besluit t) &&
    v.ongeschorstEnNietIngetrokken t

/-- De verleende vergunningen, elk met de dag van een aanvraag om verlenging en van het besluit daarop
(voor de verlengde werking van 3:11 lid 2). -/
abbrev Vergunningenregister := List (art3_3_Vergunning × Option Dag × Option Dag)

/-- Wie op welk adres, en in welke seksinrichting, een activiteit uitoefent. -/
structure Uitoefening where
  exploitant : Nat
  activiteit : Activiteit
  adres : Nat
  inrichting : Option Nat := none
  deriving DecidableEq, Repr

/-- Activiteit `a` valt binnen de vergunde activiteit `v`: wie minder doet dan is vergund, blijft binnen de
vergunning. Bemiddeling (escort) en prostitutie ter plaatse zijn verschillende activiteiten: de een dekt
de ander niet. -/
def Activiteit.valtBinnen (a v : Activiteit) : Bool :=
  (!a.gelegenheidTotProstitutie ||
      (v.gelegenheidTotProstitutie && a.viaBemiddeling == v.viaBemiddeling)) &&
    (!a.gelegenheidTotSeksueleHandelingen || v.gelegenheidTotSeksueleHandelingen) &&
    (!a.erotischeVertoningen || v.erotischeVertoningen) &&
    (!a.vertoningInBeslotenRuimte || v.vertoningInBeslotenRuimte) && (!a.raam || v.raam)

/-- Dekt vergunning `v` de uitoefening `u` op dag `t`? 3:3 lid 1 vraagt een vergunning "van het bevoegde
bestuursorgaan". 3:3 lid 6 en 7: de vergunning staat op naam van de exploitant, geldt voor bepaalde tijd
en is niet overdraagbaar. -/
def art3_3_Vergunning.dekt (v : art3_3_Vergunning) (u : Uitoefening) (t : Dag)
    (aanvraag besluit : Option Dag := none) : Bool :=
  v.gegevens.exploitant == u.exploitant &&
    (u.activiteit.valtBinnen v.gegevens.activiteit && v.gegevens.adres == u.adres &&
      u.inrichting.all (fun locatie => v.gegevens.inrichting == some locatie)) &&
    v.bevoegdVerleend && v.vanKracht t aanvraag besluit

/-- APV 3:3 lid 1: "Het is verboden een seksbedrijf uit te oefenen zonder vergunning van het
bevoegde bestuursorgaan." `vs` zijn alle verleende vergunningen. -/
@[artikel "3:3" 1]
def art3_3_lid1_overtreding (vs : Vergunningenregister) (u : Uitoefening) (t : Dag) : Prop :=
  art3_2_seksbedrijf u.activiteit ∧
    vs.any (fun (v, aanvraag, besluit) => v.dekt u t aanvraag besluit) = false

instance (vs u t) : Decidable (art3_3_lid1_overtreding vs u t) := by
  unfold art3_3_lid1_overtreding; infer_instance

/-- APV 3:3 lid 7 ("niet overdraagbaar"): wie het bedrijf overneemt, valt niet onder de
vergunning van de vorige exploitant en overtreedt dus 3:3 lid 1. -/
theorem art3_3_lid7_overname_is_overtreding (vs : Vergunningenregister) (u : Uitoefening) (t : Dag)
    (hs : art3_2_seksbedrijf u.activiteit)
    (hp : ∀ v ∈ vs, v.1.gegevens.exploitant ≠ u.exploitant) :
    art3_3_lid1_overtreding vs u t := by
  refine ⟨hs, ?_⟩
  rw [List.any_eq_false]
  intro v hv
  simp [art3_3_Vergunning.dekt, hp v hv]

/-- De vergunning van de burgemeester voor een seksbioscoop op adres 0, verleend op 5 januari 2024. -/
def voorbeeldVergunning : art3_3_Vergunning where
  gegevens := ⟨1, none, voorbeeldVertoning, 0, 10, some 0, [4], some (Datum.nr ⟨2027, 1, 5⟩), 7⟩
  verleend := Datum.nr ⟨2024, 1, 5⟩
  geldigTot := Datum.nr ⟨2027, 1, 5⟩
  duurVermeld := rfl
  verlengingen := 0
  hoogstensTwee := by decide
  object := { voorPubliekOpenstaandGebouw := true }
  namens := .burgemeester

/-- 3:3 lid 1: een ander dan de houder, een andere activiteit (prostitutie), een schorsing en een
vergunning van het onbevoegde college geven een overtreding. Minder doen dan vergund niet. -/
example :
    let u : Uitoefening := ⟨1, voorbeeldVertoning, 0, some 0⟩
    let nu := voorbeelddag.nr
    let zonder (v : art3_3_Vergunning) (u : Uitoefening) := art3_3_lid1_overtreding [(v, none, none)] u nu
    let v := voorbeeldVergunning
    ¬ zonder v u ∧ zonder v { u with exploitant := 2 } ∧
    zonder v { u with activiteit := { voorbeeldVertoning with gelegenheidTotProstitutie := true } } ∧
    zonder { v with geschorst := [(nu, some (nu + 7))] } u ∧
    ¬ zonder { v with geschorst := [(nu - 7, some nu)] } u ∧
    zonder { v with namens := .college } u ∧
    ¬ zonder { v with gegevens := { v.gegevens with
      activiteit := { voorbeeldVertoning with gelegenheidTotSeksueleHandelingen := true } } } u := by
  decide +kernel

/-- APV 3:3 lid 2: de zorgplicht bij verdeling van beschikbare vergunningen. -/
@[artikel "3:3" 2]
def art3_3_lid2_nageleefd (beschikbareVergunningen onpartijdig transparant : Bool) : Bool :=
  !beschikbareVergunningen || (onpartijdig && transparant)

/-- Verlenging van de beslistermijn (APV 3:3 lid 3): "met ten hoogste twaalf weken". -/
@[artikel "3:3"]
structure art3_3_Verlenging where
  dagen : Nat
  maximaal : dagen ≤ weken 12

@[artikel "3:3"]
def art3_3_geenVerlenging : art3_3_Verlenging := ⟨0, by decide⟩

/-- APV 3:3 lid 3: "Op een aanvraag om een vergunning wordt binnen twaalf weken beslist. Deze
termijn kan met ten hoogste twaalf weken worden verlengd." De laatste dag vóór toepassing van de
Algemene termijnenwet. -/
@[artikel "3:3" 3]
def art3_3_lid3_nominaleEinddag (ontvangen : Dag)
    (v : art3_3_Verlenging := art3_3_geenVerlenging) : Dag :=
  ontvangen + weken 12 + v.dagen

/-- De uiterste beslisdatum. Art. 145 Gemeentewet maakt de Algemene termijnenwet van toepassing;
twaalf weken vallen daar nog net onder (art. 4 onder a), net als elke verlenging op zich. -/
@[artikel "3:3" 3]
def art3_3_lid3_uitersteBeslisdatum (ontvangen : Dag)
    (v : art3_3_Verlenging := art3_3_geenVerlenging) : Dag :=
  AlgemeneTermijnenwet.verschuif (art3_3_lid3_nominaleEinddag ontvangen v)

theorem art3_3_lid3_atw :
    Gemeentewet.art145_atwVanToepassing false (.weken 12) .overig = true := by decide

/-- APV 3:3 lid 3 en Awb 4:15: beslisdeadline met opschorting, voor zover bereikt op de peildag. -/
@[artikel "3:3" 3]
def art3_3_lid3_uitersteBeslisdatumMetOpschorting (ontvangen : Dag) (v : art3_3_Verlenging)
    (opschortingen : List Awb.Opschorting) (peildag : Dag) : Option Dag :=
  ((Awb.art4_15_einddag ontvangen (art3_3_lid3_nominaleEinddag ontvangen v - ontvangen)
    opschortingen peildag).map AlgemeneTermijnenwet.verschuif).filter (fun d => decide (d ≤ peildag))

/-- De beslistermijn zonder opschorting bedraagt vóór kalendercorrectie ten hoogste 24 weken na
ontvangst. -/
theorem art3_3_lid3_hoogstens_24_weken (d : Dag) (v : art3_3_Verlenging) :
    art3_3_lid3_nominaleEinddag d v ≤ d + weken 24 := by
  have := v.maximaal
  simp only [art3_3_lid3_nominaleEinddag, weken, Dag] at *
  omega

theorem art3_3_lid3_nominaal_le_uiterste (d : Dag) (v : art3_3_Verlenging) :
    art3_3_lid3_nominaleEinddag d v ≤ art3_3_lid3_uitersteBeslisdatum d v :=
  (AlgemeneTermijnenwet.eersteVanaf_grens _ _ _).1

/-- De termijn is altijd minstens twaalf weken. -/
theorem art3_3_lid3_minstens_12_weken (d : Dag) (v : art3_3_Verlenging) :
    d + weken 12 ≤ art3_3_lid3_uitersteBeslisdatum d v :=
  Nat.le_trans (Nat.le_add_right _ _) (art3_3_lid3_nominaal_le_uiterste d v)

/-- Waarom 3:1 artikel 1:2 moet uitschakelen: 1:2 staat hoogstens 8 + 8 = 16 weken toe, 3:3
lid 3 tot 24 weken. Zonder 3:1 zouden de twee bepalingen botsen. -/
theorem art3_3_lid3_ruimer_dan_1_2 (d : Dag) :
    ∃ v : art3_3_Verlenging, art3_3_lid3_uitersteBeslisdatum d v > d + weken 16 := by
  refine ⟨⟨weken 12, Nat.le_refl _⟩, Nat.lt_of_lt_of_le ?_ (art3_3_lid3_nominaal_le_uiterste d _)⟩
  simp only [art3_3_lid3_nominaleEinddag, weken, Dag]; omega

/-- Een aanvraag van vrijdag 5 januari 2024: twaalf weken later is het Goede Vrijdag, gevolgd door
Pasen. Beslissen kan tot en met dinsdag 2 april. -/
example : art3_3_lid3_uitersteBeslisdatum (Datum.nr ⟨2024, 1, 5⟩) = Datum.nr ⟨2024, 4, 2⟩ := by
  decide +kernel

/-- Gevolg van niet tijdig beslissen. -/
inductive Termijnoverschrijding where
  /-- Awb § 4.1.3.3: de vergunning is van rechtswege verleend (positieve fictieve beschikking). -/
  | vergunningVanRechtswege
  /-- De termijnoverschrijding zelf verleent geen vergunning. -/
  | geenVergunning
  deriving DecidableEq, Repr

/-- APV 3:3 lid 4: "Paragraaf 4.1.3.3. van de Algemene wet bestuursrecht is niet van
toepassing." -/
@[artikel "3:3" 4]
def art3_3_lid4_lexSilentioPositivo : Dienstenwet.Regeling := .nietVanToepassing

/-- APV 3:3 lid 4 met art. 28 Dienstenwet: het gevolg van te laat beslissen op een aanvraag voor deze
activiteit. -/
@[artikel "3:3" 4]
def art3_3_lid4_gevolg (a : Dienstenrichtlijn.Activiteit) : Termijnoverschrijding :=
  if H1.LexSilentio.geldt { artikel := art3_3_lid4_lexSilentioPositivo, activiteit := a,
                            besluit := .toegangTotOfUitoefeningVanDienst }
  then .vergunningVanRechtswege else .geenVergunning

/-- Een seksbedrijf is een dienst: zweeg de APV, dan kwam de vergunning er bij stilzitten van
rechtswege. Lid 4 sluit dat voor elke activiteit uit. -/
theorem art3_3_lid4_geen_vergunning_van_rechtswege (a : Dienstenrichtlijn.Activiteit) :
    art3_3_lid4_gevolg a ≠ .vergunningVanRechtswege ∧
    H1.LexSilentio.geldt { artikel := .zwijgt, activiteit := ⟨true, false, true, none⟩,
                           besluit := .toegangTotOfUitoefeningVanDienst } = true := by
  constructor
  · simp [art3_3_lid4_gevolg, H1.LexSilentio.geldt, art3_3_lid4_lexSilentioPositivo,
      Dienstenwet.art28_fictieVanToepassing]
  · decide

theorem art3_3_lid4_geen_fictieve_beschikking (l : H1.LexSilentio)
    (h : l.artikel = art3_3_lid4_lexSilentioPositivo) (uiterste nu : Dag)
    (bekendgemaakt : Option Dag) :
    Awb.art4_20b_beschikking l.geldt uiterste nu bekendgemaakt = none := by
  simp [H1.LexSilentio.geldt, h, art3_3_lid4_lexSilentioPositivo,
    Dienstenwet.art28_fictieVanToepassing, Awb.art4_20b_beschikking]

/-- Een seksbioscoop die voor publiek openstaat valt onder de burgemeester; een vergunning van het college
is dan onbevoegd verleend. Een vergunning namens het juiste orgaan door de teamleider VTH is dat niet, door
de directeur van de Veiligheidsregio wel. -/
example :
    let v := voorbeeldVergunning
    v.bevoegdVerleend = true ∧ { v with namens := .college }.bevoegdVerleend = false ∧
    { v with gemandateerde := some (.teamleiderVTH, false) }.bevoegdVerleend = true ∧
    { v with gemandateerde := some (.directeurVRR, false) }.bevoegdVerleend = false := by decide

/-- APV 3:3 lid 8 (en 3:11): verlengen tot `nieuwTot`, alleen als er nog geen twee
verlengingen zijn geweest. -/
@[artikel "3:3" 8]
def art3_3_lid8_verleng (v : art3_3_Vergunning) (nieuwTot : Dag) : Option art3_3_Vergunning :=
  if h : v.verlengingen < 2 ∧ v.geldigTot < nieuwTot then
    some { v with
           gegevens := { v.gegevens with geldigTot := some nieuwTot }
           geldigTot := nieuwTot
           duurVermeld := rfl
           verlengingen := v.verlengingen + 1
           hoogstensTwee := by omega }
  else none

/-- Elke verlenging telt één op. -/
theorem art3_3_lid8_teller (v w : art3_3_Vergunning) (d : Dag)
    (h : art3_3_lid8_verleng v d = some w) : w.verlengingen = v.verlengingen + 1 := by
  unfold art3_3_lid8_verleng at h
  split at h
  · cases h; rfl
  · cases h

/-- Na twee verlengingen kan het niet meer. -/
theorem art3_3_lid8_niet_na_twee (v : art3_3_Vergunning) (d : Dag) (h : v.verlengingen = 2) :
    art3_3_lid8_verleng v d = none := by
  unfold art3_3_lid8_verleng
  simp [h]

/-- APV 3:3 lid 8: drie keer achter elkaar verlengen lukt nooit, hoe vaak de vergunning ook al
verlengd was. Een vergunning loopt dus over hoogstens drie perioden. -/
theorem art3_3_lid8_nooit_drie_keer (v : art3_3_Vergunning) (d₁ d₂ d₃ : Dag) :
    ((art3_3_lid8_verleng v d₁).bind (art3_3_lid8_verleng · d₂)).bind
      (art3_3_lid8_verleng · d₃) = none := by
  cases h₁ : art3_3_lid8_verleng v d₁ with
  | none => rfl
  | some w₁ =>
    cases h₂ : art3_3_lid8_verleng w₁ d₂ with
    | none => simp [h₂]
    | some w₂ =>
      have e₁ := art3_3_lid8_teller _ _ _ h₁
      have e₂ := art3_3_lid8_teller _ _ _ h₂
      have := w₂.hoogstensTwee
      simp only [Option.bind, h₂]
      exact art3_3_lid8_niet_na_twee w₂ d₃ (by omega)

/-- 3:8 lid 1 onder h zegt "indien van toepassing, de geldigheidsduur", maar door 3:3 lid 6
(bepaalde tijd) is die altijd van toepassing. -/
theorem art3_8_lid1_h_altijd_van_toepassing (v : art3_3_Vergunning) :
    v.gegevens.geldigTot.isSome := by
  rw [v.duurVermeld]; rfl

/-! ## APV 3:4 Concentratie seksinrichtingen -/

/-- APV 3:4: "Het college kan delen van de gemeente aanwijzen waarbinnen voor het vestigen van
seksinrichtingen een vergunning wordt verleend." Op 9 februari 2024 is geen aanwijzing gevonden; het
besluit is een parameter. -/
@[artikel "3:4"]
structure art3_4_Aanwijzing where
  /-- Ligt een adres binnen de aangewezen delen? -/
  binnen : Nat → Bool

/-- APV 3:4: het **college** wijst aan (niet het "bevoegd bestuursorgaan" uit 3:2). -/
@[artikel "3:4"]
def art3_4_bevoegd : Bestuursorgaan := .college

/-- APV 3:4: een aanwijzing beperkt de locaties waarvoor een vestigingsvergunning kan worden
verleend. Bij een activiteit zonder vestiging van een seksinrichting geldt de beperking niet. -/
@[artikel "3:4"]
def art3_4_vestigingToegestaan (aanwijzing : Option art3_4_Aanwijzing)
    (inrichtingsadres : Option Nat) : Bool :=
  inrichtingsadres.all (fun adres => aanwijzing.all (fun gebied => gebied.binnen adres))

/-! ## APV 3:5 Maximum aantal vergunningen -/

/-- APV 3:5 lid 1 en 2: de maxima, een besluit van het bevoegde orgaan. Op 9 februari 2024 is geen
besluit gevonden (`Wetgeving.APVNissewaard2020.Onderzoek.Hoofdstuk3.grondslagen`), dus het besluit is een
parameter. `none`: niet vastgesteld. Lid 1 en 2 zeggen "stelt … een
maximum" (verplicht), maar 3:7 lid 1 onder j zegt "er een maximum … is vastgesteld" (alsof het
kan ontbreken). We laten beide toe. -/
@[artikel "3:5"]
structure art3_5_Maxima where
  /-- lid 1: seksinrichtingen van seksbedrijven, niet zijnde raamprostitutiebedrijven -/
  inrichtingen : Option Nat
  /-- lid 2: prostitutiebedrijven -/
  prostitutiebedrijven : Option Nat
  deriving DecidableEq, Repr

/-- APV 3:5 leden 1 en 2 verplichten het vaststellen van beide maxima. -/
@[artikel "3:5"]
def art3_5_maximaVastgesteld (m : art3_5_Maxima) : Bool :=
  m.inrichtingen.isSome && m.prostitutiebedrijven.isSome

/-- Hoeveel vergunningen er al zijn, per maximum. -/
@[artikel "3:5"]
structure art3_5_Stand where
  inrichtingen : Nat
  prostitutiebedrijven : Nat
  deriving DecidableEq, Repr

/-- Onder welk maximum een aanvraag valt. -/
@[artikel "3:5"]
structure art3_5_Soort where
  heeftInrichting : Bool
  prostitutie : Bool
  deriving DecidableEq, Repr

/-- De soort volgt uit de activiteit (3:2). Lid 1 telt inrichtingen van seksbedrijven, "niet zijnde
raamprostitutiebedrijven". -/
def art3_5_Soort.van (a : Activiteit) (inrichting : Option Nat) : art3_5_Soort :=
  ⟨inrichting.isSome && !a.raam, decide (art3_2_prostitutiebedrijf a)⟩

/-- APV 3:5 (en 3:7 lid 1 onder j): is een voor deze soort geldend maximum al bereikt?
Interpretatie: "bereikt" = het aantal is gelijk aan of groter dan het maximum. -/
@[artikel "3:5"]
def art3_5_maximumBereikt (m : art3_5_Maxima) (s : art3_5_Stand) (k : art3_5_Soort) : Bool :=
  (k.heeftInrichting && m.inrichtingen.any (fun n => decide (n ≤ s.inrichtingen))) ||
  (k.prostitutie && m.prostitutiebedrijven.any (fun n => decide (n ≤ s.prostitutiebedrijven)))

/-- Een vergunning verlenen telt mee in de stand, maar alleen als het maximum niet bereikt is
(3:7 lid 1 onder j). -/
@[artikel "3:5"]
def art3_5_verleen (m : art3_5_Maxima) (s : art3_5_Stand) (k : art3_5_Soort) :
    Option art3_5_Stand :=
  if art3_5_maximumBereikt m s k then none
  else some ⟨s.inrichtingen + (if k.heeftInrichting then 1 else 0),
             s.prostitutiebedrijven + (if k.prostitutie then 1 else 0)⟩

/-- **Invariant** van 3:5 lid 1 met 3:7 lid 1 onder j: als het aantal seksinrichtingen binnen
het maximum ligt, blijft dat zo na elke verlening. -/
theorem art3_5_lid1_maximum_blijft (m : art3_5_Maxima) (s s' : art3_5_Stand) (k : art3_5_Soort)
    (n : Nat) (hm : m.inrichtingen = some n) (hs : s.inrichtingen ≤ n)
    (h : art3_5_verleen m s k = some s') : s'.inrichtingen ≤ n := by
  unfold art3_5_verleen at h
  split at h
  · cases h
  · rename_i hb
    cases h
    obtain ⟨i, p⟩ := k
    cases i <;> simp_all [art3_5_maximumBereikt] <;> omega

/-- Idem voor het maximum aan prostitutiebedrijven (3:5 lid 2). -/
theorem art3_5_lid2_maximum_blijft (m : art3_5_Maxima) (s s' : art3_5_Stand) (k : art3_5_Soort)
    (n : Nat) (hm : m.prostitutiebedrijven = some n) (hs : s.prostitutiebedrijven ≤ n)
    (h : art3_5_verleen m s k = some s') : s'.prostitutiebedrijven ≤ n := by
  unfold art3_5_verleen at h
  split at h
  · cases h
  · rename_i hb
    cases h
    obtain ⟨i, p⟩ := k
    cases p <;> simp_all [art3_5_maximumBereikt] <;> omega

/-- APV 3:5 lid 3: "Voor het uitoefenen van een raamprostitutiebedrijf wordt geen vergunning
verleend." -/
@[artikel "3:5" 3]
def art3_5_lid3_verleenbaar (a : Activiteit) : Bool := !a.raam

/-- Gevolg van 3:3 lid 1 en 3:5 lid 3: raamprostitutie kan nooit rechtmatig worden
uitgeoefend. Als alle verleende vergunningen aan lid 3 voldoen, is elke uitoefening van een
raamprostitutiebedrijf een overtreding van 3:3 lid 1. (3:18 onder a verbiedt de prostituee het
daarbij horende gedrag ook nog zelf.) -/
theorem art3_5_raamprostitutie_altijd_overtreding (vs : Vergunningenregister) (u : Uitoefening)
    (t : Dag) (hs : art3_2_seksbedrijf u.activiteit) (hr : u.activiteit.raam = true)
    (hv : ∀ v ∈ vs, art3_5_lid3_verleenbaar v.1.gegevens.activiteit = true) :
    art3_3_lid1_overtreding vs u t := by
  refine ⟨hs, ?_⟩
  rw [List.any_eq_false]
  intro v hmem hd
  have h1 := hv v hmem
  simp only [art3_3_Vergunning.dekt, Activiteit.valtBinnen, hr, Bool.and_eq_true] at hd
  simp [art3_5_lid3_verleenbaar] at h1
  simp [h1] at hd

/-! ## APV 3:6 Aanvraag -/

/-- De gegevens en bescheiden van APV 3:6 lid 2, onder a t/m l. -/
@[artikel "3:6"]
inductive art3_6_Gegeven where
  | a  -- persoonsgegevens exploitant
  | b  -- KvK-nummer
  | c  -- weigering/intrekking in de vijf jaar ervoor
  | d  -- adres seksbedrijf
  | e  -- adres seksinrichting
  | f  -- vast telefoonnummer voor advertenties
  | g  -- geldig identiteitsbewijs
  | h  -- indien van toepassing, verblijfstitel
  | i  -- verklaring betalingsgedrag Belastingdienst
  | j  -- bewijs gebruiksrecht ruimtes
  | k  -- indien van toepassing, situatieschets
  | l  -- indien van toepassing, plattegrond
  deriving DecidableEq, Repr

def art3_6_Gegeven.alle : List art3_6_Gegeven := [.a, .b, .c, .d, .e, .f, .g, .h, .i, .j, .k, .l]

/-- APV 3:6 lid 2: welke gegevens nodig zijn. "Indien van toepassing" (h, k, l) lezen we als: er
is een seksinrichting (k, l) of de persoon heeft een verblijfstitel nodig (h). Onder e staat
geen "indien van toepassing", maar een escortbedrijf heeft geen inrichting; we lezen e daarom
ook als "indien er een inrichting is" (interpretatiekeuze). -/
@[artikel "3:6" 2]
def art3_6_lid2_vereist (heeftInrichting verblijfstitelNodig : Bool) : art3_6_Gegeven → Bool
  | .e | .k | .l => heeftInrichting
  | .h => verblijfstitelNodig
  | _ => true

/-- APV 3:6 lid 3: "Als er een beheerder is aangesteld, is het tweede lid, onder a, b, c, g en h,
van overeenkomstige toepassing op de beheerder." -/
@[artikel "3:6" 3]
def art3_6_lid3_beheerder : List art3_6_Gegeven := [.a, .b, .c, .g, .h]

/-- Een pakket stukken over één persoon (en het bedrijf). Waar 3:6 lid 2 naar een andere regeling
verwijst, staat het stuk zelf erin (b, g, i, j); voor de andere onderdelen volstaat dat het gegeven
is overgelegd. -/
@[artikel "3:6"]
structure art3_6_Stukken where
  overgelegd : art3_6_Gegeven → Bool := fun _ => false
  /-- b. het opgegeven nummer -/
  handelsregisternummer : Option Nat := none
  /-- g. het overgelegde document -/
  identiteitsbewijs : WetOpDeIdentificatieplicht.Document := .ander
  /-- i. de verklaring betalingsgedrag -/
  betalingsverklaring : Option Bronnen.VerklaringBetalingsgedrag.Verklaring := none
  /-- j. het recht dat uit het bewijs blijkt, per ruimte -/
  gebruiksrechten : List (BurgerlijkWetboek.Recht × BurgerlijkWetboek.Object) := []

/-- Een aanvraag om een vergunning (APV 3:6). -/
@[artikel "3:6"]
structure art3_6_Aanvraag where
  /-- lid 1: op het vastgestelde formulier (er is geen vastgesteld formulier gevonden) -/
  opFormulier : Bool
  datum : Datum
  /-- lid 2 aanhef: de vermelde activiteit -/
  activiteit : Option Activiteit
  heeftInrichting : Bool
  /-- h: de verblijfsfeiten van de exploitant; de wet bepaalt of een verblijfstitel van toepassing
  is. -/
  verblijf : Vreemdelingenwet2000.Verblijf := { status := .nederlander }
  /-- De pakketten over de exploitant en het bedrijf. -/
  stukken : List art3_6_Stukken
  /-- lid 3: de verblijfsfeiten van de beheerder, als die is aangesteld, en de stukken over hem -/
  beheerder : Option (Vreemdelingenwet2000.Verblijf × List art3_6_Stukken) := none
  /-- b: het handelsregister -/
  handelsregister : List (Handelsregisterwet2007.Inschrijving Nat) := []
  /-- i: is een verklaring van de eerste datum op de tweede nog "actueel"? De APV zegt niet hoe oud
  zij mag zijn (open norm). -/
  actueel : Datum → Datum → Bool := fun _ _ => true
  /-- lid 4: aanvullend verlangde gegevens zijn geleverd (open norm). -/
  aanvullendGeleverd : Bool := true
  /-- 3:15 lid 3: het bedrijfsplan is overgelegd (nodig bij een prostitutiebedrijf). -/
  bedrijfsplanOvergelegd : Bool := false

/-- Voldoet dit pakket aan onderdeel `o` van lid 2? -/
@[artikel "3:6" 2]
def art3_6_lid2_voldoet (r : art3_6_Aanvraag) (s : art3_6_Stukken) : art3_6_Gegeven → Bool
  | .b => s.handelsregisternummer.any
      (Handelsregisterwet2007.nummerVanOnderneming r.handelsregister · r.datum.nr)
  | .g => WetOpDeIdentificatieplicht.art1_identiteitsbewijs s.identiteitsbewijs
  | .i => Bronnen.VerklaringBetalingsgedrag.voldoetAanAanvraag s.betalingsverklaring r.datum r.actueel
  | .j => !s.gebruiksrechten.isEmpty && s.gebruiksrechten.all fun (recht, ruimte) =>
      (BurgerlijkWetboek.rechtsgrondVanZeggenschap recht ruimte).isSome
  | o => s.overgelegd o

/-- Is de aanvraag volledig volgens 3:6 (en 3:15 lid 3)? -/
@[artikel "3:6"]
def art3_6_gegevensVolledig (r : art3_6_Aanvraag) : Bool :=
  let voldoet (v : Vreemdelingenwet2000.Verblijf) (stukken : List art3_6_Stukken)
      (o : art3_6_Gegeven) : Bool :=
    !art3_6_lid2_vereist r.heeftInrichting (Vreemdelingenwet2000.verblijfstitelNodig v) o ||
      stukken.any (art3_6_lid2_voldoet r · o)
  r.opFormulier && r.activiteit.isSome && r.aanvullendGeleverd &&
    art3_6_Gegeven.alle.all (voldoet r.verblijf r.stukken) &&
    r.beheerder.all fun (verblijf, stukken) => art3_6_lid3_beheerder.all (voldoet verblijf stukken)

@[artikel "3:6"]
def art3_6_volledig (r : art3_6_Aanvraag) : Bool :=
  art3_6_gegevensVolledig r &&
    r.activiteit.all (art3_15_lid3_nageleefd · r.bedrijfsplanOvergelegd)

/-- De onderdelen die lid 3 op de beheerder toepast, zijn allemaal onderdelen van lid 2 die
geen seksinrichting veronderstellen. -/
theorem art3_6_lid3_los_van_inrichting :
    ∀ gegeven ∈ art3_6_lid3_beheerder, ∀ v,
      art3_6_lid2_vereist false v gegeven = art3_6_lid2_vereist true v gegeven := by
  decide

/-- Een escortbedrijf. -/
def voorbeeldEscort : Activiteit := ⟨true, true, true, false, false, false⟩

/-- De stukken van een Nederlandse exploitant die een kantoor huurt. -/
def voorbeeldStukken : art3_6_Stukken where
  overgelegd := fun o => o == .a || o == .c || o == .d || o == .f
  handelsregisternummer := some 11
  identiteitsbewijs := .identiteitskaart true
  betalingsverklaring := some ⟨.schoon, ⟨2024, 1, 15⟩⟩
  gebruiksrechten := [(.huur, BurgerlijkWetboek.voorbeeldWoning)]

/-- Voorbeeld: een escortbedrijf (geen inrichting, geen verblijfstitel nodig) hoeft geen
inrichtingsadres, situatieschets of plattegrond over te leggen, maar wel een bedrijfsplan. -/
def voorbeeldEscortAanvraag : art3_6_Aanvraag where
  opFormulier := true
  datum := voorbeelddag
  activiteit := some voorbeeldEscort
  heeftInrichting := false
  stukken := [voorbeeldStukken]
  handelsregister := [{ nummer := 11, handelsnamen := ["Escort"], aanvang := 0 }]
  bedrijfsplanOvergelegd := true

example : art3_6_volledig voorbeeldEscortAanvraag = true := by decide +kernel
example : art3_6_volledig { voorbeeldEscortAanvraag with bedrijfsplanOvergelegd := false } =
    false := by decide +kernel
example : art3_6_volledig { voorbeeldEscortAanvraag with heeftInrichting := true } = false := by
  decide +kernel

/-- De andere regelingen beslissen: een nummer dat niet in het handelsregister staat, een verlopen
identiteitskaart, een hypotheek als gebruiksrecht of een verklaring van ná de aanvraag maakt de
aanvraag onvolledig. -/
example :
    let met (s : art3_6_Stukken) := art3_6_volledig { voorbeeldEscortAanvraag with stukken := [s] }
    met { voorbeeldStukken with handelsregisternummer := some 99 } = false ∧
    met { voorbeeldStukken with identiteitsbewijs := .identiteitskaart false } = false ∧
    met { voorbeeldStukken with
      gebruiksrechten := [(.hypotheek, BurgerlijkWetboek.voorbeeldWoning)] } = false ∧
    met { voorbeeldStukken with betalingsverklaring := some ⟨.schoon, ⟨2024, 3, 1⟩⟩ } = false := by
  decide +kernel

/-- Onder h: een vreemdeling van buiten de EU legt zijn verblijfstitel over, een Unieburger met
verblijfsrecht niet. -/
example :
    let met (v : Vreemdelingenwet2000.Verblijf) :=
      art3_6_volledig { voorbeeldEscortAanvraag with verblijf := v }
    met { status := .andere } = false ∧
    met { status := .gemeenschapsonderdaan .unieburger, verblijfsrechtUnie := true } = true := by
  decide +kernel

/-! ## APV 3:9 Intrekkingsgronden (onderdelen; nodig voor 3:7 lid 5 en 3:8a) -/

/-- De onderdelen van 3:9 lid 1 (a t/m g). -/
@[artikel "3:9" 1]
inductive art3_9_lid1_Onderdeel where
  | a | b | c | d | e | f | g
  deriving DecidableEq, Repr

/-- De onderdelen van 3:9 lid 2 (a t/m i). Er is **geen** onderdeel j (zie 3:8a lid 1). -/
@[artikel "3:9" 2]
inductive art3_9_lid2_Onderdeel where
  | a | b | c | d | e | f | g | h | i
  deriving DecidableEq, Repr

/-- Op welke grond een vergunning eerder is ingetrokken. -/
@[artikel "3:9"]
inductive art3_9_Grond where
  | lid1 (o : art3_9_lid1_Onderdeel)
  | lid2 (o : art3_9_lid2_Onderdeel)
  /-- Artikel 3 van de Wet Bibob (genoemd in 3:7 lid 5 onder a): het oordeel over de betrokkene, en
  of een voorschrift van art. 3 lid 7 is geschonden. -/
  | bibob (oordeel : WetBibob.Beoordeling) (voorschriftLid7Geschonden : Bool)
  deriving DecidableEq, Repr

/-! ## APV 3:7 Weigeringsgronden -/

/-- Een straf die de rechter oplegt: een hoofdstraf of bijkomende straf (art. 9 Sr) met de omvang, in
maanden bij vrijheidsstraf, in euro bij geldboete en in uren bij taakstraf. -/
structure OpgelegdeStraf where
  straf : WetboekVanStrafrecht.Straf
  omvang : Nat := 0
  voorwaardelijk : Bool := false
  deriving DecidableEq, Repr

/-- De grondslag van een transactie (3:7 lid 2 onder b). -/
inductive Transactiegrond where
  /-- Art. 74 lid 2 onder a Wetboek van Strafrecht. -/
  | sr74
  /-- "artikel 76, derde lid, onder a" Algemene wet inzake rijksbelastingen. -/
  | awr76
  deriving DecidableEq, Repr

/-- De transactie valt onder een bepaling die lid 2 onder b noemt en die op de dag van betaling bestond.
Art. 76 lid 3 AWR heeft sinds 1 juli 2011 geen onderdeel a meer. -/
def Transactiegrond.bestaat (betaald : Dag) : Transactiegrond → Bool
  | .sr74 => true
  | .awr76 => (AlgemeneWetInzakeRijksbelastingen.art76_onderdelenOp (Kalender.datumVan betaald)
      3).contains 'a'

/-- Een strafrechtelijke afdoening (voor 3:7 lid 1 onder c, h en i, en lid 2). -/
inductive Afdoening where
  | vonnis (uitspraak : WetboekVanStrafvordering.Einduitspraak)
      (rechtsmiddel : WetboekVanStrafvordering.Rechtsmiddel) (straffen : List OpgelegdeStraf)
  | strafbeschikking (beschikking : WetboekVanStrafvordering.Strafbeschikking)
      (verzet : WetboekVanStrafvordering.Verzet)
  /-- lid 2 a: bevel tot tenuitvoerlegging van een voorwaardelijke straf -/
  | tenuitvoerlegging (datum : Dag) (bevel : WetboekVanStrafvordering.Art6_6_21_Bevel)
  /-- lid 2 b: vrijwillige betaling van een geldsom -/
  | transactie (betaald : Dag) (euro : Nat) (grond : Transactiegrond)
  deriving DecidableEq, Repr

/-- De dag vanaf wanneer de vijf jaar lopen: de uitspraak, de uitreiking of toezending van de
strafbeschikking, het bevel of de betaling (interpretatie: niet de dag van
onherroepelijkheid). -/
def Afdoening.datum : Afdoening → Option Dag
  | .vonnis u _ _ => some u.datum
  | .strafbeschikking s _ =>
      WetboekVanStrafvordering.vroegste s.inPersoonUitgereikt s.toegezonden
  | .tenuitvoerlegging d _ => some d
  | .transactie d _ _ => some d

/-- Is de afdoening op dag `nu` onherroepelijk (Wetboek van Strafvordering)? Een bevel en een
betaling stelt lid 2 zelf met een (onherroepelijke) veroordeling gelijk. -/
def Afdoening.onherroepelijkOp (nu : Dag) : Afdoening → Bool
  | .vonnis u r _ => u.onherroepelijkOp r nu
  | .strafbeschikking s v => s.onherroepelijkOp v nu
  | .tenuitvoerlegging d _ => decide (d ≤ nu)
  | .transactie d _ _ => decide (d ≤ nu)

/-- Het bewezen feit, geordend naar de regelingen die 3:7 en 3:9 noemen. -/
inductive Feit where
  /-- Een misdrijf uit Boek 2 van het Wetboek van Strafrecht. -/
  | boek2 (m : WetboekVanStrafrecht.BewezenMisdrijf)
  | opiumwet (s : Opiumwet.Strafbepaling)
  | vreemdelingenwet (v : Vreemdelingenwet2000.Voorschrift)
  /-- Overtreding van een voorschrift bij of krachtens de Alcoholwet of de Wet arbeid vreemdelingen. De Wet
  op de economische delicten en de Alcoholwet bepalen of dat strafbaar is, en als wat. -/
  | economisch (v : WetEconomischeDelicten.Voorschrift) (opzettelijk : Bool)
  | apvHoofdstuk3
  | ander (soort : WetboekVanStrafrecht.Feitsoort)
  deriving DecidableEq, Repr

/-- Is het feit een misdrijf? Overtredingen van een verordening zijn overtredingen (art. 154 lid 3
Gemeentewet), net als de feiten van art. 108 Vreemdelingenwet 2000 (lid 3). -/
def Feit.misdrijf : Feit → Bool
  | .boek2 _ => true
  | .opiumwet s => Opiumwet.art13_misdrijf s
  | .vreemdelingenwet _ | .apvHoofdstuk3 => false
  | .economisch v opzettelijk => v.strafbaarAls opzettelijk == some .misdrijf
  | .ander s => s == .misdrijf

/-- Lid 1 onder i: overtreding van een van de genoemde regelingen. Alleen een bestaande strafbepaling
kan tot een veroordeling leiden. Niet strafbaar zijn verblijf zonder verblijfsrecht en iemand laten werken
zonder tewerkstellingsvergunning (art. 2 lid 1 Wet arbeid vreemdelingen; daarop staat een bestuurlijke
boete). Wie illegaal verblijvende vreemdelingen laat werken, begaat een misdrijf uit het Wetboek van
Strafrecht (art. 197b); dat telt voor onder h en niet voor onder i. -/
def Feit.genoemdInOnderI : Feit → Bool
  | .opiumwet s => s.bestaat
  | .vreemdelingenwet v => Vreemdelingenwet2000.art108_strafbaar v
  | .economisch v opzettelijk => (v.strafbaarAls opzettelijk).isSome
  | .apvHoofdstuk3 => true
  | .boek2 _ | .ander _ => false

/-- Lid 1 onder c en 3:9 lid 2 onder h: "een gewelds- of zedendelict of … mensenhandel". -/
def Feit.geweldZedenOfMensenhandel : Feit → Bool
  | .boek2 m => m.geweldZedenOfMensenhandel
  | _ => false

/-- Een veroordeling of daarmee gelijkgestelde afdoening, met de feiten waarvoor. -/
structure Veroordeling where
  afdoening : Afdoening
  feiten : List Feit
  deriving DecidableEq, Repr

/-- Lid 1 onder c en 3:9 lid 2 onder h: op dag `nu` door de rechter onherroepelijk veroordeeld voor
een gewelds- of zedendelict of mensenhandel, zonder termijn. Lid 2 stelt andere afdoeningen alleen
voor onderdeel h gelijk; een strafbeschikking noemt de APV alleen in onderdeel i.
Tegenargument: onderdeel i noemt ook wie een strafbeschikking kreeg "veroordeeld". In die ruimere lezing zou
een strafbeschikking ook hier tellen. -/
def Veroordeling.geweldZeden (nu : Dag) (v : Veroordeling) : Bool :=
  (match v.afdoening with | .vonnis .. => true | _ => false) && v.afdoening.onherroepelijkOp nu &&
    v.feiten.any (·.geweldZedenOfMensenhandel)

/-- Een periode waarin een onvoorwaardelijke vrijheidsstraf is ondergaan, tot (niet tot en met)
`einde`. -/
structure Detentie where
  begin : Dag
  einde : Dag
  deriving DecidableEq, Repr

/-- Lid 4: het aantal dagen detentie tussen `van` en `tot`. De perioden overlappen elkaar niet. -/
def detentiedagen (ps : List Detentie) (van tot : Dag) : Nat :=
  (ps.map fun p => min p.einde tot - max p.begin van).sum

/-- Een exploitant of beheerder, met de feiten die 3:7 lid 1 onder a t/m d, h en i gebruikt. -/
structure Persoon where
  geboren : Datum
  curatelen : List BurgerlijkWetboek.Curatele := []
  /-- De rechterlijke beslissingen over ouderlijk gezag en voogdij. -/
  gezagsbeslissingen : List BurgerlijkWetboek.Gezagsbeslissing := []
  /-- "in enig ander opzicht van slecht levensgedrag" (open norm, oordeel bestuursorgaan) -/
  slechtLevensgedrag : Bool := false
  veroordelingen : List Veroordeling := []
  detentie : List Detentie := []
  deriving DecidableEq, Repr

/-- De leeftijd van 21 of 18 jaar is op dag `nu` bereikt. -/
def leeftijdBereiktOp (geboren : Datum) (nu : Dag) (jaren : Nat) : Bool :=
  geboren.leeftijdBereikt (Kalender.datumVan nu) jaren

/-- APV 3:7 lid 1 onder h/i met lid 3 en 4: de afdoening van dag `datum` is "minder dan vijf jaar
geleden" vóór de peildatum, waarbij de tijd in detentie niet meetelt (lid 4). -/
@[artikel "3:7" 1]
def art3_7_binnenVijfJaar (peildatum datum : Dag) (detentie : Nat) : Bool :=
  decide (datum < peildatum) && decide (peildatum < Kalender.jarenLater datum 5 + detentie)

/-- Idem voor een veroordeling van deze persoon. -/
def Persoon.binnenVijfJaar (p : Persoon) (peildatum : Dag) (v : Veroordeling) : Bool :=
  v.afdoening.datum.any fun d =>
    art3_7_binnenVijfJaar peildatum d (detentiedagen p.detentie d peildatum)

/-- APV 3:7 lid 3: "De periode van vijf jaar … wordt bij de intrekking van een vergunning
teruggerekend vanaf de datum van de intrekking". Anders: de dag van de aanvraag (lid 1 h, i). -/
@[artikel "3:7" 3]
def art3_7_lid3_peildatum (aanvraag : Dag) (intrekking : Option Dag) : Dag :=
  intrekking.getD aanvraag

/-- APV 3:7 lid 1 onder h met lid 2: telt de afdoening als "onvoorwaardelijke vrijheidsstraf
van meer dan zes maanden" (of daarmee gelijkgesteld)? -/
@[artikel "3:7" 1]
def art3_7_lid1_h_zwaar : Afdoening → Bool
  | .vonnis _ _ straffen => straffen.any fun s => !s.voorwaardelijk && decide (6 < s.omvang) &&
      match s.straf with
      | .hoofd h => h.vrijheidsstraf
      | .bijkomend _ => false
  | .strafbeschikking _ _ => false
  -- lid 2 a: "zodanige voorwaardelijke straf"
  | .tenuitvoerlegging _ b => b.geldtAlsVrijheidsstraf && decide (6 < b.maandenVrijheidsstraf)
  -- lid 2 b: "tenzij … minder dan € 375"
  | .transactie d e g => g.bestaat d && decide (375 ≤ e)

/-- Een strafbeschikking kan nooit onder h vallen: art. 257a Wetboek van Strafvordering kent geen
vrijheidsstraf. -/
theorem art3_7_lid1_h_geen_strafbeschikking (s : WetboekVanStrafvordering.Art257a_Sanctie)
    (h : WetboekVanStrafrecht.Hoofdstraf) (e : s.hoofdstraf = some h) : h.vrijheidsstraf = false :=
  WetboekVanStrafvordering.art257a_geenVrijheidsstraf s h e

/-- De hoofdstraffen (art. 9 lid 1 onder a Sr) van een uitspraak of strafbeschikking, met of zij
voorwaardelijk zijn en, bij een geldboete, het bedrag. -/
def Afdoening.hoofdstraffen : Afdoening → List (WetboekVanStrafrecht.Hoofdstraf × Bool × Nat)
  | .vonnis _ _ straffen => straffen.filterMap fun s => match s.straf with
      | .hoofd h => some (h, s.voorwaardelijk, s.omvang)
      | .bijkomend _ => none
  | .strafbeschikking b _ => b.sancties.filterMap fun s => s.hoofdstraf.map fun h =>
      (h, false, match s with | .geldboete e => e | .taakstraf u => u | _ => 0)
  | _ => []

/-- APV 3:7 lid 1 onder i, **bedoelde** lezing: "onvoorwaardelijke geldboete van € 500 [of] meer
of … een andere hoofdstraf" = geldboete van ten minste € 500, of een vrijheids- of taakstraf.
"Onvoorwaardelijk" staat alleen bij de geldboete; een voorwaardelijke vrijheidsstraf telt dus mee. -/
@[artikel "3:7" 1]
def art3_7_lid1_i_telt (a : Afdoening) : Bool :=
  a.hoofdstraffen.any fun (h, voorwaardelijk, omvang) =>
    if h = .geldboete then !voorwaardelijk && decide (500 ≤ omvang) else true

/-- APV 3:7 lid 1 onder i, **letterlijke** lezing: art. 9 lid 1 onder a Sr noemt als
hoofdstraffen gevangenisstraf, hechtenis, taakstraf **en geldboete**. Een kleine geldboete is
dus ook "een andere hoofdstraf als bedoeld in artikel 9, eerste lid, onder a". -/
@[artikel "3:7" 1]
def art3_7_lid1_i_teltLetterlijk (a : Afdoening) : Bool :=
  a.hoofdstraffen.any fun (h, _, _) => WetboekVanStrafrecht.art9_lid1_a_hoofdstraf (.hoofd h)

/-- Een vonnis van dag `d`, in persoon gewezen, waartegen geen rechtsmiddel is ingesteld. -/
def voorbeeldVonnis (d : Dag) (straffen : List OpgelegdeStraf) : Afdoening :=
  .vonnis ⟨d, true, none⟩ .nietIngesteld straffen

/-- In de letterlijke lezing doet de grens van € 500 niets: elke geldboete telt. -/
theorem art3_7_lid1_i_letterlijk_drempel_zinloos (d : Dag) (e : Nat) :
    art3_7_lid1_i_teltLetterlijk (voorbeeldVonnis d [⟨.hoofd .geldboete, e, false⟩]) = true := rfl

/-- De twee lezingen verschillen: een boete van € 100 telt alleen letterlijk mee. -/
theorem art3_7_lid1_i_lezingen_verschillen :
    art3_7_lid1_i_telt (voorbeeldVonnis 0 [⟨.hoofd .geldboete, 100, false⟩]) = false ∧
    art3_7_lid1_i_teltLetterlijk (voorbeeldVonnis 0 [⟨.hoofd .geldboete, 100, false⟩]) = true := by
  decide

/-- APV 3:7 lid 1 onder h: "minder dan vijf jaar geleden voor de dag dat de vergunning wordt
aangevraagd, wegens een misdrijf onherroepelijk is veroordeeld tot een onvoorwaardelijke
vrijheidsstraf van meer dan zes maanden" (met lid 2, 3 en 4). -/
@[artikel "3:7" 1]
def art3_7_lid1_h (peildatum : Dag) (p : Persoon) : Bool :=
  p.veroordelingen.any fun v =>
    v.afdoening.onherroepelijkOp peildatum && v.feiten.any (·.misdrijf) &&
      art3_7_lid1_h_zwaar v.afdoening && p.binnenVijfJaar peildatum v

/-- Telt deze veroordeling mee voor onder i? "wegens dan wel mede wegens": één van de feiten
volstaat. -/
@[artikel "3:7" 1]
def art3_7_lid1_i_teltMee (peildatum : Dag) (p : Persoon) (v : Veroordeling) : Bool :=
  v.afdoening.onherroepelijkOp peildatum && v.feiten.any (·.genoemdInOnderI) &&
    art3_7_lid1_i_telt v.afdoening && p.binnenVijfJaar peildatum v

/-- APV 3:7 lid 1 onder i: "bij meer dan één rechterlijke uitspraak of strafbeschikking
onherroepelijk veroordeeld …" (bedoelde lezing van het bedrag). -/
@[artikel "3:7" 1]
def art3_7_lid1_i (peildatum : Dag) (p : Persoon) : Bool :=
  decide (2 ≤ (p.veroordelingen.filter (art3_7_lid1_i_teltMee peildatum p)).length)

/-- Een (beoogde) medewerker, voor 3:7 lid 1 onder g. -/
structure Medewerker extends Werkzame where
  prostituee : Bool
  /-- Slachtoffer van mensenhandel (art. 273f Sr). Lid 1 onder g vraagt alleen aanwijzingen, geen
  veroordeling van de dader; of die er zijn is een feitelijk oordeel. -/
  slachtofferMensenhandel : Bool := false
  deriving DecidableEq, Repr

/-- APV 3:7 lid 1 onder g: is er bij deze medewerker op dag `nu` een bezwaar? "als het prostituees
betreft, nog niet de leeftijd van 21 jaar …, als het overige personen betreft, nog niet de leeftijd
van 18 jaar …, slachtoffer zijn van mensenhandel of verblijven of werken in strijd met … de
Vreemdelingenwet 2000". -/
@[artikel "3:7" 1]
def art3_7_lid1_g_bezwaar (nu : Dag) (m : Medewerker) : Bool :=
  !leeftijdBereiktOp m.geboren nu (if m.prostituee then 21 else 18) ||
    m.slachtofferMensenhandel || m.strijdVreemdelingenwet (Kalender.datumVan nu)

/-- De Vreemdelingenwet beslist: iemand zonder verblijfsrecht geeft een bezwaar, iemand met een
asielvergunning niet. Een barman van 18 mag, een prostituee van 18 niet. -/
example :
    let m : Medewerker := { geboren := ⟨2005, 6, 1⟩, prostituee := false }
    let bezwaar := art3_7_lid1_g_bezwaar voorbeelddag.nr
    bezwaar m = false ∧ bezwaar { m with prostituee := true } = true ∧
    bezwaar { m with verblijf := { status := .andere } } = true ∧
    bezwaar { m with verblijf := { status := .andere
                                   vergunningen := [⟨.asielBepaald, 0, none⟩] } } = false := by
  decide +kernel

/-- De open normen van 3:7 (oordeel van het bevoegd bestuursorgaan). -/
@[artikel "3:7"]
structure art3_7_Oordeel where
  /-- lid 1 e: de feitelijke toestand zal niet met de aanvraag overeenstemmen -/
  feitelijkeToestandAfwijkend : Bool := false
  /-- lid 1 f: de aanvrager zal in strijd met beperkingen of voorschriften handelen -/
  zalVoorschriftenOvertreden : Bool := false
  /-- lid 5 d: nadelige invloed op openbare orde, woon- en leefomgeving, veiligheid of
  gezondheid -/
  nadeligeInvloed : Bool := false
  deriving DecidableEq, Repr

/-- Een eerdere intrekking (voor 3:7 lid 5 onder a en c). -/
@[artikel "3:7"]
structure art3_7_Intrekking where
  datum : Dag
  grond : art3_9_Grond
  /-- De ingetrokken vergunning gold voor hetzelfde seksbedrijf (onder a). -/
  zelfdeBedrijf : Bool := true
  /-- Het adres van de seksinrichting waarvoor de ingetrokken vergunning gold (onder c). -/
  inrichting : Option Nat := none
  deriving DecidableEq, Repr

/-- Alles wat het bestuursorgaan bij een aanvraag (of bij intrekking, 3:9 lid 1 onder e) moet
weten om 3:7 toe te passen. -/
@[artikel "3:7"]
structure art3_7_Situatie where
  exploitant : Persoon
  beheerder : Option Persoon := none
  /-- dag van de aanvraag, of van de intrekking (lid 3) -/
  peildatum : Dag
  /-- personen over wie aanwijzingen bestaan dat zij er (gaan) werken (lid 1 g) -/
  medewerkers : List Medewerker := []
  /-- lid 1 j: het besluit van 3:5 en het aantal verleende vergunningen -/
  maxima : art3_5_Maxima
  stand : art3_5_Stand
  activiteit : Activiteit
  /-- het adres van het bedrijf, en van de seksinrichting als die er is -/
  adres : Nat := 0
  inrichting : Option Nat := none
  /-- lid 1 k: de oude ruimtelijke besluiten in het omgevingsplan van Nissewaard, per adres op te
  zoeken in het Omgevingsloket -/
  plan : OmgevingsplanNissewaard.LokaalDeel Nat
  /-- lid 1 k: ontwerpwijzigingen van het omgevingsplan -/
  ontwerpen : List (Omgevingswet.Ontwerpwijziging Nat OmgevingsplanNissewaard.Activiteit)
  /-- het gebruik waaraan het omgevingsplan toetst -/
  gebruik : OmgevingsplanNissewaard.Activiteit :=
    { gebruik := .seksbedrijf, feiten := { plaats := .bouwwerk } }
  /-- lid 5 b: de actuele aanvraag na geboden gelegenheid om binnen de gestelde termijn aan te vullen.
  `none`: die gelegenheid is niet geboden, of er is geen aanvraag (bij intrekking). -/
  aanvraagNaAanvulgelegenheid : Option art3_6_Aanvraag
  bedrijfsplan : Option art3_15_Bedrijfsplan := none
  oordeel : art3_7_Oordeel := {}
  eerdereIntrekkingen : List art3_7_Intrekking := []
  /-- lid 5 c: wie eerder in een seksinrichting een bedrijf uitoefende, telkens op een dag, en de
  vergunningen die er toen waren; 3:3 lid 1 bepaalt of dat zonder vergunning was -/
  eerdereUitoefening : List (Uitoefening × Dag) := []
  register : Vergunningenregister := []
  /-- lid 5 f: de feiten die de aanvrager over de naleving van 3:17 aannemelijk maakt: per moment of de
  exploitant en of de beheerder er is, en de feiten voor lid 2. 3:17 bepaalt of dat genoeg is. -/
  aannemelijk3_17 : Option (List (Bool × Bool) × art3_17_Feiten) := none

/-- De onderdelen van 3:7 lid 1 (a t/m k). -/
@[artikel "3:7" 1]
inductive art3_7_lid1_Onderdeel where
  | a | b | c | d | e | f | g | h | i | j | k
  deriving DecidableEq, Repr

def art3_7_lid1_Onderdeel.alle : List art3_7_lid1_Onderdeel :=
  [.a, .b, .c, .d, .e, .f, .g, .h, .i, .j, .k]

/-- Onder welk maximum van 3:5 het bedrijf valt. -/
def art3_7_Situatie.soort (s : art3_7_Situatie) : art3_5_Soort := .van s.activiteit s.inrichting

/-- Strijd met het geldende omgevingsplan (3:7 lid 1 onder k en 3:9 lid 1 onder g). -/
def art3_7_Situatie.strijdMetPlan (s : art3_7_Situatie) : Bool :=
  OmgevingsplanNissewaard.strijdMetOmgevingsplan s.plan s.peildatum s.adres s.gebruik

/-- Lid 1 onder k: ook strijd met "een bekendgemaakte ontwerpwijziging" van het omgevingsplan. -/
def art3_7_Situatie.strijdMetPlanOfOntwerp (s : art3_7_Situatie) : Bool :=
  s.strijdMetPlan || Omgevingswet.art16_30_strijdMetPlanOfOntwerp
    (OmgevingsplanNissewaard.plan s.plan s.peildatum) s.ontwerpen s.peildatum s.adres s.gebruik

/-- De personen voor wie lid 1 onder a t/m d, h en i gelden: "de exploitant of de beheerder". -/
def art3_7_Situatie.personen (s : art3_7_Situatie) : List Persoon :=
  s.exploitant :: s.beheerder.toList

/-- APV 3:7 lid 1: geldt onderdeel `o`? ("Een vergunning wordt geweigerd als: …") -/
@[artikel "3:7" 1]
def art3_7_lid1_geldt (s : art3_7_Situatie) : art3_7_lid1_Onderdeel → Bool
  | .a => s.personen.any (BurgerlijkWetboek.staatOnderCuratele ·.curatelen s.peildatum)
  -- letterlijke lezing: beëindiging van gezag naar geldend recht is geen ontzetting
  | .b => s.personen.any (BurgerlijkWetboek.ontzet_letterlijk ·.gezagsbeslissingen)
  | .c => s.personen.any fun p =>
      p.veroordelingen.any (·.geweldZeden s.peildatum) || p.slechtLevensgedrag
  | .d => s.personen.any fun p => !leeftijdBereiktOp p.geboren s.peildatum 21
  | .e => s.oordeel.feitelijkeToestandAfwijkend
  | .f => s.oordeel.zalVoorschriftenOvertreden
  | .g => s.medewerkers.any (art3_7_lid1_g_bezwaar s.peildatum)
  | .h => s.personen.any (art3_7_lid1_h s.peildatum)
  | .i => s.personen.any (art3_7_lid1_i s.peildatum)
  | .j => art3_5_maximumBereikt s.maxima s.stand s.soort
  | .k => s.strijdMetPlanOfOntwerp

/-- APV 3:7 lid 1: de vergunning **moet** geweigerd worden. -/
@[artikel "3:7" 1]
def art3_7_lid1_weigeren (s : art3_7_Situatie) : Bool :=
  art3_7_lid1_Onderdeel.alle.any (art3_7_lid1_geldt s)

/-- De onderdelen van 3:7 lid 5 (a t/m f). -/
@[artikel "3:7" 5]
inductive art3_7_lid5_Onderdeel where
  | a | b | c | d | e | f
  deriving DecidableEq, Repr

def art3_7_lid5_Onderdeel.alle : List art3_7_lid5_Onderdeel := [.a, .b, .c, .d, .e, .f]

/-- APV 3:7 lid 5 onder a: welke eerdere intrekkingen tellen? "op grond van artikel 3:9, eerste
lid, aanhef en onder a tot en met f, of tweede lid, aanhef onder a tot en met g, of … artikel 3
van de Wet Bibob". -/
@[artikel "3:7" 5]
def art3_7_lid5_a_relevant : art3_9_Grond → Bool
  | .lid1 o => o != .g
  | .lid2 o => o != .h && o != .i
  | .bibob oordeel geschonden => WetBibob.art3_intrekkingMogelijk oordeel geschonden

/-- APV 3:7 lid 5: geldt onderdeel `o`? ("Een vergunning kan in ieder geval worden geweigerd") -/
@[artikel "3:7" 5]
def art3_7_lid5_geldt (s : art3_7_Situatie) : art3_7_lid5_Onderdeel → Bool
  | .a => s.eerdereIntrekkingen.any fun i =>
      i.zelfdeBedrijf && art3_7_lid5_a_relevant i.grond && decide (i.datum ≤ s.peildatum) &&
        decide (s.peildatum < Kalender.jarenLater i.datum 5)
  | .b => s.aanvraagNaAanvulgelegenheid.any (fun aanvraag => !art3_6_gegevensVolledig aanvraag)
  | .c => s.soort.prostitutie && s.inrichting.any fun plek =>
      (s.eerdereIntrekkingen.any fun i =>
        i.inrichting == some plek && decide (i.datum ≤ s.peildatum)) ||
      s.eerdereUitoefening.any fun (u, dag) => u.inrichting == some plek &&
        decide (dag < s.peildatum) && decide (art3_2_prostitutiebedrijf u.activiteit) &&
        decide (art3_3_lid1_overtreding s.register u dag)
  | .d => s.oordeel.nadeligeInvloed
  | .e => s.soort.prostitutie && !art3_15_planVoldoet s.bedrijfsplan
  | .f => s.soort.prostitutie && !s.aannemelijk3_17.any fun (aanwezigheid, feiten) =>
      aanwezigheid.all (fun (exploitant, beheerder) =>
        !art3_17_lid1_overtreding true exploitant beheerder) &&
      art3_17_lid2_nageleefd feiten (Kalender.datumVan s.peildatum)

/-- APV 3:7 lid 5: de vergunning **mag** geweigerd worden (de lijst is niet uitputtend: "in
ieder geval"). -/
@[artikel "3:7" 5]
def art3_7_lid5_magWeigeren (s : art3_7_Situatie) : Bool :=
  art3_7_lid5_Onderdeel.alle.any (art3_7_lid5_geldt s)

/-- Een schone situatie: exploitant van 30 met een seksbioscoop, niets aan de hand. -/
def basisSituatie : art3_7_Situatie where
  exploitant := { geboren := ⟨1994, 1, 1⟩ }
  peildatum := voorbeelddag.nr
  activiteit := voorbeeldVertoning
  inrichting := some 0
  maxima := ⟨none, none⟩
  stand := ⟨0, 0⟩
  plan := {}
  ontwerpen := []
  aanvraagNaAanvulgelegenheid := none

example : art3_7_lid1_weigeren basisSituatie = false := by decide +kernel
example : art3_7_lid5_magWeigeren basisSituatie = false := by decide +kernel

/-- Onder a en b volgen uit het Burgerlijk Wetboek: een lopende curatele telt, een opgeheven
curatele niet; ontzetting naar oud recht telt, beëindiging van het gezag naar geldend recht niet. -/
example :
    let met (p : Persoon) := art3_7_lid1_weigeren { basisSituatie with exploitant := p }
    let p := basisSituatie.exploitant
    met { p with curatelen := [{ uitgesproken := Datum.nr ⟨2020, 1, 1⟩ }] } = true ∧
    met { p with curatelen := [{ uitgesproken := Datum.nr ⟨2020, 1, 1⟩
                                 vervangenOfOpgeheven := some (Datum.nr ⟨2022, 1, 1⟩) }] } = false ∧
    met { p with gezagsbeslissingen := [{ maatregel := .ontzetting .ouderlijkGezag }] } = true ∧
    met { p with gezagsbeslissingen := [{ maatregel := .beeindiging .ouderlijkGezag }] } = false := by
  decide +kernel

/-- Onder c: mishandeling telt zonder termijn, diefstal niet, en een vonnis waartegen beroep loopt
evenmin. -/
example :
    let met (a : Afdoening) (n : Nat) := art3_7_lid1_geldt { basisSituatie with exploitant :=
      { geboren := ⟨1970, 1, 1⟩, veroordelingen := [⟨a, [.boek2 { artikel := { nummer := n } }]⟩] } } .c
    let d := Datum.nr ⟨1995, 1, 2⟩
    met (voorbeeldVonnis d []) 300 = true ∧ met (voorbeeldVonnis d []) 310 = false ∧
    met (.vonnis ⟨d, true, none⟩ .aanhangig []) 300 = false := by decide +kernel

/-- Onder k: een (verzonnen) bestemmingsplan dat op adres 0 alleen horeca toelaat, houdt de
vergunning tegen. Geldt het plan op een ander adres, dan niet. -/
example :
    let plan (l : Nat) : OmgevingsplanNissewaard.LokaalDeel Nat := { besluiten := [
      { figuur := .bestemmingsplan, inwerkingtreding := 0
        regels := [{ bron := "voorbeeld", geldtOp := (· == l)
                     werking := .functie fun a => a.gebruik == .openbareInrichting }] }] }
    art3_7_lid1_geldt { basisSituatie with plan := plan 0 } .k = true ∧
    art3_7_lid1_geldt { basisSituatie with plan := plan 1 } .k = false := by decide +kernel

/-- Lid 5 onder a: een Bibob-intrekking telt als art. 3 Wet Bibob haar draagt. Zonder relatie tot de
strafbare feiten is dat niet zo. -/
example :
    let met (b : WetBibob.Beoordeling) := art3_7_lid5_magWeigeren { basisSituatie with
      eerdereIntrekkingen := [{ datum := Datum.nr ⟨2022, 1, 3⟩, grond := .bibob b false }] }
    met { ernstigGevaar := [.voordeelBenutten], relatie := .zelf, evenredigMetGevaar := true } =
      true ∧
    met { ernstigGevaar := [.voordeelBenutten], relatie := .geen, evenredigMetGevaar := true } =
      false := by decide +kernel

/-- Feiten waarbij 3:17 lid 2 wordt nageleefd. -/
def voorbeeld3_17 : art3_17_Feiten where
  eigenWerktijdenRedelijkerwijsMogelijk := true
  administratie := ⟨true, true, true, true, true⟩
  steedsBeschikbaarVoorToezicht := true
  aangewezenInstellingen := []
  nodigeVoorGoedeGangVanZaken := true

/-- Lid 5 onder c en f: een prostitutiebedrijf in een inrichting waar exploitant 9 dat eerder zonder
vergunning deed, mag worden geweigerd; was het op een ander adres, dan niet. Zonder aannemelijke naleving
van 3:17 mag het ook. -/
example :
    let a : Activiteit := ⟨true, false, true, false, false, false⟩
    let s := { basisSituatie with
      activiteit := a, bedrijfsplan := some voorbeeldBedrijfsplan
      aannemelijk3_17 := some ([(true, false)], voorbeeld3_17) }
    let eerder (plek : Nat) := art3_7_lid5_magWeigeren { s with
      eerdereUitoefening := [(⟨9, a, plek, some plek⟩, Datum.nr ⟨2023, 1, 9⟩)] }
    art3_7_lid5_magWeigeren s = false ∧ eerder 0 = true ∧ eerder 5 = false ∧
    art3_7_lid5_geldt { s with aannemelijk3_17 := none } .f = true ∧
    art3_7_lid5_geldt { s with aannemelijk3_17 := some ([(false, false)], voorbeeld3_17) } .f =
      true := by decide +kernel

/-- APV 3:7 lid 1 onder d: een exploitant **of beheerder** jonger dan 21 → verplicht weigeren. -/
theorem art3_7_lid1_d_te_jong (s : art3_7_Situatie) (p : Persoon) (hp : p ∈ s.personen)
    (h : leeftijdBereiktOp p.geboren s.peildatum 21 = false) : art3_7_lid1_weigeren s = true := by
  simp only [art3_7_lid1_weigeren, List.any_eq_true]
  refine ⟨.d, by decide, ?_⟩
  simp only [art3_7_lid1_geldt, List.any_eq_true]
  exact ⟨p, hp, by simp [h]⟩

/-- Voorbeeld lid 1 onder d: een beheerder die morgen 21 wordt is te jong, wie vandaag 21 wordt
niet. -/
example : art3_7_lid1_weigeren { basisSituatie with
    beheerder := some { geboren := ⟨2003, 2, 10⟩ } } = true := by decide +kernel
example : art3_7_lid1_weigeren { basisSituatie with
    beheerder := some { geboren := ⟨2003, 2, 9⟩ } } = false := by decide +kernel

/-- APV 3:7 lid 4: tijd in detentie verlengt de periode; wat binnen vijf jaar valt, blijft
binnen vijf jaar als er meer detentie meetelt. -/
theorem art3_7_lid4_detentie_verlengt (peil datum : Dag) (d e : Nat)
    (h : art3_7_binnenVijfJaar peil datum d = true) :
    art3_7_binnenVijfJaar peil datum (d + e) = true := by
  simp only [art3_7_binnenVijfJaar, Bool.and_eq_true, decide_eq_true_eq] at *
  exact ⟨h.1, Nat.lt_of_lt_of_le h.2 (Nat.add_le_add_left (Nat.le_add_right d e) _)⟩

/-- APV 3:7 lid 1 onder h/i: een veroordeling telt na vijf jaar (plus detentie) niet meer. -/
theorem art3_7_lid1_vijf_jaar_voorbij (peil datum : Dag) (d : Nat)
    (h : Kalender.jarenLater datum 5 + d ≤ peil) : art3_7_binnenVijfJaar peil datum d = false := by
  simp only [art3_7_binnenVijfJaar, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  exact Or.inr (Nat.not_lt.mpr h)

/-- Een afdoening op of na de peildatum telt niet mee voor 3:7 lid 1 onder h en i. -/
theorem art3_7_lid1_niet_vooruit (peil datum : Dag) (d : Nat) (h : peil ≤ datum) :
    art3_7_binnenVijfJaar peil datum d = false := by
  simp only [art3_7_binnenVijfJaar, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  exact Or.inl (Nat.not_lt.mpr h)

/-- APV 3:7 lid 1 onder i: "meer dan één" uitspraak is nodig. Met maar één veroordeling geldt
onder i nooit. -/
theorem art3_7_lid1_i_een_uitspraak_niet_genoeg (peil : Dag) (p : Persoon)
    (h : p.veroordelingen.length ≤ 1) : art3_7_lid1_i peil p = false := by
  simp only [art3_7_lid1_i, decide_eq_false_iff_not]
  have := List.length_filter_le (art3_7_lid1_i_teltMee peil p) p.veroordelingen
  omega

/-- Onder i: twee onherroepelijke strafbeschikkingen van € 500 tellen als zij op strafbare feiten uit
de Opiumwet of Vreemdelingenwet berusten. Loopt er verzet, of gaat het om verblijf zonder
verblijfsrecht (niet strafbaar), dan niet. -/
example :
    let s : WetboekVanStrafvordering.Strafbeschikking :=
      { sancties := [.geldboete 500], soort := .overtreding, gepleegdOp := Datum.nr ⟨2022, 1, 3⟩
        inPersoonUitgereikt := some (Datum.nr ⟨2022, 3, 1⟩) }
    let i (v : WetboekVanStrafvordering.Verzet) (g : Feit) := art3_7_lid1_i voorbeelddag.nr
      { geboren := ⟨1980, 1, 1⟩
        veroordelingen := List.replicate 2 ⟨.strafbeschikking s v, [g]⟩ }
    i .geen (.opiumwet (.art11 1)) = true ∧ i .geen (.vreemdelingenwet .art54) = true ∧
    i .aanhangig (.opiumwet (.art11 1)) = false ∧
    i .geen (.vreemdelingenwet .verblijfZonderRecht) = false := by decide +kernel

/-- Onder i, Alcoholwet en Wet arbeid vreemdelingen: schenken aan een minderjarige (art. 20 lid 1
Alcoholwet) en een stilleggingsbevel negeren (art. 17b lid 6 Wav) tellen; werk zonder
tewerkstellingsvergunning niet. Illegale tewerkstelling (art. 197b Sr) telt niet onder i, maar is wel een
misdrijf voor onder h. -/
example :
    let i (g : Feit) := art3_7_lid1_i voorbeelddag.nr
      { geboren := ⟨1980, 1, 1⟩
        veroordelingen := List.replicate 2
          ⟨voorbeeldVonnis (Datum.nr ⟨2022, 1, 3⟩) [⟨.hoofd .geldboete, 500, false⟩], [g]⟩ }
    let illegaleArbeid : Feit := .boek2 { artikel := { nummer := 197, letter := some 'b' } }
    i (.economisch { wet := .alcoholwet, artikel := nr!"20", lid := some 1 } false) = true ∧
    i (.economisch { wet := .wetArbeidVreemdelingen, artikel := nr!"17b", lid := some 6 } true) = true ∧
    i (.economisch { wet := .wetArbeidVreemdelingen, artikel := nr!"2", lid := some 1 } true) = false ∧
    i illegaleArbeid = false ∧ illegaleArbeid.misdrijf = true := by decide +kernel

/-- Rekenvoorbeeld lid 1 onder h met lid 4: twaalf maanden gevangenisstraf op 2 januari 2018 voor
diefstal. Bij een aanvraag op 9 februari 2024 is dat te lang geleden, maar niet als de straf van
2 januari 2018 tot 2 januari 2019 is uitgezeten: 9 februari 2024 min een jaar valt nog na de vijf
jaar, min twee jaar detentie niet meer. -/
def voorbeeldVeroordeling : Veroordeling :=
  ⟨voorbeeldVonnis (Datum.nr ⟨2018, 1, 2⟩) [⟨.hoofd .gevangenisstraf, 12, false⟩],
    [.boek2 { artikel := { nummer := 310 } }]⟩

example :
    let h (einde : Datum) := art3_7_lid1_h voorbeelddag.nr
      { geboren := ⟨1980, 1, 1⟩, veroordelingen := [voorbeeldVeroordeling]
        detentie := [⟨Datum.nr ⟨2018, 1, 2⟩, einde.nr⟩] }
    h ⟨2018, 1, 2⟩ = false ∧ h ⟨2019, 1, 2⟩ = false ∧ h ⟨2020, 1, 2⟩ = true := by decide +kernel

/-- APV 3:7 lid 2 onder b: een transactie van € 375 wordt gelijkgesteld met een
**vrijheidsstraf van meer dan zes maanden**; een geldboete van € 10.000 (zonder lid 2) niet.
Zie de bevinding: de gelijkstelling past beter bij onder i dan bij onder h. Een fiscale transactie kan
alleen van vóór 1 juli 2011 zijn, dus zonder jarenlange detentie valt zij in 2024 buiten de vijf jaar. -/
theorem art3_7_lid2_b_transactie_zwaarder_dan_boete (d : Dag) :
    art3_7_lid1_h_zwaar (.transactie d 375 .sr74) = true ∧
    art3_7_lid1_h_zwaar (voorbeeldVonnis d [⟨.hoofd .geldboete, 10000, false⟩]) = false :=
  ⟨rfl, rfl⟩

example :
    let fiscaal (betaald peil : Datum) := art3_7_lid1_h peil.nr
      { geboren := ⟨1970, 1, 1⟩
        veroordelingen := [⟨.transactie betaald.nr 1000 .awr76, [.ander .misdrijf]⟩] }
    fiscaal ⟨2011, 6, 30⟩ ⟨2015, 1, 1⟩ = true ∧ fiscaal ⟨2011, 6, 30⟩ voorbeelddag = false ∧
    fiscaal ⟨2022, 1, 3⟩ voorbeelddag = false := by decide +kernel

/-- APV 3:7 lid 1 onder j hangt alleen af van het maximum van 3:5: is het voor de soort bereikt,
dan moet geweigerd worden. -/
theorem art3_7_lid1_j_maximum (s : art3_7_Situatie)
    (h : art3_5_maximumBereikt s.maxima s.stand s.soort = true) :
    art3_7_lid1_weigeren s = true := by
  simp only [art3_7_lid1_weigeren, List.any_eq_true]
  exact ⟨.j, by decide, h⟩

/-- APV 3:7 lid 5 onder a: ook een intrekking **op eigen verzoek** (3:9 lid 1 onder f) geeft
vijf jaar lang een weigeringsgrond. Wie zijn vergunning vrijwillig inlevert, kan dus vijf jaar
geweigerd worden. -/
theorem art3_7_lid5_a_ook_na_eigen_verzoek (s : art3_7_Situatie) (d : Dag)
    (h1 : d ≤ s.peildatum) (h2 : s.peildatum < Kalender.jarenLater d 5)
    (hi : { datum := d, grond := .lid1 .f } ∈ s.eerdereIntrekkingen) : art3_7_lid5_magWeigeren s = true := by
  simp only [art3_7_lid5_magWeigeren, List.any_eq_true]
  refine ⟨.a, by decide, ?_⟩
  simp only [art3_7_lid5_geldt, List.any_eq_true]
  exact ⟨_, hi, by simp [art3_7_lid5_a_relevant, h1, h2]⟩

/-- Na vijf kalenderjaren telt een eerdere intrekking niet meer (3:7 lid 5 onder a). -/
example :
    let met (d : Datum) := art3_7_lid5_magWeigeren { basisSituatie with
      eerdereIntrekkingen := [{ datum := d.nr, grond := .lid1 .a }] }
    met ⟨2019, 2, 9⟩ = false ∧ met ⟨2019, 2, 10⟩ = true := by decide +kernel

/-! ## APV 3:8 Eisen met betrekking tot de vergunning -/

/-- APV 3:8 lid 2: de vergunning (of een afschrift) is zichtbaar aanwezig in de seksinrichting
**en** aan de buitenzijde is zichtbaar dat er een vergunning is. Alleen van belang als de
vergunning mede voor een seksinrichting is verleend. -/
@[artikel "3:8" 2]
def art3_8_lid2_nageleefd (v : art3_3_Vergunning) (afschriftBinnen zichtbaarBuiten : Bool) : Bool :=
  v.gegevens.inrichting.isNone || (afschriftBinnen && zichtbaarBuiten)

/-- APV 3:13 a en b gebruiken het telefoon- en vergunningnummer uit 3:8 lid 1. Een advertentie
voor een onvergund seksbedrijf mist de wettelijk vereiste vermelding onder a. -/
@[artikel "3:13"]
def art3_13_overtreding (ad : art3_13_Advertentie) (a : Activiteit)
    (vergunningsgegevens : Option art3_8_Gegevens) : Bool :=
  decide (art3_2_seksbedrijf a) &&
    (vergunningsgegevens.isNone ||
      vergunningsgegevens.any (fun v =>
        art3_13_a_overtreding ad v.telefoon v.nummer || art3_13_b_overtreding ad v.telefoon) ||
      art3_13_c_overtreding ad a)

/-! ## APV 3:8a Sluiten van een seksinrichting -/

inductive Sluitingsbereik where
  | voorPubliek | algeheel
  deriving DecidableEq, Repr

/-- Een sluitingsbevel (APV 3:8a). -/
@[artikel "3:8a"]
structure art3_8a_Sluiting where
  bereik : Sluitingsbereik
  /-- lid 2: "De sluiting treedt in werking op het moment dat bedoeld afschrift is
  aangebracht." De tijdstippen gebruiken doorlopende minuten. -/
  aangebracht : Nat
  /-- Einde: tijdelijke sluiting (lid 1) of opheffing (lid 6). `none`: onbepaalde tijd. -/
  tot : Option Nat := none
  deriving DecidableEq, Repr

/-- APV 3:8a lid 1: gronden voor sluiting: "als het seksbedrijf wordt geëxploiteerd zonder
geldige vergunning dan wel een van de in artikel 3:9, tweede lid onder f, h en j genoemde
situaties zich voor doet". Onder **j bestaat niet** (zie `art3_verwijzingen_kapot`); we nemen
alleen f en h op. -/
@[artikel "3:8a" 1]
def art3_8a_lid1_grond (zonderGeldigeVergunning : Bool) (lid2 : art3_9_lid2_Onderdeel → Bool) :
    Bool :=
  zonderGeldigeVergunning || lid2 .f || lid2 .h
  -- De bron biedt geen inhoud voor onderdeel j.

/-- APV 3:8a lid 2: het bevoegde orgaan maakt het bevel bekend op of nabij de toegang(en). -/
@[artikel "3:8a" 2]
def art3_8a_lid2_bekendgemaakt (afschriftBevelOpOfNabijToegangen : Bool) : Bool :=
  afschriftBevelOpOfNabijToegangen

@[artikel "3:8a"]
def art3_8a_vanKracht (s : art3_8a_Sluiting) (t : Nat) : Prop :=
  s.aangebracht ≤ t ∧ ∀ e, s.tot = some e → t < e

instance (s : art3_8a_Sluiting) (t : Nat) : Decidable (art3_8a_vanKracht s t) := by
  unfold art3_8a_vanKracht
  cases s.tot with
  | none => exact if h : s.aangebracht ≤ t then isTrue ⟨h, fun _ h' => by cases h'⟩
                  else isFalse (fun ⟨h', _⟩ => h h')
  | some e => exact if h : s.aangebracht ≤ t ∧ t < e
                  then isTrue ⟨h.1, fun _ h' => by cases h'; exact h.2⟩
                  else isFalse (fun ⟨h1, h2⟩ => h ⟨h1, h2 e rfl⟩)

/-- APV 3:8a lid 3: aanbrengen moet worden toegelaten en het afschrift moet kunnen blijven. -/
@[artikel "3:8a" 3]
def art3_8a_lid3_overtreding (s : art3_8a_Sluiting) (t : Nat)
    (verhindertAanbrengen verhindertAangeplaktBlijven : Bool) : Prop :=
  verhindertAanbrengen = true ∨
    (art3_8a_vanKracht s t ∧ verhindertAangeplaktBlijven = true)

instance (s : art3_8a_Sluiting) (t : Nat) (a b : Bool) : Decidable (art3_8a_lid3_overtreding s t a b) := by
  unfold art3_8a_lid3_overtreding; infer_instance

/-- APV 3:8a lid 6: het bevoegde orgaan kan een sluiting op aanvraag opheffen. -/
@[artikel "3:8a" 6]
def art3_8a_lid6_magOpheffen (aanvraagBelanghebbende laterBekendeFeitenGevenAanleiding
    voldoendeGarantiesTegenHerhaling : Bool) : Bool :=
  aanvraagBelanghebbende && laterBekendeFeitenGevenAanleiding && voldoendeGarantiesTegenHerhaling

end Wetgeving.APVNissewaard2020.H3
