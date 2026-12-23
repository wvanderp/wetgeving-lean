import ApvNissewaard.H3.Uitoefening
import ApvNissewaard.H1.Algemeen
import wetgeving.AlgemeneWetBestuursrecht
import wetgeving.AlgemeneWetInzakeRijksbelastingen.H09.Strafbeschikking
import wetgeving.BurgerlijkWetboek.Boek1.CurateleEnGezag
import wetgeving.Handelsregisterwet2007.H02.Inschrijving
import wetgeving.OmgevingsplanNissewaard.H22.Plan
import wetgeving.Omgevingswet.H16.VoorbereidingOmgevingsplan
import wetgeving.Opiumwet.H01.Middelen
import wetgeving.UitvoeringHoofdstuk3Nissewaard.H01.Onderzoek
import wetgeving.VerklaringBetalingsgedrag.H01.Verklaring
import wetgeving.Vreemdelingenwet2000.H08.Strafbepaling
import wetgeving.WetBibob.H01.Weigering
import wetgeving.WetOpDeIdentificatieplicht.H01.Documenten
import wetgeving.WetboekVanStrafrecht.Boek2.GeweldZedenMensenhandel
import wetgeving.WetboekVanStrafvordering.Boek3.Rechtsmiddelen
import wetgeving.WetboekVanStrafvordering.Boek6.Tenuitvoerlegging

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

namespace Apv.H3

open Wetgeving

open Apv

/-! ## APV 3:3 Vergunning -/

/-- De gegevens die volgens APV 3:8 lid 1 in de vergunning staan (onder a t/m i). Personen en
adressen zijn nummers. -/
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
  /-- Actuele dossierstatus op het toetsmoment, inclusief eventuele intrekking of schorsing. -/
  ongeschorstEnNietIngetrokken : Bool := true
  /-- Het gebouw of erf waarvoor is verleend; dat bepaalt het bevoegde orgaan (3:2). -/
  object : Gemeentewet.Art174_Object := {}
  /-- Het orgaan dat, of namens wie iemand, de vergunning verleende. -/
  namens : Bestuursorgaan := .college
  /-- De gemandateerde die besliste, en of het besluit eerst moest worden voorgelegd. `none`: het
  orgaan zelf. -/
  gemandateerde : Option (UitvoeringHoofdstuk3Nissewaard.Gemandateerde × Bool) := none

/-- Verleend door het in 3:2 bevoegde orgaan, of namens dat orgaan volgens het Mandaatbesluit
gemeente Nissewaard 2021. -/
def art3_3_Vergunning.bevoegdVerleend (v : art3_3_Vergunning) : Bool :=
  v.namens == art3_2_bevoegdBestuursorgaan v.object &&
    v.gemandateerde.all fun (g, voorleggen) =>
      UitvoeringHoofdstuk3Nissewaard.mandaatApv g false voorleggen

/-- 3:11 lid 2. Het dossier levert de aanvraagdatum en de datum van het eventuele besluit. -/
def art3_11_lid2_verlengdeWerking (v : art3_3_Vergunning) (aanvraag besluit : Option Dag)
    (t : Dag) : Bool :=
  aanvraag.any (fun a => decide (a + weken 12 ≤ v.geldigTot)) &&
    !besluit.any (fun b => decide (b ≤ t))

/-- De vergunning is op dag `t` van kracht: verleend, niet verlopen (of met verlengde werking), niet
ingetrokken of geschorst en bevoegd verleend. -/
def art3_3_Vergunning.vanKracht (v : art3_3_Vergunning) (t : Dag)
    (aanvraag besluit : Option Dag := none) : Bool :=
  decide (v.verleend ≤ t) &&
    (decide (t < v.geldigTot) || art3_11_lid2_verlengdeWerking v aanvraag besluit t) &&
    v.ongeschorstEnNietIngetrokken && v.bevoegdVerleend

/-- Dekt vergunning `v` de uitoefening van activiteit `a` door persoon `p` op dag `t`?
3:3 lid 6 en 7: de vergunning staat op naam van de exploitant en is niet overdraagbaar;
3:3 lid 6: voor bepaalde tijd. -/
def art3_3_Vergunning.dekt (v : art3_3_Vergunning) (p : Nat) (a : Activiteit)
    (adres : Nat) (inrichting : Option Nat) (t : Dag)
    (aanvraag besluit : Option Dag := none) : Bool :=
  v.gegevens.exploitant == p && (v.gegevens.activiteit == a && v.gegevens.adres == adres &&
    inrichting.all (fun locatie => v.gegevens.inrichting == some locatie)) &&
    v.vanKracht t aanvraag besluit

/-- APV 3:3 lid 1: "Het is verboden een seksbedrijf uit te oefenen zonder vergunning van het
bevoegde bestuursorgaan." Persoon `p` oefent op dag `t` activiteit `a` uit; `vs` zijn alle
verleende vergunningen. -/
def art3_3_lid1_overtreding (vs : List art3_3_Vergunning) (p : Nat) (a : Activiteit)
    (adres : Nat) (inrichting : Option Nat) (t : Dag)
    (verlengingsdossier : art3_3_Vergunning → Option Dag × Option Dag := fun _ => (none, none)) :
    Prop :=
  art3_2_seksbedrijf a ∧ vs.any (fun v =>
    let (aanvraag, besluit) := verlengingsdossier v
    v.dekt p a adres inrichting t aanvraag besluit) = false

instance (vs p a adres inrichting t dossier) :
    Decidable (art3_3_lid1_overtreding vs p a adres inrichting t dossier) := by
  unfold art3_3_lid1_overtreding; infer_instance

/-- APV 3:3 lid 7 ("niet overdraagbaar"): wie het bedrijf overneemt, valt niet onder de
vergunning van de vorige exploitant en overtreedt dus 3:3 lid 1. -/
theorem art3_3_lid7_overname_is_overtreding (vs : List art3_3_Vergunning) (p : Nat)
    (a : Activiteit) (adres : Nat) (inrichting : Option Nat) (t : Dag) (hs : art3_2_seksbedrijf a)
    (hp : ∀ v ∈ vs, v.gegevens.exploitant ≠ p) :
    art3_3_lid1_overtreding vs p a adres inrichting t := by
  refine ⟨hs, ?_⟩
  rw [List.any_eq_false]
  intro v hv
  simp [art3_3_Vergunning.dekt, hp v hv]

/-- APV 3:3 lid 2: de zorgplicht bij verdeling van beschikbare vergunningen. -/
def art3_3_lid2_nageleefd (beschikbareVergunningen onpartijdig transparant : Bool) : Bool :=
  !beschikbareVergunningen || (onpartijdig && transparant)

/-- Verlenging van de beslistermijn (APV 3:3 lid 3): "met ten hoogste twaalf weken". -/
structure art3_3_Verlenging where
  dagen : Nat
  maximaal : dagen ≤ weken 12

def art3_3_geenVerlenging : art3_3_Verlenging := ⟨0, by decide⟩

/-- APV 3:3 lid 3: "Op een aanvraag om een vergunning wordt binnen twaalf weken beslist. Deze
termijn kan met ten hoogste twaalf weken worden verlengd." De laatste dag vóór toepassing van de
Algemene termijnenwet. -/
def art3_3_lid3_nominaleEinddag (ontvangen : Dag)
    (v : art3_3_Verlenging := art3_3_geenVerlenging) : Dag :=
  ontvangen + weken 12 + v.dagen

/-- De uiterste beslisdatum. Art. 145 Gemeentewet maakt de Algemene termijnenwet van toepassing;
twaalf weken vallen daar nog net onder (art. 4 onder a), net als elke verlenging op zich. -/
def art3_3_lid3_uitersteBeslisdatum (ontvangen : Dag)
    (v : art3_3_Verlenging := art3_3_geenVerlenging) : Dag :=
  AlgemeneTermijnenwet.verschuif (art3_3_lid3_nominaleEinddag ontvangen v)

theorem art3_3_lid3_atw :
    Gemeentewet.art145_atwVanToepassing false (.weken 12) .overig = true := by decide

/-- APV 3:3 lid 3 en Awb 4:15: beslisdeadline met opschorting, voor zover bereikt op de peildag. -/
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
def art3_3_lid4_lexSilentioPositivo : Dienstenwet.Regeling := .nietVanToepassing

/-- APV 3:3 lid 4 met art. 28 Dienstenwet: het gevolg van te laat beslissen op een aanvraag voor deze
activiteit. -/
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

/-- Een café dat voor publiek openstaat valt onder de burgemeester; een vergunning van het college
dekt dat niet. Een vergunning namens het juiste orgaan door de teamleider VTH wel, door de directeur
van de Veiligheidsregio niet. -/
example :
    let v : art3_3_Vergunning :=
      { gegevens := ⟨1, none, voorbeeldVertoning, 5, 10, some 5, [], some 100, 7⟩, verleend := 0
        geldigTot := 100, duurVermeld := rfl, verlengingen := 0, hoogstensTwee := by decide
        object := { voorPubliekOpenstaandGebouw := true }, namens := .burgemeester }
    v.bevoegdVerleend = true ∧ { v with namens := .college }.bevoegdVerleend = false ∧
    { v with gemandateerde := some (.teamleiderVTH, false) }.bevoegdVerleend = true ∧
    { v with gemandateerde := some (.directeurVRR, false) }.bevoegdVerleend = false := by decide

/-- APV 3:3 lid 8 (en 3:11): verlengen tot `nieuwTot`, alleen als er nog geen twee
verlengingen zijn geweest. -/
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
seksinrichtingen een vergunning wordt verleend." Op de peildatum is geen aanwijzing gevonden; het
besluit is een parameter. -/
structure art3_4_Aanwijzing where
  /-- Ligt een adres binnen de aangewezen delen? -/
  binnen : Nat → Bool

/-- APV 3:4: het **college** wijst aan (niet het "bevoegd bestuursorgaan" uit 3:2). -/
def art3_4_bevoegd : Bestuursorgaan := .college

/-- APV 3:4: een aanwijzing beperkt de locaties waarvoor een vestigingsvergunning kan worden
verleend. Bij een activiteit zonder vestiging van een seksinrichting geldt de beperking niet. -/
def art3_4_vestigingToegestaan (aanwijzing : Option art3_4_Aanwijzing)
    (inrichtingsadres : Option Nat) : Bool :=
  inrichtingsadres.all (fun adres => aanwijzing.all (fun gebied => gebied.binnen adres))

/-! ## APV 3:5 Maximum aantal vergunningen -/

/-- APV 3:5 lid 1 en 2: de maxima, een besluit van het bevoegde orgaan. Op de peildatum is geen
besluit gevonden (`Wetgeving.UitvoeringHoofdstuk3Nissewaard.grondslagen`), dus het besluit is een
parameter. `none`: niet vastgesteld. Lid 1 en 2 zeggen "stelt … een
maximum" (verplicht), maar 3:7 lid 1 onder j zegt "er een maximum … is vastgesteld" (alsof het
kan ontbreken). We laten beide toe. -/
structure art3_5_Maxima where
  /-- lid 1: seksinrichtingen van seksbedrijven, niet zijnde raamprostitutiebedrijven -/
  inrichtingen : Option Nat
  /-- lid 2: prostitutiebedrijven -/
  prostitutiebedrijven : Option Nat
  deriving DecidableEq, Repr

/-- APV 3:5 leden 1 en 2 verplichten het vaststellen van beide maxima. -/
def art3_5_maximaVastgesteld (m : art3_5_Maxima) : Bool :=
  m.inrichtingen.isSome && m.prostitutiebedrijven.isSome

/-- Hoeveel vergunningen er al zijn, per maximum. -/
structure art3_5_Stand where
  inrichtingen : Nat
  prostitutiebedrijven : Nat
  deriving DecidableEq, Repr

/-- Onder welk maximum een aanvraag valt. -/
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
def art3_5_maximumBereikt (m : art3_5_Maxima) (s : art3_5_Stand) (k : art3_5_Soort) : Bool :=
  (k.heeftInrichting && m.inrichtingen.any (fun n => decide (n ≤ s.inrichtingen))) ||
  (k.prostitutie && m.prostitutiebedrijven.any (fun n => decide (n ≤ s.prostitutiebedrijven)))

/-- Een vergunning verlenen telt mee in de stand, maar alleen als het maximum niet bereikt is
(3:7 lid 1 onder j). -/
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
def art3_5_lid3_verleenbaar (a : Activiteit) : Bool := !a.raam

/-- Gevolg van 3:3 lid 1 en 3:5 lid 3: raamprostitutie kan nooit rechtmatig worden
uitgeoefend. Als alle verleende vergunningen aan lid 3 voldoen, is elke uitoefening van een
raamprostitutiebedrijf een overtreding van 3:3 lid 1. (3:18 onder a verbiedt de prostituee het
daarbij horende gedrag ook nog zelf.) -/
theorem art3_5_raamprostitutie_altijd_overtreding (vs : List art3_3_Vergunning) (p : Nat)
    (a : Activiteit) (adres : Nat) (inrichting : Option Nat) (t : Dag)
    (hs : art3_2_seksbedrijf a) (hr : a.raam = true)
    (hv : ∀ v ∈ vs, art3_5_lid3_verleenbaar v.gegevens.activiteit = true) :
    art3_3_lid1_overtreding vs p a adres inrichting t := by
  refine ⟨hs, ?_⟩
  rw [List.any_eq_false]
  intro v hmem hd
  have h1 := hv v hmem
  simp only [art3_3_Vergunning.dekt, Bool.and_eq_true, beq_iff_eq] at hd
  obtain ⟨⟨_, ⟨⟨ha, _⟩, _⟩⟩, _⟩ := hd
  simp [art3_5_lid3_verleenbaar, ha, hr] at h1

/-! ## APV 3:6 Aanvraag -/

/-- De gegevens en bescheiden van APV 3:6 lid 2, onder a t/m l. -/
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
def art3_6_lid2_vereist (heeftInrichting verblijfstitelNodig : Bool) : art3_6_Gegeven → Bool
  | .e | .k | .l => heeftInrichting
  | .h => verblijfstitelNodig
  | _ => true

/-- APV 3:6 lid 3: "Als er een beheerder is aangesteld, is het tweede lid, onder a, b, c, g en h,
van overeenkomstige toepassing op de beheerder." -/
def art3_6_lid3_beheerder : List art3_6_Gegeven := [.a, .b, .c, .g, .h]

/-- Een pakket stukken over één persoon (en het bedrijf). Waar 3:6 lid 2 naar een andere regeling
verwijst, staat het stuk zelf erin (b, g, i, j); voor de andere onderdelen volstaat dat het gegeven
is overgelegd. -/
structure art3_6_Stukken where
  overgelegd : art3_6_Gegeven → Bool := fun _ => false
  /-- b. het opgegeven nummer -/
  handelsregisternummer : Option Nat := none
  /-- g. het overgelegde document -/
  identiteitsbewijs : WetOpDeIdentificatieplicht.Document := .ander
  /-- i. de verklaring betalingsgedrag -/
  betalingsverklaring : Option VerklaringBetalingsgedrag.Verklaring := none
  /-- j. het recht dat uit het bewijs blijkt, per ruimte -/
  gebruiksrechten : List (BurgerlijkWetboek.Recht × BurgerlijkWetboek.Object) := []

/-- Een aanvraag om een vergunning (APV 3:6). -/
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
def art3_6_lid2_voldoet (r : art3_6_Aanvraag) (s : art3_6_Stukken) : art3_6_Gegeven → Bool
  | .b => s.handelsregisternummer.any
      (Handelsregisterwet2007.nummerVanOnderneming r.handelsregister · r.datum.nr)
  | .g => WetOpDeIdentificatieplicht.art1_identiteitsbewijs s.identiteitsbewijs
  | .i => VerklaringBetalingsgedrag.voldoetAanAanvraag s.betalingsverklaring r.datum r.actueel
  | .j => !s.gebruiksrechten.isEmpty && s.gebruiksrechten.all fun (recht, ruimte) =>
      (BurgerlijkWetboek.rechtsgrondVanZeggenschap recht ruimte).isSome
  | o => s.overgelegd o

/-- Is de aanvraag volledig volgens 3:6 (en 3:15 lid 3)? -/
def art3_6_gegevensVolledig (r : art3_6_Aanvraag) : Bool :=
  let voldoet (v : Vreemdelingenwet2000.Verblijf) (stukken : List art3_6_Stukken)
      (o : art3_6_Gegeven) : Bool :=
    !art3_6_lid2_vereist r.heeftInrichting (Vreemdelingenwet2000.verblijfstitelNodig v) o ||
      stukken.any (art3_6_lid2_voldoet r · o)
  r.opFormulier && r.activiteit.isSome && r.aanvullendGeleverd &&
    art3_6_Gegeven.alle.all (voldoet r.verblijf r.stukken) &&
    r.beheerder.all fun (verblijf, stukken) => art3_6_lid3_beheerder.all (voldoet verblijf stukken)

def art3_6_volledig (r : art3_6_Aanvraag) : Bool :=
  art3_6_gegevensVolledig r && art3_15_lid3_nageleefd
    (r.activiteit.any fun a => decide (art3_2_prostitutiebedrijf a)) r.bedrijfsplanOvergelegd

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
  datum := peildatum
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
inductive art3_9_lid1_Onderdeel where
  | a | b | c | d | e | f | g
  deriving DecidableEq, Repr

/-- De onderdelen van 3:9 lid 2 (a t/m i). Er is **geen** onderdeel j (zie 3:8a lid 1). -/
inductive art3_9_lid2_Onderdeel where
  | a | b | c | d | e | f | g | h | i
  deriving DecidableEq, Repr

/-- Op welke grond een vergunning eerder is ingetrokken. -/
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

/-- De transactie valt onder een bepaling die lid 2 onder b noemt en die op de peildatum bestaat.
Art. 76 lid 3 AWR heeft dan geen onderdeel a. -/
def Transactiegrond.bestaat : Transactiegrond → Bool
  | .sr74 => true
  | .awr76 => (AlgemeneWetInzakeRijksbelastingen.art76_onderdelen 3).contains 'a'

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
  /-- Bij of krachtens de Alcoholwet. Of het een misdrijf is, volgt uit de Wet op de economische
  delicten of het Wetboek van Strafrecht; dat is een feit van de veroordeling. -/
  | alcoholwet (soort : WetboekVanStrafrecht.Feitsoort)
  /-- Bij of krachtens de Wet arbeid vreemdelingen. Die wet kent zelf alleen een bestuurlijke boete
  (`Wetgeving.WetArbeidVreemdelingen.art18_voorziet`). -/
  | wetArbeidVreemdelingen (soort : WetboekVanStrafrecht.Feitsoort)
  | apvHoofdstuk3
  | ander (soort : WetboekVanStrafrecht.Feitsoort)
  deriving DecidableEq, Repr

/-- Is het feit een misdrijf? Overtredingen van een verordening zijn overtredingen (art. 154 lid 3
Gemeentewet), net als de feiten van art. 108 Vreemdelingenwet 2000 (lid 3). -/
def Feit.misdrijf : Feit → Bool
  | .boek2 _ => true
  | .opiumwet s => Opiumwet.art13_misdrijf s
  | .vreemdelingenwet _ | .apvHoofdstuk3 => false
  | .alcoholwet s | .wetArbeidVreemdelingen s | .ander s => s == .misdrijf

/-- Lid 1 onder i: overtreding van een van de genoemde regelingen. Alleen een bestaande strafbepaling
kan tot een veroordeling leiden; verblijf zonder verblijfsrecht is niet strafbaar. -/
def Feit.genoemdInOnderI : Feit → Bool
  | .opiumwet s => s.bestaat
  | .vreemdelingenwet v => Vreemdelingenwet2000.art108_strafbaar v
  | .alcoholwet _ | .wetArbeidVreemdelingen _ | .apvHoofdstuk3 => true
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
voor onderdeel h gelijk; een strafbeschikking noemt de APV alleen in onderdeel i. -/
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
def art3_7_binnenVijfJaar (peildatum datum : Dag) (detentie : Nat) : Bool :=
  decide (datum < peildatum) && decide (peildatum < Kalender.jarenLater datum 5 + detentie)

/-- Idem voor een veroordeling van deze persoon. -/
def Persoon.binnenVijfJaar (p : Persoon) (peildatum : Dag) (v : Veroordeling) : Bool :=
  v.afdoening.datum.any fun d =>
    art3_7_binnenVijfJaar peildatum d (detentiedagen p.detentie d peildatum)

/-- APV 3:7 lid 3: "De periode van vijf jaar … wordt bij de intrekking van een vergunning
teruggerekend vanaf de datum van de intrekking". Anders: de dag van de aanvraag (lid 1 h, i). -/
def art3_7_lid3_peildatum (aanvraag : Dag) (intrekking : Option Dag) : Dag :=
  intrekking.getD aanvraag

/-- APV 3:7 lid 1 onder h met lid 2: telt de afdoening als "onvoorwaardelijke vrijheidsstraf
van meer dan zes maanden" (of daarmee gelijkgesteld)? -/
def art3_7_lid1_h_zwaar : Afdoening → Bool
  | .vonnis _ _ straffen => straffen.any fun s => !s.voorwaardelijk && decide (6 < s.omvang) &&
      match s.straf with
      | .hoofd h => h.vrijheidsstraf
      | .bijkomend _ => false
  | .strafbeschikking _ _ => false
  -- lid 2 a: "zodanige voorwaardelijke straf"
  | .tenuitvoerlegging _ b => b.geldtAlsVrijheidsstraf && decide (6 < b.maandenVrijheidsstraf)
  -- lid 2 b: "tenzij … minder dan € 375"
  | .transactie _ e g => g.bestaat && decide (375 ≤ e)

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
def art3_7_lid1_i_telt (a : Afdoening) : Bool :=
  a.hoofdstraffen.any fun (h, voorwaardelijk, omvang) =>
    if h = .geldboete then !voorwaardelijk && decide (500 ≤ omvang) else true

/-- APV 3:7 lid 1 onder i, **letterlijke** lezing: art. 9 lid 1 onder a Sr noemt als
hoofdstraffen gevangenisstraf, hechtenis, taakstraf **en geldboete**. Een kleine geldboete is
dus ook "een andere hoofdstraf als bedoeld in artikel 9, eerste lid, onder a". -/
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
def art3_7_lid1_h (peildatum : Dag) (p : Persoon) : Bool :=
  p.veroordelingen.any fun v =>
    v.afdoening.onherroepelijkOp peildatum && v.feiten.any (·.misdrijf) &&
      art3_7_lid1_h_zwaar v.afdoening && p.binnenVijfJaar peildatum v

/-- Telt deze veroordeling mee voor onder i? "wegens dan wel mede wegens": één van de feiten
volstaat. -/
def art3_7_lid1_i_teltMee (peildatum : Dag) (p : Persoon) (v : Veroordeling) : Bool :=
  v.afdoening.onherroepelijkOp peildatum && v.feiten.any (·.genoemdInOnderI) &&
    art3_7_lid1_i_telt v.afdoening && p.binnenVijfJaar peildatum v

/-- APV 3:7 lid 1 onder i: "bij meer dan één rechterlijke uitspraak of strafbeschikking
onherroepelijk veroordeeld …" (bedoelde lezing van het bedrag). -/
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
def art3_7_lid1_g_bezwaar (nu : Dag) (m : Medewerker) : Bool :=
  !leeftijdBereiktOp m.geboren nu (if m.prostituee then 21 else 18) ||
    m.slachtofferMensenhandel || m.strijdVreemdelingenwet (Kalender.datumVan nu)

/-- De Vreemdelingenwet beslist: iemand zonder verblijfsrecht geeft een bezwaar, iemand met een
asielvergunning niet. Een barman van 18 mag, een prostituee van 18 niet. -/
example :
    let m : Medewerker := { geboren := ⟨2005, 6, 1⟩, prostituee := false }
    let bezwaar := art3_7_lid1_g_bezwaar peildatum.nr
    bezwaar m = false ∧ bezwaar { m with prostituee := true } = true ∧
    bezwaar { m with verblijf := { status := .andere } } = true ∧
    bezwaar { m with verblijf := { status := .andere
                                   vergunningen := [⟨.asielBepaald, 0, none⟩] } } = false := by
  decide +kernel

/-- De open normen van 3:7 (oordeel van het bevoegd bestuursorgaan). -/
structure art3_7_Oordeel where
  /-- lid 1 e: de feitelijke toestand zal niet met de aanvraag overeenstemmen -/
  feitelijkeToestandAfwijkend : Bool := false
  /-- lid 1 f: de aanvrager zal in strijd met beperkingen of voorschriften handelen -/
  zalVoorschriftenOvertreden : Bool := false
  /-- lid 5 c, tweede deel: in de seksinrichting is eerder zonder vergunning een prostitutiebedrijf
  uitgeoefend (feit) -/
  eerderZonderVergunning : Bool := false
  /-- lid 5 d: nadelige invloed op openbare orde, woon- en leefomgeving, veiligheid of
  gezondheid -/
  nadeligeInvloed : Bool := false
  /-- lid 5 f: onvoldoende aannemelijk dat 3:17 nageleefd wordt -/
  naleving3_17Onaannemelijk : Bool := false
  deriving DecidableEq, Repr

/-- Een eerdere intrekking (voor 3:7 lid 5 onder a en c). -/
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
structure art3_7_Situatie where
  exploitant : Persoon
  beheerder : Option Persoon := none
  /-- dag van de aanvraag, of van de intrekking (lid 3) -/
  peildatum : Dag
  /-- personen over wie aanwijzingen bestaan dat zij er (gaan) werken (lid 1 g) -/
  medewerkers : List Medewerker := []
  maxima : art3_5_Maxima := ⟨none, none⟩
  stand : art3_5_Stand := ⟨0, 0⟩
  activiteit : Activiteit
  /-- het adres van het bedrijf, en van de seksinrichting als die er is -/
  adres : Nat := 0
  inrichting : Option Nat := none
  /-- lid 1 k: de oude ruimtelijke besluiten in het omgevingsplan van Nissewaard, per adres op te
  zoeken in het Omgevingsloket -/
  plan : OmgevingsplanNissewaard.LokaalDeel Nat := {}
  /-- lid 1 k: ontwerpwijzigingen van het omgevingsplan -/
  ontwerpen : List (Omgevingswet.Ontwerpwijziging Nat OmgevingsplanNissewaard.Activiteit) := []
  /-- het gebruik waaraan het omgevingsplan toetst -/
  gebruik : OmgevingsplanNissewaard.Activiteit :=
    { gebruik := .seksbedrijf, feiten := { plaats := .bouwwerk } }
  /-- De actuele aanvraag na geboden gelegenheid om binnen de gestelde termijn aan te vullen. -/
  aanvraagNaAanvulgelegenheid : Option art3_6_Aanvraag := none
  bedrijfsplan : Option art3_15_Bedrijfsplan := none
  oordeel : art3_7_Oordeel := {}
  eerdereIntrekkingen : List art3_7_Intrekking := []

/-- De onderdelen van 3:7 lid 1 (a t/m k). -/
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
def art3_7_lid1_weigeren (s : art3_7_Situatie) : Bool :=
  art3_7_lid1_Onderdeel.alle.any (art3_7_lid1_geldt s)

/-- De onderdelen van 3:7 lid 5 (a t/m f). -/
inductive art3_7_lid5_Onderdeel where
  | a | b | c | d | e | f
  deriving DecidableEq, Repr

def art3_7_lid5_Onderdeel.alle : List art3_7_lid5_Onderdeel := [.a, .b, .c, .d, .e, .f]

/-- APV 3:7 lid 5 onder a: welke eerdere intrekkingen tellen? "op grond van artikel 3:9, eerste
lid, aanhef en onder a tot en met f, of tweede lid, aanhef onder a tot en met g, of … artikel 3
van de Wet Bibob". -/
def art3_7_lid5_a_relevant : art3_9_Grond → Bool
  | .lid1 o => o != .g
  | .lid2 o => o != .h && o != .i
  | .bibob oordeel geschonden => WetBibob.art3_intrekkingMogelijk oordeel geschonden

/-- APV 3:7 lid 5: geldt onderdeel `o`? ("Een vergunning kan in ieder geval worden geweigerd") -/
def art3_7_lid5_geldt (s : art3_7_Situatie) : art3_7_lid5_Onderdeel → Bool
  | .a => s.eerdereIntrekkingen.any fun i =>
      i.zelfdeBedrijf && art3_7_lid5_a_relevant i.grond && decide (i.datum ≤ s.peildatum) &&
        decide (s.peildatum < Kalender.jarenLater i.datum 5)
  | .b => s.aanvraagNaAanvulgelegenheid.any (fun aanvraag => !art3_6_gegevensVolledig aanvraag)
  | .c => s.soort.prostitutie && s.inrichting.any fun plek => s.oordeel.eerderZonderVergunning ||
      s.eerdereIntrekkingen.any fun i => i.inrichting == some plek && decide (i.datum ≤ s.peildatum)
  | .d => s.oordeel.nadeligeInvloed
  | .e => s.soort.prostitutie && !art3_15_planVoldoet s.bedrijfsplan
  | .f => s.oordeel.naleving3_17Onaannemelijk

/-- APV 3:7 lid 5: de vergunning **mag** geweigerd worden (de lijst is niet uitputtend: "in
ieder geval"). -/
def art3_7_lid5_magWeigeren (s : art3_7_Situatie) : Bool :=
  art3_7_lid5_Onderdeel.alle.any (art3_7_lid5_geldt s)

/-- Een schone situatie: exploitant van 30 met een seksbioscoop, niets aan de hand. -/
def basisSituatie : art3_7_Situatie where
  exploitant := { geboren := ⟨1994, 1, 1⟩ }
  peildatum := peildatum.nr
  activiteit := voorbeeldVertoning
  inrichting := some 0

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
      { geboren := ⟨1970, 1, 1⟩, veroordelingen := [⟨a, [.boek2 ⟨⟨n, none⟩, false⟩]⟩] } } .c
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
    let i (v : WetboekVanStrafvordering.Verzet) (g : Feit) := art3_7_lid1_i peildatum.nr
      { geboren := ⟨1980, 1, 1⟩
        veroordelingen := List.replicate 2 ⟨.strafbeschikking s v, [g]⟩ }
    i .geen (.opiumwet (.art11 1)) = true ∧ i .geen (.vreemdelingenwet .art54) = true ∧
    i .aanhangig (.opiumwet (.art11 1)) = false ∧
    i .geen (.vreemdelingenwet .verblijfZonderRecht) = false := by decide +kernel

/-- Rekenvoorbeeld lid 1 onder h met lid 4: twaalf maanden gevangenisstraf op 2 januari 2018 voor
diefstal. Bij een aanvraag op 9 februari 2024 is dat te lang geleden, maar niet als de straf van
2 januari 2018 tot 2 januari 2019 is uitgezeten: 9 februari 2024 min een jaar valt nog na de vijf
jaar, min twee jaar detentie niet meer. -/
def voorbeeldVeroordeling : Veroordeling :=
  ⟨voorbeeldVonnis (Datum.nr ⟨2018, 1, 2⟩) [⟨.hoofd .gevangenisstraf, 12, false⟩],
    [.boek2 ⟨⟨310, none⟩, false⟩]⟩

example :
    let h (einde : Datum) := art3_7_lid1_h peildatum.nr
      { geboren := ⟨1980, 1, 1⟩, veroordelingen := [voorbeeldVeroordeling]
        detentie := [⟨Datum.nr ⟨2018, 1, 2⟩, einde.nr⟩] }
    h ⟨2018, 1, 2⟩ = false ∧ h ⟨2019, 1, 2⟩ = false ∧ h ⟨2020, 1, 2⟩ = true := by decide +kernel

/-- APV 3:7 lid 2 onder b: een transactie van € 375 wordt gelijkgesteld met een
**vrijheidsstraf van meer dan zes maanden**; een geldboete van € 10.000 (zonder lid 2) niet.
Zie de bevinding: de gelijkstelling past beter bij onder i dan bij onder h. De verwijzing naar
art. 76 AWR loopt leeg, zodat een fiscale transactie op die grond niet telt. -/
theorem art3_7_lid2_b_transactie_zwaarder_dan_boete (d : Dag) :
    art3_7_lid1_h_zwaar (.transactie d 375 .sr74) = true ∧
    art3_7_lid1_h_zwaar (.transactie d 375 .awr76) = false ∧
    art3_7_lid1_h_zwaar (voorbeeldVonnis d [⟨.hoofd .geldboete, 10000, false⟩]) = false :=
  ⟨rfl, rfl, rfl⟩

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
def art3_8_lid2_nageleefd (v : art3_3_Vergunning) (afschriftBinnen zichtbaarBuiten : Bool) : Bool :=
  v.gegevens.inrichting.isNone || (afschriftBinnen && zichtbaarBuiten)

/-- APV 3:13 a en b gebruiken het telefoon- en vergunningnummer uit 3:8 lid 1. Een advertentie
voor een onvergund seksbedrijf mist de wettelijk vereiste vermelding onder a. -/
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
def art3_8a_lid1_grond (zonderGeldigeVergunning : Bool) (lid2 : art3_9_lid2_Onderdeel → Bool) :
    Bool :=
  zonderGeldigeVergunning || lid2 .f || lid2 .h
  -- De bron biedt geen inhoud voor onderdeel j.

/-- APV 3:8a lid 2: het bevoegde orgaan maakt het bevel bekend op of nabij de toegang(en). -/
def art3_8a_lid2_bekendgemaakt (afschriftBevelOpOfNabijToegangen : Bool) : Bool :=
  afschriftBevelOpOfNabijToegangen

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
def art3_8a_lid3_overtreding (s : art3_8a_Sluiting) (t : Nat)
    (verhindertAanbrengen verhindertAangeplaktBlijven : Bool) : Prop :=
  verhindertAanbrengen = true ∨
    (art3_8a_vanKracht s t ∧ verhindertAangeplaktBlijven = true)

/-- APV 3:8a lid 4: de exploitant of beheerder laat bezoekers toe of laat ze verblijven terwijl
de sluiting van kracht is. -/
def art3_8a_lid4_overtreding (s : art3_8a_Sluiting) (t : Nat) (laatBezoekerToeOfVerblijven : Bool) :
    Prop :=
  art3_8a_vanKracht s t ∧ laatBezoekerToeOfVerblijven = true

/-- APV 3:8a lid 5: iemand bezoekt een gesloten seksinrichting of verblijft er als bezoeker. -/
def art3_8a_lid5_overtreding (s : art3_8a_Sluiting) (t : Nat) (alsBezoekerBinnen : Bool) : Prop :=
  art3_8a_vanKracht s t ∧ alsBezoekerBinnen = true

/-- APV 3:8a lid 6: het bevoegde orgaan kan een sluiting op aanvraag opheffen. -/
def art3_8a_lid6_magOpheffen (aanvraagBelanghebbende laterBekendeFeitenGevenAanleiding
    voldoendeGarantiesTegenHerhaling : Bool) : Bool :=
  aanvraagBelanghebbende && laterBekendeFeitenGevenAanleiding && voldoendeGarantiesTegenHerhaling

/-- APV 3:8a lid 2: vóór het aanbrengen van het afschrift is de sluiting niet van kracht, en
dus kan lid 4 of lid 5 dan niet overtreden worden. -/
theorem art3_8a_lid2_niet_voor_aanbrengen (s : art3_8a_Sluiting) (t : Nat) (b : Bool)
    (h : t < s.aangebracht) :
    ¬ art3_8a_lid4_overtreding s t b ∧ ¬ art3_8a_lid5_overtreding s t b := by
  constructor <;> (intro ⟨⟨h1, _⟩, _⟩; omega)

/-- Lid 4 en lid 5 gelden in precies dezelfde periode: als een bezoeker lid 5 overtreedt, dan
overtreedt de exploitant die hem binnen laat lid 4. -/
theorem art3_8a_lid5_dan_lid4 (s : art3_8a_Sluiting) (t : Nat) :
    art3_8a_lid5_overtreding s t true ↔ art3_8a_lid4_overtreding s t true := Iff.rfl

/-! ## APV 3:10 Melding gewijzigde omstandigheden -/

/-- APV 3:10: de vergunninghouder moet melden als het bedrijf "niet langer in overeenstemming is
met de op grond van artikel 3:8, eerste lid, in de vergunning opgenomen gegevens". -/
def art3_10_meldplichtig (v : art3_3_Vergunning) (feitelijk : art3_8_Gegevens) : Prop :=
  feitelijk ≠ v.gegevens

/-- APV 3:10: de vergunninghouder meldt zo spoedig mogelijk aan het bevoegde orgaan. -/
def art3_10_overtreding (v : art3_3_Vergunning) (feitelijk : art3_8_Gegevens)
    (zoSpoedigMogelijkAanBevoegdOrgaanGemeld : Bool) : Prop :=
  art3_10_meldplichtig v feitelijk ∧ zoSpoedigMogelijkAanBevoegdOrgaanGemeld = false

instance (v f) : Decidable (art3_10_meldplichtig v f) := by
  unfold art3_10_meldplichtig; infer_instance

instance (v f b) : Decidable (art3_10_overtreding v f b) := by
  unfold art3_10_overtreding; infer_instance

/-! ## APV 3:9 Intrekkingsgronden -/

/-- Waarvoor gevaar dreigt (voor 3:9 lid 1 onder d en lid 2 onder f). -/
inductive Gevaar where
  | openbareOrde | veiligheid | overig
  deriving DecidableEq, Repr

/-- De feiten over een prostitutiebedrijf voor 3:14, 3:15 en 3:17. -/
structure art3_9_Prostitutiefeiten where
  /-- 3:14 lid 1: de prostituees die de exploitant laat werken -/
  prostituees : List Werkzame := []
  /-- 3:15 lid 1 en 2 -/
  plan : Option art3_15_Bedrijfsplan
  /-- 3:15 lid 3: het plan is bij de aanvraag overgelegd -/
  planBijAanvraag : Bool := true
  /-- 3:15 lid 4: per voorgenomen wijziging van het plan: onverwijld gemeld -/
  planwijzigingenGemeld : List Bool := []
  /-- 3:15 lid 5: per werkzame prostituee: rechten op schrift, uitgereikt in begrijpelijke taal -/
  rechtenUitgereikt : List (Bool × Bool) := []
  /-- 3:15 lid 6: zichtbaar voor de klant, alle weigeringsrechten vermeld, aantal talen -/
  bekendmaking : Bool × Bool × Nat := (true, true, 2)
  /-- 3:17 lid 1: tijdens de uitoefening is een exploitant of beheerder aanwezig: per moment of
  de exploitant en of de beheerder er was -/
  aanwezigheid : List (Bool × Bool) := []
  /-- 3:17 lid 2 -/
  zorgplichten : art3_17_Feiten

/-- 3:15 is nageleefd, alle leden. -/
def art3_15_nageleefd (f : art3_9_Prostitutiefeiten) (seksinrichting : Bool) : Bool :=
  art3_15_planVoldoet f.plan && art3_15_lid3_nageleefd true f.planBijAanvraag &&
    f.planwijzigingenGemeld.all (art3_15_lid4_meldingNageleefd true) &&
    f.rechtenUitgereikt.all (fun (opSchrift, uitgereikt) =>
      art3_15_lid5_nageleefd true opSchrift uitgereikt) &&
    art3_15_lid6_nageleefd seksinrichting f.bekendmaking.1 f.bekendmaking.2.1 f.bekendmaking.2.2

/-- De feiten over een vergund seksbedrijf waaraan 3:9 toetst. Of een ander artikel is overtreden,
volgt uit dat artikel. -/
structure art3_9_Feiten where
  vergunning : art3_3_Vergunning
  /-- De gegevens van 3:8 lid 1 zoals het bedrijf feitelijk is. -/
  feitelijk : art3_8_Gegevens := vergunning.gegevens
  /-- 3:10: een verandering is zo spoedig mogelijk gemeld (open norm) -/
  gemeld : Bool := false
  /-- lid 1 a: gegevens zo onjuist of onvolledig dat anders beslist zou zijn (oordeel) -/
  onjuisteGegevens : Bool := false
  /-- lid 1 b: strijd met een ander wettelijk voorschrift dan de bevoegdheidsregel van 3:2 en
  3:5 lid 3, die hieronder worden uitgerekend -/
  anderszinsOnrechtmatigVerleend : Bool := false
  advertenties : List art3_13_Advertentie := []
  /-- lid 1 d en lid 2 f: feiten wettigen de vrees voor gevaar voor … (oordeel) -/
  vreesVoorGevaar : Gevaar → Bool := fun _ => false
  /-- lid 1 f -/
  opVerzoek : Bool := false
  /-- 3:14, 3:15 en 3:17; alleen van belang bij een prostitutiebedrijf -/
  prostitutie : Option art3_9_Prostitutiefeiten := none
  /-- 3:12: het afwijkende sluitingsrooster uit de vergunning, en per toegelaten bezoeker het moment
  en de geboortedatum -/
  sluitingsrooster : Option (Moment → Bool) := none
  bezoekers : List (Moment × Datum) := []
  /-- 3:8 lid 2: afschrift zichtbaar binnen, vergunning zichtbaar buiten -/
  vergunningZichtbaar : Bool × Bool := (true, true)
  /-- lid 2 a: de nummers van de voorschriften en beperkingen waarmee in strijd is gehandeld -/
  geschondenVoorschriften : List Nat := []
  /-- lid 2 b: gewijzigde voorschriften, omstandigheden of inzichten maken het beschermde belang
  zwaarder (oordeel) -/
  wijzigingMaaktBeschermdeBelangenZwaarder : Bool := false
  /-- lid 2 d: overtreding van een bepaling die hier niet wordt uitgerekend, zoals een nadere regel
  van 3:2a (er is er geen gevonden) of een sluiting op grond van 3:8a -/
  andereBepalingOvertreden : Bool := false
  /-- lid 2 e: gehandeld in strijd met een maatregel uit het bedrijfsplan -/
  bedrijfsplanmaatregelOvertreden : Bool := false
  /-- lid 2 g -/
  belemmertToezicht : Bool := false
  /-- lid 2 h: de veroordelingen van wie bij het bedrijf tewerkgesteld zijn -/
  veroordelingenTewerkgestelden : List Veroordeling := []
  /-- lid 2 i: de laatste dag waarop de vergunning is gebruikt; `none`: nog nooit -/
  laatstGebruikt : Option Dag := none

/-- Overtredingen van 3:14 lid 1, 3:15 en 3:17 bij een prostitutiebedrijf. -/
def art3_9_Feiten.prostitutieAny (f : art3_9_Feiten) (g : art3_9_Prostitutiefeiten → Bool) :
    Bool :=
  decide (art3_2_prostitutiebedrijf f.feitelijk.activiteit) && f.prostitutie.any g

/-- APV 3:9 lid 1 onder c: strijd met 3:10, 3:13 onder a, 3:14 lid 1, 3:15, 3:17 lid 1 of 3:17
lid 2 onder b onder 1°, op dag `nu`. -/
def art3_9_lid1_c (f : art3_9_Feiten) (nu : Dag) : Bool :=
  let v := f.vergunning.gegevens
  decide (art3_10_overtreding f.vergunning f.feitelijk f.gemeld) ||
    f.advertenties.any (art3_13_a_overtreding · v.telefoon v.nummer) ||
    f.prostitutieAny fun p =>
      p.prostituees.any (art3_14_lid1_overtreding true · (Kalender.datumVan nu)) ||
        !art3_15_nageleefd p v.inrichting.isSome ||
        p.aanwezigheid.any (fun (exploitant, beheerder) =>
          art3_17_lid1_overtreding true exploitant beheerder) ||
        !p.zorgplichten.administratie.actueleWerkzameProstituees

/-- APV 3:9 lid 1 onder b: "in strijd met een wettelijk voorschrift … gegeven". Een vergunning van
een onbevoegd orgaan (3:2) of voor raamprostitutie (3:5 lid 3) is dat altijd. -/
def art3_9_lid1_b (f : art3_9_Feiten) : Bool :=
  !f.vergunning.bevoegdVerleend || !art3_5_lid3_verleenbaar f.vergunning.gegevens.activiteit ||
    f.anderszinsOnrechtmatigVerleend

/-- APV 3:9 lid 1 onder d: "feiten … die de vrees wettigen, dat het van kracht blijven van de
vergunning gevaar oplevert voor de openbare orde of veiligheid". -/
def art3_9_lid1_d (o : art3_9_Feiten) : Bool :=
  o.vreesVoorGevaar .openbareOrde || o.vreesVoorGevaar .veiligheid

/-- APV 3:9 lid 2 onder d: strijd met een bepaling van dit hoofdstuk: naast lid 1 onder c ook 3:8
lid 2, 3:12, 3:13 en 3:17 lid 2. -/
def art3_9_lid2_d (f : art3_9_Feiten) (nu : Dag) : Bool :=
  art3_9_lid1_c f nu || f.andereBepalingOvertreden ||
    !art3_8_lid2_nageleefd f.vergunning f.vergunningZichtbaar.1 f.vergunningZichtbaar.2 ||
    f.advertenties.any (art3_13_overtreding · f.feitelijk.activiteit (some f.vergunning.gegevens)) ||
    f.bezoekers.any (fun (t, geboren) =>
      art3_12_lid1_overtreding (art3_12_gesloten t f.sluitingsrooster) false true false ||
        art3_12_lid3_overtreding geboren t.datum true false) ||
    f.prostitutieAny fun p => !art3_17_lid2_nageleefd p.zorgplichten (Kalender.datumVan nu)

/-- APV 3:9 lid 2 onder f: "… gevaar oplevert" (zonder te zeggen waarvoor). -/
def art3_9_lid2_f (o : art3_9_Feiten) : Bool :=
  o.vreesVoorGevaar .openbareOrde || o.vreesVoorGevaar .veiligheid || o.vreesVoorGevaar .overig

/-- APV 3:9 lid 2 onder a t/m i op dag `nu`. Bij i lopen de zes (kalender)maanden vanaf het laatste
gebruik, of vanaf de verlening als de vergunning nooit is gebruikt. -/
def art3_9_lid2_grond (f : art3_9_Feiten) (nu : Dag) : art3_9_lid2_Onderdeel → Bool
  | .a => f.vergunning.gegevens.voorschriften.any f.geschondenVoorschriften.contains
  | .b => f.wijzigingMaaktBeschermdeBelangenZwaarder
  | .c => f.feitelijk.exploitant != f.vergunning.gegevens.exploitant ||
      f.feitelijk.beheerder.any (some · != f.vergunning.gegevens.beheerder)
  | .d => art3_9_lid2_d f nu
  | .e => f.bedrijfsplanmaatregelOvertreden
  | .f => art3_9_lid2_f f
  | .g => f.belemmertToezicht
  | .h => f.veroordelingenTewerkgestelden.any (·.geweldZeden nu)
  | .i => decide (Kalender.maandenLater (f.laatstGebruikt.getD f.vergunning.verleend) 6 ≤ nu)

/-- APV 3:8a lid 1 op dag `nu`: de vergunning van dit bedrijf is niet (meer) van kracht, of 3:9 lid 2
onder f of h geldt. -/
def art3_8a_lid1_magSluiten (f : art3_9_Feiten) (nu : Dag)
    (aanvraag besluit : Option Dag := none) : Bool :=
  art3_8a_lid1_grond (!f.vergunning.vanKracht nu aanvraag besluit) (art3_9_lid2_grond f nu)

/-- Lid 2 onder f is ruimer dan lid 1 onder d: als intrekken verplicht is op grond van lid 1
onder d, dan is schorsen of intrekken op grond van lid 2 onder f ook mogelijk. Lid 2 onder f
voegt alleen iets toe voor ander gevaar dan voor openbare orde of veiligheid. -/
theorem art3_9_lid1_d_dan_lid2_f (o : art3_9_Feiten) :
    art3_9_lid1_d o = true → art3_9_lid2_f o = true := by
  simp only [art3_9_lid1_d, art3_9_lid2_f, Bool.or_eq_true]
  intro h; exact Or.inl h

/-- APV 3:9 lid 1 onder e: "zich een omstandigheid voordoet als bedoeld in artikel 3:7, eerste
lid, onder a tot en met i". De peildatum is de dag van intrekking (3:7 lid 3). -/
def art3_9_lid1_e (s : art3_7_Situatie) : Bool :=
  [.a, .b, .c, .d, .e, .f, .g, .h, .i].any (art3_7_lid1_geldt s)

/-- APV 3:9 lid 1 onder g: strijd met het omgevingsplan of met een aanwijzing (3:4). Anders dan 3:7
lid 1 onder k noemt onder g een ontwerpwijziging niet. -/
def art3_9_lid1_g (s : art3_7_Situatie) (aanwijzing : Option art3_4_Aanwijzing) : Bool :=
  s.strijdMetPlan || !art3_4_vestigingToegestaan aanwijzing s.inrichting

/-- APV 3:9 lid 1: de vergunning **moet** worden ingetrokken. `s.peildatum` is de dag van de
intrekking (3:7 lid 3). -/
def art3_9_lid1_intrekken (f : art3_9_Feiten) (s : art3_7_Situatie)
    (aanwijzing : Option art3_4_Aanwijzing) : Bool :=
  f.onjuisteGegevens || art3_9_lid1_b f || art3_9_lid1_c f s.peildatum || art3_9_lid1_d f ||
    art3_9_lid1_e s || f.opVerzoek || art3_9_lid1_g s aanwijzing

/-- De discretionaire keuze van lid 2 wijkt voor de verplichte intrekking van lid 1. -/
def art3_9_lid2_magSchorsenOfIntrekken (f : art3_9_Feiten) (s : art3_7_Situatie)
    (aanwijzing : Option art3_4_Aanwijzing) : Bool :=
  !art3_9_lid1_intrekken f s aanwijzing &&
    [.a, .b, .c, .d, .e, .f, .g, .h, .i].any (art3_9_lid2_grond f s.peildatum)

/-- De vergunning van de seksbioscoop uit `basisSituatie`, vijf weken eerder verleend. -/
def voorbeeldVergunning : art3_3_Vergunning where
  gegevens := ⟨1, none, voorbeeldVertoning, 0, 10, some 0, [4], some (Datum.nr ⟨2027, 1, 5⟩), 7⟩
  verleend := Datum.nr ⟨2024, 1, 5⟩
  geldigTot := Datum.nr ⟨2027, 1, 5⟩
  duurVermeld := rfl
  verlengingen := 0
  hoogstensTwee := by decide

def basisFeiten : art3_9_Feiten where
  vergunning := voorbeeldVergunning

example : art3_9_lid1_intrekken basisFeiten basisSituatie none = false ∧
    art3_9_lid2_magSchorsenOfIntrekken basisFeiten basisSituatie none = false ∧
    art3_8a_lid1_magSluiten basisFeiten peildatum.nr = false := by decide +kernel

/-- Lid 2 volgt uit de feiten: een geschonden voorschrift dat in de vergunning staat, een bezoeker
van 17, een voor mensenhandel (art. 273f Sr) veroordeelde medewerker en zes maanden ongebruik geven
de bevoegdheid. Een voorschrift dat niet in de vergunning staat, een bezoeker van 18, een voor
diefstal veroordeelde en vijf weken ongebruik niet. -/
example :
    let mag (f : art3_9_Feiten) := art3_9_lid2_magSchorsenOfIntrekken f basisSituatie none
    let bezoeker (d : Datum) := mag { basisFeiten with
      bezoekers := [(.inPeilweek .maandag 20 0, d)] }
    let medewerker (artikel : Nat) := mag { basisFeiten with veroordelingenTewerkgestelden :=
      [⟨voorbeeldVonnis (Datum.nr ⟨2010, 1, 4⟩) [], [.boek2 ⟨⟨artikel, some 'f'⟩, false⟩]⟩] }
    mag { basisFeiten with geschondenVoorschriften := [4] } = true ∧
    mag { basisFeiten with geschondenVoorschriften := [5] } = false ∧
    bezoeker ⟨2006, 6, 1⟩ = true ∧ bezoeker ⟨2006, 1, 1⟩ = false ∧
    medewerker 273 = true ∧ medewerker 310 = false ∧
    mag { basisFeiten with vergunning := { voorbeeldVergunning with
      verleend := Datum.nr ⟨2023, 8, 9⟩ } } = true := by decide +kernel

/-- Lid 1 onder c volgt uit de genoemde artikelen: een niet gemelde nieuwe beheerder of een
advertentie zonder vergunningnummer verplicht tot intrekking. Een advertentie met een extra
telefoonnummer (3:13 onder b) geeft alleen de bevoegdheid van lid 2 onder d. -/
example :
    let moet (f : art3_9_Feiten) := art3_9_lid1_intrekken f basisSituatie none
    let anderNummer := { basisFeiten with advertenties := [⟨[10, 11], some 7, true, false, false⟩] }
    let nieuweBeheerder := { basisFeiten with
      feitelijk := { voorbeeldVergunning.gegevens with beheerder := some 3 } }
    moet nieuweBeheerder = true ∧ moet { nieuweBeheerder with gemeld := true } = false ∧
    moet { basisFeiten with advertenties := [⟨[10], none, true, false, false⟩] } = true ∧
    moet anderNummer = false ∧
    art3_9_lid2_magSchorsenOfIntrekken anderNummer basisSituatie none = true := by decide +kernel

/-- Bij een prostitutiebedrijf beslissen 3:14, 3:15 en 3:17 mee: een prostituee zonder verblijfsrecht
of een bedrijfsplan met ongeldige condooms verplicht tot intrekking. -/
example :
    let zorg : art3_17_Feiten := {
      eigenWerktijdenRedelijkerwijsMogelijk := true, administratie := ⟨true, true, true, true, true⟩
      steedsBeschikbaarVoorToezicht := true, nodigeVoorGoedeGangVanZaken := true }
    let p : art3_9_Prostitutiefeiten := {
      prostituees := [{ geboren := ⟨1998, 1, 1⟩ }], plan := some voorbeeldBedrijfsplan
      zorgplichten := zorg }
    let g := { voorbeeldVergunning.gegevens with activiteit := voorbeeldEscort }
    let moet (p : art3_9_Prostitutiefeiten) := art3_9_lid1_intrekken
      { vergunning := { voorbeeldVergunning with gegevens := g }, prostitutie := some p }
      basisSituatie none
    moet p = false ∧
    moet { p with prostituees := [{ geboren := ⟨1998, 1, 1⟩
                                    verblijf := { status := .andere } }] } = true ∧
    moet { p with plan := some { voorbeeldBedrijfsplan with waarborgen :=
      { voorbeeldBedrijfsplan.waarborgen with condooms := [[]] } } } = true := by decide +kernel

/-- 3:7 lid 1 onder k telt een bekendgemaakte ontwerpwijziging, 3:9 lid 1 onder g niet: zo'n ontwerp
houdt een nieuwe vergunning tegen maar kost een bestaande niet. -/
theorem art3_9_lid1_g_zonder_ontwerp (s : art3_7_Situatie) (a : Option art3_4_Aanwijzing) (o) :
    art3_9_lid1_g { s with ontwerpen := o } a = art3_9_lid1_g s a := rfl

/-- 3:9 lid 1 onder e neemt 3:7 lid 1 onder j (maximum bereikt) niet over: een volle
gemeente is geen reden om bestaande vergunningen in te trekken. -/
theorem art3_9_lid1_e_zonder_maximum :
    let s := { basisSituatie with maxima := ⟨some 0, some 0⟩ }
    art3_7_lid1_weigeren s = true ∧ art3_9_lid1_e s = false := by decide +kernel

/-- De gebiedsbeperking volgt uit 3:4 zelf. De opsomming van 3:7 lid 1 bevat deze grond niet.
3:9 lid 1 g verplicht intrekking bij strijd met de aanwijzing. -/
theorem art3_4_buiten_gebied_niet_weigeren_wel_intrekken :
    art3_7_lid1_weigeren basisSituatie = false ∧
    art3_4_vestigingToegestaan (some ⟨fun _ => false⟩) (some 0) = false ∧
    art3_9_lid1_intrekken basisFeiten basisSituatie (some ⟨fun _ => false⟩) = true := by
  decide +kernel

/-- 3:9 lid 2 onder c ("een niet in de vergunning vermelde persoon [is] exploitant of beheerder
geworden") is altijd ook een meldplichtige wijziging onder 3:10. Wie niet meldt, handelt
daarnaast in strijd met 3:10, en dat is een verplichte intrekkingsgrond (3:9 lid 1 onder c). -/
theorem art3_9_lid2_c_dan_meldplicht (v : art3_3_Vergunning) (f : art3_8_Gegevens)
    (h : f.exploitant ≠ v.gegevens.exploitant ∨ f.beheerder ≠ v.gegevens.beheerder) :
    art3_10_meldplichtig v f := by
  intro heq
  subst heq
  cases h <;> contradiction

/-- APV 3:10 tweede zin: "Deze verleent een gewijzigde vergunning, als het seksbedrijf aan de
vereisten voldoet." Nummer en geldigheidsduur blijven gelijk. -/
def art3_10_gewijzigd (v : art3_3_Vergunning) (f : art3_8_Gegevens) (voldoet : Bool) :
    Option art3_3_Vergunning :=
  if voldoet && f.exploitant == v.gegevens.exploitant then
    some { v with
      gegevens := { f with geldigTot := some v.geldigTot, nummer := v.gegevens.nummer }
      duurVermeld := rfl }
  else none

/-- Na een gewijzigde vergunning is er voor dezelfde gegevens geen meldplicht meer. -/
theorem art3_10_na_wijziging_geen_meldplicht (v w : art3_3_Vergunning) (f : art3_8_Gegevens)
    (hf : f.geldigTot = some v.geldigTot) (hn : f.nummer = v.gegevens.nummer)
    (h : art3_10_gewijzigd v f true = some w) : ¬ art3_10_meldplichtig w f := by
  unfold art3_10_gewijzigd at h
  split at h
  · cases h
    intro hne
    apply hne
    cases f; simp_all
  · contradiction

/-! ## APV 3:11 Verlenging vergunning -/

/-- APV 3:11 lid 1: actuele stukken die het bevoegde orgaan al heeft voldoen ook voor de
verlengingsaanvraag. Dezelfde toets van 3:6 en 3:15 lid 3 geldt daarna voor het dossier. -/
def art3_11_lid1_aanvraagVolledig (r : art3_6_Aanvraag) (bijOrgaan bijOrgaanBeheerder :
    List art3_6_Stukken) (aanvullendBijOrgaan planBijOrgaan : Bool) : Bool :=
  art3_6_volledig { r with
    stukken := r.stukken ++ bijOrgaan
    beheerder := r.beheerder.map fun (v, s) => (v, s ++ bijOrgaanBeheerder)
    aanvullendGeleverd := r.aanvullendGeleverd || aanvullendBijOrgaan
    bedrijfsplanOvergelegd := r.bedrijfsplanOvergelegd || planBijOrgaan }

/-- Wie bij de verlenging niets overlegt, kan volstaan met het dossier van het orgaan, maar niet met
een identiteitskaart die intussen is verlopen. -/
example :
    let r := { voorbeeldEscortAanvraag with stukken := [] }
    art3_11_lid1_aanvraagVolledig r [voorbeeldStukken] [] false false = true ∧
    art3_11_lid1_aanvraagVolledig r
      [{ voorbeeldStukken with identiteitsbewijs := .identiteitskaart false }] [] false false =
      false := by decide +kernel

/-- Verlenging onder de corresponderende vergunning- en weigeringsregels. Het dossier levert
het volledigheidsoordeel en de uitkomst van de discretionaire beoordeling. -/
def art3_11_lid1_verleng (v : art3_3_Vergunning) (s : art3_7_Situatie)
    (nieuwTot : Dag) (aanvraagVolledig discretionairGeweigerd : Bool) : Option art3_3_Vergunning :=
  if aanvraagVolledig && !discretionairGeweigerd && art3_5_lid3_verleenbaar v.gegevens.activiteit &&
      !art3_7_lid1_weigeren s then
    art3_3_lid8_verleng v nieuwTot
  else none

/-- APV 3:11 lid 2: "Als ten minste twaalf weken voorafgaand aan de vervaltermijn van de
vergunning verlenging van de vergunning is aangevraagd, blijft de vergunning van kracht totdat
op de aanvraag om verlenging is besloten." -/
def art3_11_lid2_vanKracht (v : art3_3_Vergunning) (aanvraag besluit : Option Dag) (t : Dag) :
    Prop :=
  v.verleend ≤ t ∧
    (t < v.geldigTot ∨
     ∃ a, aanvraag = some a ∧ a + weken 12 ≤ v.geldigTot ∧ ∀ b, besluit = some b → t < b)

theorem eersteVanaf_le (telt : Dag → Bool) :
    ∀ (n : Nat) (d : Dag), AlgemeneTermijnenwet.eersteVanaf telt n d ≤ d + n
  | 0, d => Nat.le_refl d
  | n + 1, d => by
    unfold AlgemeneTermijnenwet.eersteVanaf
    split
    · exact Nat.le_add_right ..
    · have := eersteVanaf_le telt n (d + 1)
      simp only [Dag] at *; omega

/-- Wie op tijd verlenging vraagt en tijdig een besluit krijgt (3:3 lid 3, van overeenkomstige
toepassing via 3:11 lid 1), heeft na de vervaldatum hoogstens twaalf weken "verlengde werking", plus
de verschuiving van de Algemene termijnenwet. -/
theorem art3_11_lid2_hoogstens_twaalf_weken_na_verval (v : art3_3_Vergunning) (a b t : Dag)
    (ver : art3_3_Verlenging) (htijdig : b ≤ art3_3_lid3_uitersteBeslisdatum a ver)
    (h : art3_11_lid2_vanKracht v (some a) (some b) t) :
    t < v.geldigTot + weken 12 + AlgemeneTermijnenwet.zoekruimte := by
  have hm := ver.maximaal
  have hv := eersteVanaf_le AlgemeneTermijnenwet.teltMee AlgemeneTermijnenwet.zoekruimte
    (art3_3_lid3_nominaleEinddag a ver)
  simp only [art3_3_lid3_uitersteBeslisdatum, AlgemeneTermijnenwet.verschuif] at htijdig
  have hb' := Nat.le_trans htijdig hv
  obtain ⟨_, h | ⟨a', ha, hop, hb⟩⟩ := h
  · exact Nat.lt_of_lt_of_le h (Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..))
  · cases ha
    have := hb b rfl
    simp only [art3_3_lid3_nominaleEinddag, weken, Dag] at *
    omega

/-- Zonder verdaging van de beslistermijn voegt 3:11 lid 2 niets toe als vóór het einde van de twaalf
weken beslist wordt: de vergunning vervalt dan nooit vóór het besluit. -/
theorem art3_11_lid2_zonder_verdaging_overbodig (v : art3_3_Vergunning) (a b t : Dag)
    (htijdig : b ≤ art3_3_lid3_nominaleEinddag a) (hop : a + weken 12 ≤ v.geldigTot)
    (ht : t < b) : t < v.geldigTot := by
  simp only [art3_3_lid3_nominaleEinddag, art3_3_geenVerlenging, weken, Dag] at *
  omega

/-- De Algemene termijnenwet maakt lid 2 ook zonder verdaging soms nodig. Aangevraagd op 5 januari
2024, precies twaalf weken voor het verval op Goede Vrijdag: het orgaan mag tot en met 2 april
beslissen, en tweede paasdag valt dan na het verval. Alleen lid 2 houdt de vergunning van kracht. -/
example :
    let v := { voorbeeldVergunning with
      verleend := 0, geldigTot := Datum.nr ⟨2024, 3, 29⟩, duurVermeld := rfl
      gegevens := { voorbeeldVergunning.gegevens with geldigTot := some (Datum.nr ⟨2024, 3, 29⟩) } }
    let a := Datum.nr ⟨2024, 1, 5⟩
    let paasmaandag := Datum.nr ⟨2024, 4, 1⟩
    paasmaandag < art3_3_lid3_uitersteBeslisdatum a ∧ v.vanKracht paasmaandag = false ∧
    v.vanKracht paasmaandag (some a) (some (Datum.nr ⟨2024, 4, 2⟩)) = true := by decide +kernel

/-- Te laat aangevraagd (minder dan twaalf weken voor het verval): geen verlengde werking. -/
theorem art3_11_lid2_te_laat_aangevraagd (v : art3_3_Vergunning) (a t : Dag) (besluit : Option Dag)
    (hlaat : v.geldigTot < a + weken 12) (h : art3_11_lid2_vanKracht v (some a) besluit t) :
    t < v.geldigTot := by
  obtain ⟨_, h | ⟨a', ha, hop, _⟩⟩ := h
  · exact h
  · cases ha
    exact False.elim (Nat.not_lt.mpr hop hlaat)

/-- 3:11 lid 1 past 3:5 en 3:7 toe op een verlenging. Letterlijk gelezen telt de eigen,
nog lopende vergunning dan mee in de stand. Is het maximum precies vol, dan moet een
verlenging verplicht worden geweigerd (3:7 lid 1 onder j), ook al komt er geen bedrijf bij.
Zie BEVINDINGEN_H3.md. -/
theorem art3_11_verlenging_bij_vol_maximum_geweigerd (s : art3_7_Situatie) (n : Nat)
    (hm : s.maxima.prostitutiebedrijven = some n) (hs : s.stand.prostitutiebedrijven = n)
    (hp : s.soort.prostitutie = true) : art3_7_lid1_weigeren s = true := by
  apply art3_7_lid1_j_maximum
  simp [art3_5_maximumBereikt, hm, hs, hp]

end Apv.H3
