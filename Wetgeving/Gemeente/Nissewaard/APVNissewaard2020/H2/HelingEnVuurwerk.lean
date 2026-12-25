import Basis.Verwijzing
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H1.Algemeen
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.Aanwijzing
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.Lokaal
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H2.Termijnen
import Wetgeving.Rijk.BesluitVervoerGevaarlijkeStoffen.H01.Vrijstellingen
import Wetgeving.Rijk.UitvoeringsbesluitArt437.H01.Handelaren
import Wetgeving.Rijk.Vuurwerkbesluit.H02.Consumentenvuurwerk
import Wetgeving.Rijk.WetMilieubeheer.H10.Afvalstoffen
import Wetgeving.Rijk.WetVervoerGevaarlijkeStoffen.H01.Reikwijdte
import Wetgeving.Rijk.WetWapensEnMunitie.H06.Verboden
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.GevaarEnVernieling

/-!
# Hoofdstuk 2, afdelingen 9 en 10 — heling, consumentenvuurwerk en carbid (2:66–2:73b)

Brontekst: `bron/tekst/H2.md`. Art. 2:69 en 2:70 zijn vervallen.

Wie handelaar is, beslist het Uitvoeringsbesluit ex artikel 437 Sr; wat consumentenvuurwerk is, het
Vuurwerkbesluit met de Regeling aanwijzing consumentenvuurwerk. Bij carbid rekenen de Wet milieubeheer,
de Wet wapens en munitie, de Wet vervoer gevaarlijke stoffen en het Wetboek van Strafrecht zelf uit of
zij in de situatie voorzien. Wat daarvan niet speelt, blijft leeg.
-/

namespace Wetgeving.APVNissewaard2020.H2

open Wetgeving
open H5 (Aanwijzingsbesluit Locatie)
open Wetgeving.UitvoeringsbesluitArt437 (Handelaar)

/-! ## 2:66 Definitie -/

/-- APV 2:66: de handelaar die het Uitvoeringsbesluit ex artikel 437 Sr aanwijst. -/
@[artikel "2:66"]
def art2_66_handelaar (h : Handelaar) : Bool := UitvoeringsbesluitArt437.art1_aangewezen h

/-- Dit is de handelaar van art. 437 lid 1 Sr. -/
theorem art2_66_is437 (h : Handelaar) :
    art2_66_handelaar h = true ↔
      WetboekVanStrafrecht.art437_lid1_handelaar UitvoeringsbesluitArt437.aanwijzing h := Iff.rfl

/-! ## 2:67 Verkoopregister -/

/-- Een goed dat de handelaar verkoopt of op andere wijze overdraagt. -/
@[artikel "2:67"]
structure Art2_67_Goed where
  gebruikt : Bool := false
  /-- Art. 437 lid 4 Sr (open normen): wegens aard of uitvoering, herkomst of staat niet algemeen
  gangbaar. -/
  afwijkendeAard : Bool := false
  afwijkendeHerkomst : Bool := false
  afwijkendeStaat : Bool := false
  deriving DecidableEq, Repr

/-- Lid 1: gebruikt of ongeregeld. De APV omschrijft "ongeregeld" niet; art. 437 lid 4 Sr wel. -/
def Art2_67_Goed.registerplichtig (g : Art2_67_Goed) : Bool :=
  g.gebruikt ||
    WetboekVanStrafrecht.art437_lid4_ongeregeld g.afwijkendeAard g.afwijkendeHerkomst g.afwijkendeStaat

/-- De aantekening van lid 1 onder a–e: welke gegevens zijn opgenomen. -/
@[artikel "2:67"]
structure Art2_67_Aantekening where
  a_volgnummer : Bool := true
  b_datum : Bool := true
  /-- c: omschrijving, met soort, merk en nummer voor zover van toepassing. -/
  c_omschrijving : Bool := true
  d_prijsOfVoorwaarden : Bool := true
  e_naamEnAdresVerkrijger : Bool := true
  /-- In het digitale opkopersregister, niet op papier. -/
  inDigitaalRegister : Bool := true
  /-- Onverwijld na de overdracht (open norm). -/
  onverwijld : Bool := true
  deriving DecidableEq, Repr

def Art2_67_Aantekening.voldoet (a : Art2_67_Aantekening) : Bool :=
  a.a_volgnummer && a.b_datum && a.c_omschrijving && a.d_prijsOfVoorwaarden &&
    a.e_naamEnAdresVerkrijger && a.inDigitaalRegister && a.onverwijld

/-- Een overdracht door de handelaar. -/
@[artikel "2:67"]
structure Art2_67_Situatie where
  handelaar : Handelaar
  goed : Art2_67_Goed
  dag : Dag
  aantekening : Option Art2_67_Aantekening
  /-- Lid 2: de looptijd van een vrijstelling van de burgemeester, ook als zij van rechtswege is
  ontstaan (`art2_67_lid3_vrijstellingVanRechtswege`). -/
  vrijstelling : Option Looptijd := none
  deriving DecidableEq, Repr

/-- APV 2:67 leden 1 en 2. -/
@[artikel "2:67"]
def art2_67_overtreding (s : Art2_67_Situatie) : Bool :=
  art2_66_handelaar s.handelaar && s.goed.registerplichtig &&
    !s.vrijstelling.any (·.geldtOp (Kalender.datumVan s.dag)) &&
    !s.aantekening.any (·.voldoet)

/-- Een handelaar in tweedehands goederen moet de verkoop van een gebruikte fiets aantekenen, op naam van
de koper en in het digitale register. Voor nieuwe, gangbare goederen of met een vrijstelling hoeft het
niet, en een winkel in alleen nieuwe kleding is geen handelaar. -/
example :
    let s : Art2_67_Situatie :=
      { handelaar := ⟨true, [.gebruikt]⟩, goed := { gebruikt := true }, dag := voorbeelddag.nr
        aantekening := none }
    art2_67_overtreding s = true ∧
    art2_67_overtreding { s with aantekening := some {} } = false ∧
    art2_67_overtreding { s with aantekening := some { e_naamEnAdresVerkrijger := false } } = true ∧
    art2_67_overtreding { s with aantekening := some { inDigitaalRegister := false } } = true ∧
    art2_67_overtreding { s with goed := {} } = false ∧
    art2_67_overtreding { s with goed := { afwijkendeHerkomst := true } } = true ∧
    art2_67_overtreding { s with vrijstelling := some ⟨⟨2024, 1, 1⟩, none⟩ } = false ∧
    art2_67_overtreding { s with handelaar := ⟨true, [.overig]⟩ } = false := by
  decide +kernel

/-- APV 2:67 lid 3: paragraaf 4.1.3.3 van de Awb is van toepassing. -/
@[artikel "2:67" 3]
def art2_67_lid3_lexSilentioPositivo : Dienstenwet.Regeling := .welVanToepassing

/-- APV 2:67 lid 3 en Awb 4:20b: de vrijstelling van rechtswege als er geen tijdig bekendgemaakt besluit
is. **Interpretatie:** 1:2 noemt alleen de vergunning en de ontheffing. Een vrijstelling op aanvraag van
één handelaar is naar haar aard een ontheffing; anders zou lid 3 geen beslistermijn hebben. -/
@[artikel "2:67" 3]
def art2_67_lid3_vrijstellingVanRechtswege (ontvangen : Dag) (v : H1.Verdaging)
    (opschortingen : List Awb.Opschorting) (peildag : Dag) (bekendgemaakt : Option Dag) :
    Option Awb.BeschikkingVanRechtswege :=
  H1.art1_2_beschikkingVanRechtswege
    { soort := .ontheffing, grondslag := ⟨2, 67, .geen⟩, ontvangen := ontvangen }
    v opschortingen { artikel := art2_67_lid3_lexSilentioPositivo } peildag bekendgemaakt

/-- Een aanvraag van 8 januari 2024 waarop op 1 april niet is beslist, geeft een vrijstelling; op
1 maart is de beslistermijn nog niet voorbij. -/
example :
    let vr (peildag : Datum) := art2_67_lid3_vrijstellingVanRechtswege (⟨2024, 1, 8⟩ : Datum).nr
      H1.geenVerdaging [] peildag.nr none
    (vr ⟨2024, 4, 1⟩).isSome = true ∧ vr ⟨2024, 3, 1⟩ = none := by decide +kernel

/-! ## 2:68 Voorschriften als bedoeld in art. 437ter Sr -/

/-- Onder a: wat de burgemeester moet weten. -/
@[artikel "2:68"]
inductive Art2_68_Aanleiding where
  /-- Sub 1: hij oefent het beroep uit, met vermelding van zijn woonadres en het adres van de vestiging. -/
  | uitoefening (woonadresVermeld vestigingsadresVermeld : Bool)
  /-- Sub 2. -/
  | adreswijziging
  /-- Sub 3. -/
  | einde
  /-- Sub 4: hij kan een goed verkrijgen dat redelijkerwijs van een misdrijf afkomstig is of verloren is
  (open norm). -/
  | verdachtGoed
  deriving DecidableEq, Repr

/-- Een aanleiding voor een kennisgeving, met de dag waarop zij zich voordeed. -/
@[artikel "2:68"]
structure Art2_68_Kennisgeving where
  aanleiding : Art2_68_Aanleiding
  opgetreden : Dag
  /-- De dag van de kennisgeving; `none`: niet gedaan. -/
  gedaan : Option Dag
  /-- Schriftelijk, via het digitale opkopersloket. -/
  viaDigitaalLoket : Bool := true
  deriving DecidableEq, Repr

/-- Onder a: de laatste dag. Vijf dagen, met de verlenging van de Algemene termijnenwet. -/
def Art2_68_Kennisgeving.uiterlijk (k : Art2_68_Kennisgeving) : Option Dag :=
  laatsteDag k.opgetreden (.dagen 5)

/-- De kennisgeving voldoet. Eerder melden dan de aanleiding mag ook. -/
def Art2_68_Kennisgeving.voldoet (k : Art2_68_Kennisgeving) : Bool :=
  k.viaDigitaalLoket && k.gedaan.any (fun d => k.uiterlijk.any fun e => decide (d ≤ e)) &&
    match k.aanleiding with
    | .uitoefening woon vestiging => woon && vestiging
    | _ => true

/-- Onder a is op dag `d` overtreden: de termijn is voorbij en er is geen goede kennisgeving. -/
def Art2_68_Kennisgeving.overtredenOp (k : Art2_68_Kennisgeving) (d : Dag) : Bool :=
  !k.voldoet && k.uiterlijk.any fun e => decide (e < d)

/-- Onder c: het kenteken aan de hoofdingang van een vestiging. -/
@[artikel "2:68"]
structure Art2_68_Vestiging where
  naamZichtbaar : Bool
  aardZichtbaar : Bool
  deriving DecidableEq, Repr

/-- Onder d: een door opkoop verkregen goed. -/
@[artikel "2:68"]
structure Art2_68_Opkoop where
  verkregen : Dag
  /-- De dag waarop het goed de deur uitging of is veranderd; `none`: nog niet. -/
  wegOfVeranderd : Option Dag := none
  deriving DecidableEq, Repr

/-- Onder d is overtreden: het goed is weg of veranderd binnen de vijf dagen. De dag van verkrijging telt
niet mee en de Algemene termijnenwet geldt ook hier (art. 145 Gemeentewet). -/
def Art2_68_Opkoop.teVroeg (o : Art2_68_Opkoop) : Bool :=
  o.wegOfVeranderd.any fun w => (laatsteDag o.verkregen (.dagen 5)).any fun e => decide (w ≤ e)

/-- De feiten bij 2:68 op een peildag. -/
@[artikel "2:68"]
structure Art2_68_Situatie where
  handelaar : Handelaar
  peildag : Dag
  kennisgevingen : List Art2_68_Kennisgeving := []
  /-- Onder b: de burgemeester heeft om inzage gevraagd, en die is op de eerste aanvraag gegeven. -/
  inzageGevraagd : Bool := false
  inzageGegeven : Bool := false
  vestigingen : List Art2_68_Vestiging := []
  opkoop : List Art2_68_Opkoop := []
  deriving DecidableEq, Repr

/-- APV 2:68 onder a–d: een van de verplichtingen is niet nagekomen. -/
@[artikel "2:68"]
def art2_68_overtreding (s : Art2_68_Situatie) : Bool :=
  art2_66_handelaar s.handelaar &&
    (s.kennisgevingen.any (·.overtredenOp s.peildag) || (s.inzageGevraagd && !s.inzageGegeven) ||
      s.vestigingen.any (fun v => !(v.naamZichtbaar && v.aardZichtbaar)) || s.opkoop.any (·.teVroeg))

/-- Vijf dagen na vrijdag 2 februari 2024 is woensdag 7 februari. Een goed dat op 7 februari doorverkocht
wordt is te vroeg weg, op 8 februari niet. -/
example :
    let h : Handelaar := ⟨true, [.gebruikt]⟩
    let vr := (⟨2024, 2, 2⟩ : Datum).nr
    let k : Art2_68_Kennisgeving := ⟨.uitoefening true true, vr, some (vr + 5), true⟩
    let s : Art2_68_Situatie := { handelaar := h, peildag := voorbeelddag.nr }
    art2_68_overtreding { s with kennisgevingen := [k] } = false ∧
    art2_68_overtreding { s with kennisgevingen := [{ k with gedaan := some (vr + 6) }] } = true ∧
    art2_68_overtreding { s with kennisgevingen := [{ k with gedaan := none }] } = true ∧
    art2_68_overtreding { s with peildag := vr + 5, kennisgevingen := [{ k with gedaan := none }] } =
      false ∧
    art2_68_overtreding { s with
      kennisgevingen := [{ k with aanleiding := .uitoefening false true }] } = true ∧
    art2_68_overtreding { s with inzageGevraagd := true } = true ∧
    art2_68_overtreding { s with vestigingen := [⟨true, false⟩] } = true ∧
    art2_68_overtreding { s with opkoop := [⟨vr, some (vr + 5)⟩] } = true ∧
    art2_68_overtreding { s with opkoop := [⟨vr, some (vr + 6)⟩] } = false := by
  decide +kernel

/-- 2:67 en 2:68 staan niet in 6:1. Zij zijn een verordening ter bestrijding van heling: de handelaar die
ze overtreedt is strafbaar volgens art. 437ter lid 1 Sr. -/
theorem art2_67_2_68_strafbaar_via_437ter (s : Art2_67_Situatie) (t : Art2_68_Situatie)
    (h : s.handelaar = t.handelaar)
    (ho : art2_67_overtreding s = true ∨ art2_68_overtreding t = true) :
    WetboekVanStrafrecht.art437ter_lid1_strafbaar UitvoeringsbesluitArt437.aanwijzing t.handelaar
      (art2_67_overtreding s = true ∨ art2_68_overtreding t = true) := by
  refine ⟨?_, ho⟩
  rcases ho with ho | ho
  · simp only [art2_67_overtreding, Bool.and_eq_true] at ho
    exact h ▸ ho.1.1.1
  · simp only [art2_68_overtreding, Bool.and_eq_true] at ho
    exact ho.1

/-- **Bevinding.** Art. 437ter lid 2 Sr vraagt de kennisgeving van het opkopen vooraf. 2:68 onder a laat
nog vijf dagen na de start. Wie op dag drie meldt, houdt zich aan de APV en is toch strafbaar. -/
theorem art2_68_a_ruimerDan437ter :
    let start := (⟨2024, 2, 5⟩ : Datum).nr
    let k : Art2_68_Kennisgeving := ⟨.uitoefening true true, start, some (start + 3), true⟩
    k.voldoet = true ∧
      WetboekVanStrafrecht.art437ter_lid2_strafbaar true (k.gedaan.any fun d => decide (d < start)) =
        true := by
  decide +kernel

/-! ## 2:71 Definitie -/

/-- APV 2:71: vuurwerk van categorie F1, F2 of F3 dat op grond van art. 2.1.1 van het Vuurwerkbesluit is
aangewezen. -/
@[artikel "2:71"]
def art2_71_consumentenvuurwerk (a : Vuurwerkbesluit.PyrotechnischArtikel) : Bool :=
  (a.categorie == .f1 || a.categorie == .f2 || a.categorie == .f3) && Vuurwerkbesluit.art2_1_1_aangewezen a

/-- **Bevinding.** De ministeriële regeling wijst alleen F1 en F2 aan. F3 in 2:71 heeft dus geen
betekenis en het begrip is hetzelfde als in het Vuurwerkbesluit. -/
theorem art2_71_isVuurwerkbesluit (a : Vuurwerkbesluit.PyrotechnischArtikel) :
    art2_71_consumentenvuurwerk a = Vuurwerkbesluit.art1_1_1_consumentenvuurwerk a := by
  cases h : Vuurwerkbesluit.art2_1_1_aangewezen a with
  | false => simp [art2_71_consumentenvuurwerk, Vuurwerkbesluit.art1_1_1_consumentenvuurwerk, h]
  | true =>
    have hc := Vuurwerkbesluit.art2_1_1_aangewezen_consumentenvuurwerk a h
    rw [hc]
    simp only [Vuurwerkbesluit.art1_1_1_consumentenvuurwerk, Bool.and_eq_true, Bool.or_eq_true] at hc
    simp only [art2_71_consumentenvuurwerk, h, Bool.and_true, Bool.or_eq_true]
    exact .inl hc.1

/-- Een sterretje van 20 gram (F2), voor voorbeelden. -/
def voorbeeldSterretje : Vuurwerkbesluit.PyrotechnischArtikel :=
  { categorie := .f2
    samenstelling := some ⟨.enkel (.los
      { soort := .sterretje, categorie := .f2,
        gewicht := RegelingAanwijzingConsumentenvuurwerk.gram 20 }), {}⟩ }

/-- Vuurwerk van F3 of F4 is geen consumentenvuurwerk; een sterretje van F2 wel. -/
example : art2_71_consumentenvuurwerk voorbeeldSterretje = true ∧
    art2_71_consumentenvuurwerk { voorbeeldSterretje with categorie := .f3 } = false ∧
    art2_71_consumentenvuurwerk { categorie := .f4 } = false := by decide

/-! ## 2:72 Ter beschikking stellen van consumentenvuurwerk -/

/-- De feiten bij 2:72. -/
@[artikel "2:72"]
structure Art2_72_Situatie where
  artikel : Vuurwerkbesluit.PyrotechnischArtikel
  dag : Dag
  /-- In de uitoefening van een bedrijf of nevenbedrijf. -/
  bedrijfOfNevenbedrijf : Bool
  terBeschikkingGesteld : Bool := false
  /-- Aanwezig gehouden om ter beschikking te stellen. -/
  daarvoorAanwezig : Bool := false
  /-- De looptijd van de vergunning van het college. -/
  vergunning : Option Looptijd := none
  deriving DecidableEq, Repr

/-- APV 2:72 lid 1. -/
@[artikel "2:72" 1]
def art2_72_overtreding (s : Art2_72_Situatie) : Bool :=
  art2_71_consumentenvuurwerk s.artikel && s.bedrijfOfNevenbedrijf &&
    (s.terBeschikkingGesteld || s.daarvoorAanwezig) &&
    !s.vergunning.any (·.geldtOp (Kalender.datumVan s.dag))

/-- APV 2:72 lid 2: geen vergunning van rechtswege. -/
@[artikel "2:72" 2]
def art2_72_lid2_lexSilentioPositivo : Dienstenwet.Regeling := .nietVanToepassing

/-- Ook een voorraad vraagt een vergunning. Een particulier valt niet onder 2:72, en professioneel vuurwerk
(F4) ook niet: dat regelt het Vuurwerkbesluit. -/
example :
    let s : Art2_72_Situatie :=
      { artikel := voorbeeldSterretje, dag := (⟨2023, 12, 29⟩ : Datum).nr, bedrijfOfNevenbedrijf := true
        daarvoorAanwezig := true }
    art2_72_overtreding s = true ∧
    art2_72_overtreding { s with vergunning := some ⟨⟨2023, 12, 1⟩, some ⟨2023, 12, 31⟩⟩ } = false ∧
    art2_72_overtreding { s with bedrijfOfNevenbedrijf := false } = false ∧
    art2_72_overtreding { s with artikel := { categorie := .f4 } } = false := by decide +kernel

/-- **Bevinding.** De kop spreekt van "de verkoopdagen", lid 1 niet: het verbod geldt het hele jaar. Dat
raakt vooral fop- en schertsvuurwerk, dat volgens art. 2.3.7 van het Vuurwerkbesluit ook buiten 29–31
december verkocht mag worden. Zonder vergunning van het college mag het in Nissewaard niet. -/
theorem art2_72_heleJaar :
    let zomer : Vuurwerkbesluit.Verkoop :=
      { artikel := voorbeeldSterretje, moment := { maand := 7, dag := 1, weekdag := 0 }
        gewichtGram := 100, leeftijdKoper := 18, bedrijfsmatig := true, inVerkoopruimte := true
        metBrilLontEnInstructies := false }
    Vuurwerkbesluit.verkoopAanParticulier_verboden zomer = false ∧
      art2_72_overtreding
        { artikel := zomer.artikel, dag := (⟨2024, 7, 1⟩ : Datum).nr
          bedrijfOfNevenbedrijf := true, terBeschikkingGesteld := true } = true := by
  decide +kernel

/-! ## 2:73 Gebruik van consumentenvuurwerk -/

/-- De feiten bij het gebruiken (afsteken) van vuurwerk. -/
@[artikel "2:73"]
structure Art2_73_Situatie where
  artikel : Vuurwerkbesluit.PyrotechnischArtikel
  plaats : H1.Plaats
  locatie : Locatie
  dag : Dag
  /-- Lid 2 (open norm): het gebruik kan gevaar, schade of overlast veroorzaken. -/
  kanGevaarSchadeOfOverlast : Bool := false
  /-- Art. 429 onder 1° Sr: zo dicht bij gebouwen of goederen dat brandgevaar kan ontstaan. -/
  brandgevaarDoorAfstand : Bool := false
  deriving DecidableEq, Repr

/-- APV 2:73 lid 1: een plaats die het college heeft aangewezen. Er is geen aanwijzingsbesluit gevonden;
`besluiten` is invoer. -/
@[artikel "2:73" 1]
def art2_73_lid1_verboden (besluiten : List Aanwijzingsbesluit) (s : Art2_73_Situatie) : Bool :=
  art2_71_consumentenvuurwerk s.artikel && aangewezenDoor .college besluiten s.locatie s.dag

/-- APV 2:73 lid 2: een openbare plaats, als het gevaar, schade of overlast kan veroorzaken. -/
@[artikel "2:73" 2]
def art2_73_lid2_verboden (s : Art2_73_Situatie) : Bool :=
  art2_71_consumentenvuurwerk s.artikel && decide (H1.art1_1_openbarePlaats s.plaats) &&
    s.kanGevaarSchadeOfOverlast

/-- APV 2:73 lid 3: art. 429 onder 1° Sr voorziet in de situatie. -/
@[artikel "2:73" 3]
def art2_73_lid3_voorzien (s : Art2_73_Situatie) : Bool :=
  WetboekVanStrafrecht.art429_onder1_vervuld ⟨some .vuurwerkOntsteken, s.brandgevaarDoorAfstand⟩

/-- APV 2:73. -/
@[artikel "2:73"]
def art2_73_overtreding (besluiten : List Aanwijzingsbesluit) (s : Art2_73_Situatie) : Bool :=
  (art2_73_lid1_verboden besluiten s || art2_73_lid2_verboden s) && !art2_73_lid3_voorzien s

/-- Zonder besluit blijft alleen lid 2 over. -/
theorem art2_73_zonderBesluit (s : Art2_73_Situatie) :
    art2_73_overtreding [] s = (art2_73_lid2_verboden s && !s.brandgevaarDoorAfstand) := by
  simp [art2_73_overtreding, art2_73_lid1_verboden, art2_73_lid3_voorzien,
    WetboekVanStrafrecht.art429_onder1_vervuld]

/-- Een sterretje in het plantsoen mag, tenzij het gevaar of overlast kan geven of het college de plaats
heeft aangewezen. Bij brandgevaar voor gebouwen geldt het Wetboek van Strafrecht. -/
example :
    let b : Aanwijzingsbesluit := { voorbeeldAanwijzing with orgaan := .college }
    let s : Art2_73_Situatie :=
      { artikel := voorbeeldSterretje, plaats := H1.voorbeeldPlantsoen, locatie := "Raadhuislaan"
        dag := voorbeelddag.nr }
    art2_73_overtreding [] s = false ∧ art2_73_overtreding [b] s = true ∧
    art2_73_overtreding [] { s with kanGevaarSchadeOfOverlast := true } = true ∧
    art2_73_overtreding [b] { s with kanGevaarSchadeOfOverlast := true, brandgevaarDoorAfstand := true } =
      false ∧
    art2_73_overtreding [b] { s with artikel := { categorie := .f4 } } = false := by
  decide +kernel

/-- **Bevinding.** De kop noemt de jaarwisseling, de leden niet. Buiten het tijdvak van art. 2.3.6 van het
Vuurwerkbesluit is afsteken al landelijk verboden; 2:73 voegt vooral iets toe binnen dat tijdvak en voor
fop- en schertsvuurwerk, waarvoor art. 2.3.6 niet geldt. -/
theorem art2_73_fopEnSchertsHeleJaar :
    Vuurwerkbesluit.art2_3_6_verboden
        { artikel := voorbeeldSterretje, moment := { maand := 2, dag := 9, weekdag := 4 } } = false ∧
      art2_73_overtreding []
        { artikel := voorbeeldSterretje, plaats := H1.voorbeeldPlantsoen, locatie := "park"
          dag := voorbeelddag.nr, kanGevaarSchadeOfOverlast := true } = true := by
  decide +kernel

/-! ## 2:73a Carbidschieten -/

/-- Welk gas wordt verbrand. -/
@[artikel "2:73a"]
inductive Art2_73a_Gas where
  /-- Acetyleengas uit een reactie van carbid met water. -/
  | acetyleenUitCarbid
  /-- Een gasmengsel met vergelijkbare eigenschappen (open norm). -/
  | vergelijkbaarMengsel
  | ander
  deriving DecidableEq, Repr

/-- Lid 2 en 3: de ontheffing van het college, met een locatie en een tijdvak. -/
@[artikel "2:73a"]
structure Art2_73a_Ontheffing where
  locatie : Locatie
  begin : Moment
  /-- Tot dit moment. -/
  eind : Moment

/-- Lid 2: het tijdvak valt tussen 31 december 10.00 uur en 1 januari 02.00 uur daarna. -/
def Art2_73a_Ontheffing.binnenJaarwisseling (o : Art2_73a_Ontheffing) : Bool :=
  let jaar := if o.begin.datum.maand == 12 then o.begin.datum.jaar else o.begin.datum.jaar - 1
  decide ((Moment.op ⟨jaar, 12, 31⟩ 10 0).tijdstip ≤ o.begin.tijdstip) &&
    decide (o.eind.tijdstip ≤ (Moment.op ⟨jaar + 1, 1, 1⟩ 2 0).tijdstip)

/-- De feiten bij het carbidschieten. -/
@[artikel "2:73a"]
structure Art2_73a_Situatie where
  gas : Art2_73a_Gas := .acetyleenUitCarbid
  /-- Op explosieve wijze verbrand. -/
  explosief : Bool := true
  locatie : Locatie
  moment : Moment
  ontheffing : Option Art2_73a_Ontheffing := none
  /-- Lid 3 a (open norm): hij weet of had kunnen vermoeden dat gevaar, schade of hinder kan optreden. -/
  gevaarSchadeOfHinderTeVermoeden : Bool := false
  /-- Lid 3 b: de afstand van elke gebruikte of gebruiksklare bus tot de schietplaats. -/
  bussen : List Cm := [0]
  /-- Lid 3 c. -/
  vrijSchootsveld : Cm := meter 75
  openbaarPadOfWegInSchootsveld : Bool := false
  /-- Lid 5: de situatie voor de Wet milieubeheer, als er een afvalstof bij is betrokken. -/
  afval : Option WetMilieubeheer.Situatie := none
  /-- Lid 5: het voorwerp waarmee wordt geschoten, volgens de Wet wapens en munitie. Een melkbus is geen
  wapen. -/
  voorwerp : WetWapensEnMunitie.Voorwerp := { aard := .ander }
  /-- Lid 5: de feiten voor het Wetboek van Strafrecht. -/
  sr : WetboekVanStrafrecht.Situatie := {}

/-- APV 2:73a lid 1. -/
@[artikel "2:73a" 1]
def art2_73a_lid1_verboden (s : Art2_73a_Situatie) : Bool := s.gas != .ander && s.explosief

/-- APV 2:73a lid 3 onder a–c: de voorwaarden die in ieder geval gelden. -/
@[artikel "2:73a" 3]
def art2_73a_lid3_voorwaarden (s : Art2_73a_Situatie) : Bool :=
  !s.gevaarSchadeOfHinderTeVermoeden &&
    decide ((s.bussen.filter fun a => decide (a ≤ meter 100)).length ≤ 2) &&
    decide (meter 75 ≤ s.vrijSchootsveld) && !s.openbaarPadOfWegInSchootsveld

/-- APV 2:73a leden 2 en 3: een geldige ontheffing voor deze plaats en dit moment, en de voorwaarden zijn
nageleefd. -/
@[artikel "2:73a"]
def art2_73a_ontheven (s : Art2_73a_Situatie) : Bool :=
  s.ontheffing.any (fun o => o.binnenJaarwisseling && o.locatie == s.locatie &&
    decide (o.begin.tijdstip ≤ s.moment.tijdstip) && decide (s.moment.tijdstip < o.eind.tijdstip)) &&
    art2_73a_lid3_voorwaarden s

/-- De Wet milieubeheer voorziet in de situatie, in de tekst van die dag: vanaf 1 januari 2024 met de
Omgevingswet. -/
def wmVoorziet (s : Option WetMilieubeheer.Situatie) (dag : Dag) : Bool :=
  s.any (WetMilieubeheer.voorziet
    (if dag < (⟨2024, 1, 1⟩ : Datum).nr then .december2023 else .februari2024))

/-- APV 2:73a lid 5: de Wet milieubeheer, de Wet wapens en munitie of het Wetboek van Strafrecht voorziet
in de situatie. -/
@[artikel "2:73a" 5]
def art2_73a_lid5_voorzien (s : Art2_73a_Situatie) : Bool :=
  wmVoorziet s.afval s.moment.dag || WetWapensEnMunitie.voorwerp_voorziet s.voorwerp || s.sr.voorziet

/-- APV 2:73a. -/
@[artikel "2:73a"]
def art2_73a_overtreding (s : Art2_73a_Situatie) : Bool :=
  art2_73a_lid1_verboden s && !art2_73a_ontheven s && !art2_73a_lid5_voorzien s

/-- APV 2:73a lid 4: geen ontheffing van rechtswege. -/
@[artikel "2:73a" 4]
def art2_73a_lid4_lexSilentioPositivo : Dienstenwet.Regeling := .nietVanToepassing

/-- Carbidschieten op oudjaarsmiddag 2023 in een weiland, zonder ontheffing. -/
def voorbeeldCarbid : Art2_73a_Situatie :=
  { locatie := "weiland Hekelingen", moment := .op ⟨2023, 12, 31⟩ 15 0 }

/-- Met een ontheffing voor die middag mag het. Niet elders, niet na afloop, niet met drie bussen of een te
kort schootsveld. Een ontheffing voor Pasen kan het college niet geven. -/
example :
    let o : Art2_73a_Ontheffing :=
      ⟨"weiland Hekelingen", .op ⟨2023, 12, 31⟩ 10 0, .op ⟨2024, 1, 1⟩ 2 0⟩
    let s := { voorbeeldCarbid with ontheffing := some o }
    art2_73a_overtreding voorbeeldCarbid = true ∧ art2_73a_overtreding s = false ∧
    art2_73a_overtreding { s with moment := .op ⟨2024, 1, 1⟩ 1 59 } = false ∧
    art2_73a_overtreding { s with moment := .op ⟨2024, 1, 1⟩ 2 0 } = true ∧
    art2_73a_overtreding { s with locatie := "elders" } = true ∧
    art2_73a_overtreding { s with bussen := [0, meter 5, meter 100] } = true ∧
    art2_73a_overtreding { s with bussen := [0, meter 5, meter 101] } = false ∧
    art2_73a_overtreding { s with vrijSchootsveld := meter 74 } = true ∧
    art2_73a_overtreding { s with
      moment := .op ⟨2024, 4, 1⟩ 15 0
      ontheffing := some ⟨o.locatie, .op ⟨2024, 4, 1⟩ 10 0, .op ⟨2024, 4, 1⟩ 20 0⟩ } = true ∧
    art2_73a_overtreding { voorbeeldCarbid with gas := .ander } = false := by
  decide +kernel

/-- **Bevinding.** Lid 5 maakt het verbod kleiner naarmate het schieten erger is. Zonder ontheffing is
schieten in een leeg weiland verboden door de APV. Verstoort hetzelfde schieten de nachtrust, is er gevaar
voor goederen te duchten of is de bus een wapen, dan wijkt het APV-verbod en gelden de andere wetten. -/
theorem art2_73a_wijktBijErgereGevallen :
    art2_73a_overtreding voorbeeldCarbid = true ∧
    art2_73a_overtreding { voorbeeldCarbid with sr := { burengerucht := some ⟨true, true⟩ } } = false ∧
    art2_73a_overtreding { voorbeeldCarbid with
      sr := { brandOfOntploffing :=
                some ⟨true, .opzet, { teDuchten := { gemeenGevaarGoederen := true } }⟩ } } = false ∧
    art2_73a_overtreding { voorbeeldCarbid with voorwerp := { aard := .brandOfOntploffing false } } =
      false := by
  decide +kernel

/-- De Wet milieubeheer gaat alleen over afvalstoffen; carbid dat iemand wil gebruiken is dat niet. -/
theorem wmVoorziet_geenAfval (s : WetMilieubeheer.Situatie) (d : Dag)
    (h : WetMilieubeheer.art1_1_afvalstof s.voorwerp = false) : wmVoorziet (some s) d = false := by
  simp [wmVoorziet, WetMilieubeheer.geenAfvalstof_voorzietNiet _ s h]

/-! ## 2:73b Vervoeren of bij zich hebben van carbid -/

/-- Wat iemand vervoert of bij zich heeft. -/
@[artikel "2:73b"]
inductive Art2_73b_Zaak where
  | carbid
  /-- Een stof die een gasmengsel met vergelijkbare eigenschappen geeft. -/
  | soortgelijkeStof (stof : WetVervoerGevaarlijkeStoffen.Stof)
  /-- "[of voorwerpen]": een voorwerp voor carbidschieten, zoals een melkbus. -/
  | voorwerp
  deriving DecidableEq, Repr

/-- De stof voor de Wet vervoer gevaarlijke stoffen. -/
def Art2_73b_Zaak.stof : Art2_73b_Zaak → WetVervoerGevaarlijkeStoffen.Stof
  | .carbid => WetVervoerGevaarlijkeStoffen.carbid
  | .soortgelijkeStof s => s
  | .voorwerp => {}

/-- De feiten bij 2:73b. -/
@[artikel "2:73b"]
structure Art2_73b_Situatie where
  zaak : Art2_73b_Zaak
  plaats : H1.Plaats
  dag : Dag
  /-- Vervoert hij het, of heeft hij het alleen bij zich? -/
  vervoert : Bool := false
  /-- Waarmee hij zich verplaatst. -/
  middel : WetVervoerGevaarlijkeStoffen.Middel := .teVoet
  /-- Lid 1 (open norm): het gebruik dat gelet op de aard of de omstandigheden redelijkerwijs kan worden
  aangenomen; `none`: niets in de zin van 2:73a. Of dat gebruik in strijd is met 2:73a, beslist dat
  artikel. -/
  verwachtGebruik : Option Art2_73a_Situatie
  /-- Lid 2: het carbid is bij hem afgeleverd en hij is nog onderweg naar huis. -/
  onderwegNaAflevering : Bool := false
  /-- Lid 2: hij maakt aannemelijk dat hij het carbid voor beroep of bedrijf nodig heeft. -/
  voorBeroepOfBedrijf : Bool := false
  /-- Lid 3, zoals bij 2:73a. -/
  afval : Option WetMilieubeheer.Situatie := none
  voorwerp : WetWapensEnMunitie.Voorwerp := { aard := .ander }
  sr : WetboekVanStrafrecht.Situatie := {}

/-- De handeling voor de Wet vervoer gevaarlijke stoffen. -/
def Art2_73b_Situatie.vervoer (s : Art2_73b_Situatie) : WetVervoerGevaarlijkeStoffen.Vervoer where
  stof := s.zaak.stof
  handeling := if s.vervoert then .vervoeren else .geen
  middel := s.middel

/-- APV 2:73b lid 1. -/
@[artikel "2:73b" 1]
def art2_73b_lid1_verboden (s : Art2_73b_Situatie) : Bool :=
  decide (H1.art1_1_openbarePlaats s.plaats) && s.verwachtGebruik.any art2_73a_overtreding

/-- APV 2:73b lid 2. De uitzonderingen noemen alleen carbid, niet de soortgelijke stoffen en voorwerpen. -/
@[artikel "2:73b" 2]
def art2_73b_lid2_uitgezonderd (s : Art2_73b_Situatie) : Bool :=
  s.zaak == .carbid && (s.onderwegNaAflevering || s.voorBeroepOfBedrijf)

/-- APV 2:73b lid 3: een van de vier wetten voorziet in de situatie. -/
@[artikel "2:73b" 3]
def art2_73b_lid3_voorzien (s : Art2_73b_Situatie) : Bool :=
  wmVoorziet s.afval s.dag || WetWapensEnMunitie.voorwerp_voorziet s.voorwerp ||
    WetVervoerGevaarlijkeStoffen.art2_vanToepassing s.vervoer || s.sr.voorziet

/-- APV 2:73b. -/
@[artikel "2:73b"]
def art2_73b_overtreding (s : Art2_73b_Situatie) : Bool :=
  art2_73b_lid1_verboden s && !art2_73b_lid2_uitgezonderd s && !art2_73b_lid3_voorzien s

/-- Met carbid op de fiets naar een plek zonder ontheffing is verboden. Met een ontheffing voor die plek,
voor het werk of op weg naar huis na aflevering mag het. De melkbus zelf kent die laatste uitzonderingen
niet. -/
example :
    let s : Art2_73b_Situatie :=
      { zaak := .carbid, plaats := H1.voorbeeldPlantsoen, dag := (⟨2023, 12, 31⟩ : Datum).nr
        vervoert := true, middel := .minderDanVierWielen, verwachtGebruik := some voorbeeldCarbid }
    let o : Art2_73a_Ontheffing :=
      ⟨"weiland Hekelingen", .op ⟨2023, 12, 31⟩ 10 0, .op ⟨2024, 1, 1⟩ 2 0⟩
    art2_73b_overtreding s = true ∧
    art2_73b_overtreding { s with
      verwachtGebruik := some { voorbeeldCarbid with ontheffing := some o } } = false ∧
    art2_73b_overtreding { s with verwachtGebruik := none } = false ∧
    art2_73b_overtreding { s with voorBeroepOfBedrijf := true } = false ∧
    art2_73b_overtreding { s with onderwegNaAflevering := true } = false ∧
    art2_73b_overtreding { s with zaak := .voorwerp, voorBeroepOfBedrijf := true } = true := by
  decide +kernel

/-- **Bevinding.** De Wet vervoer gevaarlijke stoffen geldt voor carbid in een auto of aanhangwagen, dus
2:73b geldt daar nooit: alleen wie te voet, op de fiets of op een bromfiets gaat valt onder de APV. De
vrijstelling voor huishoudelijk gebruik in het Besluit vervoer gevaarlijke stoffen helpt de schutter in de
auto niet, zodat voor hem de gewone vervoersregels gelden. -/
theorem art2_73b_inAuto (s : Art2_73b_Situatie) (redelijkeHoeveelheid : Bool)
    (hz : s.zaak = .carbid) (hv : s.vervoert = true)
    (hm : WetVervoerGevaarlijkeStoffen.art1_vervoermiddel s.middel = true) :
    art2_73b_overtreding s = false ∧
      BesluitVervoerGevaarlijkeStoffen.art4_lid1_toegestaan
        (.g_huishoudelijk false false redelijkeHoeveelheid) = false := by
  have : WetVervoerGevaarlijkeStoffen.art2_vanToepassing s.vervoer = true := by
    simp only [Art2_73b_Situatie.vervoer, hz, hv, Art2_73b_Zaak.stof, ite_true]
    exact (WetVervoerGevaarlijkeStoffen.carbid_vervoermiddel s.middel).trans hm
  exact ⟨by simp [art2_73b_overtreding, art2_73b_lid3_voorzien, this],
    BesluitVervoerGevaarlijkeStoffen.art4_carbidschieten redelijkeHoeveelheid⟩

end Wetgeving.APVNissewaard2020.H2
