import ApvNissewaard.Basis.Tijd
import ApvNissewaard.H1.Definities
import ApvNissewaard.H3.Begrippen
import wetgeving.AVG.H02.Bewaren
import wetgeving.AlgemeneWetInzakeRijksbelastingen.H08.Administratie
import wetgeving.Arbeidsomstandighedenwet.H03.Bedrijfshulpverlening
import wetgeving.BurgerlijkWetboek.Boek2.Administratie
import wetgeving.HygienerichtlijnSeksbedrijven.H01.Normen
import wetgeving.VerordeningMedischeHulpmiddelen.H02.CEMarkering
import wetgeving.Vreemdelingenwet2000.H03.Verblijf

/-! # APV 3:12–3:22 — Uitoefening en overige bepalingen -/

namespace Apv.H3

open Apv
open Wetgeving

/-- 3:12 lid 1. Een vergunning kan een ruimer of beperkter sluitingsrooster vastleggen. -/
def art3_12_gesloten (tijd : Moment) (vergunningSluitingsrooster : Option (Moment → Bool)) :
    Bool :=
  match vergunningSluitingsrooster with
  | some rooster => rooster tijd
  | none => decide (tussen (hm 1 0) (hm 10 0) tijd.minuut)

def art3_12_lid1_overtreding (gesloten openVoorBezoekers laatBezoekerToe laatBezoekerVerblijven :
    Bool) : Bool :=
  gesloten && (openVoorBezoekers || laatBezoekerToe || laatBezoekerVerblijven)

def art3_12_lid2_overtreding (gesloten bezoekerAanwezig : Bool) : Bool :=
  gesloten && bezoekerAanwezig

/-- 3:12 lid 3: toelaten of laten verblijven van iemand die op dag `op` nog geen 18 is. -/
def art3_12_lid3_overtreding (geboren op : Datum) (laatToe laatVerblijven : Bool) : Bool :=
  !geboren.leeftijdBereikt op 18 && (laatToe || laatVerblijven)

/-- Op de achttiende verjaardag mag iemand binnen, de dag ervoor niet. -/
example : art3_12_lid3_overtreding ⟨2006, 2, 9⟩ peildatum true false = false ∧
    art3_12_lid3_overtreding ⟨2006, 2, 10⟩ peildatum true false = true := by decide

example : art3_12_gesloten (.inPeilweek .maandag 1 0) none = true := by decide
example : art3_12_gesloten (.inPeilweek .maandag 10 0) none = false := by decide

structure art3_13_Advertentie where
  telefoonnummers : List Nat
  vergunningnummer : Option Nat
  bedrijfsnaamVermeld : Bool
  biedtOnveiligeSeksAan : Bool
  garandeertSoaVrij : Bool

def art3_13_a_overtreding (ad : art3_13_Advertentie) (telefoon nummer : Nat) : Bool :=
  !(ad.telefoonnummers.contains telefoon && ad.vergunningnummer == some nummer &&
    ad.bedrijfsnaamVermeld)

def art3_13_b_overtreding (ad : art3_13_Advertentie) (telefoon : Nat) : Bool :=
  ad.telefoonnummers.any (· != telefoon)

example :
    let advertentie : art3_13_Advertentie := ⟨[10, 11], some 1, true, false, false⟩
    art3_13_a_overtreding advertentie 10 1 = false ∧
      art3_13_b_overtreding advertentie 10 = true := by decide

def art3_13_c_overtreding (ad : art3_13_Advertentie) (a : Activiteit) : Bool :=
  decide (art3_2_prostitutiebedrijf a) && (ad.biedtOnveiligeSeksAan || ad.garandeertSoaVrij)

/-- Een prostituee of andere medewerker, met de feiten die 3:7 lid 1 onder g en 3:14 lid 1
gebruiken. -/
structure Werkzame where
  geboren : Datum
  verblijf : Vreemdelingenwet2000.Verblijf := { status := .nederlander }
  /-- Werkt buiten de beperking waaronder de verblijfsvergunning is verleend (art. 14 lid 3
  Vreemdelingenwet 2000). Een vaststelling per geval. -/
  arbeidBuitenBeperking : Bool := false
  deriving DecidableEq, Repr

/-- Verblijft of werkt op dag `op` in strijd met het bepaalde bij of krachtens de
Vreemdelingenwet 2000. -/
def Werkzame.strijdVreemdelingenwet (w : Werkzame) (op : Datum) : Bool :=
  Vreemdelingenwet2000.verblijftOfWerktInStrijd w.verblijf op.nr w.arbeidBuitenBeperking

/-- 3:14 lid 1: de exploitant laat een prostituee werken die nog geen 21 is (a) of in Nederland
verblijft of werkt in strijd met de Vreemdelingenwet 2000 (b). -/
def art3_14_lid1_overtreding (laatWerken : Bool) (prostituee : Werkzame) (op : Datum) : Bool :=
  laatWerken && (!prostituee.geboren.leeftijdBereikt op 21 || prostituee.strijdVreemdelingenwet op)

/-- Een Nederlandse prostituee van 21 mag werken, een van 20 niet. Een vreemdeling zonder
verblijfsrecht mag niet werken, een Unieburger wel. -/
example :
    let w : Werkzame := { geboren := ⟨2003, 2, 9⟩ }
    art3_14_lid1_overtreding true w peildatum = false ∧
    art3_14_lid1_overtreding true { w with geboren := ⟨2003, 2, 10⟩ } peildatum = true ∧
    art3_14_lid1_overtreding true { w with verblijf := { status := .andere } } peildatum = true ∧
    art3_14_lid1_overtreding true { w with
      verblijf := { status := .gemeenschapsonderdaan .unieburger, verblijfsrechtUnie := true } }
      peildatum = false := by decide

def art3_14_lid2_overtreding (werktAlsProstitueeVoorOfBijExploitant
    exploitantHeeftProstitutiebedrijfsvergunning : Bool) : Bool :=
  werktAlsProstitueeVoorOfBijExploitant && !exploitantHeeftProstitutiebedrijfsvergunning

/-- 3:15 lid 1 a–d. De waarden betreffen de beschrijving van maatregelen in het bedrijfsplan. -/
structure art3_15_Maatregelen where
  hygiëne : Bool
  gezondheidVeiligheidZelfbeschikkingProstituee : Bool
  gezondheidKlanten : Bool
  voorkomenStrafbareFeiten : Bool

def art3_15_lid1_voldoet (m : art3_15_Maatregelen) : Bool :=
  m.hygiëne && m.gezondheidVeiligheidZelfbeschikkingProstituee && m.gezondheidKlanten &&
    m.voorkomenStrafbareFeiten

/-- 3:15 lid 2 a–o, in bronvolgorde. Elk veld betreft de waarborg van de maatregelen uit lid 1
onder a en b. Bij een bedrijf zonder werkruimte worden locatiegebonden eisen naar toepasselijkheid
beoordeeld. Onder a, c en j verwijst de APV naar eisen van buiten; daar staan de feiten waaraan die
eisen toetsen. De andere onderdelen zijn eigen normen van de APV. -/
structure art3_15_Waarborgen where
  /-- a: hoe elke norm van de hygiënerichtlijn voor seksbedrijven is ingevuld. -/
  hygiëne : HygienerichtlijnSeksbedrijven.Norm → HygienerichtlijnSeksbedrijven.Invulling
  overigeHygiënenormenVoldoen : Bool
  hygiëneControleerbaar : Bool
  gezondeVeiligeWerkmaatregelenInzichtelijkEnControleerbaar : Bool
  /-- c: de voorraad condooms per werkruimte, met de markering op elk condoom. -/
  condooms : List (List VerordeningMedischeHulpmiddelen.Aangebracht)
  /-- c: wat per werkruimte voldoende is (open norm). -/
  condoomsNodig : Nat
  /-- c: "te allen tijde": het plan houdt de voorraad op peil. -/
  condoomsSteedsAangevuld : Bool
  goedWerkendAlarmInWerkruimte : Bool
  regelmatigSoaOnderzoekMogelijkEnInformatieVoldoende : Bool
  geenGedwongenGeneeskundigOnderzoek : Bool
  vrijeArtsenkeuze : Bool
  klantenEnDienstenWeigerenZonderGevolgen : Bool
  alcoholEnDrugsWeigerenZonderGevolgen : Bool
  /-- j: wat de beheerders volgens het plan aan bedrijfshulpverlening moeten kunnen. -/
  beheerders : List Arbeidsomstandighedenwet.Bedrijfshulpverlener
  /-- j: voldoende eisen voor agressiebeheersing, en scholing waar nodig (open norm; er is geen
  wettelijke standaard). -/
  eisenAgressiebeheersingEnScholing : Bool
  voorafZelfredzaamheidBeoordeeldAanEigenPlaneisen : Bool
  verhuurOfArbeidsvoorwaardenPerProstitueeAantoonbaar : Bool
  regelmatigeDwangcontroleEnInformatieHulpverlening : Bool
  informatieOverHulpBijStoppen : Bool
  beperkingOverlastOmgeving : Bool

/-- 3:15 lid 2 onder a: de algemene hygiëne-eisen in de branche, gelezen als de landelijke
hygiënerichtlijn. -/
def art3_15_lid2_a (w : art3_15_Waarborgen) : Bool :=
  HygienerichtlijnSeksbedrijven.hygiëneVolgensRichtlijn w.hygiëne w.overigeHygiënenormenVoldoen
    w.hygiëneControleerbaar

/-- 3:15 lid 2 onder c: steeds voldoende condooms met een geldige CE-markering. -/
def art3_15_lid2_c (w : art3_15_Waarborgen) : Bool :=
  VerordeningMedischeHulpmiddelen.voldoendeCondooms w.condooms w.condoomsNodig &&
    w.condoomsSteedsAangevuld

/-- 3:15 lid 2 onder j: de professionele eisen aan elke beheerder. Voor bedrijfshulpverlening zijn dat
de taken van art. 15 lid 2 Arbeidsomstandighedenwet. -/
def art3_15_lid2_j (w : art3_15_Waarborgen) : Bool :=
  w.beheerders.all Arbeidsomstandighedenwet.beheerderGeschiktVoorBhv &&
    w.eisenAgressiebeheersingEnScholing

def art3_15_lid2_voldoet (w : art3_15_Waarborgen) : Bool :=
  art3_15_lid2_a w &&
  w.gezondeVeiligeWerkmaatregelenInzichtelijkEnControleerbaar &&
  art3_15_lid2_c w && w.goedWerkendAlarmInWerkruimte &&
  w.regelmatigSoaOnderzoekMogelijkEnInformatieVoldoende && w.geenGedwongenGeneeskundigOnderzoek &&
  w.vrijeArtsenkeuze && w.klantenEnDienstenWeigerenZonderGevolgen &&
  w.alcoholEnDrugsWeigerenZonderGevolgen && art3_15_lid2_j w &&
  w.voorafZelfredzaamheidBeoordeeldAanEigenPlaneisen &&
  w.verhuurOfArbeidsvoorwaardenPerProstitueeAantoonbaar &&
  w.regelmatigeDwangcontroleEnInformatieHulpverlening && w.informatieOverHulpBijStoppen &&
  w.beperkingOverlastOmgeving

structure art3_15_Bedrijfsplan where
  maatregelen : art3_15_Maatregelen
  waarborgen : art3_15_Waarborgen

def art3_15_planVoldoet (plan : Option art3_15_Bedrijfsplan) : Bool :=
  plan.any fun p => art3_15_lid1_voldoet p.maatregelen && art3_15_lid2_voldoet p.waarborgen

/-- Een condoom met een geldige CE-markering. -/
def voorbeeldCondoom : VerordeningMedischeHulpmiddelen.Aangebracht where
  markering := ⟨true, true, 5, none⟩
  conformOfOvergangsrecht := true
  zichtbaarLeesbaarOnuitwisbaar := true
  nummerAangemeldeInstantie := true

/-- Een bedrijfsplan dat aan 3:15 lid 1 en 2 voldoet, voor een bedrijf met één werkruimte. -/
def voorbeeldBedrijfsplan : art3_15_Bedrijfsplan where
  maatregelen := ⟨true, true, true, true⟩
  waarborgen :=
    { hygiëne := fun _ => .nageleefd, overigeHygiënenormenVoldoen := true
      hygiëneControleerbaar := true
      gezondeVeiligeWerkmaatregelenInzichtelijkEnControleerbaar := true
      condooms := [[voorbeeldCondoom, voorbeeldCondoom]], condoomsNodig := 2
      condoomsSteedsAangevuld := true, goedWerkendAlarmInWerkruimte := true
      regelmatigSoaOnderzoekMogelijkEnInformatieVoldoende := true
      geenGedwongenGeneeskundigOnderzoek := true, vrijeArtsenkeuze := true
      klantenEnDienstenWeigerenZonderGevolgen := true
      alcoholEnDrugsWeigerenZonderGevolgen := true
      beheerders := [⟨.zelfstandige, true, true, true⟩]
      eisenAgressiebeheersingEnScholing := true
      voorafZelfredzaamheidBeoordeeldAanEigenPlaneisen := true
      verhuurOfArbeidsvoorwaardenPerProstitueeAantoonbaar := true
      regelmatigeDwangcontroleEnInformatieHulpverlening := true
      informatieOverHulpBijStoppen := true, beperkingOverlastOmgeving := true }

/-- De eisen van buiten beslissen mee: zonder nummer van de aangemelde instantie is de CE-markering
ongeldig, een ontbrekende wastafel schendt de hygiënerichtlijn en een beheerder die niet kan
evacueren voldoet niet aan de eisen voor bedrijfshulpverlening. -/
example :
    let p := voorbeeldBedrijfsplan
    let met (w : art3_15_Waarborgen) := art3_15_planVoldoet (some { p with waarborgen := w })
    art3_15_planVoldoet (some p) = true ∧
    met { p.waarborgen with
      condooms := [[{ voorbeeldCondoom with nummerAangemeldeInstantie := false }]] } = false ∧
    met { p.waarborgen with
      hygiëne := fun n => if n = .wastafel then .nietNageleefd else .nageleefd } = false ∧
    met { p.waarborgen with beheerders := [⟨.zelfstandige, true, true, false⟩] } = false := by
  decide

def art3_15_lid3_nageleefd (prostitutiebedrijf planBijAanvraagBeschikbaar : Bool) : Bool :=
  !prostitutiebedrijf || planBijAanvraagBeschikbaar

def art3_15_lid4_meldingNageleefd (wijzigingVoorgenomen onverwijldAanBevoegdOrgaanGemeld : Bool) :
    Bool :=
  !wijzigingVoorgenomen || onverwijldAanBevoegdOrgaanGemeld

def art3_15_lid4_wijzigingOnderdeel (gewijzigdPlan : art3_15_Bedrijfsplan)
    (doorBevoegdOrgaanGoedgekeurd : Bool) : Bool :=
  doorBevoegdOrgaanGoedgekeurd && art3_15_planVoldoet (some gewijzigdPlan)

def art3_15_lid5_nageleefd (werkzameProstituee rechtenOpSchrift
    uitgereiktInBegrijpelijkeTaal : Bool) : Bool :=
  !werkzameProstituee || (rechtenOpSchrift && uitgereiktInBegrijpelijkeTaal)

def art3_15_lid6_nageleefd (seksinrichting zichtbaarVoorKlant
    alleWeigeringsrechtenVermeld : Bool) (aantalVerschillendeTalen : Nat) : Bool :=
  !seksinrichting ||
    (zichtbaarVoorKlant && alleWeigeringsrechtenVermeld && decide (2 ≤ aantalVerschillendeTalen))

def art3_17_lid1_overtreding (daadwerkelijkUitgeoefend exploitantAanwezig beheerderAanwezig :
    Bool) : Bool :=
  daadwerkelijkUitgeoefend && !(exploitantAanwezig || beheerderAanwezig)

structure art3_17_Administratie where
  deugdelijk : Bool
  actueleWerkzameProstituees : Bool
  actueleVerhuur : Bool
  actueleZelfredzaamheidsdocumentatiePerProstituee : Bool
  actueleBeheerdersroosters : Bool

def art3_17_lid2_b_nageleefd (a : art3_17_Administratie) : Bool :=
  a.deugdelijk && a.actueleWerkzameProstituees && a.actueleVerhuur &&
    a.actueleZelfredzaamheidsdocumentatiePerProstituee && a.actueleBeheerdersroosters

/-- Een stuk uit de bedrijfsadministratie, met de feiten voor de wettelijke bewaartermijnen. -/
structure art3_17_Stuk where
  /-- Wie de administratie voert, voor art. 2:10 en 3:15i BW. -/
  burgerlijk : BurgerlijkWetboek.Administratieplichtige := .bedrijfOfBeroep
  /-- Idem voor art. 52 Algemene wet inzake rijksbelastingen. -/
  fiscaal : AlgemeneWetInzakeRijksbelastingen.Administratieplichtige := .ondernemer
  /-- Het stuk hoort tot de administratie die deze wetten voorschrijven. -/
  behoortTotAdministratie : Bool := true
  /-- Het begin van de termijn. De wetten noemen die dag niet. -/
  vanaf : Datum
  /-- De dag waarop het stuk is weggedaan. -/
  vernietigd : Option Datum := none
  /-- De gegevens in het stuk, voor de bovengrens van art. 5 AVG. -/
  gegevens : List AVG.Gegeven := []

/-- Het stuk is op dag `op` bewaard zoals BW en AWR eisen (zeven jaar), en bevat niets wat volgens de
AVG al weg had gemoeten. -/
def art3_17_Stuk.bewaringNageleefd (s : art3_17_Stuk) (op : Datum) : Bool :=
  let bewaard := !s.vernietigd.any (fun d => decide (d.nr ≤ op.nr))
  BurgerlijkWetboek.art2_10_bewaringNageleefd s.burgerlijk s.behoortTotAdministratie bewaard
      (s.vanaf.plusJaren 7).nr op.nr &&
    (!s.behoortTotAdministratie || AlgemeneWetInzakeRijksbelastingen.art52_lid4_nageleefd s.fiscaal
      false s.vanaf.nr op.nr (s.vernietigd.map Datum.nr)) &&
    (!bewaard || AVG.bewaringNageleefd s.gegevens)

/-- 3:17 lid 2 onder c: "met inachtneming van de wettelijke termijnen" bewaard en steeds beschikbaar
voor toezichthouders. -/
def art3_17_lid2_c_nageleefd (stukken : List art3_17_Stuk) (op : Datum)
    (steedsBeschikbaarVoorToezicht : Bool) : Bool :=
  stukken.all (·.bewaringNageleefd op) && steedsBeschikbaarVoorToezicht

/-- Een stuk van 2018 mag in 2024 nog niet weg, een stuk van 2016 wel. Documentatie met een gegeven
over gezondheid zonder uitzondering van art. 9 AVG mag er niet zijn. -/
example :
    let nageleefd (s : art3_17_Stuk) := art3_17_lid2_c_nageleefd [s] peildatum true
    nageleefd { vanaf := ⟨2018, 1, 1⟩, vernietigd := some ⟨2024, 1, 1⟩ } = false ∧
    nageleefd { vanaf := ⟨2016, 1, 1⟩, vernietigd := some ⟨2024, 1, 1⟩ } = true ∧
    nageleefd { vanaf := ⟨2018, 1, 1⟩ } = true ∧
    nageleefd { vanaf := ⟨2023, 1, 1⟩, gegevens := [⟨true, true, true, false, true⟩] } = false := by
  decide +kernel

/-- Van wie een medewerker komt die voorlichting wil geven. -/
inductive art3_17_Instelling where
  | ggd
  /-- Een andere instelling, met een volgnummer. -/
  | anders (nummer : Nat)
  deriving DecidableEq, Repr

/-- 3:17 lid 2 onder d. `aangewezen` is het besluit van de burgemeester of het college dat
instellingen aanwijst; er is geen besluit gevonden
(`Wetgeving.UitvoeringHoofdstuk3Nissewaard.grondslagen`). De GGD hoeft niet te zijn aangewezen. -/
def art3_17_lid2_d_nageleefd (aangewezen : List Nat) (instelling : Option art3_17_Instelling)
    (seksinrichting voorlichtingPreventieOfVerspreiding toegelaten : Bool) : Bool :=
  let bevoegd := instelling.any fun
    | .ggd => true
    | .anders n => aangewezen.contains n
  !(seksinrichting && bevoegd && voorlichtingPreventieOfVerspreiding) || toegelaten

/-- Weigeren mag alleen bij een instelling die niet is aangewezen. -/
example : art3_17_lid2_d_nageleefd [] (some .ggd) true true false = false ∧
    art3_17_lid2_d_nageleefd [] (some (.anders 1)) true true false = true ∧
    art3_17_lid2_d_nageleefd [1] (some (.anders 1)) true true false = false := by decide

def art3_17_lid2_e_nageleefd (signaalMensenhandelDwangOfUitbuiting onverwijldBijPolitieGemeld :
    Bool) : Bool :=
  !signaalMensenhandelDwangOfUitbuiting || onverwijldBijPolitieGemeld

/-- 3:17 lid 2 onder f: een voorgenomen periode zonder gebruik, van `van` tot `tot`, van ten minste
één (kalender)maand wordt gemeld. -/
def art3_17_lid2_f_nageleefd (nietGebruik : Option (Datum × Datum))
    (onverwijldAanBevoegdOrgaanGemeld redenVermeld verwachteDuurVermeld : Bool) : Bool :=
  !nietGebruik.any (fun (van, tot) => decide ((van.plusMaanden 1).nr ≤ tot.nr)) ||
    (onverwijldAanBevoegdOrgaanGemeld && redenVermeld && verwachteDuurVermeld)

/-- Van 9 februari tot 9 maart is een maand, tot 8 maart niet. -/
example :
    art3_17_lid2_f_nageleefd (some (⟨2024, 2, 9⟩, ⟨2024, 3, 9⟩)) false false false = false ∧
    art3_17_lid2_f_nageleefd (some (⟨2024, 2, 9⟩, ⟨2024, 3, 8⟩)) false false false = true := by
  decide

/-- De feiten over een prostitutiebedrijf voor de zorgplichten van 3:17 lid 2. Voor d, e en f per
bezoek, signaal en periode. -/
structure art3_17_Feiten where
  eigenWerktijdenRedelijkerwijsMogelijk : Bool
  administratie : art3_17_Administratie
  stukken : List art3_17_Stuk := []
  steedsBeschikbaarVoorToezicht : Bool
  /-- d: het aanwijzingsbesluit, en per bezoek de instelling, of het bezoek een seksinrichting en
  voorlichting betreft, en of de medewerker is toegelaten. -/
  aangewezenInstellingen : List Nat := []
  bezoeken : List (Option art3_17_Instelling × Bool × Bool × Bool) := []
  /-- e: per signaal van mensenhandel, dwang of uitbuiting: onverwijld bij de politie gemeld. -/
  signalenGemeld : List Bool := []
  /-- f: per voorgenomen periode zonder gebruik: gemeld, reden en duur vermeld. -/
  nietGebruik : List ((Datum × Datum) × Bool × Bool × Bool) := []
  /-- g (open norm). -/
  nodigeVoorGoedeGangVanZaken : Bool

/-- Zorgplichten 3:17 lid 2 a–g op dag `op`. -/
def art3_17_lid2_nageleefd (f : art3_17_Feiten) (op : Datum) : Bool :=
  f.eigenWerktijdenRedelijkerwijsMogelijk && art3_17_lid2_b_nageleefd f.administratie &&
    art3_17_lid2_c_nageleefd f.stukken op f.steedsBeschikbaarVoorToezicht &&
    f.bezoeken.all (fun (i, inrichting, voorlichting, toegelaten) =>
      art3_17_lid2_d_nageleefd f.aangewezenInstellingen i inrichting voorlichting toegelaten) &&
    f.signalenGemeld.all (art3_17_lid2_e_nageleefd true) &&
    f.nietGebruik.all (fun (periode, gemeld, reden, duur) =>
      art3_17_lid2_f_nageleefd (some periode) gemeld reden duur) &&
    f.nodigeVoorGoedeGangVanZaken

def art3_18_a_overtreding (prostituee vanuitGebouwOfToegang steltZichBeschikbaar : Bool)
    (plaatsVanKlanten : H1.Plaats) : Bool :=
  prostituee && vanuitGebouwOfToegang && steltZichBeschikbaar &&
    decide (H1.art1_1_openbarePlaats plaatsVanKlanten)

def art3_18_b_overtreding (prostituee bejegentHinderlijk dringtZichOp
    vrijwelOfGeheelOngekleed achterRaamOfInToegangSeksinrichting : Bool) : Bool :=
  prostituee && (bejegentHinderlijk || dringtZichOp ||
    (vrijwelOfGeheelOngekleed && achterRaamOfInToegangSeksinrichting))

/-- De plaats is de openbare plaats waarop of waaraan men zich bevindt of vanwaar men zichtbaar is. -/
def art3_19_overtreding (plaats : H1.Plaats)
    (opOfAanPlaats zichtbaarVanafPlaats vergundeSeksinrichting houdtZichOpMetKennelijkDoel
      ontuchtKennelijkInKaderVanProstitutie : Bool) : Bool :=
  decide (H1.art1_1_openbarePlaats plaats) &&
    (((opOfAanPlaats || zichtbaarVanafPlaats) && !vergundeSeksinrichting &&
      houdtZichOpMetKennelijkDoel) || (opOfAanPlaats && ontuchtKennelijkInKaderVanProstitutie))

def art3_20_magVerwijderingsbevelGeven (politieambtenaar toezichthouder
    metOogOpNalevingArt3_19 onmiddellijkInBepaaldeRichting : Bool) : Bool :=
  (politieambtenaar || toezichthouder) && metOogOpNalevingArt3_19 &&
    onmiddellijkInBepaaldeRichting

def art3_21_lid1_overtreding (klant seksueleHandelingenMetProstituee werkVoorOfBijOnvergundeExploitant
    weetOfMoetRedelijkerwijsVermoeden : Bool) : Bool :=
  klant && seksueleHandelingenMetProstituee && werkVoorOfBijOnvergundeExploitant &&
    weetOfMoetRedelijkerwijsVermoeden

/-- 3:21 leden 2 en 3. De uitzondering geldt uitsluitend voor het locatieverbod. -/
def art3_21_lid2_overtreding (plaats : H1.Plaats)
    (opOfAanPlaats inAnderePubliekToegankelijkePlaats vergundeSeksinrichting
      gebruiktDienstenProstituee : Bool) : Bool :=
  gebruiktDienstenProstituee && !vergundeSeksinrichting &&
    ((opOfAanPlaats && decide (H1.art1_1_openbarePlaats plaats)) || inAnderePubliekToegankelijkePlaats)

inductive art3_22_Handeling where
  | tentoonstellen | aanbieden | aanbrengen

/-- De rechthebbende (APV 1:1) op een zaak die volgens art. 3:3 BW onroerend is. -/
def rechthebbendeOpOnroerendeZaak {Persoon Zaak : Type} (zs : List (H1.Zeggenschap Persoon Zaak))
    (p : Persoon) (z : Zaak) : Prop :=
  H1.art1_1_rechthebbende (zs.filter fun x => BurgerlijkWetboek.art3_3_onroerend x.object) p z

instance {Persoon Zaak : Type} [DecidableEq Persoon] [DecidableEq Zaak]
    (zs : List (H1.Zeggenschap Persoon Zaak)) (p : Persoon) (z : Zaak) :
    Decidable (rechthebbendeOpOnroerendeZaak zs p z) := by
  unfold rechthebbendeOpOnroerendeZaak; infer_instance

/-- De eigenaar van een woning valt eronder, de eigenaar van een losse kraam en de hypotheekhouder
van de woning niet. -/
example :
    rechthebbendeOpOnroerendeZaak H1.voorbeeldPand 1 () ∧
    ¬ rechthebbendeOpOnroerendeZaak H1.voorbeeldPand 4 () ∧
    ¬ rechthebbendeOpOnroerendeZaak
      [(⟨1, (), BurgerlijkWetboek.voorbeeldKraam, some .eigendom⟩ : H1.Zeggenschap Nat Unit)]
      1 () := by decide

/-- Leden 1 en 2. De bekendmaking betreft deze rechthebbende en wijze van handelen; het oordeel dat
die wijze gevaar oplevert, is aan de burgemeester. `bekendgemaakt` is de dag van die bekendmaking.
Lid 2 zondert uit wat dient "tot het openbaren van gedachten en gevoelens, bedoeld in artikel 7,
eerste lid, van de Grondwet": een uiting door de drukpers die geen handelsreclame is
(`Wetgeving.Grondwet.art7_lid1_drukpers`). De kwalificatie van het materiaal als uiting is
invoer. -/
def art3_22_overtreding {Persoon Zaak : Type} (zeggenschap : List (H1.Zeggenschap Persoon Zaak))
    (persoon : Persoon) (onroerendeZaak : Zaak) (_handeling : art3_22_Handeling)
    (inOfOpZaak openlijk erotischPornografischMateriaal : Bool) (bekendgemaakt : Option Dag)
    (op : Dag) (uiting : Wetgeving.Grondwet.Art7_Uiting) : Prop :=
  rechthebbendeOpOnroerendeZaak zeggenschap persoon onroerendeZaak ∧ inOfOpZaak = true ∧
    openlijk = true ∧ erotischPornografischMateriaal = true ∧
    bekendgemaakt.any (fun d => decide (d ≤ op)) = true ∧
    Wetgeving.Grondwet.art7_lid1_drukpers uiting = false

/-- 3:22 lid 2: drukwerk dat gedachten of gevoelens openbaart, valt nooit onder het verbod. -/
theorem art3_22_lid2_drukpers {Persoon Zaak : Type} (zs : List (H1.Zeggenschap Persoon Zaak))
    (p : Persoon) (z : Zaak) (h : art3_22_Handeling) (a b c : Bool) (d : Option Dag) (op : Dag) :
    ¬ art3_22_overtreding zs p z h a b c d op { middel := .drukpers } := by
  intro ⟨_, _, _, _, _, hu⟩
  exact absurd hu (by decide)

/-- 3:22 lid 2 volgt art. 7 lid 4 Grondwet: erotische handelsreclame in drukwerk is niet
uitgezonderd. -/
example : Wetgeving.Grondwet.art7_lid1_drukpers
    { middel := .drukpers, handelsreclame := true } = false := rfl

end Apv.H3
