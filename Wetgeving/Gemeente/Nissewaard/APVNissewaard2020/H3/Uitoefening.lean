import Basis.Verwijzing
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.Basis.Tijd
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H1.Definities
import Wetgeving.Gemeente.Nissewaard.APVNissewaard2020.H3.Begrippen
import Wetgeving.Europa.AVG.H02.Bewaren
import Wetgeving.Rijk.AlgemeneWetInzakeRijksbelastingen.H08.Administratie
import Wetgeving.Rijk.Arbeidsomstandighedenwet.H03.Bedrijfshulpverlening
import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Administratie
import Bronnen.HygienerichtlijnSeksbedrijven.H01.Normen
import Wetgeving.Europa.VerordeningMedischeHulpmiddelen.H02.CEMarkering
import Wetgeving.Rijk.Vreemdelingenwet2000.H03.Verblijf

/-! # APV 3:12–3:18 en 3:22 — Uitoefening en overige bepalingen

3:12 leden 1 en 2 gebruiken het begrip bezoeker, dat van APV 6:2 afhangt, en 3:14 lid 2 en 3:19–3:21
hangen van de vergunning af. Die staan in `Prostitutie.lean`. -/

namespace Wetgeving.APVNissewaard2020.H3

open Wetgeving.APVNissewaard2020
open Wetgeving

/-- 3:12 lid 1. Een vergunning kan een ruimer of beperkter sluitingsrooster vastleggen. -/
@[artikel "3:12"]
def art3_12_gesloten (tijd : Moment) (vergunningSluitingsrooster : Option (Moment → Bool)) :
    Bool :=
  match vergunningSluitingsrooster with
  | some rooster => rooster tijd
  | none => decide (tussen (hm 1 0) (hm 10 0) tijd.minuut)

/-- 3:12 lid 3: iemand die op dag `op` nog geen 18 is in een seksinrichting (3:2) toelaten of laten
verblijven. -/
@[artikel "3:12" 3]
def art3_12_lid3_overtreding (r : Ruimte) (geboren op : Datum) (laatToe laatVerblijven : Bool) :
    Bool :=
  r.seksinrichting && !geboren.leeftijdBereikt op 18 && (laatToe || laatVerblijven)

/-- De zaal van een seksbioscoop. -/
def voorbeeldRuimte : Ruimte := ⟨voorbeeldVertoning, true, true, true⟩

/-- Op de achttiende verjaardag mag iemand binnen, de dag ervoor niet. In een ruimte die niet voor het
publiek toegankelijk is (geen seksinrichting) geldt het verbod niet. -/
example :
    let laatToe (r : Ruimte) (geboren : Datum) :=
      art3_12_lid3_overtreding r geboren ⟨2024, 2, 9⟩ true false
    laatToe voorbeeldRuimte ⟨2006, 2, 9⟩ = false ∧ laatToe voorbeeldRuimte ⟨2006, 2, 10⟩ = true ∧
    laatToe { voorbeeldRuimte with publiekToegankelijk := false } ⟨2006, 2, 10⟩ = false := by decide

example : art3_12_gesloten (.inPeilweek .maandag 1 0) none = true := by decide
example : art3_12_gesloten (.inPeilweek .maandag 10 0) none = false := by decide

@[artikel "3:13"]
structure art3_13_Advertentie where
  /-- 3:2 "advertentie": commercieel, in een medium, en brengt een seksbedrijf of prostituee onder de
  aandacht van het publiek -/
  commercieel : Bool := true
  inMedium : Bool := true
  onderDeAandacht : Bool := true
  telefoonnummers : List Nat
  vergunningnummer : Option Nat
  bedrijfsnaamVermeld : Bool
  biedtOnveiligeSeksAan : Bool
  garandeertSoaVrij : Bool

/-- De uiting is een advertentie volgens 3:2. -/
def art3_13_Advertentie.isAdvertentie (ad : art3_13_Advertentie) : Bool :=
  art3_2_advertentie ad.commercieel ad.inMedium ad.onderDeAandacht

@[artikel "3:13"]
def art3_13_a_overtreding (ad : art3_13_Advertentie) (telefoon nummer : Nat) : Bool :=
  ad.isAdvertentie && !(ad.telefoonnummers.contains telefoon &&
    ad.vergunningnummer == some nummer && ad.bedrijfsnaamVermeld)

@[artikel "3:13"]
def art3_13_b_overtreding (ad : art3_13_Advertentie) (telefoon : Nat) : Bool :=
  ad.isAdvertentie && ad.telefoonnummers.any (· != telefoon)

example :
    let advertentie : art3_13_Advertentie :=
    { telefoonnummers := [10, 11], vergunningnummer := some 1
      bedrijfsnaamVermeld := true, biedtOnveiligeSeksAan := false, garandeertSoaVrij := false }
    art3_13_a_overtreding advertentie 10 1 = false ∧ art3_13_b_overtreding advertentie 10 = true ∧
      art3_13_b_overtreding { advertentie with commercieel := false } 10 = false := by decide

@[artikel "3:13"]
def art3_13_c_overtreding (ad : art3_13_Advertentie) (a : Activiteit) : Bool :=
  ad.isAdvertentie && decide (art3_2_prostitutiebedrijf a) &&
    (ad.biedtOnveiligeSeksAan || ad.garandeertSoaVrij)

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
@[artikel "3:14" 1]
def art3_14_lid1_overtreding (laatWerken : Bool) (prostituee : Werkzame) (op : Datum) : Bool :=
  laatWerken && (!prostituee.geboren.leeftijdBereikt op 21 || prostituee.strijdVreemdelingenwet op)

/-- Op 9 februari 2024: een Nederlandse prostituee van 21 mag werken, een van 20 niet. Een vreemdeling zonder
verblijfsrecht mag niet werken, een Unieburger wel. -/
example :
    let w : Werkzame := { geboren := ⟨2003, 2, 9⟩ }
    art3_14_lid1_overtreding true w ⟨2024, 2, 9⟩ = false ∧
    art3_14_lid1_overtreding true { w with geboren := ⟨2003, 2, 10⟩ } ⟨2024, 2, 9⟩ = true ∧
    art3_14_lid1_overtreding true { w with verblijf := { status := .andere } } ⟨2024, 2, 9⟩ = true ∧
    art3_14_lid1_overtreding true { w with
      verblijf := { status := .gemeenschapsonderdaan .unieburger, verblijfsrechtUnie := true } }
      ⟨2024, 2, 9⟩ = false := by decide

/-- 3:15 lid 1 a–d. De waarden betreffen de beschrijving van maatregelen in het bedrijfsplan. -/
@[artikel "3:15"]
structure art3_15_Maatregelen where
  hygiëne : Bool
  gezondheidVeiligheidZelfbeschikkingProstituee : Bool
  gezondheidKlanten : Bool
  voorkomenStrafbareFeiten : Bool

@[artikel "3:15" 1]
def art3_15_lid1_voldoet (m : art3_15_Maatregelen) : Bool :=
  m.hygiëne && m.gezondheidVeiligheidZelfbeschikkingProstituee && m.gezondheidKlanten &&
    m.voorkomenStrafbareFeiten

/-- 3:15 lid 2 a–o, in bronvolgorde. Elk veld betreft de waarborg van de maatregelen uit lid 1
onder a en b. Bij een bedrijf zonder werkruimte worden locatiegebonden eisen naar toepasselijkheid
beoordeeld. Onder a, c en j verwijst de APV naar eisen van buiten; daar staan de feiten waaraan die
eisen toetsen. De andere onderdelen zijn eigen normen van de APV. -/
@[artikel "3:15"]
structure art3_15_Waarborgen where
  /-- a: hoe elke norm van de hygiënerichtlijn voor seksbedrijven is ingevuld. -/
  hygiëne : Bronnen.HygienerichtlijnSeksbedrijven.Norm → Bronnen.HygienerichtlijnSeksbedrijven.Invulling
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
@[artikel "3:15" 2]
def art3_15_lid2_a (w : art3_15_Waarborgen) : Bool :=
  Bronnen.HygienerichtlijnSeksbedrijven.hygiëneVolgensRichtlijn w.hygiëne w.overigeHygiënenormenVoldoen
    w.hygiëneControleerbaar

/-- 3:15 lid 2 onder c: steeds voldoende condooms met een geldige CE-markering. -/
@[artikel "3:15" 2]
def art3_15_lid2_c (w : art3_15_Waarborgen) : Bool :=
  VerordeningMedischeHulpmiddelen.voldoendeCondooms w.condooms w.condoomsNodig &&
    w.condoomsSteedsAangevuld

/-- 3:15 lid 2 onder j: de professionele eisen aan elke beheerder. Voor bedrijfshulpverlening zijn dat
de taken van art. 15 lid 2 Arbeidsomstandighedenwet. -/
@[artikel "3:15" 2]
def art3_15_lid2_j (w : art3_15_Waarborgen) : Bool :=
  w.beheerders.all Arbeidsomstandighedenwet.beheerderGeschiktVoorBhv &&
    w.eisenAgressiebeheersingEnScholing

@[artikel "3:15" 2]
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

@[artikel "3:15"]
structure art3_15_Bedrijfsplan where
  maatregelen : art3_15_Maatregelen
  waarborgen : art3_15_Waarborgen

@[artikel "3:15"]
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

@[artikel "3:15" 3]
def art3_15_lid3_nageleefd (a : Activiteit) (planBijAanvraagBeschikbaar : Bool) : Bool :=
  !decide (art3_2_prostitutiebedrijf a) || planBijAanvraagBeschikbaar

@[artikel "3:15" 4]
def art3_15_lid4_meldingNageleefd (wijzigingVoorgenomen onverwijldAanBevoegdOrgaanGemeld : Bool) :
    Bool :=
  !wijzigingVoorgenomen || onverwijldAanBevoegdOrgaanGemeld

@[artikel "3:15" 4]
def art3_15_lid4_wijzigingOnderdeel (gewijzigdPlan : art3_15_Bedrijfsplan)
    (doorBevoegdOrgaanGoedgekeurd : Bool) : Bool :=
  doorBevoegdOrgaanGoedgekeurd && art3_15_planVoldoet (some gewijzigdPlan)

@[artikel "3:15" 5]
def art3_15_lid5_nageleefd (werkzameProstituee rechtenOpSchrift
    uitgereiktInBegrijpelijkeTaal : Bool) : Bool :=
  !werkzameProstituee || (rechtenOpSchrift && uitgereiktInBegrijpelijkeTaal)

/-- 3:15 lid 6. `inrichting`: het adres van de seksinrichting van het bedrijf (3:8 lid 1); een
escortbedrijf zonder inrichting hoeft niets bekend te maken. -/
@[artikel "3:15" 6]
def art3_15_lid6_nageleefd (inrichting : Option Nat) (zichtbaarVoorKlant
    alleWeigeringsrechtenVermeld : Bool) (aantalVerschillendeTalen : Nat) : Bool :=
  inrichting.isNone ||
    (zichtbaarVoorKlant && alleWeigeringsrechtenVermeld && decide (2 ≤ aantalVerschillendeTalen))

@[artikel "3:17" 1]
def art3_17_lid1_overtreding (daadwerkelijkUitgeoefend exploitantAanwezig beheerderAanwezig :
    Bool) : Bool :=
  daadwerkelijkUitgeoefend && !(exploitantAanwezig || beheerderAanwezig)

@[artikel "3:17"]
structure art3_17_Administratie where
  deugdelijk : Bool
  actueleWerkzameProstituees : Bool
  actueleVerhuur : Bool
  actueleZelfredzaamheidsdocumentatiePerProstituee : Bool
  actueleBeheerdersroosters : Bool

@[artikel "3:17" 2]
def art3_17_lid2_b_nageleefd (a : art3_17_Administratie) : Bool :=
  a.deugdelijk && a.actueleWerkzameProstituees && a.actueleVerhuur &&
    a.actueleZelfredzaamheidsdocumentatiePerProstituee && a.actueleBeheerdersroosters

/-- Een stuk uit de bedrijfsadministratie, met de feiten voor de wettelijke bewaartermijnen. -/
@[artikel "3:17"]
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
@[artikel "3:17" 2]
def art3_17_lid2_c_nageleefd (stukken : List art3_17_Stuk) (op : Datum)
    (steedsBeschikbaarVoorToezicht : Bool) : Bool :=
  stukken.all (·.bewaringNageleefd op) && steedsBeschikbaarVoorToezicht

/-- Een stuk van 2018 mag in 2024 nog niet weg, een stuk van 2016 wel. Documentatie met een gegeven
over gezondheid zonder uitzondering van art. 9 AVG mag er niet zijn. -/
example :
    let nageleefd (s : art3_17_Stuk) := art3_17_lid2_c_nageleefd [s] voorbeelddag true
    nageleefd { vanaf := ⟨2018, 1, 1⟩, vernietigd := some ⟨2024, 1, 1⟩ } = false ∧
    nageleefd { vanaf := ⟨2016, 1, 1⟩, vernietigd := some ⟨2024, 1, 1⟩ } = true ∧
    nageleefd { vanaf := ⟨2018, 1, 1⟩ } = true ∧
    nageleefd { vanaf := ⟨2023, 1, 1⟩, gegevens := [⟨true, true, true, false, true⟩] } = false := by
  decide +kernel

/-- Van wie een medewerker komt die voorlichting wil geven. -/
@[artikel "3:17"]
inductive art3_17_Instelling where
  | ggd
  /-- Een andere instelling, met een volgnummer. -/
  | anders (nummer : Nat)
  deriving DecidableEq, Repr

/-- 3:17 lid 2 onder d. `aangewezen` is het besluit van de burgemeester of het college dat
instellingen aanwijst; er is geen besluit gevonden
(`Wetgeving.APVNissewaard2020.Onderzoek.Hoofdstuk3.grondslagen`). De GGD hoeft niet te zijn aangewezen. -/
@[artikel "3:17" 2]
def art3_17_lid2_d_nageleefd (aangewezen : List Nat) (instelling : Option art3_17_Instelling)
    (ruimte : Ruimte) (voorlichtingPreventieOfVerspreiding toegelaten : Bool) : Bool :=
  let bevoegd := instelling.any fun
    | .ggd => true
    | .anders n => aangewezen.contains n
  !(ruimte.seksinrichting && bevoegd && voorlichtingPreventieOfVerspreiding) || toegelaten

/-- Weigeren mag bij een instelling die niet is aangewezen, en in een ruimte die geen seksinrichting
is. -/
example :
    let weigert (aangewezen : List Nat) (i : art3_17_Instelling) (r : Ruimte) :=
      art3_17_lid2_d_nageleefd aangewezen (some i) r true false
    weigert [] .ggd voorbeeldRuimte = false ∧ weigert [] (.anders 1) voorbeeldRuimte = true ∧
    weigert [1] (.anders 1) voorbeeldRuimte = false ∧
    weigert [] .ggd { voorbeeldRuimte with publiekToegankelijk := false } = true := by decide

@[artikel "3:17" 2]
def art3_17_lid2_e_nageleefd (signaalMensenhandelDwangOfUitbuiting onverwijldBijPolitieGemeld :
    Bool) : Bool :=
  !signaalMensenhandelDwangOfUitbuiting || onverwijldBijPolitieGemeld

/-- 3:17 lid 2 onder f: een voorgenomen periode zonder gebruik, van `van` tot `tot`, van ten minste
één (kalender)maand wordt gemeld. -/
@[artikel "3:17" 2]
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
@[artikel "3:17"]
structure art3_17_Feiten where
  eigenWerktijdenRedelijkerwijsMogelijk : Bool
  administratie : art3_17_Administratie
  stukken : List art3_17_Stuk := []
  steedsBeschikbaarVoorToezicht : Bool
  /-- d: het aanwijzingsbesluit, en per bezoek de instelling, de ruimte, of het om voorlichting
  gaat en of de medewerker is toegelaten. -/
  aangewezenInstellingen : List Nat
  bezoeken : List (Option art3_17_Instelling × Ruimte × Bool × Bool) := []
  /-- e: per signaal van mensenhandel, dwang of uitbuiting: onverwijld bij de politie gemeld. -/
  signalenGemeld : List Bool := []
  /-- f: per voorgenomen periode zonder gebruik: gemeld, reden en duur vermeld. -/
  nietGebruik : List ((Datum × Datum) × Bool × Bool × Bool) := []
  /-- g (open norm). -/
  nodigeVoorGoedeGangVanZaken : Bool

/-- Zorgplichten 3:17 lid 2 a–g op dag `op`. -/
@[artikel "3:17" 2]
def art3_17_lid2_nageleefd (f : art3_17_Feiten) (op : Datum) : Bool :=
  f.eigenWerktijdenRedelijkerwijsMogelijk && art3_17_lid2_b_nageleefd f.administratie &&
    art3_17_lid2_c_nageleefd f.stukken op f.steedsBeschikbaarVoorToezicht &&
    f.bezoeken.all (fun (i, ruimte, voorlichting, toegelaten) =>
      art3_17_lid2_d_nageleefd f.aangewezenInstellingen i ruimte voorlichting toegelaten) &&
    f.signalenGemeld.all (art3_17_lid2_e_nageleefd true) &&
    f.nietGebruik.all (fun (periode, gemeld, reden, duur) =>
      art3_17_lid2_f_nageleefd (some periode) gemeld reden duur) &&
    f.nodigeVoorGoedeGangVanZaken

/-- Een gedraging van een prostituee, met de feiten voor 3:18. -/
@[artikel "3:18"]
structure art3_18_Gedraging where
  /-- a: de plaats waar de klanten zijn -/
  plaatsVanKlanten : H1.Plaats := {}
  vanuitGebouwOfToegang : Bool := false
  steltZichBeschikbaar : Bool := false
  /-- b -/
  bejegentHinderlijk : Bool := false
  dringtZichOp : Bool := false
  vrijwelOfGeheelOngekleed : Bool := false
  achterRaamOfInToegangSeksinrichting : Bool := false

/-- 3:18 onder a: de plaats van de klanten is een openbare plaats (APV 1:1). -/
@[artikel "3:18"]
def art3_18_a_overtreding (g : art3_18_Gedraging) : Bool :=
  g.vanuitGebouwOfToegang && g.steltZichBeschikbaar &&
    decide (H1.art1_1_openbarePlaats g.plaatsVanKlanten)

@[artikel "3:18"]
def art3_18_b_overtreding (g : art3_18_Gedraging) : Bool :=
  g.bejegentHinderlijk || g.dringtZichOp ||
    (g.vrijwelOfGeheelOngekleed && g.achterRaamOfInToegangSeksinrichting)

@[artikel "3:18"]
def art3_18_overtreding (g : art3_18_Gedraging) : Bool :=
  art3_18_a_overtreding g || art3_18_b_overtreding g

/-- Klanten in een plantsoen lokken mag niet; klanten in een besloten ruimte vallen niet onder a. -/
example :
    let g : art3_18_Gedraging :=
      { plaatsVanKlanten := H1.voorbeeldPlantsoen, vanuitGebouwOfToegang := true
        steltZichBeschikbaar := true }
    art3_18_overtreding g = true ∧ art3_18_overtreding { g with plaatsVanKlanten := {} } = false := by
  decide

@[artikel "3:22"]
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
@[artikel "3:22"]
def art3_22_overtreding {Persoon Zaak : Type} (zeggenschap : List (H1.Zeggenschap Persoon Zaak))
    (persoon : Persoon) (onroerendeZaak : Zaak) (_handeling : art3_22_Handeling)
    (inOfOpZaak openlijk erotischPornografischMateriaal : Bool) (bekendgemaakt : Option Dag)
    (op : Dag) (uiting : Wetgeving.Grondwet.Art7_Uiting) : Prop :=
  rechthebbendeOpOnroerendeZaak zeggenschap persoon onroerendeZaak ∧ inOfOpZaak = true ∧
    openlijk = true ∧ erotischPornografischMateriaal = true ∧
    bekendgemaakt.any (fun d => decide (d ≤ op)) = true ∧
    Wetgeving.Grondwet.art7_lid1_drukpers uiting = false

instance {Persoon Zaak : Type} [DecidableEq Persoon] [DecidableEq Zaak]
    (zs : List (H1.Zeggenschap Persoon Zaak)) (p : Persoon) (z : Zaak) (h a b c d op u) :
    Decidable (art3_22_overtreding zs p z h a b c d op u) := by
  unfold art3_22_overtreding; infer_instance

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

end Wetgeving.APVNissewaard2020.H3
