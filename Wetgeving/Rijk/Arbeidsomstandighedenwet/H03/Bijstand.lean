import Basis.VerkeerdeVerwijzing
import Wetgeving.Rijk.Arbeidsomstandighedenwet.H02.Beleid
import Wetgeving.Rijk.Arbeidsomstandighedenwet.H03.Raadpleging2026
import Wetgeving.Rijk.WetEconomischeDelicten.H01.Notatie
import Wetgeving.Rijk.WetOpDeOndernemingsraden.H03.Faciliteiten
import Wetgeving.Rijk.WetOpDeOndernemingsraden.H04a.Instemming

/-!
# Arbeidsomstandighedenwet, art. 13, 14, 14a en 15a: preventiemedewerker, bedrijfsarts en arbodienst

Bron: BWBR0010346, toestand van 1 juli 2026.
<https://wetten.overheid.nl/BWBR0010346/2026-07-01>

Drie lagen: de eigen deskundige werknemer (art. 13), gecertificeerde hulp bij vijf taken (art. 14) en, als daarover niets is afgesproken, een arbodienst (art. 14a).
-/

namespace Wetgeving.Arbeidsomstandighedenwet

open Wetgeving.Kalender (jarenLater)
open WetOpDeOndernemingsraden (Regelingsbesluit Instemmingstraject Nietigheidsberoep geldigheidBesluit art21_rechter Rechtbankkamer)
open BurgerlijkWetboek (Geldigheid)

/-! ## De preventiemedewerker (art. 13) -/

/-- In hoeverre het bedrijf de bijstand zelf kan organiseren (art. 13 lid 1–3; oordeel). -/
@[artikel "13" 1, artikel "13" 2, artikel "13" 3]
inductive Mogelijkheden where
  | voldoende | onvoldoende | geen
  deriving DecidableEq, Repr

/-- Wie de bijstand verleent (art. 13 lid 1–3 en 10). -/
@[artikel "13" 1, artikel "13" 2, artikel "13" 3, artikel "13" 10]
inductive Bijstandverlener where
  /-- Lid 1: deskundige werknemers. -/
  | eigenWerknemers
  /-- Lid 2: eigen werknemers samen met anderen. -/
  | gemengd
  /-- Lid 3: alleen deskundigen van buiten. -/
  | extern
  /-- Lid 10: de werkgever zelf, als hij een mens is, of de directeur van een rechtspersoon. -/
  | werkgeverZelf
  deriving DecidableEq, Repr

/-- Art. 13 lid 10: "niet meer dan 25 werknemers". Dezelfde grens geldt in art. 14 lid 12 onder b. -/
@[artikel "13" 10, artikel "14" 12]
def grensKleineWerkgever : Nat := 25

/-- Art. 13 lid 1–3 en 10: is deze keuze toegestaan? `zelfDeskundig`: werkgever of directeur heeft genoeg deskundigheid, ervaring en uitrusting. -/
@[artikel "13" 1, artikel "13" 2, artikel "13" 3, artikel "13" 10]
def Bijstandverlener.toegestaan (m : Mogelijkheden) (werknemers : Nat) (zelfDeskundig : Bool) : Bijstandverlener → Bool
  | .eigenWerknemers => m == .voldoende
  | .gemengd => m == .onvoldoende
  | .extern => m == .geen
  | .werkgeverZelf => decide (werknemers ≤ grensKleineWerkgever) && zelfDeskundig

/-- **Uitbesteden mag pas als het zelf niet lukt.** Een groot bedrijf dat de mogelijkheden heeft, kan niet alleen een adviesbureau inhuren. -/
theorem uitbesteden_laatst (n : Nat) (z : Bool) (b : Bijstandverlener) (h : b.toegestaan .voldoende n z = true) (hn : 25 < n) : b = .eigenWerknemers := by
  cases b with
  | eigenWerknemers => rfl
  | werkgeverZelf =>
    simp only [Bijstandverlener.toegestaan, Bool.and_eq_true] at h
    exact absurd (of_decide_eq_true h.1) (Nat.not_le.2 hn)
  | _ => exact Bool.noConfusion h

/-- De baas van een zaak met vijfentwintig mensen kan het zelf doen, bij zesentwintig niet. -/
theorem baasZelf (m : Mogelijkheden) (n : Nat) : Bijstandverlener.werkgeverZelf.toegestaan m n true = true ↔ n ≤ 25 := by
  simp only [Bijstandverlener.toegestaan, Bool.and_true]
  exact decide_eq_true_iff

/-- Art. 13 lid 1, tweede en derde zin: wat de keuze voor de preventiemedewerker waard is. Is er een ondernemingsraad of personeelsvertegenwoordiging, dan is instemming nodig, met art. 27 lid
3–6 Wet op de ondernemingsraden: ook hier is de keuze pas nietig als het orgaan dat op tijd inroept. -/
@[artikel "13" 1]
def keuzePreventiemedewerker (o : Onderneming) (inhoudelijkInCao : Bool) (t : Instemmingstraject) (beroep : Option Nietigheidsberoep) : Geldigheid :=
  if o.medezeggenschap then geldigheidBesluit { onderwerp := .arbeidsomstandigheden, inhoudelijkInCao } t beroep else .geldig

/-- **De werkgever kiest de preventiemedewerker niet alleen.** Zonder instemming en zonder kantonrechter kan het orgaan de keuze onderuithalen; zonder orgaan beslist de werkgever zelf. -/
theorem preventiemedewerker_instemming (n : Nat) (t : Instemmingstraject) (ht : t.gedekt = false) (b : Nietigheidsberoep) (hb : b.tijdig = true) :
    keuzePreventiemedewerker ⟨true, n⟩ false t (some b) = .nietig ∧ keuzePreventiemedewerker ⟨false, n⟩ false t (some b) = .geldig := by
  constructor
  · simp [keuzePreventiemedewerker, geldigheidBesluit, Regelingsbesluit.instemmingNodig, ht, hb]
  · rfl

/-- Hoe de deskundige werknemer zijn werk kan doen (art. 13 lid 4–6). -/
@[artikel "13" 4, artikel "13" 5, artikel "13" 6]
structure Bijstandspositie where
  /-- Lid 4: deskundigheid, ervaring, uitrusting, aantal, tijd en organisatie zijn genoeg (oordeel). -/
  opPeil : Bool
  /-- Lid 5 en 6: zelfstandig en onafhankelijk. -/
  onafhankelijk : Bool
  /-- Lid 5: benadeeld omdat hij zijn taak goed deed. -/
  benadeeld : Bool := false
  deriving DecidableEq, Repr

@[artikel "13" 4, artikel "13" 5, artikel "13" 6, artikel "14" 8, artikel "14a" 5]
def Bijstandspositie.inOrde (p : Bijstandspositie) : Bool := p.opPeil && p.onafhankelijk && !p.benadeeld

/-- Een preventiemedewerker die wordt gepasseerd voor promotie omdat hij een gevaarlijke machine stillegde, is verboden benadeeld. -/
theorem preventiemedewerker_benadeeld (o p : Bool) : (Bijstandspositie.mk o p true).inOrde = false := by simp [Bijstandspositie.inOrde]

/-- Art. 13 lid 5, derde zin: de rechter voor een benadeelde deskundige werknemer. Alleen de vierde zin van art. 21 Wet op de ondernemingsraden is overgenomen, dus altijd de kantonrechter. -/
@[artikel "13" 5]
def art13_lid5_rechter (_publiekrechtelijkAangesteld : Bool) : Rechtbankkamer := .kantonrechter

/-- **Een benadeelde ambtenaar gaat als preventiemedewerker naar een andere kamer dan als raadslid.** Art. 13 lid 5 slaat de vijfde zin van art. 21 over, die voor een publiekrechtelijke
aanstelling een andere kamer van de rechtbank aanwijst. Voor ieder ander is het dezelfde rechter. -/
theorem art13_lid5_ambtenaar (a : Bool) : art13_lid5_rechter a = art21_rechter a ↔ a = false := by cases a <;> decide

/-- De taken van de deskundige werknemers (art. 13 lid 7). -/
@[artikel "13" 7, artikel "13" 8]
inductive Preventietaak where
  /-- a: meewerken aan de RI&E. -/
  | medewerkingInventarisatie
  /-- b: adviseren en samenwerken over maatregelen. -/
  | adviseren
  /-- c: maatregelen (mee) uitvoeren. -/
  | uitvoeren
  deriving DecidableEq, Repr

/-- Aan wie het advies over maatregelen gaat (art. 13 lid 7 onder b en lid 8). -/
@[artikel "13" 7, artikel "13" 8]
inductive Adviesontvanger where
  /-- De bedrijfsarts en andere deskundigen van art. 14. -/
  | deskundigenArt14
  | medezeggenschapsorgaan
  | belanghebbendeWerknemers
  /-- Lid 8: krijgt altijd een afschrift. -/
  | werkgever
  deriving DecidableEq, Repr

/-- Art. 13 lid 7 onder b en lid 8: krijgt hij het advies? -/
@[artikel "13" 7, artikel "13" 8]
def Adviesontvanger.krijgt (o : Onderneming) : Adviesontvanger → Bool
  | .deskundigenArt14 | .werkgever => true
  | .medezeggenschapsorgaan => o.raadpleegt == .medezeggenschapsorgaan
  | .belanghebbendeWerknemers => o.raadpleegt == .belanghebbendeWerknemers

/-- **Het advies gaat naar dezelfde partij als waarmee de werkgever overlegt** (art. 12 lid 1), en nooit naar allebei. -/
theorem advies_eenPartij (o : Onderneming) : Adviesontvanger.medezeggenschapsorgaan.krijgt o = !Adviesontvanger.belanghebbendeWerknemers.krijgt o := by
  obtain ⟨m, n⟩ := o; cases m <;> rfl

/-- Alleen van een advies krijgt de werkgever een afschrift (art. 13 lid 8). -/
@[artikel "13" 8]
def Preventietaak.afschriftWerkgever (t : Preventietaak) : Bool := t == .adviseren

/-- Meewerken aan de inventarisatie of een maatregel uitvoeren levert geen afschrift op. -/
theorem afschrift_alleenAdvies (t : Preventietaak) : t.afschriftWerkgever = true ↔ t = .adviseren := by cases t <;> decide

/-! ## Aanvullende bijstand (art. 14) -/

/-- De taken waarvoor een gecertificeerde deskundige of bedrijfsarts nodig is (art. 14 lid 1). -/
@[artikel "14" 1]
inductive Arbotaak where
  /-- a: de RI&E toetsen. -/
  | toetsing
  /-- b: zieke werknemers begeleiden. -/
  | verzuimbegeleiding
  /-- c 1°: het onderzoek van art. 18. -/
  | gezondheidsonderzoek
  /-- c 2°: de aanstellingskeuring; `laatVerrichten`: de werkgever wil er een. -/
  | aanstellingskeuring (laatVerrichten : Bool)
  /-- c 3°: het spreekuur over gezondheid en werk. -/
  | consultatie
  deriving DecidableEq, Repr

vereist WetWerkEnInkomenNaarArbeidsvermogen art "25" voor Arbotaak omdat "art. 14 lid 1 onder b: plan van aanpak en re-integratieverslag"
vereist WetOpDeArbeidsongeschiktheidsverzekering art "71a" voor Arbotaak omdat "art. 14 lid 1 onder b: plan van aanpak en re-integratieverslag"

/-- Wie zo'n taak kan doen (art. 14 lid 1, aanhef). -/
@[artikel "14" 1]
structure Arbodeskundige where
  /-- Een certificaat volgens art. 20. -/
  certificaat : Bool
  /-- Als bedrijfsarts ingeschreven in een erkend specialistenregister. -/
  bedrijfsarts : Bool
  deriving DecidableEq, Repr

vereist WetOpDeBeroepenInDeIndividueleGezondheidszorg art "14" voor Arbodeskundige omdat "art. 14 lid 1: het erkende specialistenregister"

@[artikel "14" 1]
def Arbodeskundige.bevoegd (d : Arbodeskundige) : Bool := d.certificaat || d.bedrijfsarts

/-- De omvang van een werkgever, voor zover art. 14 lid 12 haar gebruikt. -/
@[artikel "14" 12]
structure Werkgeversomvang where
  werknemers : Nat
  /-- a: de uren van alle werknemers samen per week. -/
  uren : Nat
  /-- b: de RI&E is gemaakt met een model uit een cao of publieke regeling, of een aangemeld instrument. -/
  metModel : Bool := false
  deriving DecidableEq, Repr

vereist Arbeidsomstandighedenbesluit voor Werkgeversomvang omdat "art. 14 lid 13: welke uren niet meetellen en welk model geldt"

/-- Art. 14 lid 12: de RI&E hoeft niet te worden getoetst. -/
@[artikel "14" 12]
def Werkgeversomvang.toetsingVrij (w : Werkgeversomvang) : Bool := decide (w.uren ≤ 40) || (decide (w.werknemers ≤ grensKleineWerkgever) && w.metModel)

/-- Art. 14 lid 1, 12 en 14: voor deze taak is deskundige bijstand verplicht. `vrijgesteldBijBesluit`: een algemene maatregel van bestuur haalt de plicht weg; dat kan alleen bij b en c. -/
@[artikel "14" 1, artikel "14" 12, artikel "14" 14]
def Arbotaak.verplicht (w : Werkgeversomvang) (vrijgesteldBijBesluit : Bool) : Arbotaak → Bool
  | .toetsing => !w.toetsingVrij
  | .aanstellingskeuring laat => laat && !vrijgesteldBijBesluit
  | _ => !vrijgesteldBijBesluit

/-- **Eén werknemer op veertig uur is genoeg om een bedrijfsarts nodig te hebben, maar niet om de RI&E te laten toetsen.** -/
theorem eenWerknemer (m : Bool) : let w : Werkgeversomvang := ⟨1, 40, m⟩
    Arbotaak.verzuimbegeleiding.verplicht w false = true ∧ Arbotaak.toetsing.verplicht w false = false := by cases m <;> decide

/-- **Klein zijn is niet genoeg, het model moet ook zijn gebruikt.** Met vijfentwintig mensen en een eigen formulier is toetsing nodig; met zesentwintig altijd. -/
theorem toetsing_model (n u : Nat) (hu : 40 < u) (m : Bool) : Arbotaak.toetsing.verplicht ⟨25, u, m⟩ false = !m ∧
    (25 < n → Arbotaak.toetsing.verplicht ⟨n, u, m⟩ false = true) := by
  have h : ¬ u ≤ 40 := by omega
  refine ⟨by simp [Arbotaak.verplicht, Werkgeversomvang.toetsingVrij, grensKleineWerkgever, h], fun hn => ?_⟩
  have h2 : ¬ n ≤ 25 := by omega
  simp [Arbotaak.verplicht, Werkgeversomvang.toetsingVrij, grensKleineWerkgever, h, h2]

/-- Een eis aan de aanvullende bijstand (art. 14 lid 2). -/
@[artikel "14" 2]
inductive Bijstandseis where
  /-- a -/ | doeltreffend
  /-- b: toetsing binnen het bedrijf. -/ | toetsingIntern
  /-- c: en anders door anderen. -/ | toetsingExtern
  /-- d -/ | uitrustingEnAantal
  /-- e -/ | toegangBedrijfsarts
  /-- f -/ | bezoekArbeidsplaats
  /-- g -/ | secondOpinion
  /-- h -/ | klachtenprocedure
  /-- i -/ | samenwerking
  /-- j -/ | preventieadvies
  deriving DecidableEq, Repr

/-- Op wie de eis rust, en dus wie een overtreding begaat (art. 14 lid 2 en 15, 27 lid 6 en 33 lid 1). -/
@[artikel "14" 15, artikel "33" 1]
inductive Verantwoordelijke where
  | werkgever | bedrijfsarts
  /-- Ieder die bijstand verleent. -/
  | deskundigen
  deriving DecidableEq, Repr

@[artikel "14" 2, artikel "14" 15, artikel "33" 1]
def Bijstandseis.verantwoordelijke : Bijstandseis → Verantwoordelijke
  | .secondOpinion | .klachtenprocedure | .preventieadvies => .bedrijfsarts
  | .samenwerking => .deskundigen
  | _ => .werkgever

/-- De letter in art. 14 lid 2. -/
@[artikel "14" 2]
def Bijstandseis.letter : Bijstandseis → Char
  | .doeltreffend => 'a' | .toetsingIntern => 'b' | .toetsingExtern => 'c' | .uitrustingEnAantal => 'd' | .toegangBedrijfsarts => 'e'
  | .bezoekArbeidsplaats => 'f' | .secondOpinion => 'g' | .klachtenprocedure => 'h' | .samenwerking => 'i' | .preventieadvies => 'j'

/-- Art. 14 lid 4 en 5: over welke eisen moet het contract met de bedrijfsarts "in het bijzonder" iets regelen: onderdeel f tot en met j (en het melden van beroepsziekten, art. 9 lid 3). -/
@[artikel "14" 4, artikel "14" 5]
def Bijstandseis.inContract (e : Bijstandseis) : Bool := decide ('f' ≤ e.letter) && decide (e.letter ≤ 'j')

/-- **Alles waarop de bedrijfsarts zelf kan worden aangesproken, moet in zijn contract staan.** Zo kan de werkgever hem niet de tijd voor een second opinion onthouden zonder dat het op papier staat. -/
theorem contract_dektBedrijfsarts (e : Bijstandseis) (h : e.verantwoordelijke ≠ .werkgever) : e.inContract = true := by cases e <;> first | decide | exact absurd rfl h

/-- Art. 14 lid 2 onder g: de bedrijfsarts regelt een andere bedrijfsarts voor wie dat vraagt na een advies over ziekte, onderzoek of spreekuur, tenzij zwaarwegende argumenten zich verzetten. -/
@[artikel "14" 2]
def secondOpinionVerplicht (gevraagd zwaarwegendBezwaar : Bool) (over : Arbotaak) : Bool := gevraagd && !zwaarwegendBezwaar && over != .toetsing

/-- Over de risico-inventarisatie kan een werknemer geen second opinion vragen, over zijn eigen ziekte wel. -/
theorem secondOpinion_eigenZaak : secondOpinionVerplicht true false .toetsing = false ∧ secondOpinionVerplicht true false .verzuimbegeleiding = true := by decide

/-- Art. 14 lid 3: wie het toetsingsadvies doorstuurt: de deskundige aan het medezeggenschapsorgaan, en als dat er niet is de werkgever aan de werknemers. -/
@[artikel "14" 3]
def toetsingsadviesDoor (o : Onderneming) : Verantwoordelijke := match o.raadpleegt with | .medezeggenschapsorgaan => .deskundigen | .belanghebbendeWerknemers => .werkgever

/-- **De werkgever kan een kritisch advies niet voor de ondernemingsraad verborgen houden**: de deskundige stuurt het zelf. Zonder raad hangt het van de werkgever af. -/
theorem toetsingsadvies_buitenWerkgeverOm (o : Onderneming) : toetsingsadviesDoor o = .deskundigen ↔ o.medezeggenschap = true := by
  obtain ⟨m, n⟩ := o; cases m <;> simp [toetsingsadviesDoor, Onderneming.raadpleegt]

/-- Mag een bedrijfsarts die een zieke begeleidt, de werkgever inlichten zonder dat de patiënt daarin toestemt? Art. 14 lid 7 zet daarvoor art. 7:457 en 7:464 lid 2 onder b BW opzij, maar alleen bij
taak b. -/
@[artikel "14" 7]
def Arbotaak.geheimhoudingBWOpzij (t : Arbotaak) : Bool := t == .verzuimbegeleiding

vereist BurgerlijkWetboek art "7:464" voor Arbotaak.geheimhoudingBWOpzij omdat "art. 14 lid 7: geneeskundige handelingen zonder behandelingsovereenkomst"
vereist BurgerlijkWetboek art "7:457" voor Arbotaak.geheimhoudingBWOpzij omdat "art. 14 lid 7: het geheim van de patiënt"

/-- Art. 14 lid 6: ook het burgerservicenummer mag alleen bij taak b worden gebruikt. -/
@[artikel "14" 6]
def Arbotaak.burgerservicenummer (t : Arbotaak) : Bool := t == .verzuimbegeleiding

/-- **Wat iemand op het spreekuur vertelt, blijft geheim.** De ruimere regels gelden alleen bij de begeleiding van zieken. -/
theorem spreekuur_geheim (t : Arbotaak) : (t.geheimhoudingBWOpzij = true ↔ t = .verzuimbegeleiding) ∧ t.burgerservicenummer = t.geheimhoudingBWOpzij := by
  cases t with
  | aanstellingskeuring l => cases l <;> decide
  | _ => decide

/-! ## Maatwerk of vangnet (art. 14 lid 9–11 en 14a) -/

/-- Een afspraak over hoe de bijstand is georganiseerd (art. 14 lid 9). -/
@[artikel "14" 9]
inductive Maatwerkbron where
  /-- a: een cao of publieke regeling. -/
  | cao
  /-- b: schriftelijke overeenstemming met de ondernemingsraad of personeelsvertegenwoordiging. -/
  | metOrgaan (schriftelijk : Bool)
  deriving DecidableEq, Repr

/-- Een maatwerkregeling (art. 14 lid 9 en 11). -/
@[artikel "14" 9, artikel "14" 11]
structure Maatwerk where
  bron : Maatwerkbron
  ingegaan : Dag
  /-- Lid 11: binnen vijf jaar gewijzigd; de dag waarop de wijziging ingaat. Dan begint een nieuw tijdvak. -/
  gewijzigd : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 14 lid 9 en 11: geldt het maatwerk op dag `d`? Hoogstens vijf jaar, en met het orgaan alleen als dat er is. -/
@[artikel "14" 9, artikel "14" 11]
def Maatwerk.geldt (m : Maatwerk) (o : Onderneming) (d : Dag) : Bool :=
  (match m.bron with | .cao => true | .metOrgaan s => s && o.medezeggenschap) && decide (m.ingegaan ≤ d) && decide (d < jarenLater m.ingegaan 5) && m.gewijzigd.all (d < ·)

/-- Hoe de bijstand bij de taken van art. 14 is geregeld. -/
@[artikel "14" 9, artikel "14a" 1]
inductive Bijstandsregime where
  /-- Art. 14: maatwerk. -/
  | maatwerk
  /-- Art. 14a: een arbodienst. -/
  | vangnet
  deriving DecidableEq, Repr

/-- Art. 14 lid 9 en 14a lid 1: zonder geldend maatwerk geldt het vangnet. -/
@[artikel "14" 9, artikel "14a" 1]
def bijstandsregime (ms : List Maatwerk) (o : Onderneming) (d : Dag) : Bijstandsregime := if ms.any (·.geldt o d) then .maatwerk else .vangnet

/-- **Een bedrijf zonder ondernemingsraad en zonder cao-afspraak zit vast aan een arbodienst**: met wie zou het maatwerk moeten afspreken? -/
theorem zonderOrgaan_vangnet (n : Nat) (ms : List Maatwerk) (h : ∀ m ∈ ms, m.bron ≠ .cao) (d : Dag) : bijstandsregime ms ⟨false, n⟩ d = .vangnet := by
  have : ms.any (·.geldt ⟨false, n⟩ d) = false := by
    rw [List.any_eq_false]
    intro m hm
    have := h m hm
    rcases hb : m.bron with _ | s <;> simp_all [Maatwerk.geldt]
  simp [bijstandsregime, this]

/-- **Na vijf jaar vervalt het maatwerk vanzelf.** Een regeling van 1 januari 2022 geldt op 31 december 2026 nog en op 1 januari 2027 niet meer; dan is er weer een arbodienst nodig. -/
theorem maatwerk_vijfJaar : let m : Maatwerk := ⟨.metOrgaan true, Datum.nr ⟨2022, 1, 1⟩, none⟩
    bijstandsregime [m] ⟨true, 60⟩ (Datum.nr ⟨2026, 12, 31⟩) = .maatwerk ∧ bijstandsregime [m] ⟨true, 60⟩ (Datum.nr ⟨2027, 1, 1⟩) = .vangnet := by decide +kernel

/-- Art. 14 lid 10: cao en regeling met het orgaan gelden naast elkaar; botsen zij, dan wint de cao. -/
@[artikel "14" 10]
def bepalingBij {Bepaling : Type} (cao orgaan : Option Bepaling) : Option Bepaling := cao.or orgaan

/-- Zwijgt de cao, dan telt wat met de ondernemingsraad is afgesproken. -/
theorem bepaling_aanvullend {B : Type} (a b : B) : bepalingBij (some a) (some b) = some a ∧ bepalingBij none (some b) = some b := ⟨rfl, rfl⟩

/-- Een arbodienst (art. 14a lid 2 en 3). -/
@[artikel "14a" 2, artikel "14a" 3]
structure Arbodienst where
  certificaat : Bool
  /-- Hij hoort bij het bedrijf zelf. -/
  intern : Bool
  deriving DecidableEq, Repr

/-- Art. 14a lid 2 en 3: is deze arbodienst goed? Een van buiten alleen als het binnen het bedrijf niet kan. -/
@[artikel "14a" 2, artikel "14a" 3]
def Arbodienst.toegestaan (a : Arbodienst) (m : Mogelijkheden) : Bool := a.certificaat && a.intern == (m == .voldoende)

/-- Zonder certificaat is het geen arbodienst in de zin van de wet, en een groot bedrijf dat het zelf kan, moet het zelf doen. -/
theorem arbodienst_certificaat (i : Bool) (m : Mogelijkheden) : (Arbodienst.mk false i).toegestaan m = false ∧ (Arbodienst.mk true false).toegestaan .voldoende = false := by
  cases i <;> cases m <;> decide

/-- Wie op grond van het geldende regime de taak mag doen (art. 14 lid 1 en 14a lid 2). -/
@[artikel "14" 1, artikel "14a" 2, artikel "14a" 6]
def bijstandInOrde (r : Bijstandsregime) (d : Arbodeskundige) (a : Option Arbodienst) (m : Mogelijkheden) : Bool :=
  match r with
  | .maatwerk => d.bevoegd
  | .vangnet => a.any (·.toegestaan m)

/-- **Een losse bedrijfsarts is alleen genoeg bij maatwerk.** In het vangnet moet er een hele arbodienst zijn. -/
theorem losseBedrijfsarts (m : Mogelijkheden) : bijstandInOrde .maatwerk ⟨false, true⟩ none m = true ∧ bijstandInOrde .vangnet ⟨false, true⟩ none m = false := ⟨rfl, rfl⟩

/-! ## Wat deskundigen mogen zien (art. 15a) -/

/-- De stukken waarvan deskundigen, bedrijfshulpverleners en de arbodienst kennis kunnen nemen (art. 15a). -/
@[artikel "15a"]
inductive Inzagestuk where
  /-- a -/ | ongevallen
  /-- b: art. 27. -/ | eis
  /-- c: art. 28. -/ | stillegging
  /-- d: art. 28a. -/ | recidivebevel
  /-- e: art. 28b. -/ | last
  /-- f: art. 30. -/ | ontheffingsverzoek
  /-- g: art. 36. -/ | boeterapport
  /-- h: art. 37. -/ | boetebeschikking
  deriving DecidableEq, Repr

/-- Waar elk stuk in deze wet staat, met het lid dat art. 15a noemt. -/
@[artikel "15a"]
def Inzagestuk.plaats : Inzagestuk → WetEconomischeDelicten.Nummer × Option Nat
  | .ongevallen => (nr!"9", none) | .eis => (nr!"27", some 1) | .stillegging => (nr!"28", some 1) | .recidivebevel => (nr!"28a", some 2) | .last => (nr!"28b", none)
  | .ontheffingsverzoek => (nr!"30", some 2) | .boeterapport => (nr!"36", some 1) | .boetebeschikking => (nr!"37", some 1)

/-- De artikelen van hoofdstuk 5 tot en met 7 die geen genummerde leden hebben. -/
def zonderLeden : List WetEconomischeDelicten.Nummer := [nr!"25", nr!"26", nr!"28b", nr!"32", nr!"37", nr!"38", nr!"43"]

/-- **Art. 15a onder h noemt een lid dat niet bestaat**: "artikel 37, eerste lid". Art. 37 heeft geen leden. Bij de andere stukken klopt de verwijzing. -/
@[verkeerdeVerwijzing in "15a" onder "h", staat "37" lid 1, bedoeld "37"]
theorem art15a_lidBestaatNiet (s : Inzagestuk) : (zonderLeden.contains s.plaats.1 && s.plaats.2.isSome) = true ↔ s = .boetebeschikking := by cases s <;> decide

/-! ## Elke eis telt

Laat één eis weg, en de uitkomst verandert. Zo valt het op als een voorwaarde bij het overnemen van de tekst is vergeten. -/

/-- De bijstand is op peil, onafhankelijk en zonder straf voor wie haar geeft. -/
theorem bijstandspositie_elkeEis (p o b : Bool) : (Bijstandspositie.mk p o b).inOrde = true ↔ p = true ∧ o = true ∧ b = false := by cases p <;> cases o <;> cases b <;> decide

/-- Wie de bijstand geeft, volgt uit de mogelijkheden: zelf, samen of van buiten. -/
theorem bijstand_perMogelijkheid (m : Mogelijkheden) (n : Nat) : [Bijstandverlener.eigenWerknemers, .gemengd, .extern].map (·.toegestaan m n false) = [m == .voldoende, m == .onvoldoende, m == .geen] ∧
    Bijstandverlener.werkgeverZelf.toegestaan m n false = false := by simp [Bijstandverlener.toegestaan]

/-- Een certificaat of een inschrijving als bedrijfsarts: een van beide is genoeg. -/
theorem deskundige_eenIsGenoeg (c b : Bool) : (Arbodeskundige.mk c b).bevoegd = true ↔ c = true ∨ b = true := by cases c <;> cases b <;> decide

/-- Een keuring is alleen aan regels gebonden als de werkgever er een wil, en een besluit kan alleen de toetsing van de RI&E niet vrijstellen. -/
theorem taak_vrijstelling (l b : Bool) (w : Werkgeversomvang) : (Arbotaak.aanstellingskeuring l).verplicht w b = (l && !b) ∧ Arbotaak.consultatie.verplicht w b = !b ∧ Arbotaak.gezondheidsonderzoek.verplicht w b = !b ∧
    Arbotaak.verzuimbegeleiding.verplicht w b = !b ∧ Arbotaak.toetsing.verplicht w b = Arbotaak.toetsing.verplicht w false := by cases l <;> cases b <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Eén-en-veertig uur is te veel voor de vrijstelling. -/
theorem toetsing_uren : (Werkgeversomvang.mk 3 40 false).toetsingVrij = true ∧ (Werkgeversomvang.mk 3 41 false).toetsingVrij = false ∧ (Werkgeversomvang.mk 25 900 true).toetsingVrij = true ∧
    (Werkgeversomvang.mk 26 900 true).toetsingVrij = false := by decide

/-- Een second opinion komt er alleen op verzoek, en niet bij zwaarwegend bezwaar. -/
theorem secondOpinion_elkeEis (g z : Bool) : secondOpinionVerplicht g z .consultatie = (g && !z) := by cases g <;> cases z <;> decide

/-- Maatwerk met de raad staat op papier en begint niet vóór zijn ingangsdag; een wijziging sluit het oude tijdvak af. -/
theorem maatwerk_elkeEis (s : Bool) : let d := Datum.nr ⟨2025, 6, 1⟩; let o : Onderneming := ⟨true, 60⟩
    (Maatwerk.mk (.metOrgaan s) (Datum.nr ⟨2025, 1, 1⟩) none).geldt o d = s ∧ (Maatwerk.mk .cao (Datum.nr ⟨2025, 6, 2⟩) none).geldt o d = false ∧
    (Maatwerk.mk .cao (Datum.nr ⟨2025, 1, 1⟩) (some (Datum.nr ⟨2025, 6, 1⟩))).geldt o d = false ∧ (Maatwerk.mk .cao (Datum.nr ⟨2025, 1, 1⟩) (some (Datum.nr ⟨2025, 6, 2⟩))).geldt o d = true := by
  cases s <;> decide +kernel

/-- Een arbodienst van buiten mag als het binnen niet of niet helemaal lukt. -/
theorem arbodienst_buiten : [Mogelijkheden.voldoende, .onvoldoende, .geen].map (Arbodienst.mk true false).toegestaan = [false, true, true] ∧ (Arbodienst.mk true true).toegestaan .voldoende = true := by decide

/-- De plaats van de vier stukken van art. 15a die geen bevel of last zijn. -/
theorem inzage_plaatsen : [Inzagestuk.ongevallen, .eis, .ontheffingsverzoek, .boeterapport].map (·.plaats) = [(nr!"9", none), (nr!"27", some 1), (nr!"30", some 2), (nr!"36", some 1)] := by decide

end Wetgeving.Arbeidsomstandighedenwet
