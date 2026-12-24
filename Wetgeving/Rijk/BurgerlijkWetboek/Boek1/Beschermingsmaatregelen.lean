import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Administratie
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.CurateleEnGezag
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.OuderlijkGezag

/-!
# Burgerlijk Wetboek Boek 1, titel 16, 19 en 20: wat curatele, bewind en mentorschap delen

Bron: BWBR0002656, toestand 1 januari 2024 (`BWBR0002656_2024-01-01_0.xml`), geldend op de
peildatum 9 februari 2024. <https://wetten.overheid.nl/BWBR0002656/2024-02-09>

De drie maatregelen voor meerderjarigen hebben bijna gelijke regels over gronden, verzoekers, benoeming, begin, ontslag en einde. Ze staan hier naast elkaar, zodat de verschillen te bewijzen zijn. Wat eigen is aan elke maatregel staat in
`Curatele.lean`, `Beschermingsbewind.lean` en `Mentorschap.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- De maatregelen ter bescherming van meerderjarigen. -/
inductive Beschermingsmaatregel where
  /-- Titel 16: persoon en vermogen. -/
  | curatele
  /-- Titel 19: (een deel van) het vermogen. -/
  | bewind
  /-- Titel 20: verzorging, verpleging, behandeling en begeleiding. -/
  | mentorschap
  deriving DecidableEq, Repr

/-! ## Gronden (art. 1:378, 1:431 en 1:450) -/

/-- Waarom iemand zijn belangen niet behoorlijk kan waarnemen. -/
@[artikel "1:378" 1, artikel "1:431" 1, artikel "1:450" 1]
inductive Beschermingsgrond where
  | toestand
  | drankOfDrugs
  | verkwistingOfSchulden
  deriving DecidableEq, Repr

/-- De gronden per maatregel. -/
@[artikel "1:378" 1, artikel "1:431" 1, artikel "1:450" 1]
def Beschermingsmaatregel.grond : Beschermingsmaatregel → Beschermingsgrond → Bool
  | .curatele, g => g == .toestand || g == .drankOfDrugs
  | .bewind, g => g == .toestand || g == .verkwistingOfSchulden
  | .mentorschap, g => g == .toestand

/-- **Alleen de lichamelijke of geestelijke toestand opent alle drie de deuren.** Schulden leiden alleen tot bewind, verslaving op zichzelf alleen tot curatele: voor een verslaafde die niet meer dan een bewind of mentor nodig heeft, moet de rechter
die verslaving als geestelijke toestand of als oorzaak van schulden kunnen zien. -/
theorem beschermingsgronden :
    [Beschermingsmaatregel.curatele, .bewind, .mentorschap].map (·.grond .toestand) = [true, true, true] ∧
      [Beschermingsmaatregel.curatele, .bewind, .mentorschap].map (·.grond .drankOfDrugs) = [true, false, false] ∧
      [Beschermingsmaatregel.curatele, .bewind, .mentorschap].map (·.grond .verkwistingOfSchulden) = [false, true, false] := by decide

/-- Voor wanneer de maatregel wordt gevraagd. -/
@[artikel "1:378" 2, artikel "1:431" 2, artikel "1:431" 3, artikel "1:450" 2, artikel "1:450" 3]
inductive Beschermingsmoment where
  | nu
  /-- Voor een minderjarige, met werking vanaf zijn meerderjarigheid. -/
  | bijMeerderjarigheid
  /-- Omdat de toestand binnen afzienbare tijd wordt verwacht. -/
  | verwacht
  deriving DecidableEq, Repr

/-- Art. 1:378 lid 2, 1:431 lid 2 en 3 en 1:450 lid 2 en 3: vooruit regelen kan bij meerderjarigheid voor alle drie, op een verwachte achteruitgang alleen voor bewind en mentorschap. -/
@[artikel "1:378" 2, artikel "1:431" 2, artikel "1:431" 3, artikel "1:450" 2, artikel "1:450" 3]
def Beschermingsmaatregel.kanVoor (m : Beschermingsmaatregel) (w : Beschermingsmoment) : Bool := w != .verwacht || m != .curatele

/-- Art. 1:378 lid 3, 1:431 lid 4 en 1:450 lid 4: de rechter die al over gedwongen zorg oordeelt, mag ook het verzoek om de maatregel behandelen. -/
@[artikel "1:378" 3, artikel "1:431" 4, artikel "1:450" 4]
inductive Zorgzaak where
  /-- Wet zorg en dwang. -/
  | rechterlijkeMachtiging
  /-- Wet verplichte ggz. -/
  | zorgmachtiging
  /-- Wet verplichte ggz. -/
  | voortzettingCrisismaatregel
  deriving DecidableEq, Repr

vereist WetZorgEnDwang voor Zorgzaak omdat "art. 1:378 lid 3, 1:431 lid 4 en 1:450 lid 4: de rechterlijke machtiging"
vereist WetVerplichteGeestelijkeGezondheidszorg voor Zorgzaak omdat "art. 1:378 lid 3, 1:431 lid 4 en 1:450 lid 4: de zorgmachtiging"

/-! ## Wie de maatregel kan vragen (art. 1:379, 1:432 en 1:451) -/

/-- Wie een maatregel vraagt. -/
@[artikel "1:379" 1, artikel "1:379" 2, artikel "1:432" 1, artikel "1:432" 2, artikel "1:451" 1, artikel "1:451" 2]
inductive Beschermingsverzoeker where
  | betrokkene
  /-- Echtgenoot, geregistreerde partner of andere levensgezel. -/
  | partner
  | bloedverwant (v : Verwantschap)
  | aanverwant (v : Verwantschap)
  /-- Wie met een ouder het gezag heeft (art. 1:253sa en 1:253t), of de voogd. -/
  | gezagsdragerOfVoogd
  | curator
  | bewindvoerder
  | mentor
  | openbaarMinisterie
  /-- De instelling die de betrokkene verzorgt of begeleidt. -/
  | instelling
  /-- Het college van burgemeester en wethouders van zijn woonplaats. -/
  | college
  deriving DecidableEq, Repr

/-- Bloedverwanten in de rechte lijn onbeperkt, in de zijlijn tot en met de vierde graad. -/
def verwantMagVerzoeken (v : Verwantschap) : Bool := v.rechteLijn || (v.zijlijn && v.totEnMet 4)

/-- Wie wat kan vragen. `moment = verwacht`: alleen de betrokkene zelf. `grond`: het college alleen bij verkwisting of schulden. -/
@[artikel "1:379" 1, artikel "1:379" 2, artikel "1:432" 1, artikel "1:432" 2, artikel "1:451" 1, artikel "1:451" 2]
def Beschermingsmaatregel.magVerzoeken (m : Beschermingsmaatregel) (door : Beschermingsverzoeker) (moment : Beschermingsmoment := .nu) (grond : Beschermingsgrond := .toestand) : Bool :=
  if moment == .verwacht then m != .curatele && door == .betrokkene else match door with
    | .betrokkene | .partner | .gezagsdragerOfVoogd | .openbaarMinisterie | .instelling => true
    | .bloedverwant v => verwantMagVerzoeken v
    | .aanverwant _ => false
    | .curator => m != .curatele
    | .bewindvoerder => m != .bewind
    | .mentor => m != .mentorschap
    | .college => m == .bewind && grond == .verkwistingOfSchulden

/-- **Een neef kan curatele vragen, een schoonzoon niet.** De drie artikelen noemen alleen bloedverwanten; aanverwanten moeten via het openbaar ministerie of de instelling. -/
theorem beschermingsverzoek_familie (m : Beschermingsmaatregel) : m.magVerzoeken (.bloedverwant ⟨2, 2⟩) = true ∧ (∀ v, m.magVerzoeken (.aanverwant v) = false) := by cases m <;> simp [Beschermingsmaatregel.magVerzoeken] <;> decide

/-- **Wie zijn toekomst zelf wil regelen, kan dat alleen zelf**: voor een verwachte achteruitgang kan niemand anders vragen, ook het openbaar ministerie niet. Bij het bewind staat dat alleen in lid 1 ("uitsluitend"); art. 1:432 lid 2 ("voorts") herhaalt de uitzondering niet, art. 1:451 lid 2 wel. -/
theorem beschermingsverzoek_verwacht (m : Beschermingsmaatregel) (d : Beschermingsverzoeker) (h : m.magVerzoeken d .verwacht = true) : d = .betrokkene := by
  cases m <;> simp_all [Beschermingsmaatregel.magVerzoeken]

/-- Art. 1:379 lid 2, 1:432 lid 2 en 1:451 lid 2: een instelling (en het college) moet uitleggen waarom de naaste familie niets deed; familie in de derde en vierde graad van de zijlijn telt daarbij niet. -/
@[artikel "1:379" 2, artikel "1:432" 2, artikel "1:451" 2]
def Beschermingsverzoeker.uitlegNodig (d : Beschermingsverzoeker) : Bool := d == .instelling || d == .college

/-- Hoe zij ambtshalve tot stand kunnen komen: art. 1:432 lid 3–5 en 1:451 lid 3 en 4: bij afwijzing van curatele of opheffing daarvan kan de rechter ambtshalve bewind of mentorschap instellen; voor bewind ook bij een bestuursopdracht tussen echtgenoten (art. 1:91). -/
@[artikel "1:432" 3, artikel "1:432" 4, artikel "1:432" 5, artikel "1:451" 3, artikel "1:451" 4]
def Beschermingsmaatregel.ambtshalve (m : Beschermingsmaatregel) (curateleAfgewezenOfOpgeheven bestuursopdracht : Bool) : Bool := match m with
  | .curatele => false
  | .bewind => curateleAfgewezenOfOpgeheven || bestuursopdracht
  | .mentorschap => curateleAfgewezenOfOpgeheven

/-! ## Benoeming (art. 1:383, 1:435 en 1:452) -/

/-- Iemand die curator, bewindvoerder of mentor wil worden. -/
@[artikel "1:383" 5, artikel "1:383" 6, artikel "1:383" 7, artikel "1:435" 6, artikel "1:435" 7, artikel "1:452" 6, artikel "1:452" 7]
structure Beschermer where
  /-- Partner, ouder, kind, broer of zus (art. 1:383 lid 3). -/
  naaste : Bool := false
  handelingsonbekwaam : Bool := false
  onderMentorschap : Bool := false
  /-- Bewindvoerder van de betrokkene in diens schuldsanering (art. 287 lid 3 Faillissementswet). -/
  schuldsaneringsbewindvoerder : Bool := false
  hulpverlener : Bool := false
  /-- Hoort bij leiding of personeel van de instelling, of is op een van de drie manieren daarmee verbonden (meer dan de helft van de stemmen of benoemingen, een groep naar art. 2:24b, of een gedeelde bestuurder). -/
  verbondenMetInstelling : Bool := false
  goederenOnderBewind : Bool := false
  failliet : Bool := false
  inSchuldsanering : Bool := false
  /-- Voor hoeveel mensen hij al curator, bewindvoerder of mentor is, deze meegeteld. -/
  aantalPersonen : Nat := 1
  /-- Voldoet aan de kwaliteitseisen van de AMvB en aan de administratieplichten, met de verklaringen en het verslag. -/
  voldoetKwaliteitseisen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:383 lid 7, 1:435 lid 7 en 1:452 lid 7: welke administratieplicht geldt: art. 2:10 voor een rechtspersoon, art. 3:15i voor wie het zelfstandig als beroep doet. -/
@[artikel "1:383" 7, artikel "1:435" 7, artikel "1:452" 7]
def Beschermer.administratieplicht (_b : Beschermer) (rechtspersoon : Bool) : Administratieplichtige := if rechtspersoon then .bestuurRechtspersoon else .bedrijfOfBeroep

/-- **Een zelfstandige beschermer en een stichting bewaren hun administratie allebei zeven jaar.** -/
theorem beschermer_bewaart (b : Beschermer) (r : Bool) : art2_10_bewaarjaren (b.administratieplicht r) = some 7 := by cases r <;> rfl

/-- Eigen financiële problemen. -/
def Beschermer.financieelOnbekwaam (b : Beschermer) : Bool := b.goederenOnderBewind || b.failliet || b.inSchuldsanering

/-- De uitsluitingen. Voor het bewind sluiten eigen financiële problemen altijd uit; voor de curatele niet bij een naaste als de medecurator het vermogen beheert; voor het mentorschap noemt art. 1:452 lid 6 ze niet. -/
@[artikel "1:383" 5, artikel "1:383" 6, artikel "1:435" 6, artikel "1:452" 6]
def Beschermingsmaatregel.uitgesloten (m : Beschermingsmaatregel) (b : Beschermer) (medecuratorVoertBewind : Bool := false) : Bool :=
  b.handelingsonbekwaam || b.onderMentorschap || b.hulpverlener || b.verbondenMetInstelling || match m with
    | .curatele => b.schuldsaneringsbewindvoerder || (b.financieelOnbekwaam && !(b.naaste && medecuratorVoertBewind))
    | .bewind => b.schuldsaneringsbewindvoerder || b.financieelOnbekwaam
    | .mentorschap => false

/-- Art. 1:383 lid 7, 1:435 lid 7 en 1:452 lid 7: wie voor drie of meer mensen optreedt en geen naaste is, moet aan de kwaliteitseisen voldoen. "Ten behoeve van drie of meer personen ... is" is gelezen met de nieuwe benoeming meegeteld; strikt gelezen telt alleen wie al is benoemd, en
geldt de eis pas bij de vierde. -/
@[artikel "1:383" 7, artikel "1:435" 7, artikel "1:452" 7]
def Beschermer.kwaliteitseisen (b : Beschermer) : Bool := !b.naaste && decide (3 ≤ b.aantalPersonen)

@[artikel "1:383" 5, artikel "1:383" 6, artikel "1:383" 7, artikel "1:435" 6, artikel "1:435" 7, artikel "1:452" 6, artikel "1:452" 7]
def Beschermingsmaatregel.benoembaar (m : Beschermingsmaatregel) (b : Beschermer) (medecuratorVoertBewind : Bool := false) : Bool :=
  !m.uitgesloten b medecuratorVoertBewind && (!b.kwaliteitseisen || b.voldoetKwaliteitseisen)

/-- **Een failliete zoon kan mentor zijn, nooit bewindvoerder, en curator alleen naast iemand die het geld beheert.** -/
theorem benoeming_faillieteZoon :
    let z : Beschermer := { naaste := true, failliet := true }
    Beschermingsmaatregel.mentorschap.benoembaar z = true ∧ Beschermingsmaatregel.bewind.benoembaar z true = false ∧
      Beschermingsmaatregel.curatele.benoembaar z = false ∧ Beschermingsmaatregel.curatele.benoembaar z true = true := by decide

/-- **De behandelend arts en het personeel van de zorginstelling kunnen nooit worden benoemd**, ook niet als zij familie zijn. -/
theorem benoeming_hulpverlener (m : Beschermingsmaatregel) (b : Beschermer) (c : Bool) (h : b.hulpverlener = true ∨ b.verbondenMetInstelling = true) : m.benoembaar b c = false := by
  rcases h with h | h <;> simp [Beschermingsmaatregel.benoembaar, Beschermingsmaatregel.uitgesloten, h]

/-- Wie voorrang heeft bij de benoeming. -/
@[artikel "1:383" 2, artikel "1:383" 3, artikel "1:435" 3, artikel "1:435" 4, artikel "1:452" 3, artikel "1:452" 4]
inductive Benoemingsvoorkeur where
  | doorBetrokkeneGewenst
  | partner
  | ouderKindBroerOfZus
  | ander
  deriving DecidableEq, Repr

/-- De volgorde: de uitdrukkelijke wens van de betrokkene, tenzij gegronde redenen zich verzetten; dan de partner; dan naaste familie. Een nieuwe partner kan vragen in de plaats te komen. -/
@[artikel "1:383" 2, artikel "1:383" 3, artikel "1:435" 3, artikel "1:435" 4, artikel "1:452" 3, artikel "1:452" 4]
def benoemingsvolgorde (wens gegrondeRedenenTegenWens partner naasteFamilie : Bool) : Benoemingsvoorkeur :=
  if wens && !gegrondeRedenenTegenWens then .doorBetrokkeneGewenst else if partner then .partner else if naasteFamilie then .ouderKindBroerOfZus else .ander

/-- Art. 1:383 lid 1 en 4, 1:435 lid 1, 2 en 5 en 1:452 lid 1, 2 en 5: de rechter toetst bereidheid en geschiktheid; ook een rechtspersoon met volledige rechtsbevoegdheid kan. Een tijdelijke benoeming noemt de wet alleen bij bewind en mentorschap; bij curatele is er de provisionele bewindvoerder. -/
@[artikel "1:383" 1, artikel "1:383" 4, artikel "1:435" 1, artikel "1:435" 2, artikel "1:435" 5, artikel "1:452" 1, artikel "1:452" 2, artikel "1:452" 5]
def Beschermingsmaatregel.tijdelijkeBenoeming (m : Beschermingsmaatregel) : Bool := m != .curatele

/-- De stukken die een beroepsmatige vertegenwoordiger overlegt. -/
@[artikel "1:383" 8, artikel "1:383" 9, artikel "1:435" 8, artikel "1:435" 9, artikel "1:452" 8]
inductive Kwaliteitsstuk where
  /-- Onder a: eigen verklaring dat hij voldoet. -/
  | eigenVerklaring
  /-- Onder b: verslag van een accountant (bij een mentor ook van een deskundige). -/
  | verslag
  /-- Onder c: verklaring van een accountant bij de balans of jaarrekening. -/
  | accountantsverklaring
  deriving DecidableEq, Repr

/-- Hoeveel maanden een eerder overgelegd stuk volstaat: twaalf, maar voor de accountantsverklaring van een mentor 24. -/
@[artikel "1:383" 8, artikel "1:435" 8, artikel "1:452" 8]
def Beschermingsmaatregel.stukGeldigMaanden (m : Beschermingsmaatregel) (s : Kwaliteitsstuk) : Nat := if m == .mentorschap && s == .accountantsverklaring then 24 else 12

/-- Welke stukken nodig zijn. Banken, notarissen, gerechtsdeurwaarders en accountants hoeven als curator of bewindvoerder geen accountantsverklaring over te leggen; voor mentoren ontbreekt die vrijstelling. -/
@[artikel "1:383" 8, artikel "1:383" 9, artikel "1:435" 8, artikel "1:435" 9, artikel "1:452" 8]
def Beschermingsmaatregel.stukNodig (m : Beschermingsmaatregel) (s : Kwaliteitsstuk) (vrijgesteldBeroep : Bool) : Bool := !(s == .accountantsverklaring && vrijgesteldBeroep && m != .mentorschap)

/-- Art. 1:383 lid 10, 1:437 en 1:452 lid 9: er kunnen er twee zijn. Ieder kan dan alles alleen, tenzij de rechter de taken verdeelt; bij onenigheid beslist de kantonrechter. -/
@[artikel "1:383" 10, artikel "1:437" 1, artikel "1:437" 2, artikel "1:437" 3, artikel "1:452" 9]
def mederBevoegd (takenVerdeeld taakVanDeze : Bool) : Bool := !takenVerdeeld || taakVanDeze

vereist Faillissementswet art "287" lid 3 voor Beschermer omdat "art. 1:383 lid 5 c en 1:435 lid 6 f: de bewindvoerder in de schuldsanering"
vereist WetOpHetFinancieelToezicht art "1:1" voor Beschermingsmaatregel.stukNodig omdat "art. 1:383 lid 9 en 1:435 lid 9: de bank"

/-! ## Begin, ontslag en einde -/

/-- Art. 1:383 lid 11, 1:434 lid 2, 1:435 lid 10, 1:451 lid 5 en 1:452 lid 10: de taak begint de dag na verstrekking of verzending, of later als de beschikking dat zegt, en niet voor de meerderjarigheid. De curatele zelf werkt al vanaf de uitspraak (art. 1:381 lid 1, `art1_381_lid1_werktVanaf`). -/
@[artikel "1:383" 11, artikel "1:434" 2, artikel "1:435" 10, artikel "1:451" 5, artikel "1:452" 10]
def beschermingstaakVanaf (verzonden : Dag) (later meerderjarigOp : Option Dag := none) : Dag := max (max (verzonden + 1) (later.getD 0)) (meerderjarigOp.getD 0)

/-- **Wie onder curatele komt, is minstens een dag onbekwaam zonder dat zijn curator al iets mag**: de curatele werkt vanaf de uitspraak, de taak van de curator pas de dag na verzending. -/
theorem art1_383_gat (c : Curatele) (h : c.meerderjarigOp = none) (verzonden : Nat) (hv : c.uitgesproken ≤ verzonden) :
    art1_381_lid1_werktVanaf c < beschermingstaakVanaf verzonden := by
  have hulp (u v : Nat) (h : u ≤ v) : u < max (max (v + 1) 0) 0 := by omega
  simpa [art1_381_lid1_werktVanaf, h, beschermingstaakVanaf] using hulp _ _ hv

/-- Waardoor een curator, bewindvoerder of mentor ophoudt. -/
@[artikel "1:385" 1, artikel "1:448" 1, artikel "1:461" 1]
inductive Taakeinde where
  | eindeMaatregel
  | tijdVerstreken
  | overlijden
  | onderCuratele
  | faillissementOfSchuldsanering
  | bewindOverEigenGoederen
  | mentorschapVoorHemzelf
  | ontslag
  deriving DecidableEq, Repr

/-- Art. 1:448 lid 1 en 1:461 lid 1: faillissement en eigen bewind beëindigen de taak van een bewindvoerder, niet die van een mentor; een mentorschap voor hemzelf alleen die van een mentor. Voor de curator zijn deze gronden er niet: hij verliest zijn taak door ontslag (art. 1:385 lid 1 onder d). -/
@[artikel "1:385" 1, artikel "1:448" 1, artikel "1:461" 1]
def Beschermingsmaatregel.taakEindigtDoor (m : Beschermingsmaatregel) (e : Taakeinde) : Bool := match e with
  | .eindeMaatregel | .ontslag => true
  | .tijdVerstreken | .overlijden | .onderCuratele => m != .curatele
  | .faillissementOfSchuldsanering | .bewindOverEigenGoederen => m == .bewind
  | .mentorschapVoorHemzelf => m == .mentorschap

/-- **Komt een bewindvoerder zelf onder mentorschap, dan blijft hij formeel bewindvoerder**, al had hij zo nooit benoemd mogen worden (art. 1:435 lid 6 onder b); hij moet worden ontslagen. -/
theorem art1_448_mentorschap : Beschermingsmaatregel.bewind.taakEindigtDoor .mentorschapVoorHemzelf = false ∧ Beschermingsmaatregel.bewind.benoembaar { onderMentorschap := true } = false := by decide

/-- Art. 1:385 lid 1 onder d, 1:448 lid 2 en 1:461 lid 2: ontslag op eigen verzoek, om gewichtige redenen of omdat hij niet meer aan de eisen voldoet. -/
@[artikel "1:385" 1, artikel "1:448" 2, artikel "1:461" 2]
def beschermerOntslaan (eigenVerzoek gewichtigeRedenen voldoetNietMeer : Bool) : Bool := eigenVerzoek || gewichtigeRedenen || voldoetNietMeer

/-- Art. 1:448 lid 2 en 1:461 lid 2: een schorsing zonder hem te horen vervalt na twee weken, tenzij hij intussen gehoord kon worden. -/
@[artikel "1:448" 2, artikel "1:461" 2]
def schorsingGeldt (beschikking op : Dag) (gehoordOp : Option Dag) : Bool :=
  (AlgemeneTermijnenwet.einddag beschikking (.weken 2)).any fun e => decide (op ≤ e) || gehoordOp.any fun g => decide (g ≤ e)

/-- Art. 1:448 lid 3 en 1:461 lid 3: wie stopt, doet nog wat niet kan wachten tot een opvolger het overneemt; bij overlijden of faillissement rust dat op erfgenamen of curator als zij ervan weten. -/
@[artikel "1:448" 3, artikel "1:461" 3]
def nazorgplicht (kanWachtenZonderNadeel opvolgerBegonnen : Bool) : Bool := !kanWachtenZonderNadeel && !opvolgerBegonnen

/-- Een lopende maatregel. -/
@[artikel "1:389" 1, artikel "1:449" 1, artikel "1:462" 1]
structure LopendeMaatregel where
  soort : Beschermingsmaatregel
  tot : Option Dag := none
  /-- De dag van een opheffing die in kracht van gewijsde is, of een eerdere dag die de beschikking noemt. -/
  opgeheven : Option Dag := none
  overleden : Option Dag := none
  /-- Een andere maatregel die ervoor in de plaats kwam, en wanneer. -/
  vervangenDoor : Option (Beschermingsmaatregel × Dag) := none
  deriving DecidableEq, Repr

/-- Art. 1:389 lid 1 c, 1:449 lid 1 en 1:462 lid 1: curatele eindigt als er bewind of mentorschap voor in de plaats komt; bewind en mentorschap eindigen door curatele. Bewind en mentorschap kunnen samen bestaan. -/
@[artikel "1:389" 1, artikel "1:449" 1, artikel "1:462" 1]
def Beschermingsmaatregel.verdringt (nieuw oud : Beschermingsmaatregel) : Bool := (nieuw == .curatele) != (oud == .curatele)

@[artikel "1:389" 1, artikel "1:389" 2, artikel "1:449" 1, artikel "1:449" 2, artikel "1:462" 1, artikel "1:462" 2]
def LopendeMaatregel.looptOp (l : LopendeMaatregel) (op : Dag) : Bool :=
  l.tot.all (fun t => decide (op < t)) && l.opgeheven.all (fun t => decide (op < t)) && l.overleden.all (fun t => decide (op < t)) &&
    l.vervangenDoor.all fun (m, t) => !m.verdringt l.soort || decide (op < t)

/-- **Curatele staat altijd alleen, bewind en mentorschap gaan samen.** -/
theorem maatregelen_samen (a b : Beschermingsmaatregel) : a.verdringt b = false ↔ (a = .curatele ∧ b = .curatele) ∨ (a ≠ .curatele ∧ b ≠ .curatele) := by cases a <;> cases b <;> decide

/-- Art. 1:389 lid 2, 1:449 lid 2 en 1:462 lid 2: opheffing als de maatregel niet meer nodig is of niet zinvol blijkt. -/
@[artikel "1:389" 2, artikel "1:449" 2, artikel "1:462" 2]
def maatregelOpheffen (nogNodig zinvol : Bool) : Bool := !nogNodig || !zinvol

/-- Art. 1:389 lid 3, 1:449 lid 3 en 1:462 lid 3: op een verzoek om verlenging beslist de kantonrechter binnen twee maanden; tegen een afwijzing staat niets open. -/
@[artikel "1:389" 3, artikel "1:449" 3, artikel "1:462" 3]
def verlengingBeslissenVoor (verzoek : Dag) : Option Dag := AlgemeneTermijnenwet.einddag verzoek (.maanden 2)

/-- Art. 1:384, 1:448 lid 4 en 1:461 lid 4: wordt de maatregel in hoger beroep vernietigd, dan stopt de taak de dag na die uitspraak; wat intussen is gedaan, blijft de betrokkene binden. -/
@[artikel "1:384", artikel "1:448" 4, artikel "1:461" 4]
def art1_384_blijftBinden (handeling vernietiging : Dag) : Bool := decide (handeling ≤ vernietiging)

/-- Art. 1:385 lid 2, 1:446a en 1:459 lid 3: minstens elke vijf jaar een verslag over de vraag of de maatregel moet doorlopen. -/
@[artikel "1:385" 2, artikel "1:446a", artikel "1:459" 3]
def vijfjaarsverslagVoor (vorige : Dag) (rechterEerder : Option Dag := none) : Dag := min (Kalender.jarenLater vorige 5) (rechterEerder.getD (Kalender.jarenLater vorige 5))

/-- Hoe de rechter de gronden voor een maatregel weegt; de ruimste maatregel alleen als een lichtere niet volstaat. Alleen art. 1:378 lid 1 schrijft die toets voor, art. 1:431 en 1:450 niet. -/
@[artikel "1:378" 1]
theorem art1_378_lichtsteMiddel (g : Option Art1_378_Grond) (n : Bool) : art1_378_lid1_kan g n true = false := by simp [art1_378_lid1_kan]

end Wetgeving.BurgerlijkWetboek
