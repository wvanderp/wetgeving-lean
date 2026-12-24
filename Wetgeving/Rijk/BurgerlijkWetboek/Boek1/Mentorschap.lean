import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Beschermingsbewind
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Curatele

/-!
# Burgerlijk Wetboek Boek 1, titel 20: mentorschap (art. 1:450–1:462)

Bron: BWBR0002656, toestand 1 januari 2024 (`BWBR0002656_2024-01-01_0.xml`), geldend op de
peildatum 9 februari 2024. <https://wetten.overheid.nl/BWBR0002656/2024-02-09>

Verzoekers, benoeming, begin en einde staan in `Beschermingsmaatregelen.lean`; art. 1:456 en 1:454 lid 2 staan bij de gelijke regels in `Beschermingsbewind.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 1:450 lid 1: mentorschap als iemand door zijn toestand zijn persoonlijke belangen niet goed kan waarnemen, of daarin wordt bemoeilijkt. -/
@[artikel "1:450" 1]
def art1_450_kan (toestand nietInStaat bemoeilijkt : Bool) : Bool := toestand && (nietInStaat || bemoeilijkt)

/-- **De drempel voor een mentor ligt lager dan die voor een bewindvoerder**: "bemoeilijkt wordt" volstaat, terwijl art. 1:431 vraagt dat iemand "niet in staat is". -/
theorem art1_450_drempel : art1_450_kan true false true = true ∧ ({ grond := .toestand, nietInStaat := false } : Bewindsverzoek).kan = false := by decide

/-- Waar een handeling over gaat. -/
@[artikel "1:453" 1, artikel "1:453" 4, artikel "1:458"]
inductive Zorgaangelegenheid where
  /-- Verzorging, verpleging, behandeling of begeleiding. -/
  | zorg
  /-- Andere persoonlijke zaken; de mentor geeft raad en waakt (lid 4). -/
  | anderPersoonlijk
  | vermogen
  deriving DecidableEq, Repr

/-- Wat mentorschap met iemands bevoegdheid doet. -/
@[artikel "1:453" 1, artikel "1:453" 2, artikel "1:453" 3, artikel "1:458"]
structure Mentorhandeling where
  over : Zorgaangelegenheid
  rechtshandeling : Bool
  /-- De mentor geeft toestemming om het zelf te doen (lid 2). -/
  toestemmingMentor : Bool := false
  /-- Uit een wet of verdrag volgt iets anders, zoals bij een wilsbekwame patiënt (art. 7:450 en verder, nog niet in Lean). -/
  wetAnders : Bool := false
  /-- De aard van de handeling laat geen vertegenwoordiging toe. -/
  hoogstpersoonlijk : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:453 lid 1 en 2: mag de betrokkene deze rechtshandeling zelf verrichten? -/
@[artikel "1:453" 1, artikel "1:453" 2]
def Mentorhandeling.betrokkeneBevoegd (h : Mentorhandeling) : Bool := h.over != .zorg || !h.rechtshandeling || h.toestemmingMentor || h.wetAnders

/-- Art. 1:453 lid 2 en 3 en 1:458: treedt de mentor op? Een bewindvoerder die geen mentor is, blijft hier buiten. -/
@[artikel "1:453" 2, artikel "1:453" 3, artikel "1:458"]
def Mentorhandeling.mentorBevoegd (h : Mentorhandeling) : Bool := h.over == .zorg && !h.wetAnders && (h.rechtshandeling || !h.hoogstpersoonlijk)

/-- **Een mentor gaat niet over geld, en een bewindvoerder niet over zorg.** Wie beide nodig heeft, krijgt twee maatregelen of curatele. -/
theorem art1_453_gescheiden (r t w p : Bool) : (⟨.vermogen, r, t, w, p⟩ : Mentorhandeling).mentorBevoegd = false ∧ (⟨.vermogen, r, t, w, p⟩ : Mentorhandeling).betrokkeneBevoegd = true := by cases r <;> cases t <;> cases w <;> cases p <;> decide

/-- Art. 1:453 lid 5 (en 1:381 lid 4 voor curatele): verzet de betrokkene zich tegen iets ingrijpends, dan mag het alleen als het kennelijk nodig is om ernstig nadeel voor hem te voorkomen. -/
@[artikel "1:453" 5, artikel "1:381" 4]
def art1_453_magDoorgaan (ingrijpend verzet kennelijkNodigTegenErnstigNadeel : Bool) : Bool := !(ingrijpend && verzet) || kennelijkNodigTegenErnstigNadeel

/-- **Ook wie onbevoegd is, kan een operatie tegenhouden.** Lid 5 vraagt geen wilsbekwaamheid, alleen verzet. -/
theorem art1_453_verzet (h : Mentorhandeling) (_z : h.betrokkeneBevoegd = false) : art1_453_magDoorgaan true true false = false := rfl

/-- Art. 1:453a: het gezag over kinderen. Een mentorschap neemt het niet weg, tenzij de rechter art. 1:246 van toepassing verklaart, bij de instelling of later. -/
@[artikel "1:453a" 1, artikel "1:453a" 2]
def onbevoegdTotGezagDoor (m : Beschermingsmaatregel) (rechterVerklaart246 : Bool) : Bool := match m with
  | .curatele => true
  | .bewind => false
  | .mentorschap => rechterVerklaart246

/-- **Een ouder onder curatele verliest het gezag vanzelf, onder mentorschap alleen als de rechter het zegt, onder bewind nooit.** -/
theorem art1_453a_gezag : [Beschermingsmaatregel.curatele, .mentorschap, .bewind].map (onbevoegdTotGezagDoor · false) = [true, false, false] := by decide

/-- Art. 1:454 lid 1: de mentor betrekt de betrokkene zoveel mogelijk en laat hem zelf doen wat hij redelijk kan beoordelen. -/
@[artikel "1:454" 1, artikel "1:381" 4]
def art1_454_zelfLatenDoen (redelijkeWaardering : Bool) : Bool := redelijkeWaardering

/-- Art. 1:455: de betrokkene staat in voor de schulden die de mentor namens hem maakt; wat een mentor buiten zijn hoedanigheid doet, bindt hem niet. Art. 6:172 (schade door een vertegenwoordiger) staat nog niet in Lean. -/
@[artikel "1:455"]
def art1_455_aansprakelijk (inHoedanigheid namensBetrokkene : Bool) : Bool := inHoedanigheid && namensBetrokkene

/-- Wie de rechtshandeling in strijd met art. 1:453 verrichtte. -/
@[artikel "1:457" 1, artikel "1:457" 2, artikel "1:457" 3]
inductive Onbevoegde where
  | betrokkene
  | mentor
  deriving DecidableEq, Repr

/-- Art. 1:457: vernietigbaar tegenover een wederpartij die het mentorschap (bij de betrokkene) of de onbevoegdheid (bij de mentor) kende of had moeten kennen. -/
@[artikel "1:457" 1, artikel "1:457" 2, artikel "1:457" 3]
def Onbevoegde.vernietigbaar (o : Onbevoegde) (kendeMentorschap kendeOnbevoegdheid : Bool) : Bool := match o with
  | .betrokkene => kendeMentorschap
  | .mentor => kendeOnbevoegdheid

/-- Art. 1:459 lid 1 en 4: verslag als de kantonrechter erom vraagt, en aan het einde schriftelijk aan opvolger, kantonrechter en, bij afloop of opheffing, aan de betrokkene. -/
@[artikel "1:459" 1, artikel "1:459" 4]
def art1_459_verslagAanBetrokkene (afgelopenOfOpgeheven : Bool) : Bool := afgelopenOfOpgeheven

/-- Art. 1:459 lid 2 (tegenover art. 1:386 lid 1 en 1:445 lid 4): hoe vaak een beroepsmatige vertegenwoordiger zijn stukken overlegt, in jaren. De mentor hoeft de accountantsverklaring maar eens in de twee jaar. -/
@[artikel "1:386" 1, artikel "1:445" 4, artikel "1:459" 2]
def Beschermingsmaatregel.stukElke (m : Beschermingsmaatregel) (s : Kwaliteitsstuk) : Nat := if m == .mentorschap && s == .accountantsverklaring then 2 else 1

/-- **Een stuk hoeft nooit vaker te worden gemaakt dan het bij een nieuwe benoeming nog meetelt**: de jaarlijkse of tweejaarlijkse plicht sluit precies aan op de twaalf en 24 maanden van art. 1:383, 1:435 en 1:452 lid 8. -/
theorem kwaliteitsstuk_aansluiting (m : Beschermingsmaatregel) (s : Kwaliteitsstuk) : m.stukGeldigMaanden s = 12 * m.stukElke s := by cases m <;> cases s <;> rfl

/-- Art. 1:460: de mentor mag noodzakelijke kosten rekenen en krijgt een beloning volgens een ministeriële regeling. -/
@[artikel "1:460" 1, artikel "1:460" 2]
def art1_460_kosten (noodzakelijk gemaaktBijTaak : Bool) : Bool := noodzakelijk && gemaaktBijTaak

end Wetgeving.BurgerlijkWetboek
