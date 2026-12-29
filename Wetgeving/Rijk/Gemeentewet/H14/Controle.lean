import Wetgeving.Rijk.BurgerlijkWetboek.Boek2.Jaarrekening
import Wetgeving.Rijk.Gemeentewet.H09.Raad
import Wetgeving.Rijk.Gemeentewet.H11a.Rekenkameronderzoek
import Wetgeving.Rijk.AlgemeneTermijnenwet.H01.Kalender

/-!
# Gemeentewet, hoofdstuk XIV: de administratie en de controle (art. 212–215)

Bron: BWBR0005416, toestand 1 oktober 2026.
<https://wetten.overheid.nl/BWBR0005416/2026-10-01>
-/

namespace Wetgeving.Gemeentewet

/-- De financiële verordening (art. 212). -/
@[artikel "212"]
structure FinancieleVerordening where
  /-- Lid 1: uitgangspunten voor beleid, beheer en organisatie, met waarborgen voor rechtmatigheid, verantwoording en controle. -/
  uitgangspuntenEnWaarborgen : Bool
  /-- Lid 2 onder a. -/
  waarderingEnAfschrijving : Bool
  /-- Lid 2 onder b: grondslagen voor prijzen en tarieven van art. 229b. -/
  grondslagenTarieven : Bool
  /-- Lid 2 onder b: ook voor de afvalstoffenheffing. -/
  grondslagenAfval : Bool
  /-- Lid 2 onder c: de financieringsfunctie. -/
  financieringsfunctie : Bool
  deriving DecidableEq, Repr

/-- Art. 212 lid 1 en 2: de verordening is volledig. Grondslagen voor de afvalstoffenheffing zijn alleen nodig als de gemeente die
heft. -/
@[artikel "212" 1, artikel "212" 2]
def FinancieleVerordening.volledig (v : FinancieleVerordening) (heftAfvalstoffenheffing : Bool) : Bool :=
  v.uitgangspuntenEnWaarborgen && v.waarderingEnAfschrijving && v.grondslagenTarieven && v.financieringsfunctie &&
    (!heftAfvalstoffenheffing || v.grondslagenAfval)

/-- Wat de accountant verklaart (art. 213 lid 3). -/
@[artikel "213" 3]
structure Accountantsverklaring where
  /-- a: getrouw beeld van baten, lasten en vermogen. -/
  getrouwBeeld : Bool
  /-- b: specifieke uitkeringen rechtmatig. -/
  specifiekeUitkeringenRechtmatig : Bool
  /-- c: opgesteld volgens de regels van art. 186. -/
  volgensRegels : Bool
  /-- d: het jaarverslag past bij de jaarrekening. -/
  jaarverslagVerenigbaar : Bool
  deriving DecidableEq, Repr

vereist FinancieleVerhoudingswet art "17" voor Accountantsverklaring omdat "specifieke uitkeringen"

/-- Art. 213 lid 3: de verklaring is op alle punten goedkeurend. Of de overige lasten rechtmatig zijn, staat er niet in: dat
verantwoordt het college zelf in de jaarrekening (vergelijk art. 198 lid 2). -/
@[artikel "213" 3]
def Accountantsverklaring.goedkeurend (v : Accountantsverklaring) : Bool :=
  v.getrouwBeeld && v.specifiekeUitkeringenRechtmatig && v.volgensRegels && v.jaarverslagVerenigbaar

/-- De controle door de accountant (art. 213 lid 1, 2, 4 en 5). -/
@[artikel "213" 1, artikel "213" 2, artikel "213" 4, artikel "213" 5]
structure Accountantscontrole where
  /-- Lid 1: de raad stelde regels, die toetsing van de rechtmatigheid waarborgen. -/
  verordening : Bool
  /-- Lid 2: de raad wees hem aan. -/
  aangewezenDoorRaad : Bool
  /-- Lid 2: wie controleert; hij moet accountant zijn volgens art. 2:393 lid 1 BW. -/
  accountant : BurgerlijkWetboek.Controleur
  /-- Lid 4 onder a: bevindingen over de inrichting van beheer en organisatie. -/
  bevindingenInrichting : Bool
  /-- Lid 4 onder b: de tabel van fouten en onzekerheden. -/
  tabelFouten : Bool
  /-- Lid 5: naar de raad, met afschrift aan het college. -/
  naarRaadEnCollege : Bool
  deriving DecidableEq, Repr

@[inherit_doc Accountantscontrole, artikel "213" 1, artikel "213" 2, artikel "213" 4, artikel "213" 5]
def Accountantscontrole.inOrde (c : Accountantscontrole) : Bool :=
  c.verordening && c.aangewezenDoorRaad && c.accountant.bevoegd && c.bevindingenInrichting && c.tabelFouten && c.naarRaadEnCollege

/-- **Een boekhouder kan de jaarrekening van een gemeente niet controleren**, ook niet als de raad hem aanwijst; een accountant-administratieconsulent alleen met de
aantekening van art. 2:393 lid 1 BW. -/
theorem art213_boekhouder (v a i t n : Bool) (b : Bool) : (Accountantscontrole.mk v a .ander i t n).inOrde = false ∧
    (Accountantscontrole.mk true true (.accountantAdministratieconsulent b) true true true).inOrde = b := by
  cases b <;> simp [Accountantscontrole.inOrde, BurgerlijkWetboek.Controleur.bevoegd]

/-- Art. 213 lid 6: nadere regels over reikwijdte en verslaglegging van de controle kunnen alleen bij algemene maatregel van bestuur, dus
niet bij ministeriële regeling ("krachtens" ontbreekt). -/
@[artikel "213" 6]
def art213_lid6_nadereRegels (bijAmvb _krachtensAmvb : Bool) : Bool := bijAmvb

/-- Op wie een deel van de Wet toezicht accountantsorganisaties van toepassing is als de gemeente eigen accountants heeft. -/
@[artikel "213" 7, artikel "213" 8, artikel "213" 9]
inductive Wta_Adressaat where
  | accountant | gemeente
  /-- Wie de dagelijkse leiding heeft over het onderdeel met de accountants. -/
  | dagelijkseLeiding
  deriving DecidableEq, Repr

/-- Art. 213 lid 8 en 9: welke artikelen van de Wta gelden. `eigenAccountants`: de aangewezen accountants zijn in dienst (lid 7);
`openbaarBelang`: de gemeente is aangewezen als organisatie van openbaar belang (lid 9). Lid 9 stelt de eis van eigen accountants
niet. -/
@[artikel "213" 8, artikel "213" 9]
def art213_wta (eigenAccountants openbaarBelang : Bool) : Wta_Adressaat → List String
  | .accountant => if eigenAccountants then ["25", "25a", "27"] else []
  | .dagelijkseLeiding => if eigenAccountants then ["15", "16"] else []
  | .gemeente => (if eigenAccountants then ["14", "18", "19", "20", "21"] else []) ++
      if openbaarBelang then ["22", "23", "24"] else []

vereist WetToezichtAccountantsorganisaties art "25" voor art213_wta omdat "de eisen aan de externe accountant"
vereist WetToezichtAccountantsorganisaties art "14" voor art213_wta omdat "de eisen aan de accountantsorganisatie"
vereist WetToezichtAccountantsorganisaties art "15" voor art213_wta omdat "geschiktheid en betrouwbaarheid van de leiding"
vereist WetToezichtAccountantsorganisaties art "22" voor art213_wta omdat "de extra eisen bij een organisatie van openbaar belang"

/-- De Wet toezicht accountantsorganisaties raakt een gemeente met een externe accountant niet. De rekenkamer houdt toezicht op lid 8
(art. 184a). -/
theorem art213_externeAccountant (a : Wta_Adressaat) : art213_wta false false a = [] := by cases a <;> rfl

/-- Art. 213a lid 1–3: het college onderzoekt zijn eigen doelmatigheid en doeltreffendheid volgens een verordening, meldt het onderzoek
tijdig aan de rekenkamer en stuurt het verslag aan raad en rekenkamer. -/
@[artikel "213a" 1, artikel "213a" 2, artikel "213a" 3]
def art213a_voldaan (periodiekOnderzoek verordening rekenkamerTijdigIngelicht verslagAanRaad afschriftAanRekenkamer : Bool) : Bool :=
  periodiekOnderzoek && verordening && rekenkamerTijdigIngelicht && verslagAanRaad && afschriftAanRekenkamer

/-- Art. 214: de drie verordeningen (art. 212, 213 en 213a) gaan binnen twee weken naar gedeputeerde staten; de laatste dag. -/
@[artikel "214"]
def art214_uiterlijk (vaststelling : Dag) : Option Dag := AlgemeneTermijnenwet.einddag vaststelling (.weken 2)

/-- De raad kan geen van deze drie verordeningen aan het college overlaten (art. 156 lid 2 onder f). -/
theorem art214_nietOverdraagbaar : ["212", "213", "213a"].all (fun a => art156_lid2_onderdelen.any
    fun o => o.2.1.contains a && !art156_overdraagbaar o.2.2 false) = true := by decide

/-- Art. 215: gedeputeerde staten kunnen "te allen tijde" het beheer en de inrichting van de financiële organisatie onderzoeken; een
aanleiding is niet nodig. -/
@[artikel "215"]
def art215_magOnderzoeken (_aanleiding : Bool) : Bool := true

end Wetgeving.Gemeentewet
