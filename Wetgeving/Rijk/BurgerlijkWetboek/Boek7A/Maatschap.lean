import Wetgeving.Rijk.BurgerlijkWetboek.Boek6.Verbintenissen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Conformiteit
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.HuurEnPacht
import Basis.VerkeerdeVerwijzing

/-!
# Burgerlijk Wetboek Boek 7A, titel 9, afdeling 1 en 2: wat een maatschap is, de inbreng en de verdeling (art. 7A:1655–1672)

Bron: BWBR0006000, toestand 1 juli 2025. <https://wetten.overheid.nl/BWBR0006000/2025-07-01>
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 7A:1655: "twee of meerdere personen zich verbinden om iets in gemeenschap te brengen, met het oogmerk om het daaruit ontstaande voordeel met elkander te deelen". -/
@[artikel "7A:1655"]
def art7A_1655_maatschap (partijen : Nat) (brengenInGemeenschap voordeelDelen : Bool) : Bool := decide (2 ≤ partijen) && brengenInGemeenschap && voordeelDelen

/-- **Alleen kan niemand een maatschap vormen, en zonder inbreng of gedeeld voordeel is er geen.** -/
theorem art7A_1655_samen (b v : Bool) : art7A_1655_maatschap 1 b v = false ∧ art7A_1655_maatschap 2 true true = true ∧ art7A_1655_maatschap 2 false v = false ∧ art7A_1655_maatschap 2 b false = false := by
  cases b <;> cases v <;> decide

/-- Art. 7A:1657, 1658 en 1660. -/
@[artikel "7A:1657", artikel "7A:1660"]
inductive Maatschapssoort where
  /-- Alles wat partijen door hun vlijt verkrijgen (art. 7A:1659). -/
  | algeheelVanWinst
  /-- Alle goederen, of een bepaald gedeelte daarvan, onder algemene titel. -/
  | algeheelVanGoederen
  /-- Bepaalde goederen, hun gebruik of vruchten, een bepaalde onderneming, of een bedrijf of beroep. -/
  | bijzonder
  deriving DecidableEq, Repr

/-- Art. 7A:1658: mag deze maatschap? `huwelijksOfPartnerschapsgemeenschap`: de gemeenschap van goederen van titel 7 of 8 van Boek 1, die de wet onverlet laat. -/
@[artikel "7A:1658"]
def art7A_1658_toegestaan (s : Maatschapssoort) (huwelijksOfPartnerschapsgemeenschap : Bool) : Bool := s != .algeheelVanGoederen || huwelijksOfPartnerschapsgemeenschap

/-- **Alleen de goederengemeenschap van echtgenoten en partners mag alles omvatten.** Een algehele maatschap van winst en een bijzondere maatschap mogen altijd. -/
theorem art7A_1658_alleenWinst (s : Maatschapssoort) : (art7A_1658_toegestaan s false = false ↔ s = .algeheelVanGoederen) ∧ art7A_1658_toegestaan s true = true := by cases s <;> decide

/-- Art. 7A:1659: valt een verkrijging in de algehele maatschap van winst? Alleen wat "gedurende den loop der maatschap door hare vlijt" wordt verkregen. -/
@[artikel "7A:1659"]
def art7A_1659_inWinstmaatschap (tijdensMaatschap doorVlijt : Bool) : Bool := tijdensMaatschap && doorVlijt

/-- **Een erfenis tijdens de maatschap valt er niet in, het loon van vóór de maatschap ook niet.** -/
theorem art7A_1659_vlijt : art7A_1659_inWinstmaatschap true false = false ∧ art7A_1659_inWinstmaatschap false true = false ∧ art7A_1659_inWinstmaatschap true true = true := by decide

/-- Art. 7A:1661: de maatschap begint op het ogenblik van de overeenkomst, tenzij daarbij een ander tijdstip is bepaald. -/
@[artikel "7A:1661"]
def art7A_1661_begin (overeenkomst : Dag) (bepaald : Option Dag) : Dag := bepaald.getD overeenkomst

/-- **Een later of eerder bepaald tijdstip gaat voor.** -/
theorem art7A_1661_bepaald (o b : Dag) : art7A_1661_begin o (some b) = b ∧ art7A_1661_begin o none = o := ⟨rfl, rfl⟩

/-- Art. 7A:1662 lid 1: waaruit de inbreng kan bestaan. -/
@[artikel "7A:1662" 1]
inductive Inbreng where
  | geld
  | goed
  | genotVanGoed
  | arbeid
  deriving DecidableEq, Repr

/-- Welke regels art. 7A:1662 lid 2 van overeenkomstige toepassing verklaart. -/
@[artikel "7A:1662" 2]
inductive Inbrengregels where
  | koop
  | huur
  deriving DecidableEq, Repr

/-- Art. 7A:1662 lid 2: op de inbreng van een goed de regels van koop, op die van genot de "artikelen 1584-1623", beide voor zover de rechtsverhouding zich daartegen niet verzet.
Die artikelen zijn vervallen; de huur staat sinds 2003 in titel 4 van Boek 7, en die passen wij toe. -/
@[artikel "7A:1662" 2]
def art7A_1662_regels (i : Inbreng) (aardVerzetZich : Bool) : Option Inbrengregels :=
  if aardVerzetZich then none else match i with
    | .goed => some .koop
    | .genotVanGoed => some .huur
    | .geld | .arbeid => none

/-- **De verwijzing naar de huurartikelen 1584-1623 wijst naar niets; de huur begint nu bij art. 7:201.** Wie het genot inbrengt, krijgt de huurregels, ook al is de inbreng zelf geen huur:
zonder tegenprestatie is art. 7:201 niet vervuld. -/
@[verkeerdeVerwijzing in "7A:1662" lid 2, staat "7A:1584", bedoeld "7:201"]
theorem art7A_1662_huurVervallen (g : Gebruiksovereenkomst) (h : g.tegenprestatie = false) :
    art7A_1662_regels .genotVanGoed false = some .huur ∧ art7_201_huur g = false := by
  simp [art7A_1662_regels, art7_201_huur, h]

/-- Art. 7A:1662 lid 2 met art. 7:17: beantwoordt een ingebracht goed niet aan de overeenkomst, dan schiet de inbrenger tekort als een verkoper. -/
@[artikel "7A:1662" 2]
def art7A_1662_gebrekkigGoed (g : Geleverd) (aardVerzetZich : Bool) : Bool := art7A_1662_regels .goed aardVerzetZich == some .koop && !g.beantwoordt

/-- **Wie iets anders inbrengt dan afgesproken, staat als een verkoper te boek**, tenzij de maatschap zich daartegen verzet. -/
theorem art7A_1662_andereZaak (g : Geleverd) (h : g.andereZaak = true) : art7A_1662_gebrekkigGoed g false = true ∧ art7A_1662_gebrekkigGoed g true = false := by
  simp [art7A_1662_gebrekkigGoed, art7A_1662_regels, Geleverd.beantwoordt, h]

/-- Art. 7A:1665: een vennoot ontvangt `betaling` van iemand die hem `eigen` en de maatschap `vanMaatschap` opeisbaar schuldig is. De uitkomst: wat op de schuld aan de maatschap en wat op
die aan de vennoot komt. Bepaalde de vennoot bij de kwijting dat alles voor de maatschap was, dan geldt dat; anders naar evenredigheid, ook als hij alles voor zichzelf boekte.
Wij ronden het deel van de maatschap naar beneden af op hele centen; de wet zegt daarover niets. -/
@[artikel "7A:1665"]
def art7A_1665_toerekening (eigen vanMaatschap betaling : Nat) (allesVoorMaatschap : Bool) : Nat × Nat :=
  let deel := if allesVoorMaatschap then min betaling vanMaatschap else betaling * vanMaatschap / (eigen + vanMaatschap)
  (deel, betaling - deel)

/-- **Boekt de vennoot alles voor zichzelf, dan krijgt de maatschap toch haar evenredige deel**; andersom mag hij haar wel alles gunnen. -/
theorem art7A_1665_evenredig : art7A_1665_toerekening 300 100 200 false = (50, 150) ∧ art7A_1665_toerekening 300 100 100 true = (100, 0) := by decide

/-- Art. 7A:1666: wat de vennoot in de gemene kas moet inbrengen. Alleen als hij zijn gehele aandeel in een gemene vordering ontving en de schuldenaar daarna onvermogend werd. -/
@[artikel "7A:1666"]
def art7A_1666_inbrengen (ontvangen : Nat) (geheelEigenAandeel laterOnvermogend : Bool) : Nat := if geheelEigenAandeel && laterOnvermogend then ontvangen else 0

/-- **Wie zijn deel al binnen had, deelt het verlies alsnog**, ook al gaf hij alleen voor zijn aandeel kwijting. -/
theorem art7A_1666_terug (n : Nat) : art7A_1666_inbrengen n true true = n ∧ art7A_1666_inbrengen n true false = 0 ∧ art7A_1666_inbrengen n false true = 0 := ⟨rfl, rfl, rfl⟩

/-- Art. 7A:1670: de gewichten van de aandelen in winst en verlies, als de overeenkomst niets bepaalt. Per vennoot: `some n` voor wat hij inbracht, `none` wie alleen zijn nijverheid
inbracht; die telt als de vennoot die het minst inbracht. Brengt niemand iets anders in, dan is er geen minste en geeft de wet geen maat (`none`). -/
@[artikel "7A:1670" 1, artikel "7A:1670" 2]
def art7A_1670_gewichten (inbreng : List (Option Nat)) : Option (List Nat) :=
  (inbreng.filterMap id).min?.map fun minste => inbreng.map (·.getD minste)

/-- **Wie alleen werkt, deelt mee als de kleinste inbrenger.** Werkt iedereen alleen, dan zegt de wet niet hoe er wordt verdeeld. -/
theorem art7A_1670_nijverheid : art7A_1670_gewichten [some 500, none, some 200] = some [500, 200, 200] ∧ art7A_1670_gewichten [none, none] = none := by decide

/-- Art. 7A:1671: welke verdeling geldt. Een afgesproken verdeling geldt; het beding dat een vennoot of derde haar later vaststelt, wordt "niet geschreven" geacht, en dan geldt art. 7A:1670. -/
@[artikel "7A:1671" 1, artikel "7A:1671" 2]
def art7A_1671_verdeling (afgesproken : Option (List Nat)) (aanVennootOfDerdeOvergelaten : Bool) (inbreng : List (Option Nat)) : Option (List Nat) :=
  match if aanVennootOfDerdeOvergelaten then none else afgesproken with
  | some a => some a
  | none => art7A_1670_gewichten inbreng

/-- **Laat de overeenkomst de verdeling aan een ander over, dan telt wat die bepaalt niet** en verdeelt de wet naar inbreng. -/
theorem art7A_1671_nietGeschreven (a : Option (List Nat)) (i : List (Option Nat)) : art7A_1671_verdeling a true i = art7A_1670_gewichten i := rfl

/-- Art. 7A:1672: een beding dat alle voordelen aan één vennoot toekomen, is nietig; dat een of meer vennoten alle verliezen dragen, mag. -/
@[artikel "7A:1672" 1, artikel "7A:1672" 2]
def art7A_1672_beding (alleVoordelenAanEen : Bool) : Geldigheid := if alleVoordelenAanEen then .nietig else .geldig

/-- **Alle winst aan één mag niet, alle verlies bij één wel.** -/
theorem art7A_1672_leeuwenmaatschap : art7A_1672_beding true = .nietig ∧ art7A_1672_beding false = .geldig := ⟨rfl, rfl⟩

end Wetgeving.BurgerlijkWetboek
