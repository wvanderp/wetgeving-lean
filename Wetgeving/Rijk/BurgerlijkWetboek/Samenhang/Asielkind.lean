import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Kinderbescherming
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Minderjarigen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek1.Voogdij
import Wetgeving.Rijk.Vreemdelingenwet2000.H03.Asielvergunning
import Wetgeving.Rijk.WetCentraalOrgaanOpvangAsielzoekers.H01.Opvangtaak

/-!
# Burgerlijk Wetboek en Vreemdelingenwet 2000: wie zorgt voor een asielzoekend kind?

Art. 1:241 lid 6, 1:256 lid 1 en 1:302 lid 2 BW wijzen een aparte rechtspersoon aan voor een kind voor wie "een aanvraag tot het verlenen van een
verblijfsvergunning voor bepaalde tijd als bedoeld in artikel 28 van de Vreemdelingenwet 2000" is ingediend. Zo'n vergunning voor bepaalde tijd bestaat sinds 12 juni
2026 niet meer. Interpretatiekeuze: bedoeld is de vergunning die nu in art. 28 staat.
-/

namespace Wetgeving.BurgerlijkWetboek

open Vreemdelingenwet2000 (Verblijf art28_aanvraagLoopt)

/-- **Zolang de asielaanvraag loopt en het kind daarom hier is, kan van de rechtspersonen alleen de aanvaarde gewoon voogd worden; voor de voorlopige voogdij heeft de kinderrechter de keus.** Art. 1:302 lid 2
zegt "uitsluitend", art. 1:241 lid 6 alleen "kan". -/
theorem asielkind_tijdensAanvraag (v : Verblijf) (h : art28_aanvraagLoopt v = true) :
    art1_241_voorlopigeVoogd .raad true false { aanvraag := art28_aanvraagLoopt v, verblijftDaarom := true } = [.gecertificeerdeInstelling, .aanvaardeRechtspersoon] ∧
    Voogdsoort.aanvaardeRechtspersoon.benoembaar (art28_aanvraagLoopt v) = true ∧
    Voogdsoort.gecertificeerdeInstelling.benoembaar (art28_aanvraagLoopt v) = false := by
  rw [h]; exact ⟨rfl, rfl, rfl⟩

/-- **Met de vergunning houdt de uitzondering op.** Wie de asielvergunning al heeft, vraagt haar niet meer aan. Een nieuwe voogd is dan weer een
gecertificeerde instelling. -/
theorem asielkind_naVergunning (d : Dag) :
    let v : Verblijf := { status := .andere, vergunningen := [Vreemdelingenwet2000.asielvergunning d] }
    art1_241_voorlopigeVoogd .raad true false { aanvraag := art28_aanvraagLoopt v, verblijftDaarom := true } = [.gecertificeerdeInstelling] ∧
    Voogdsoort.gecertificeerdeInstelling.benoembaar (art28_aanvraagLoopt v) = true := ⟨rfl, rfl⟩

/-- Art. 1:256 lid 1: mag deze rechtspersoon dit kind onder toezicht hebben? Alleen als de aanvraag loopt en het kind in een opvangcentrum verblijft. -/
@[artikel "1:256" 1]
def AanvaardeRechtspersoon.toezichtOp (r : AanvaardeRechtspersoon) (v : Verblijf) (inOpvangcentrum : Bool) (op : Dag) : Bool :=
  r.bevoegd op && art28_aanvraagLoopt v && inOpvangcentrum

/-- Een kind dat in een pleeggezin woont, valt niet onder art. 1:256, ook niet als zijn aanvraag nog loopt. Voor de voogdij maakt dat niet uit. -/
theorem asielkind_pleeggezin (r : AanvaardeRechtspersoon) (v : Verblijf) (op : Dag) (h : art28_aanvraagLoopt v = true) :
    r.toezichtOp v false op = false ∧ Voogdsoort.aanvaardeRechtspersoon.benoembaar (art28_aanvraagLoopt v) = true := by
  simp [AanvaardeRechtspersoon.toezichtOp, h, Voogdsoort.benoembaar]

/-- **Vangt de gemeente een kind op, dan kan de aanvaarde rechtspersoon het niet onder toezicht krijgen.** Art. 1:256 lid 1 verlangt een opvangcentrum in de zin van
art. 1 onder d Wet COA, en dat is altijd van het COA. Ook een hotel of woning van het COA telt niet. Voogd kan de rechtspersoon wel zijn. -/
theorem asielkind_gemeentelijkeOpvang (r : AanvaardeRechtspersoon) (v : Verblijf) (op : Dag) (w : Bool) (h : art28_aanvraagLoopt v = true) :
    r.toezichtOp v (WetCentraalOrgaanOpvangAsielzoekers.art1_opvangcentrum false w) op = false ∧
    r.toezichtOp v (WetCentraalOrgaanOpvangAsielzoekers.art1_opvangcentrum true true) op = false ∧
    r.toezichtOp v (WetCentraalOrgaanOpvangAsielzoekers.art1_opvangcentrum true false) op = r.bevoegd op ∧
    Voogdsoort.aanvaardeRechtspersoon.benoembaar (art28_aanvraagLoopt v) = true := by
  simp [AanvaardeRechtspersoon.toezichtOp, WetCentraalOrgaanOpvangAsielzoekers.art1_opvangcentrum, h, Voogdsoort.benoembaar]

end Wetgeving.BurgerlijkWetboek
