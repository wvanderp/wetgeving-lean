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

/-- Een kind over wie toezicht door een aanvaarde rechtspersoon wordt overwogen, zoals het er op de dag van de beslissing voor staat. -/
@[artikel "1:256" 1, artikel "1:256" 3]
structure Asieltoezicht where
  verblijf : Verblijf
  /-- Het verblijft in een centrum als bedoeld in art. 1 onder d Wet COA. -/
  inOpvangcentrum : Bool
  /-- "In verband daarmee": het verblijft er om de asielaanvraag. -/
  verblijftDaarom : Bool := true
  /-- Lid 3 met art. 1:255 lid 1: de feiten voor de gewone grond. -/
  feiten : Toezichtsfeiten
  /-- Lid 3 met art. 1:326: wie de voogdij heeft, als het kind niet onder ouderlijk gezag staat. -/
  voogd : Option Voogdsoort := none
  deriving DecidableEq, Repr

/-- De grond van art. 1:255 lid 1, bij een kind onder voogdij volgens art. 1:326. Lid 3 verklaart beide van overeenkomstige toepassing. -/
@[artikel "1:256" 3]
def Asieltoezicht.grond (k : Asieltoezicht) : Bool := match k.voogd with
  | none => k.feiten.grond
  | some s => art1_326_mogelijk s k.feiten

/-- Art. 1:256 lid 1 en 3: kan de kinderrechter dit kind op deze dag onder toezicht stellen van deze rechtspersoon? De eisen gelden "onder toezicht stellen", dus op de dag van de beslissing; dat de aanvraag daarna wordt afgewezen of het kind verhuist, beëindigt het toezicht niet.
Gekozen lezing: de aanvraag "is ingediend" zolang er nog niet op is beslist (`art28_aanvraagLoopt`). -/
@[artikel "1:256" 1, artikel "1:256" 3]
def AanvaardeRechtspersoon.toezichtOp (r : AanvaardeRechtspersoon) (k : Asieltoezicht) (op : Dag) : Bool :=
  r.bevoegd op && art28_aanvraagLoopt k.verblijf && k.inOpvangcentrum && k.verblijftDaarom && k.grond

/-- **Een asielkind in een opvangcentrum komt niet onder toezicht alleen omdat het asiel vraagt**: het moet net als elk ander kind ernstig worden bedreigd. Heeft een rechtspersoon al de voogdij, dan kan het helemaal niet. -/
theorem asielkind_gewoneGrond (r : AanvaardeRechtspersoon) (k : Asieltoezicht) (op : Dag) (s : Voogdsoort) (hs : s ≠ .natuurlijkPersoon) : (k.feiten.grond = false → r.toezichtOp k op = false) ∧
    r.toezichtOp { k with voogd := some s } op = false ∧ r.toezichtOp { k with verblijftDaarom := false } op = false := by
  refine ⟨fun h => ?_, ?_, by simp [AanvaardeRechtspersoon.toezichtOp]⟩
  · have hg : k.grond = false := by unfold Asieltoezicht.grond; split <;> simp [art1_326_mogelijk, h]
    simp [AanvaardeRechtspersoon.toezichtOp, hg]
  · have hg : ({ k with voogd := some s } : Asieltoezicht).grond = false := by cases s <;> first | rfl | exact absurd rfl hs
    simp [AanvaardeRechtspersoon.toezichtOp, hg]

/-- Een kind dat in een pleeggezin woont, valt niet onder art. 1:256, ook niet als zijn aanvraag nog loopt. Voor de voogdij maakt dat niet uit. -/
theorem asielkind_pleeggezin (r : AanvaardeRechtspersoon) (v : Verblijf) (f : Toezichtsfeiten) (op : Dag) (h : art28_aanvraagLoopt v = true) :
    r.toezichtOp { verblijf := v, inOpvangcentrum := false, feiten := f } op = false ∧ Voogdsoort.aanvaardeRechtspersoon.benoembaar (art28_aanvraagLoopt v) = true := by
  simp [AanvaardeRechtspersoon.toezichtOp, h, Voogdsoort.benoembaar]

/-- **Vangt de gemeente een kind op, dan kan de aanvaarde rechtspersoon het niet onder toezicht krijgen.** Art. 1:256 lid 1 verlangt een opvangcentrum in de zin van
art. 1 onder d Wet COA, en dat is altijd van het COA. Ook een hotel of woning van het COA telt niet. Voogd kan de rechtspersoon wel zijn. -/
theorem asielkind_gemeentelijkeOpvang (r : AanvaardeRechtspersoon) (v : Verblijf) (op : Dag) (w : Bool) (h : art28_aanvraagLoopt v = true) :
    let k (centrum : Bool) : Asieltoezicht := { verblijf := v, inOpvangcentrum := centrum, feiten := ⟨true, true, true⟩ }
    r.toezichtOp (k (WetCentraalOrgaanOpvangAsielzoekers.art1_opvangcentrum false w)) op = false ∧
    r.toezichtOp (k (WetCentraalOrgaanOpvangAsielzoekers.art1_opvangcentrum true true)) op = false ∧
    r.toezichtOp (k (WetCentraalOrgaanOpvangAsielzoekers.art1_opvangcentrum true false)) op = r.bevoegd op ∧
    Voogdsoort.aanvaardeRechtspersoon.benoembaar (art28_aanvraagLoopt v) = true := by
  simp [AanvaardeRechtspersoon.toezichtOp, Asieltoezicht.grond, Toezichtsfeiten.grond, WetCentraalOrgaanOpvangAsielzoekers.art1_opvangcentrum, h, Voogdsoort.benoembaar]

end Wetgeving.BurgerlijkWetboek
