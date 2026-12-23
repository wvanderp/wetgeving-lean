import Basis.Verwijzing
import Basis.Tijd

/-!
# Wet Bibob: weigering en intrekking wegens ernstig gevaar

Bron: BWBR0013798, toestand 2024-01-01_0, geldend op 9 februari 2024. Art. 3 en 7.

APV 3:7 lid 5 onder a verwijst naar een eerdere intrekking op grond van art. 3. "Ernstig gevaar",
"in relatie staan" en evenredigheid zijn oordelen van het bestuursorgaan; zij zijn invoer.
-/

namespace Wetgeving.WetBibob

/-- Art. 3 lid 1: waarvoor de beschikking mede zal worden gebruikt. -/
@[artikel "3" 1]
inductive Art3_Gebruik where
  /-- a: voordelen uit gepleegde strafbare feiten benutten. -/
  | voordeelBenutten
  /-- b: strafbare feiten plegen. -/
  | strafbareFeitenPlegen
  deriving DecidableEq, Repr

/-- Art. 3 lid 4: de relatie van de betrokkene tot de strafbare feiten. -/
@[artikel "3" 4]
inductive Art3_lid4_Relatie where
  /-- a: zelf begaan. -/
  | zelf
  /-- b: leiding, zeggenschap of vermogen bij een rechtspersoon die ze heeft begaan. -/
  | viaRechtspersoon
  /-- c: begaan door een leidinggevende, zeggenschaphebbende, vermogensverschaffer of iemand in een
  zakelijk samenwerkingsverband. -/
  | anderInRelatie
  /-- Geen van deze gevallen. -/
  | geen
  deriving DecidableEq, Repr

def Art3_lid4_Relatie.inRelatie : Art3_lid4_Relatie → Bool
  | .geen => false
  | _ => true

/-- Het oordeel van het bestuursorgaan over de betrokkene. -/
structure Beoordeling where
  /-- Lid 1: de vormen van gebruik waarvoor ernstig gevaar bestaat. -/
  ernstigGevaar : List Art3_Gebruik := []
  /-- Leden 2–4: de relatie tot de strafbare feiten waarop het gevaar berust. -/
  relatie : Art3_lid4_Relatie := .geen
  /-- Lid 5 onder a: evenredig met de mate van het gevaar. -/
  evenredigMetGevaar : Bool := false
  /-- Lid 5 onder b: evenredig met de ernst van de strafbare feiten. -/
  evenredigMetErnstFeiten : Bool := false
  /-- Lid 6: feiten wijzen erop dat ter verkrijging of behoud van de beschikking een strafbaar feit is
  gepleegd. -/
  feitTerVerkrijging : Bool := false
  /-- Lid 6: evenredig met het vermoeden en de ernst van dat feit. -/
  evenredigLid6 : Bool := false
  /-- Lid 7: mindere mate van gevaar. -/
  minderGevaar : Bool := false
  deriving DecidableEq, Repr

/-- Art. 3 leden 1–5: weigering of intrekking wegens ernstig gevaar. De ernst van de feiten (lid 5
onder b) telt alleen bij gevaar voor nieuwe strafbare feiten. -/
@[artikel "3" 1]
def art3_lid1_grond (b : Beoordeling) : Bool :=
  b.relatie.inRelatie && b.evenredigMetGevaar &&
    (b.ernstigGevaar.contains .voordeelBenutten ||
      (b.ernstigGevaar.contains .strafbareFeitenPlegen && b.evenredigMetErnstFeiten))

/-- Art. 3 lid 6. -/
@[artikel "3" 6]
def art3_lid6_grond (b : Beoordeling) : Bool := b.feitTerVerkrijging && b.evenredigLid6

/-- Art. 3: een van de gronden voor weigering of intrekking. -/
@[artikel "3"]
def art3_grond (b : Beoordeling) : Bool := art3_lid1_grond b || art3_lid6_grond b

/-- Art. 3 lid 7: voorschriften zijn mogelijk bij mindere mate van gevaar, of bij ernstig gevaar waarbij
de ernst van de feiten weigering of intrekking niet rechtvaardigt. -/
@[artikel "3" 7]
def art3_lid7_voorschriftenMogelijk (b : Beoordeling) : Bool :=
  if b.ernstigGevaar.isEmpty then b.minderGevaar else !b.evenredigMetErnstFeiten

/-- Art. 3 lid 7, laatste zin: intrekken kan ook als een Bibob-voorschrift niet wordt nageleefd. -/
@[artikel "3" 7]
def art3_intrekkingMogelijk (b : Beoordeling) (voorschriftLid7Geschonden : Bool) : Bool :=
  art3_grond b || voorschriftLid7Geschonden

/-- De soort gemeentelijke beschikking. -/
inductive Beschikking where
  | vergunning
  | ontheffing
  | anders
  deriving DecidableEq, Repr

/-- Art. 7 leden 1 en 3: de gemeentelijke beschikking die krachtens een verordening verplicht is. Lid 1
geldt voor een vergunning voor een inrichting of bedrijf; lid 3 verklaart dat van overeenkomstige
toepassing op een ontheffing. -/
@[artikel "7"]
def art7_valtOnder (b : Beschikking) (krachtensVerordeningVerplicht voorInrichtingOfBedrijf : Bool) :
    Bool :=
  (b == .vergunning || b == .ontheffing) && krachtensVerordeningVerplicht && voorInrichtingOfBedrijf

/-- Een intrekkingsbesluit, zoals APV 3:7 lid 5 onder a het nodig heeft. -/
structure Intrekking where
  datum : Dag
  beoordeling : Beoordeling
  voorschriftLid7Geschonden : Bool := false
  deriving DecidableEq, Repr

/-- Koppelpunt: berust de intrekking op art. 3? -/
def Intrekking.opGrondVanArt3 (i : Intrekking) : Bool :=
  art3_intrekkingMogelijk i.beoordeling i.voorschriftLid7Geschonden

/-- Zonder relatie tot de strafbare feiten is er geen grond in lid 1, hoe groot het gevaar ook is. -/
theorem art3_lid1_relatieNodig (b : Beoordeling) (h : b.relatie = .geen) :
    art3_lid1_grond b = false := by
  simp [art3_lid1_grond, h, Art3_lid4_Relatie.inRelatie]

/-- Een seksbedrijfsvergunning (APV 3:3) valt onder art. 7. -/
example : art7_valtOnder .vergunning true true = true := by decide

end Wetgeving.WetBibob
