import Basis.Verwijzing
import Wetgeving.Provincie.ZuidHolland.ZuidHollandseOmgevingsverordening.H02.Locaties

/-!
# Zuid-Hollandse Omgevingsverordening, afdeling 3.3: opslag en verbranding bij grondwaterwinning

Bron: CVDR730926 versie 5 (geldend vanaf 1 september 2026), art. 3.37, 3.44–3.46, 3.50 en 3.51. Voor APV 4:13 lid 3 (opslag van
voertuigen, mest en afval) en 5:34 lid 5 (afval verbranden). De overige paragrafen van afdeling
3.3 raken geen APV-norm. De ligging van de gebieden staat op een kaart (art. 2.2).
-/

namespace Wetgeving.ZuidHollandseOmgevingsverordening

/-- Art. 3.46 lid 2: de meststoffengroepen van PGS 7. -/
@[artikel "3.46" 2]
inductive Meststoffengroep where
  | groep1_2of1_3 | groep2 | groep3of4
  deriving DecidableEq, Repr

/-- Art. 3.46 lid 2: de hoeveelheid in kilogram waarboven een vergunning nodig is. -/
@[artikel "3.46" 2]
def art3_46_lid2_drempelKg : Meststoffengroep → Nat
  | .groep1_2of1_3 => 100000
  | .groep2 => 50000
  | .groep3of4 => 50

/-- Meststoffen die worden opgeslagen. -/
@[artikel "3.44" 1]
inductive Meststof where
  /-- Lid 1 onder b: vaste minerale anorganische meststoffen (kunstmest). -/
  | mineraal (groep : Meststoffengroep) (kg : Nat)
  /-- Lid 1 onder e: dierlijke mest. `eigenVee`: van landbouwhuisdieren van degene die opslaat, voor agrarisch werk op dezelfde plaats (lid 2). -/
  | dierlijk (eigenVee : Bool)
  /-- Lid 1 onder e: compost en andere organische mest uit plantaardig materiaal, in kubieke meters. -/
  | plantaardig (m3 : Nat)
  /-- Lid 1 onder e: andere organische meststoffen. -/
  | overigOrganisch
  deriving DecidableEq, Repr

/-- Handelingen die onder de APV vallen en die ook afdeling 3.3 noemt. -/
inductive Grondwateractiviteit where
  /-- Art. 3.37: vaste of vloeibare schadelijke stoffen (bijlage III, onder A1) opslaan. `gering`:
  een geringe, goed verpakte hoeveelheid voor normaal gebruik bij een gebouw (lid 3 onder a). -/
  | schadelijkeStoffenOpslaan (tijdensBodemactiviteit gering : Bool)
  /-- Art. 3.44 lid 1 onder b en e: meststoffen opslaan. -/
  | mestOpslaan (m : Meststof)
  /-- Art. 3.50: afvalstoffen opslaan. `uitgezonderd`: huishoudelijk afval op een gemeentelijke
  locatie of in vuilcontainers, of tijdelijk bedrijfsafval in containers (lid 2). -/
  | afvalOpslaan (uitgezonderd : Bool)
  /-- Art. 3.50 lid 1: autowrakken en wrakken van tweewielers inzamelen of demonteren. -/
  | wrakkenInzamelenOfDemonteren
  /-- Art. 3.50 lid 1: afvalstoffen verbranden. -/
  | afvalVerbranden
  deriving DecidableEq, Repr

/-- Een waterwingebied of grondwaterbeschermingszone. -/
def Grondwatergebied.streng : Grondwatergebied → Bool
  | .waterwingebied | .grondwaterbeschermingszone => true
  | _ => false

/-- Art. 3.44 lid 1 onder b en e en lid 2: de mestopslag is aangewezen. Lid 2 zondert mest van eigen vee uit, maar alleen in een
grondwaterbeschermingszone. -/
@[artikel "3.44"]
def art3_44_aangewezen (g : Grondwatergebied) (m : Meststof) : Bool :=
  g.streng && !(g == .grondwaterbeschermingszone && m == .dierlijk true)

/-- Art. 3.46 lid 2 en 3: de mestopslag is vergunningplichtig. In een beschermingszone: veel kunstmest. In een waterwingebied: ten hoogste 10 m³
plantaardige mest in een duingebied. -/
@[artikel "3.46" 2, artikel "3.46" 3]
def art3_46_vergunningplicht (g : Grondwatergebied) (inDuingebied : Bool) : Meststof → Bool
  | .mineraal groep kg => g == .grondwaterbeschermingszone && decide (art3_46_lid2_drempelKg groep < kg)
  | .plantaardig m3 => g == .waterwingebied && inDuingebied && decide (m3 ≤ 10)
  | .dierlijk _ | .overigOrganisch => false

/-- Art. 3.45: de mestopslag is verboden zonder dat een vergunning mogelijk is. Lid 1: in een waterwingebied elke mest; lid 2: in een
beschermingszone alle organische mest; lid 3: niet als het geval vergunningplichtig is. -/
@[artikel "3.45"]
def art3_45_mestVerboden (g : Grondwatergebied) (inDuingebied : Bool) (m : Meststof) : Bool :=
  art3_44_aangewezen g m && !art3_46_vergunningplicht g inDuingebied m &&
    (g == .waterwingebied || match m with | .mineraal .. => false | _ => true)

/-- **De mesthoop van een boer: vrij in de beschermingszone, verboden in het waterwingebied.** Tot 18 februari 2025 viel opslag op de plaats waar de mest vandaan
komt overal buiten de regels. Mest van een ander is in beide gebieden verboden. -/
theorem art3_44_mesthoop (duin : Bool) :
    art3_44_aangewezen .grondwaterbeschermingszone (.dierlijk true) = false ∧
      art3_45_mestVerboden .waterwingebied duin (.dierlijk true) = true ∧
      art3_45_mestVerboden .waterwingebied duin (.dierlijk false) = true ∧
      art3_45_mestVerboden .grondwaterbeschermingszone duin (.dierlijk false) = true := by cases duin <;> decide

/-- **Een geval is verboden of vergunningplichtig, nooit allebei** (lid 3). Tien kuub compost in de duinen mag met een vergunning, elf niet. Precies
50.000 kg kunstmest van groep 2 in een beschermingszone mag zonder. -/
theorem art3_45_lid3 :
    (∀ g d m, (art3_45_mestVerboden g d m && art3_46_vergunningplicht g d m) = false) ∧
      art3_46_vergunningplicht .waterwingebied true (.plantaardig 10) = true ∧ art3_45_mestVerboden .waterwingebied true (.plantaardig 11) = true ∧
      art3_46_vergunningplicht .grondwaterbeschermingszone false (.mineraal .groep2 50000) = false ∧
      art3_45_mestVerboden .grondwaterbeschermingszone false (.mineraal .groep2 50000) = false := by
  refine ⟨fun g d m => ?_, by decide, by decide, by decide, by decide⟩
  cases h : art3_46_vergunningplicht g d m <;> simp [art3_45_mestVerboden, h]

/-- **Van de gevaarlijkste kunstmest is een zak al te veel.** Van groep 3 en 4 vraagt meer dan 50 kg een vergunning, van groep 1.2 en 1.3 pas meer dan
100.000 kg. In een waterwingebied is elke hoeveelheid verboden. -/
theorem art3_46_kunstmest (kg : Nat) :
    art3_46_vergunningplicht .grondwaterbeschermingszone false (.mineraal .groep3of4 kg) = decide (50 < kg) ∧
      art3_46_vergunningplicht .grondwaterbeschermingszone false (.mineraal .groep1_2of1_3 kg) = decide (100000 < kg) ∧
      art3_45_mestVerboden .waterwingebied false (.mineraal .groep3of4 kg) = true := ⟨rfl, rfl, rfl⟩

/-- **Koppelpunt APV 4:13 lid 3 en 5:34 lid 5.** De activiteit is aangewezen in art. 3.37, 3.44
of 3.50; daarmee gelden de zorgplicht en de verboden van afdeling 3.3. `none`: buiten elk
grondwaterbeschermingsgebied. -/
@[artikel "3.37"]
def art3_37_art3_50_aangewezen (g : Option Grondwatergebied) (a : Grondwateractiviteit) : Bool :=
  g.any fun g => match a with
    | .schadelijkeStoffenOpslaan bodem gering => !gering && (g.streng || bodem)
    | .mestOpslaan m => art3_44_aangewezen g m
    | .afvalOpslaan uitgezonderd => g.streng && !uitgezonderd
    | .wrakkenInzamelenOfDemonteren | .afvalVerbranden => g.streng

/-- Art. 3.45 en 3.51: verboden zonder dat een vergunning mogelijk is. Afval nuttig toepassen in
grond-, weg- of waterbouw (art. 3.52) is hier niet gemodelleerd. -/
@[artikel "3.45"]
def art3_45_art3_51_verboden (g : Option Grondwatergebied) (a : Grondwateractiviteit) (inDuingebied : Bool := false) : Bool :=
  art3_37_art3_50_aangewezen g a && match a with
    | .mestOpslaan m => g.any (art3_45_mestVerboden · inDuingebied m)
    | .afvalOpslaan _ | .wrakkenInzamelenOfDemonteren | .afvalVerbranden => true
    | .schadelijkeStoffenOpslaan .. => false

/-- Buiten de grondwaterbeschermingsgebieden regelt de verordening geen vuur en geen opslag. Hout
stoken is ook daarbinnen niet geregeld; alleen het verbranden van afvalstoffen. APV 5:34 lid 5
heeft voor deze verordening dus alleen in die gebieden betekenis. -/
theorem art3_50_buiten_gebied (a : Grondwateractiviteit) :
    art3_37_art3_50_aangewezen none a = false := rfl

/-- In een boringsvrije zone is afval verbranden niet aangewezen, in een
grondwaterbeschermingszone is het verboden. -/
example : art3_37_art3_50_aangewezen (some .boringsvrijeZone) .afvalVerbranden = false ∧
    art3_45_art3_51_verboden (some .grondwaterbeschermingszone) .afvalVerbranden = true := by
  decide

end Wetgeving.ZuidHollandseOmgevingsverordening
