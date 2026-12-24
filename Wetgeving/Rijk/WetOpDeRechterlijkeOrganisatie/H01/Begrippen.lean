import Basis.Verwijzing

/-!
# Wet op de rechterlijke organisatie, art. 1 en 2: gerechten en rechterlijke ambtenaren

Bron: BWBR0001830, toestand 2023-07-01_0, geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0001830/2024-02-09>
-/

namespace Wetgeving.WetOpDeRechterlijkeOrganisatie

/-- Art. 2: de gerechten die tot de rechterlijke macht behoren. -/
@[artikel "1", artikel "2"]
inductive Gerecht where
  | rechtbank | gerechtshof | hogeRaad
  deriving DecidableEq, Repr

/-- Art. 1 onder b: de rechterlijke ambtenaren, in de volgorde van de wet. -/
@[artikel "1"]
inductive Ambt where
  -- 1°: bij de Hoge Raad, met rechtspraak belast
  | presidentHR | vicePresidentHR | raadsheerHR | raadsheerBuitengewoneDienstHR
  -- 2°: in de gerechtshoven
  | seniorRaadsheer | raadsheer | raadsheerPlaatsvervanger
  -- 3°: in de rechtbanken
  | seniorRechterA | seniorRechter | rechter | rechterPlaatsvervanger
  -- 4°: het parket bij de Hoge Raad
  | procureurGeneraalHR | plvProcureurGeneraalHR | advocaatGeneraalHR | advocaatGeneraalBuitengewoneDienstHR
  /-- 5°: lid van het College van procureurs-generaal, behalve het lid dat geen rechterlijk ambtenaar is (art. 130 lid 4). -/
  | procureurGeneraal
  -- 6°: het ressortsparket en het parket-generaal
  | landelijkHoofdadvocaatGeneraal | hoofdadvocaatGeneraal | seniorAdvocaatGeneraal | advocaatGeneraal | plvAdvocaatGeneraal
  -- 7°: de andere parketten en het parket-generaal
  | hoofdofficier | plvHoofdofficier | seniorOfficierA | seniorOfficier | officier | substituutOfficier | plvOfficier
  | officierEnkelvoudigeZittingen | plvOfficierEnkelvoudigeZittingen
  -- 8°
  | seniorGerechtsauditeur | gerechtsauditeur
  -- 9°
  | griffierHR | substituutGriffierHR
  -- 10°
  | rechterInOpleiding | officierInOpleiding
  deriving DecidableEq, Repr

/-- Alle ambten van art. 1 onder b. -/
@[artikel "1"]
def Ambt.alle : List Ambt :=
  [.presidentHR, .vicePresidentHR, .raadsheerHR, .raadsheerBuitengewoneDienstHR, .seniorRaadsheer, .raadsheer,
    .raadsheerPlaatsvervanger, .seniorRechterA, .seniorRechter, .rechter, .rechterPlaatsvervanger, .procureurGeneraalHR,
    .plvProcureurGeneraalHR, .advocaatGeneraalHR, .advocaatGeneraalBuitengewoneDienstHR, .procureurGeneraal,
    .landelijkHoofdadvocaatGeneraal, .hoofdadvocaatGeneraal, .seniorAdvocaatGeneraal, .advocaatGeneraal, .plvAdvocaatGeneraal,
    .hoofdofficier, .plvHoofdofficier, .seniorOfficierA, .seniorOfficier, .officier, .substituutOfficier, .plvOfficier,
    .officierEnkelvoudigeZittingen, .plvOfficierEnkelvoudigeZittingen, .seniorGerechtsauditeur, .gerechtsauditeur, .griffierHR,
    .substituutGriffierHR, .rechterInOpleiding, .officierInOpleiding]

theorem Ambt.mem_alle (a : Ambt) : a ∈ Ambt.alle := by cases a <;> decide

/-- Het onderdeel (1°–10°) van art. 1 onder b. Andere artikelen verwijzen naar dit nummer. -/
@[artikel "1"]
def Ambt.onderdeel : Ambt → Nat
  | .presidentHR | .vicePresidentHR | .raadsheerHR | .raadsheerBuitengewoneDienstHR => 1
  | .seniorRaadsheer | .raadsheer | .raadsheerPlaatsvervanger => 2
  | .seniorRechterA | .seniorRechter | .rechter | .rechterPlaatsvervanger => 3
  | .procureurGeneraalHR | .plvProcureurGeneraalHR | .advocaatGeneraalHR | .advocaatGeneraalBuitengewoneDienstHR => 4
  | .procureurGeneraal => 5
  | .landelijkHoofdadvocaatGeneraal | .hoofdadvocaatGeneraal | .seniorAdvocaatGeneraal | .advocaatGeneraal
  | .plvAdvocaatGeneraal => 6
  | .hoofdofficier | .plvHoofdofficier | .seniorOfficierA | .seniorOfficier | .officier | .substituutOfficier | .plvOfficier
  | .officierEnkelvoudigeZittingen | .plvOfficierEnkelvoudigeZittingen => 7
  | .seniorGerechtsauditeur | .gerechtsauditeur => 8
  | .griffierHR | .substituutGriffierHR => 9
  | .rechterInOpleiding | .officierInOpleiding => 10

/-- Art. 1 onder c: met rechtspraak belast zijn de ambtenaren van 1° tot en met 3°. -/
@[artikel "1"]
def Ambt.metRechtspraakBelast (a : Ambt) : Bool := decide (a.onderdeel ≤ 3)

/-- **Niet elke rechterlijk ambtenaar is rechter.** Officieren van justitie, gerechtsauditeurs en rechters in opleiding zijn het niet. -/
example : Ambt.officier.metRechtspraakBelast = false ∧ Ambt.gerechtsauditeur.metRechtspraakBelast = false ∧
    Ambt.rechterInOpleiding.metRechtspraakBelast = false ∧ Ambt.rechterPlaatsvervanger.metRechtspraakBelast = true := by decide

/-- Het gerecht waar een met rechtspraak belaste ambtenaar werkt (art. 40 lid 1, 58 lid 1 en 72 lid 1). -/
@[artikel "40" 1, artikel "58" 1, artikel "72" 1]
def Ambt.gerecht (a : Ambt) : Option Gerecht :=
  match a.onderdeel with
  | 1 => some .hogeRaad
  | 2 => some .gerechtshof
  | 3 => some .rechtbank
  | _ => none

/-- De lijsten van art. 40 en 58 zijn dezelfde als die van art. 1: wie bij een gerecht hoort, is met rechtspraak belast, en
omgekeerd. -/
theorem gerecht_iff_rechtspraak (a : Ambt) : a.gerecht.isSome = a.metRechtspraakBelast := by cases a <;> rfl

/-- Art. 40 lid 2 en 58 lid 2: een rechter is van rechtswege rechter-plaatsvervanger in alle andere rechtbanken, een raadsheer
raadsheer-plaatsvervanger in de andere hoven. Bij de Hoge Raad geldt dat niet, en niet van de ene soort gerecht naar de andere. -/
@[artikel "40" 2, artikel "58" 2]
def Ambt.vanRechtswegeElders (a : Ambt) : Option Ambt :=
  match a.gerecht with
  | some .rechtbank => some .rechterPlaatsvervanger
  | some .gerechtshof => some .raadsheerPlaatsvervanger
  | _ => none

/-- Wie bij of voor een gerecht of parket werkt. -/
@[artikel "1", artikel "14" 4]
inductive Functionaris where
  | rechterlijk (a : Ambt)
  /-- Art. 1 onder d: burgerlijk rijksambtenaar met een arbeidsovereenkomst, werkzaam bij een gerecht. -/
  | gerechtsambtenaar
  /-- Art. 14 lid 4. -/
  | buitengriffier
  /-- Art. 73 lid 2. -/
  | waarnemendGriffierHR
  /-- Deskundig of militair lid van een kamer: geen rechterlijk ambtenaar. -/
  | lekenlid
  /-- De procureur-generaal van art. 130 lid 4. -/
  | procureurGeneraalNietRechterlijk
  /-- Een andere ambtenaar bij een parket. -/
  | parketambtenaar
  deriving DecidableEq, Repr

/-- Art. 1 onder f: Onze Minister. De wet noemt nog "Veiligheid en Justitie"; sinds 2017 heet het ministerie Justitie en Veiligheid. -/
@[artikel "1"]
def art1_f_ministerInWet : String := "Onze Minister van Veiligheid en Justitie"

/-- Art. 1 onder i: zittingscapaciteit. -/
@[artikel "1"]
structure Zittingscapaciteit where
  voldoendeZittingsruimte : Bool
  voldoendeRechters : Bool
  voldoendeGerechtsambtenaren : Bool
  deriving DecidableEq, Repr

/-- Er is gebrek zodra een van de drie tekortschiet ("of"). -/
@[artikel "1"]
def Zittingscapaciteit.gebrek (z : Zittingscapaciteit) : Bool :=
  !z.voldoendeZittingsruimte || !z.voldoendeRechters || !z.voldoendeGerechtsambtenaren

end Wetgeving.WetOpDeRechterlijkeOrganisatie
