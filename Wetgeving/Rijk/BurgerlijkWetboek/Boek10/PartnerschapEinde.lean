import Wetgeving.Rijk.BurgerlijkWetboek.Boek10.Echtscheiding
import Wetgeving.Rijk.BurgerlijkWetboek.Boek10.PartnerschapBetrekkingen

/-!
# Burgerlijk Wetboek Boek 10, titel 4, afdeling 5 tot en met 8: beëindiging, onderhoud en overgangsrecht (art. 10:86 t/m 10:91)

Bron: BWBR0030068, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0030068/2026-07-01>

Het Haags Protocol 2007 en het Verdrag 1973 over onderhoud (art. 10:90) hebben geen map; welk recht zij aanwijzen, is invoer.

Gekozen lezingen:
- Art. 10:87 lid 2: de keuze is gedaan in de overeenkomst over de beëindiging met wederzijds goedvinden; een keuze buiten die overeenkomst telt
  niet.
- Art. 10:91 lid 2: "na 1 januari 2005 is beëindigd" is een dag later dan 1 januari 2005.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 10:86: of een in Nederland aangegaan partnerschap met wederzijds goedvinden of door ontbinding kan worden beëindigd, en op welke
gronden, bepaalt het Nederlandse recht. `_keuze`: een gekozen ander recht doet er niet toe. -/
@[artikel "10:86"]
def art10_86_recht (_keuze : Option Staat) : Staat := nederland

/-- **Een rechtskeuze verandert voor een Nederlands partnerschap niets.** -/
theorem art10_86_geenKeuze (k k' : Option Staat) : art10_86_recht k = art10_86_recht k' := rfl

/-- Art. 10:87 lid 1 en 2: een buiten Nederland aangegaan partnerschap, beëindiging met wederzijds goedvinden: Nederlands recht, tenzij in de
beëindigingsovereenkomst gezamenlijk is gekozen voor het recht van de staat van aangaan (`gekozenInOvereenkomst`). -/
@[artikel "10:87" 1, artikel "10:87" 2]
def art10_87_goedvinden (aangegaanIn : Staat) (gekozenInOvereenkomst : Bool) : Staat :=
  if gekozenInOvereenkomst then aangegaanIn else nederland

/-- Art. 10:87 lid 1 en 3: bij ontbinding het recht van de staat van aangaan als de partners in het geding gezamenlijk of onweersproken daarvoor
kozen, of een van hen koos en beiden een werkelijke maatschappelijke band met die staat hebben. -/
@[artikel "10:87" 1, artikel "10:87" 3]
def art10_87_ontbinding (aangegaanIn : Staat) (keuze : Option Scheidingskeuze) (beidenWerkelijkeBand : Bool) : Staat :=
  match keuze with
  | some soort => if soort != .betwist || beidenWerkelijkeBand then aangegaanIn else nederland
  | none => nederland

/-- Art. 10:87 lid 4: hoe een buiten Nederland aangegaan partnerschap wordt beëindigd, bepaalt het Nederlandse recht. -/
@[artikel "10:87" 4]
def art10_87_lid4_wijze (_aangegaanIn : Staat) : Staat := nederland

/-- **De wijze van beëindigen blijft Nederlands, ook als de gronden vreemd recht volgen.** -/
theorem art10_87_lid4_altijdNederlands :
    art10_87_ontbinding "F" (some .gezamenlijk) false = "F" ∧ art10_87_goedvinden "F" true = "F" ∧ art10_87_lid4_wijze "F" = nederland := by
  decide

/-- **Een betwiste keuze telt alleen met een band van beiden,** en bij goedvinden alleen een keuze in de overeenkomst. -/
theorem art10_87_keuzes :
    art10_87_ontbinding "F" (some .betwist) false = nederland ∧ art10_87_ontbinding "F" (some .betwist) true = "F" ∧
    art10_87_ontbinding "F" (some .onweersproken) false = "F" ∧ art10_87_ontbinding "F" none true = nederland ∧
    art10_87_goedvinden "F" false = nederland := by decide

/-- Art. 10:86 en 10:87 met Boek 1: het recht voor de gronden van de twee routes van art. 1:80c lid 1 onder c en d; `none` voor de andere
manieren van eindigen. -/
@[artikel "10:86", artikel "10:87" 1]
def art10_86_87_recht (einde : Partnerschapseinde) (aangegaanIn : Staat) (keuzeOvereenkomst : Bool) (keuze : Option Scheidingskeuze)
    (band : Bool) : Option Staat :=
  match einde with
  | .wederzijdsGoedvinden => some (if aangegaanIn = nederland then art10_86_recht none else art10_87_goedvinden aangegaanIn keuzeOvereenkomst)
  | .ontbindingDoorRechter => some (if aangegaanIn = nederland then art10_86_recht none else art10_87_ontbinding aangegaanIn keuze band)
  | _ => none

/-- Een Nederlands partnerschap krijgt altijd Nederlands recht; overlijden krijgt uit deze artikelen geen recht. -/
theorem art10_86_87_nederlands (k : Bool) (s : Option Scheidingskeuze) (b : Bool) :
    art10_86_87_recht .wederzijdsGoedvinden nederland k s b = some nederland ∧
    art10_86_87_recht .ontbindingDoorRechter nederland k s b = some nederland ∧
    art10_86_87_recht .dood nederland k s b = none := by
  simp [art10_86_87_recht, art10_86_recht]

/-- Een buiten Nederland tot stand gekomen beëindiging (art. 10:88 en 10:89). -/
structure BuitenlandseBeeindiging where
  /-- `true`: met wederzijds goedvinden; anders een ontbinding door rechter of autoriteit. -/
  metGoedvinden : Bool
  /-- Lid 1: daar rechtsgeldig tot stand gebracht. -/
  daarRechtsgeldig : Bool := false
  behoorlijkeRechtspleging : Bool := false
  doorRechterOfAutoriteit : Bool := false
  rechtsmachtToekwam : Bool := false
  ingestemd : Bool := false
  neergelegd : Bool := false
  strijdOpenbareOrde : Bool := false
  deriving DecidableEq, Repr

/-- Art. 10:88 en 10:89: bij goedvinden genoeg dat het daar rechtsgeldig is; een ontbinding als bij het huwelijk (art. 10:57); en nooit tegen de
openbare orde. -/
@[artikel "10:88" 1, artikel "10:88" 2, artikel "10:88" 3, artikel "10:89"]
def BuitenlandseBeeindiging.erkend (b : BuitenlandseBeeindiging) : Bool :=
  if b.metGoedvinden then b.daarRechtsgeldig && !b.strijdOpenbareOrde
  else BuitenlandseScheiding.erkend
    ⟨b.behoorlijkeRechtspleging, b.doorRechterOfAutoriteit, b.rechtsmachtToekwam, b.ingestemd, b.neergelegd, b.strijdOpenbareOrde, false⟩

/-- **Voor goedvinden is geen rechter nodig; voor een ontbinding zonder voorwaarden wel instemming of berusting.** -/
theorem art10_88_wegen :
    BuitenlandseBeeindiging.erkend { metGoedvinden := true, daarRechtsgeldig := true } = true ∧
    BuitenlandseBeeindiging.erkend { metGoedvinden := true } = false ∧
    BuitenlandseBeeindiging.erkend { metGoedvinden := false, daarRechtsgeldig := true } = false ∧
    BuitenlandseBeeindiging.erkend { metGoedvinden := false, neergelegd := true } = true ∧
    BuitenlandseBeeindiging.erkend
      { metGoedvinden := false, behoorlijkeRechtspleging := true, doorRechterOfAutoriteit := true, rechtsmachtToekwam := true } = true := by
  decide

/-- **De openbare orde geldt voor beide wegen.** -/
theorem art10_89_orde (b : BuitenlandseBeeindiging) (h : b.strijdOpenbareOrde = true) : b.erkend = false := by
  cases hg : b.metGoedvinden <;> simp [BuitenlandseBeeindiging.erkend, BuitenlandseScheiding.erkend, hg, h]

/-- Art. 10:90: het recht op onderhoud tijdens en na het partnerschap volgt het Protocol van 2007 of het Verdrag van 1973. `protocol`, `verdrag`: wat
zij aanwijzen. Het Protocol gaat voor als beide iets zeggen. -/
@[artikel "10:90"]
def art10_90_recht (protocol verdrag : Option Staat) : Option Staat := protocol <|> verdrag

/-- Dit artikel geeft zelf geen recht: zonder Protocol en Verdrag is er niets. -/
theorem art10_90_alleenVerdragen (s t : Staat) :
    art10_90_recht none none = none ∧ art10_90_recht (some s) (some t) = some s ∧ art10_90_recht none (some t) = some t := by
  simp [art10_90_recht]

/-- Art. 10:91 lid 1: de titel geldt niet voor partnerschappen die voor 1 januari 2005 zijn aangegaan. -/
@[artikel "10:91" 1]
def art10_91_titelGeldt (aangegaan : Datum) : Bool := decide ((⟨2005, 1, 1⟩ : Datum).nr ≤ aangegaan.nr)

/-- Art. 10:91 lid 2: toch geldt art. 10:85 als het partnerschap na 1 januari 2005 is beëindigd. -/
@[artikel "10:91" 2]
def art10_91_art85Geldt (aangegaan beeindigd : Datum) : Bool :=
  art10_91_titelGeldt aangegaan || decide ((⟨2005, 1, 1⟩ : Datum).nr < beeindigd.nr)

/-- **Een oud partnerschap krijgt alleen het pensioenrecht, en alleen bij een einde na 1 januari 2005.** -/
theorem art10_91_grenzen : art10_91_titelGeldt ⟨2004, 12, 31⟩ = false ∧ art10_91_titelGeldt ⟨2005, 1, 1⟩ = true ∧
    art10_91_art85Geldt ⟨2000, 1, 1⟩ ⟨2005, 1, 1⟩ = false ∧ art10_91_art85Geldt ⟨2000, 1, 1⟩ ⟨2005, 1, 2⟩ = true := by decide

end Wetgeving.BurgerlijkWetboek
