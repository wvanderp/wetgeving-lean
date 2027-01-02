import Wetgeving.Rijk.BurgerlijkWetboek.Boek4.Erfgenamen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek10.Algemeen

/-!
# Burgerlijk Wetboek Boek 10, titel 12: erfrecht (art. 10:145 t/m 10:152)

Bron: BWBR0030068, toestand 1 juli 2026.
<https://wetten.overheid.nl/BWBR0030068/2026-07-01>

De Erfrechtverordening heeft nog geen regels; het Haags Erfrechtverdrag 1989 en het Haags Testamentsvormenverdrag 1961 hebben geen map. Wat
zij aanwijzen, is invoer. Art. 10:146 is vervallen.

Gekozen lezingen:
- Art. 10:147 lid 2: verrekening is niet hoger dan het nadeel en niet hoger dan wat uit nalatenschapsgoederen of door vermindering van een last
  kan worden vergoed.
- Art. 10:149 lid 2: "tenzij de deelgenoten gezamenlijk het recht van een ander land aanwijzen" ziet alleen op de verdeling, niet op lid 1.
- Art. 10:152 lid 1: "ligt in een staat die niet gebonden is door de verordening" is een feit van het vermogensbestanddeel.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Art. 10:145 lid 1: de verordening die de titel de verordening erfrecht noemt. -/
@[artikel "10:145" 1]
def art10_145_erfrechtverordening : String := "Verordening (EU) nr. 650/2012"

/-- Art. 10:145 lid 2: het Haags Erfrechtverdrag 1989. -/
@[artikel "10:145" 2]
def art10_145_erfrechtverdrag : String := "Haags Erfrechtverdrag, 's-Gravenhage 1 augustus 1989 (Trb. 1994, 49)"

/-- De dag van art. 10:152. -/
def erfrecht1996 : Datum := ⟨1996, 10, 1⟩
def erfrecht2015 : Datum := ⟨2015, 8, 17⟩

/-- Art. 10:152 lid 1: art. 10:147 geldt voor wie na 1 oktober 1996 overleed; vanaf 17 augustus 2015 alleen als het goed in een staat ligt die niet aan
de verordening erfrecht is gebonden. `liggingGebondenAan`: de regelingen waaraan de staat van ligging is gebonden. -/
@[artikel "10:152" 1]
def art10_152_147geldt (overleden : Datum) (liggingGebondenAan : List String) : Bool :=
  decide (erfrecht1996.nr < overleden.nr) &&
    (decide (overleden.nr < erfrecht2015.nr) || !liggingGebondenAan.contains art10_145_erfrechtverordening)

/-- Art. 10:152 lid 1: art. 10:148 geldt voor wie na 1 oktober 1996 overleed. -/
@[artikel "10:152" 1]
def art10_152_148geldt (overleden : Datum) : Bool := decide (erfrecht1996.nr < overleden.nr)

/-- Art. 10:152 lid 5: art. 10:149 en 10:150 alleen bij overlijden na 1 oktober 1996 en voor 17 augustus 2015. -/
@[artikel "10:152" 5]
def art10_152_lid5_geldt (overleden : Datum) : Bool :=
  decide (erfrecht1996.nr < overleden.nr) && decide (overleden.nr < erfrecht2015.nr)

/-- De gerechtigden van art. 10:147 lid 3. -/
inductive Nalatenschapsgerechtigde where
  | erfgenaam | legataris | lastbevoordeelde | schuldeiser
  deriving DecidableEq, Repr

/-- Art. 10:147 lid 3: een erfgenaam, legataris of lastbevoordeelde. -/
@[artikel "10:147" 3]
def art10_147_gerechtigde : Nalatenschapsgerechtigde → Bool
  | .schuldeiser => false
  | _ => true

/-- Art. 10:147 lid 1: wat een ander volgens het recht van het land van ligging verkreeg, wordt als geldig verkregen erkend, ook als het een
gerechtigde benadeelt. -/
@[artikel "10:147" 1]
def art10_147_erkend (volgensLigging : Bool) : Bool := volgensLigging

/-- Art. 10:147 lid 2: de benadeelde kan bij de vereffening een verrekening vorderen tot ten hoogste het nadeel, uit goederen van de nalatenschap of
door vermindering van een last. Uitkomst: het bedrag. -/
@[artikel "10:147" 2]
def art10_147_verrekening (overleden : Datum) (liggingGebondenAan : List String) (benadeelde bevoordeelde : Nalatenschapsgerechtigde)
    (nadeel goederenNalatenschap last : Nat) : Nat :=
  if art10_152_147geldt overleden liggingGebondenAan && art10_147_gerechtigde benadeelde && art10_147_gerechtigde bevoordeelde then
    min nadeel (goederenNalatenschap + last) else 0

/-- **Nooit meer dan het nadeel, en nooit uit ander vermogen dan de nalatenschap of een last;** een schuldeiser heeft dit recht niet. -/
theorem art10_147_grenzen (d : Datum) (l : List String) (n g z : Nat) :
    art10_147_verrekening d l .erfgenaam .legataris n g z ≤ n ∧ art10_147_verrekening d l .erfgenaam .legataris n g z ≤ g + z ∧
    art10_147_verrekening d l .schuldeiser .legataris n g z = 0 := by
  unfold art10_147_verrekening
  cases art10_152_147geldt d l <;> simp [art10_147_gerechtigde] <;> omega

/-- **Bij een overlijden vanaf 17 augustus 2015 alleen nog voor goederen in een staat buiten de verordening.** -/
theorem art10_147_overgang :
    art10_147_verrekening ⟨2010, 1, 1⟩ [art10_145_erfrechtverordening] .erfgenaam .legataris 100 30 20 = 50 ∧
    art10_147_verrekening ⟨2020, 1, 1⟩ [art10_145_erfrechtverordening] .erfgenaam .legataris 100 30 20 = 0 ∧
    art10_147_verrekening ⟨2020, 1, 1⟩ [] .erfgenaam .legataris 100 30 20 = 50 ∧ art10_147_erkend true = true := by decide

/-- Art. 10:148: herroept de erflater alle eerdere uiterste wilsbeschikkingen, dan wordt vermoed dat ook een eerdere rechtskeuze voor zijn
nalatenschap is herroepen. Tegenbewijs is mogelijk. -/
@[artikel "10:148"]
def art10_148_aanwijzingVervalt (alleHerroepen tegenbewijs : Bool) : Bool := alleHerroepen && !tegenbewijs

/-- Alleen een algemene herroeping, en alleen zolang het tegendeel niet blijkt. -/
theorem art10_148 : art10_148_aanwijzingVervalt true false = true ∧ art10_148_aanwijzingVervalt true true = false ∧
    art10_148_aanwijzingVervalt false false = false := by decide

/-- Art. 10:149 lid 1 en 10:152 lid 5: bij een overlijden na 1 oktober 1996 en voor 17 augustus 2015, met de laatste gewone verblijfplaats in Nederland beheerst Nederlands recht de vereffening; ook de gehoudenheid voor schulden
van de volgens het verdrag aangewezen erfgenamen (art. 4:184). `none`: deze artikelen wijzen niets aan. -/
@[artikel "10:149" 1]
def art10_149_vereffeningsrecht (overleden : Datum) (laatsteVerblijfplaats : Staat) : Option Staat :=
  if art10_152_lid5_geldt overleden && decide (laatsteVerblijfplaats = nederland) then some nederland else none

/-- Art. 10:149 lid 1: een erfgenaam moet de schuld uit eigen vermogen voldoen naar de Nederlandse regels, welk recht ook zijn erfrecht beheerst. -/
@[artikel "10:149" 1]
def art10_149_uitEigenVermogen (overleden : Datum) (laatsteVerblijfplaats : Staat) (e : Erfgenaamgedrag) : Option Bool :=
  (art10_149_vereffeningsrecht overleden laatsteVerblijfplaats).map fun _ => e.metEigenVermogen

/-- **Een beneficiaire aanvaarding beschermt het eigen vermogen ook als het erfrecht vreemd is,** mits de erflater hier woonde en voor 17 augustus
2015 overleed. -/
theorem art10_149_lid1 : let d : Datum := ⟨2010, 1, 1⟩
    art10_149_uitEigenVermogen d nederland { keuze := some .beneficiair } = some false ∧
    art10_149_uitEigenVermogen d nederland { keuze := some .zuiver } = some true ∧ art10_149_uitEigenVermogen d "F" { keuze := some .zuiver } = none ∧
    art10_149_uitEigenVermogen ⟨2020, 1, 1⟩ nederland { keuze := some .zuiver } = none := by decide

/-- Art. 10:149 lid 2: ook de wijze van verdelen volgt dan Nederlands recht, tenzij de deelgenoten gezamenlijk een ander land aanwijzen. -/
@[artikel "10:149" 2]
def art10_149_verdeling (overleden : Datum) (laatsteVerblijfplaats : Staat) (gezamenlijkAangewezen : Option Staat) : Option Staat :=
  (art10_149_vereffeningsrecht overleden laatsteVerblijfplaats).map fun nl => gezamenlijkAangewezen.getD nl

/-- De deelgenoten kunnen de verdeling verplaatsen, de vereffening niet. -/
theorem art10_149_lid2 : let d : Datum := ⟨2010, 1, 1⟩
    art10_149_verdeling d nederland (some "F") = some "F" ∧ art10_149_verdeling d nederland none = some nederland ∧
    art10_149_vereffeningsrecht d nederland = some nederland ∧ art10_149_verdeling d "F" (some "F") = none := by decide

/-- Art. 10:150 lid 1: de taak en bevoegdheden van een door de erflater aangewezen vereffenaar volgen dan Nederlands recht. -/
@[artikel "10:150" 1]
def art10_150_vereffenaar (overleden : Datum) (laatsteVerblijfplaats : Staat) : Option Staat :=
  art10_149_vereffeningsrecht overleden laatsteVerblijfplaats

/-- Woonde de erflater niet hier, of overleed hij vanaf 17 augustus 2015, dan zegt art. 10:150 niets. -/
theorem art10_150_lid1 : art10_150_vereffenaar ⟨2010, 1, 1⟩ nederland = some nederland ∧ art10_150_vereffenaar ⟨2010, 1, 1⟩ "F" = none ∧
    art10_150_vereffenaar ⟨2015, 8, 17⟩ nederland = none := by decide

/-- Art. 10:150 lid 2: op verlangen van een belanghebbende kan de rechter voorzieningen treffen, ook zekerheid, zodat op de vererving van de
Nederlandse goederen het recht volgens het verdrag wordt toegepast. -/
@[artikel "10:150" 2]
def art10_150_kanVoorzien (belanghebbendeVraagt goedInNederland : Bool) : Bool := belanghebbendeVraagt && goedInNederland

theorem art10_150_lid2 : art10_150_kanVoorzien true true = true ∧ art10_150_kanVoorzien false true = false ∧
    art10_150_kanVoorzien true false = false := by decide

/-- Art. 10:151 lid 1: de vorm van een uiterste wil volgt het Testamentsvormenverdrag (`volgensVerdrag`); de verordening laat dat onverlet. -/
@[artikel "10:151" 1]
def art10_151_vormGeldig (volgensVerdrag : Bool) : Bool := volgensVerdrag

/-- Art. 10:151 lid 2: een mondelinge beschikking van een Nederlander zonder andere nationaliteit wordt niet erkend, tenzij in buitengewone
omstandigheden gemaakt. -/
@[artikel "10:151" 2]
def art10_151_erkend (volgensVerdrag mondeling alleenNederlander buitengewoon : Bool) : Bool :=
  art10_151_vormGeldig volgensVerdrag && !(mondeling && alleenNederlander && !buitengewoon)

/-- **Dubbele nationaliteit of nood redt de mondelinge wil;** een geschrift raakt lid 2 niet. -/
theorem art10_151_mondeling : art10_151_erkend true true true false = false ∧ art10_151_erkend true true false false = true ∧
    art10_151_erkend true true true true = true ∧ art10_151_erkend true false true false = true ∧ art10_151_erkend false false false false = false := by
  decide

/-- Art. 10:152 lid 2 en 3: waar een aanwijzing van voor 1 oktober 1996 over gaat. -/
inductive Oudeaanwijzing where
  /-- Lid 2: van de erflater, voor zijn erfopvolging. -/
  | erfopvolging
  /-- Lid 3: van de partijen bij een overeenkomst inzake erfopvolging. -/
  | erfovereenkomst
  deriving DecidableEq, Repr

/-- Art. 10:152 lid 2 en 3: de aanwijzing geldt als geldig als zij voldoet aan art. 5, onderscheidenlijk art. 11 van het Haags Erfrechtverdrag 1989.
`voldoetAan`: of aan dat artikel van dat verdrag is voldaan. -/
@[artikel "10:152" 2, artikel "10:152" 3]
def art10_152_aanwijzingGeldig (soort : Oudeaanwijzing) (aangewezen : Datum) (voldoetAan : String → Nat → Bool) : Bool :=
  decide (aangewezen.nr < erfrecht1996.nr) &&
    voldoetAan art10_145_erfrechtverdrag (match soort with | .erfopvolging => 5 | .erfovereenkomst => 11)

/-- Art. 10:152 lid 4: een aanwijzing (of wijziging) van voor die dag is niet ongeldig op de enkele grond dat de wet haar toen niet regelde. -/
@[artikel "10:152" 4]
def art10_152_lid4_gebrekHelptNiet (gedaan : Datum) : Bool := decide (gedaan.nr < erfrecht1996.nr)

/-- **De grensdagen,** en na 17 augustus 2015 telt of de staat van ligging aan de verordening is gebonden. -/
theorem art10_152_grenzen : art10_152_148geldt ⟨1996, 10, 1⟩ = false ∧ art10_152_148geldt ⟨1996, 10, 2⟩ = true ∧
    art10_152_lid5_geldt ⟨2015, 8, 16⟩ = true ∧ art10_152_lid5_geldt ⟨2015, 8, 17⟩ = false ∧
    art10_152_147geldt ⟨2015, 8, 17⟩ [art10_145_erfrechtverordening] = false ∧ art10_152_147geldt ⟨2015, 8, 17⟩ [] = true ∧
    art10_152_147geldt ⟨2015, 8, 16⟩ [art10_145_erfrechtverordening] = true ∧ art10_152_147geldt ⟨1996, 10, 1⟩ [] = false ∧
    art10_152_lid5_geldt ⟨1996, 10, 1⟩ = false ∧ art10_152_lid5_geldt ⟨1996, 10, 2⟩ = true := by
  decide

/-- **De erfopvolging toetst aan art. 5, de erfovereenkomst aan art. 11,** en alleen voor een aanwijzing van voor 1 oktober 1996. -/
theorem art10_152_aanwijzing :
    let vijf := fun (v : String) (a : Nat) => v == art10_145_erfrechtverdrag && a == 5
    art10_152_aanwijzingGeldig .erfopvolging ⟨1996, 9, 30⟩ vijf = true ∧ art10_152_aanwijzingGeldig .erfovereenkomst ⟨1996, 9, 30⟩ vijf = false ∧
    art10_152_aanwijzingGeldig .erfopvolging ⟨1996, 10, 1⟩ vijf = false ∧
    art10_152_aanwijzingGeldig .erfovereenkomst ⟨1996, 9, 30⟩ (fun v a => v == art10_145_erfrechtverdrag && a == 11) = true ∧ art10_152_lid4_gebrekHelptNiet ⟨1996, 10, 1⟩ = false ∧
    art10_152_lid4_gebrekHelptNiet ⟨1996, 9, 30⟩ = true := by decide

end Wetgeving.BurgerlijkWetboek
