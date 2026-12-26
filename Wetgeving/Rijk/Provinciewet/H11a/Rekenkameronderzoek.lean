import Wetgeving.Rijk.Gemeentewet.H11a.Rekenkameronderzoek
import Wetgeving.Rijk.Provinciewet.H04a.Rekenkamer

/-!
# Provinciewet, hoofdstuk XIA: de bevoegdheid van de rekenkamer (art. 183–186a)

Bron: BWBR0005645, toestand van 1 juli 2026.
<https://wetten.overheid.nl/BWBR0005645/2026-07-01>
-/

namespace Wetgeving.Provinciewet

/-- Art. 183 lid 1: onderzoekt de rekenkamer dit? Doelmatigheid, doeltreffendheid en rechtmatigheid; de controle van de jaarrekening is voor de accountant. -/
@[artikel "183" 1]
def art183_voorRekenkamer : Gemeentewet.Onderzoeksvraag → Bool
  | .doelmatigheid | .doeltreffendheid | .rechtmatigheid => true
  | .controleJaarrekening => false

/-- Art. 183 lid 2 en 3: de rekenkamer kiest zelf: een verzoek van provinciale staten verplicht haar niet, en werk van anderen houdt haar niet tegen. -/
@[artikel "183" 2, artikel "183" 3]
def art183_stelIn (rekenkamerWil _verzoekStaten _controleDoorAnderen : Bool) : Bool := rekenkamerWil

/-- Art. 184 lid 1 en 3: welke documenten de rekenkamer mag onderzoeken: bij het provinciebestuur, en in een uitbestede administratie. -/
@[artikel "184" 1, artikel "184" 3]
def art184_magOnderzoeken (bijProvinciebestuur uitbesteedeAdministratie nodigVolgensRekenkamer : Bool) : Bool := nodigVolgensRekenkamer && (bijProvinciebestuur || uitbesteedeAdministratie)

/-- Art. 184 lid 2: het provinciebestuur geeft alle inlichtingen die de rekenkamer nodig vindt; het openbaar belang is geen uitzondering. -/
@[artikel "184" 2]
def art184_lid2_moetInlichten (nodigVolgensRekenkamer _strijdMetOpenbaarBelang : Bool) : Bool := nodigVolgensRekenkamer

/-- Art. 185 lid 1 onder b en c: valt een vennootschap eronder? Als de provincie alleen (b), of samen met andere overheden (c), meer dan de helft van de aandelen heeft. `gemeente` in `Aandelen` is hier het deel van de provincie. -/
@[artikel "185" 1]
def aandelenOnderdeel (a : Gemeentewet.Aandelen) : Option Char :=
  if a.geplaatst < 2 * a.gemeente then some 'b'
  else if 0 < a.gemeente ∧ 0 < a.andereOverheden ∧ a.geplaatst < 2 * (a.gemeente + a.andereOverheden) then some 'c' else none

/-- Precies de helft is niet genoeg, en zonder eigen aandeel is er geen bevoegdheid, hoeveel de andere overheden ook hebben. -/
theorem aandelen_grenzen : aandelenOnderdeel ⟨100, 50, 0⟩ = none ∧ aandelenOnderdeel ⟨100, 51, 0⟩ = some 'b' ∧ aandelenOnderdeel ⟨100, 25, 26⟩ = some 'c' ∧ aandelenOnderdeel ⟨100, 25, 25⟩ = none ∧ aandelenOnderdeel ⟨100, 0, 90⟩ = none := by decide

/-- Art. 185 lid 1 en 6: kan de rekenkamer deze instelling over dit jaar onderzoeken? Een samenwerkingsverband waaraan de provincie deelneemt, een vennootschap of dochter, wie subsidie, lening of garantie krijgt, en een leverancier van een
publieke taak bij wie controle is bedongen. Financiële ondernemingen niet. -/
@[artikel "185" 1, artikel "185" 6]
def instellingOnderzoekbaar (i : Gemeentewet.Instelling) (jaarRelevant financieleOnderneming : Bool) : Bool :=
  !financieleOnderneming && jaarRelevant && match i with
    | .gemeenschappelijkeRegeling vorm neemtDeel => neemtDeel && vorm.eigenBestuur
    | .vennootschap a => (aandelenOnderdeel a).isSome
    | .dochter moeder meerderheid => meerderheid && (aandelenOnderdeel moeder).isSome
    | .gesubsidieerd => true
    | .leverancier controlerecht => controlerecht

vereist WetOpHetFinancieelToezicht art "1:1" voor instellingOnderzoekbaar omdat "financiële onderneming en elektronischgeldinstelling"

/-- Art. 185 lid 2–5: mag de rekenkamer deze stap zetten? Eerst documenten en inlichtingen; onderzoek ter plaatse als die daartoe aanleiding geven, en na bericht aan provinciale en gedeputeerde staten, en zo nodig aan de andere deelnemers.
Naar het beleid alleen bij een samenwerkingsverband. -/
@[artikel "185" 2, artikel "185" 3, artikel "185" 4, artikel "185" 5]
def stapToegestaan (i : Gemeentewet.Instelling) : Gemeentewet.Instellingsstap → Bool
  | .inlichtingen => true
  | .documentenVorderen ontbreken => ontbreken
  | .onderzoekTerPlaatse aanleiding ingelicht anderen => aanleiding && ingelicht && match i with
      | .vennootschap a | .dochter a _ => anderen || aandelenOnderdeel a != some 'c'
      | _ => true
  | .beleidsonderzoek aanleiding ingelicht anderen => aanleiding && ingelicht && anderen && match i with
      | .gemeenschappelijkeRegeling _ _ => true
      | _ => false

/-- Art. 185a: waarop de rekenkamer toezicht houdt: art. 217 lid 8, over accountants in provinciale dienst. -/
@[artikel "185a"]
def art185a_toezichtOp : String × Nat := ("217", 8)

/-- Art. 186 lid 1, 2, 5 en 6: het rapport is in orde: zonder vertrouwelijke gegevens, na wederhoor, verzonden en openbaar. -/
@[artikel "186" 1, artikel "186" 2, artikel "186" 5, artikel "186" 6]
def rapportInOrde (r : Gemeentewet.Rekenkamerrapport) : Bool := r.wederhoor && !r.bevatVertrouwelijk && r.openbaar && r.verzonden

/-- Art. 186 lid 3: wat elke ontvanger kan krijgen: vertrouwelijke gegevens alleen provinciale staten, voorstellen alleen provinciale en gedeputeerde staten. -/
@[artikel "186" 3]
def kanKrijgen (vertrouwelijk voorstel : Bool) : Gemeentewet.Rapportontvanger → Bool
  | .raad => true
  | .college => !vertrouwelijk
  | .instelling => !vertrouwelijk && !voorstel

/-- Art. 186 lid 4: het jaarverslag is klaar "voor 1 april". -/
@[artikel "186" 4]
def art186_lid4_tijdig (verslagjaar : Nat) (opgesteld : Datum) : Bool := decide (opgesteld.nr < Datum.nr ⟨verslagjaar + 1, 4, 1⟩)

/-- Art. 186a: het jaarlijkse overzicht van gedeputeerde staten geeft bij elk voorstel een standpunt en het vervolg. -/
@[artikel "186a"]
def art186a_volledig (voorstellen : List (Bool × Bool)) : Bool := voorstellen.all fun (standpunt, vervolg) => standpunt && vervolg

/-- 31 maart is op tijd, 1 april niet; en één voorstel zonder standpunt of vervolg maakt het overzicht onvolledig. -/
theorem art186_grenzen (a b : Bool) : art186_lid4_tijdig 2025 ⟨2026, 3, 31⟩ = true ∧ art186_lid4_tijdig 2025 ⟨2026, 4, 1⟩ = false ∧ art186a_volledig [(true, true), (a, b)] = (a && b) := by cases a <;> cases b <;> decide +kernel

/-- **Bij een centrumprovincie kan de rekenkamer van een deelnemer niet terecht**: er is geen eigen bestuur, dus geen instelling van onderdeel a. Bij elk ander samenwerkingsverband wel. -/
theorem instelling_centrum (d : Bool) : instellingOnderzoekbaar (.gemeenschappelijkeRegeling .centrum d) true false = false ∧ instellingOnderzoekbaar (.gemeenschappelijkeRegeling .openbaarLichaam d) true false = d ∧
    instellingOnderzoekbaar .gesubsidieerd true false = true ∧ instellingOnderzoekbaar .gesubsidieerd false false = false ∧ instellingOnderzoekbaar .gesubsidieerd true true = false ∧ instellingOnderzoekbaar (.leverancier d) true false = d := by cases d <;> decide

end Wetgeving.Provinciewet
