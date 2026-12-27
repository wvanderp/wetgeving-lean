import Basis.VerkeerdeVerwijzing
import Wetgeving.Rijk.Gemeentewet.H11a.Rekenkameronderzoek
import Wetgeving.Rijk.Waterschapswet.H06a.Rekenkamer

/-!
# Waterschapswet, hoofdstuk XIIa: de bevoegdheid van de rekenkamer (art. 97a–97e)

Bron: BWBR0005108, toestand van 1 januari 2026.
<https://wetten.overheid.nl/BWBR0005108/2026-01-01>
-/

namespace Wetgeving.Waterschapswet

/-- Art. 97a lid 1: onderzoekt de rekenkamer dit? Doelmatigheid, doeltreffendheid en rechtmatigheid; de controle van de jaarrekening is voor de accountant. -/
@[artikel "97a" 1]
def art97a_voorRekenkamer : Gemeentewet.Onderzoeksvraag → Bool
  | .doelmatigheid | .doeltreffendheid | .rechtmatigheid => true
  | .controleJaarrekening => false

/-- Art. 97a lid 2 en 3: de rekenkamer kiest zelf: een verzoek van het algemeen bestuur verplicht haar niet, en werk van anderen houdt haar niet tegen. -/
@[artikel "97a" 2, artikel "97a" 3]
def art97a_stelIn (rekenkamerWil _verzoekBestuur _controleDoorAnderen : Bool) : Bool := rekenkamerWil

/-- Art. 97b lid 1 en 3: welke documenten zij mag onderzoeken: bij het waterschapsbestuur, en in een uitbestede administratie. -/
@[artikel "97b" 1, artikel "97b" 3]
def art97b_magOnderzoeken (bijWaterschapsbestuur uitbesteedeAdministratie nodigVolgensRekenkamer : Bool) : Bool := nodigVolgensRekenkamer && (bijWaterschapsbestuur || uitbesteedeAdministratie)

/-- Art. 97b lid 2: het waterschapsbestuur geeft alle inlichtingen die de rekenkamer nodig vindt; het openbaar belang is geen uitzondering. -/
@[artikel "97b" 2]
def art97b_lid2_moetInlichten (nodigVolgensRekenkamer _strijdMetOpenbaarBelang : Bool) : Bool := nodigVolgensRekenkamer

/-- **De rekenkamer krijgt meer te horen dan een bestuurslid**, en niemand kan haar een onderzoek opdragen of verbieden. -/
theorem rekenkamer_zelfstandig (w v c s b u : Bool) (q : Gemeentewet.Onderzoeksvraag) : art97a_stelIn w v c = w ∧ art97b_lid2_moetInlichten true s = true ∧ art97b_magOnderzoeken b u true = (b || u) ∧ art97b_magOnderzoeken b u false = false ∧
    (art97a_voorRekenkamer q = false ↔ q = .controleJaarrekening) := by cases q <;> simp [art97a_stelIn, art97b_lid2_moetInlichten, art97b_magOnderzoeken, art97a_voorRekenkamer]

/-- Art. 97c lid 1 onder b en c: valt een vennootschap eronder? Als het waterschap alleen (b), of samen met andere overheden (c), meer dan de helft van de aandelen heeft. `gemeente` in `Aandelen` is hier het deel van het waterschap. -/
@[artikel "97c" 1]
def aandelenOnderdeel (a : Gemeentewet.Aandelen) : Option Char :=
  if a.geplaatst < 2 * a.gemeente then some 'b' else if 0 < a.gemeente ∧ 0 < a.andereOverheden ∧ a.geplaatst < 2 * (a.gemeente + a.andereOverheden) then some 'c' else none

/-- Precies de helft is niet genoeg, en zonder eigen aandeel is er geen bevoegdheid, hoeveel de andere overheden ook hebben. -/
theorem aandelen_grenzen : aandelenOnderdeel ⟨100, 50, 0⟩ = none ∧ aandelenOnderdeel ⟨100, 51, 0⟩ = some 'b' ∧ aandelenOnderdeel ⟨100, 25, 26⟩ = some 'c' ∧ aandelenOnderdeel ⟨100, 25, 25⟩ = none ∧ aandelenOnderdeel ⟨100, 0, 90⟩ = none := by decide

/-- Over welke jaren de rekenkamer onderzoek kan doen, zoals art. 97c lid 1 het schrijft: de jaren van het waterschap, of die van "de gemeente". -/
@[artikel "97c" 1]
def art97c_jarenVan : Char → String
  | 'a' | 'b' | 'd' => "waterschap"
  | 'c' | 'e' => "gemeente"
  | _ => ""

/-- **Twee onderdelen tellen de jaren van een gemeente.** Onder c staat "over de jaren dat de gemeente het geplaatste aandelenkapitaal houdt", onder e "ten laste komt van de gemeentebegroting". Overgenomen uit de Gemeentewet; bedoeld is het waterschap. -/
theorem art97c_gemeente : ['a', 'b', 'c', 'd', 'e'].filter (art97c_jarenVan · != "waterschap") = ['c', 'e'] ∧ ['c', 'e'].all (art97c_jarenVan · == "gemeente") = true := by decide

/-- Art. 97c lid 1 en 6: kan de rekenkamer deze instelling over dit jaar onderzoeken? Een samenwerkingsverband waaraan het waterschap deelneemt, een vennootschap of dochter, wie subsidie, lening of garantie krijgt, en een leverancier van een publieke taak bij wie controle is
bedongen. Financiële ondernemingen niet. `jaarRelevant`: gelezen als de jaren van het waterschap (`art97c_gemeente`). -/
@[artikel "97c" 1, artikel "97c" 6]
def instellingOnderzoekbaar (i : Gemeentewet.Instelling) (jaarRelevant financieleOnderneming : Bool) : Bool :=
  !financieleOnderneming && jaarRelevant && match i with
    | .gemeenschappelijkeRegeling vorm neemtDeel => neemtDeel && vorm.eigenBestuur
    | .vennootschap a => (aandelenOnderdeel a).isSome
    | .dochter moeder meerderheid => meerderheid && (aandelenOnderdeel moeder).isSome
    | .gesubsidieerd => true
    | .leverancier controlerecht => controlerecht

vereist WetOpHetFinancieelToezicht art "1:1" voor instellingOnderzoekbaar omdat "financiële onderneming en elektronischgeldinstelling"

/-- **Een belastingkantoor van waterschappen kan elke rekenkamer onderzoeken**, een bank waarin het waterschap aandelen heeft niet. -/
theorem instelling_wie (d j m c : Bool) : instellingOnderzoekbaar (.gemeenschappelijkeRegeling .openbaarLichaam d) true false = d ∧ instellingOnderzoekbaar (.gemeenschappelijkeRegeling .centrum d) true false = false ∧ instellingOnderzoekbaar .gesubsidieerd j false = j ∧
    instellingOnderzoekbaar (.vennootschap ⟨100, 51, 0⟩) true true = false ∧ instellingOnderzoekbaar (.vennootschap ⟨100, 51, 0⟩) true false = true ∧ instellingOnderzoekbaar (.dochter ⟨100, 51, 0⟩ m) true false = m ∧ instellingOnderzoekbaar (.dochter ⟨100, 50, 0⟩ true) true false = false ∧
    instellingOnderzoekbaar (.leverancier c) true false = c := by cases d <;> cases j <;> cases m <;> cases c <;> decide

/-- Art. 97c lid 2–5: mag de rekenkamer deze stap zetten? Eerst documenten en inlichtingen; onderzoek ter plaatse als die daartoe aanleiding geven, en na bericht aan beide besturen, en zo nodig aan de andere deelnemers. Naar het beleid alleen bij een samenwerkingsverband. -/
@[artikel "97c" 2, artikel "97c" 3, artikel "97c" 4, artikel "97c" 5]
def stapToegestaan (i : Gemeentewet.Instelling) : Gemeentewet.Instellingsstap → Bool
  | .inlichtingen => true
  | .documentenVorderen ontbreken => ontbreken
  | .onderzoekTerPlaatse aanleiding ingelicht anderen => aanleiding && ingelicht && match i with
      | .vennootschap a | .dochter a _ => anderen || aandelenOnderdeel a != some 'c'
      | _ => true
  | .beleidsonderzoek aanleiding ingelicht anderen => aanleiding && ingelicht && anderen && match i with
      | .gemeenschappelijkeRegeling _ _ => true
      | _ => false

/-- Art. 97d lid 1, 2, 5 en 6: het rapport is in orde: zonder vertrouwelijke gegevens, na wederhoor, verzonden en openbaar. -/
@[artikel "97d" 1, artikel "97d" 2, artikel "97d" 5, artikel "97d" 6]
def rapportInOrde (r : Gemeentewet.Rekenkamerrapport) : Bool := r.wederhoor && !r.bevatVertrouwelijk && r.openbaar && r.verzonden

/-- Art. 97d lid 5: bij onderzoek op grond van welk artikel de rekenkamer het rapport naar "de betrokken instelling" stuurt, volgens de tekst. -/
@[artikel "97d" 5]
def art97d_lid5_verwijstNaar : String := "97a"

/-- Het artikel over onderzoek bij instellingen. -/
@[artikel "97c" 1]
def instellingsartikel : String := "97c"

/-- **Letterlijk hoeft een onderzochte vennootschap haar rapport niet te krijgen.** Art. 97d lid 5 koppelt de toezending aan art. 97a, over onderzoek bij het waterschap zelf. De Provinciewet noemt op die plaats wel het artikel over instellingen (185). -/
@[verkeerdeVerwijzing in "97d" lid 5, staat "97a", bedoeld "97c"]
theorem art97d_verkeerdArtikel : art97d_lid5_verwijstNaar ≠ instellingsartikel := by decide

/-- Art. 97d lid 3: wat elke ontvanger kan krijgen: vertrouwelijke gegevens alleen het algemeen bestuur (`raad`), voorstellen alleen de twee besturen. -/
@[artikel "97d" 3]
def kanKrijgen (vertrouwelijk voorstel : Bool) : Gemeentewet.Rapportontvanger → Bool
  | .raad => true
  | .college => !vertrouwelijk
  | .instelling => !vertrouwelijk && !voorstel

/-- Art. 97d lid 4: het jaarverslag is klaar "voor 1 april". -/
@[artikel "97d" 4]
def art97d_lid4_tijdig (verslagjaar : Nat) (opgesteld : Datum) : Bool := decide (opgesteld.nr < Datum.nr ⟨verslagjaar + 1, 4, 1⟩)

/-- Art. 97e: het jaarlijkse overzicht van het dagelijks bestuur geeft bij elk voorstel een standpunt en het vervolg. -/
@[artikel "97e"]
def art97e_volledig (voorstellen : List (Bool × Bool)) : Bool := voorstellen.all fun (standpunt, vervolg) => standpunt && vervolg

/-- **Alles gaat als bij de gemeente**: dezelfde instellingen, stappen, eisen aan het rapport en termijnen. -/
theorem rekenkameronderzoek_alsGemeentewet (i : Gemeentewet.Instelling) (s : Gemeentewet.Instellingsstap) (r : Gemeentewet.Rekenkamerrapport) (o : Gemeentewet.Rapportontvanger) (j f v p : Bool) (n : Nat) (d : Datum) (l : List (Bool × Bool)) :
    instellingOnderzoekbaar i j f = i.onderzoekbaar j f ∧ stapToegestaan i s = s.toegestaan i ∧ rapportInOrde r = r.inOrde ∧ kanKrijgen v p o = o.kanKrijgen v p ∧ art97d_lid4_tijdig n d = Gemeentewet.art185_lid4_tijdig n d ∧ art97e_volledig l = Gemeentewet.art185a_volledig l := by
  have ha : ∀ a, aandelenOnderdeel a = a.onderdeel := fun a => by
    obtain ⟨g, w, x⟩ := a
    rcases w with _ | w
    · simp [aandelenOnderdeel, Gemeentewet.Aandelen.onderdeel]
    · simp [aandelenOnderdeel, Gemeentewet.Aandelen.onderdeel, Nat.succ_le_iff]
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl⟩
  · cases i <;> cases j <;> cases f <;> simp [instellingOnderzoekbaar, Gemeentewet.Instelling.onderzoekbaar, ha, Bool.and_comm]
  · cases s <;> cases i <;> simp [stapToegestaan, Gemeentewet.Instellingsstap.toegestaan, ha, Bool.and_comm, Bool.and_left_comm, Bool.or_comm]
  · obtain ⟨a, b, c, d⟩ := r; cases a <;> cases b <;> cases c <;> cases d <;> rfl
  · cases o <;> cases v <;> cases p <;> rfl

/-- 31 maart is op tijd, 1 april niet; en één voorstel zonder standpunt of vervolg maakt het overzicht onvolledig. -/
theorem art97d_grenzen (a b : Bool) : art97d_lid4_tijdig 2025 ⟨2026, 3, 31⟩ = true ∧ art97d_lid4_tijdig 2025 ⟨2026, 4, 1⟩ = false ∧ art97e_volledig [(true, true), (a, b)] = (a && b) := by cases a <;> cases b <;> decide +kernel

end Wetgeving.Waterschapswet
