import Basis.Kalender
import Basis.Verwijzing

/-!
# Burgerlijk Wetboek Boek 2 en 5: vergaderen in een zaal, op afstand of allebei

Bron: BWBR0003045 en BWBR0005288, toestand 1 januari 2027 (Stb. 2026, 161, in werking door Stb. 2026, 259).
<https://wetten.overheid.nl/BWBR0003045/2027-01-01>

Wat de vereniging (art. 2:38), de nv (2:117a en 2:117aa), de bv (2:227a), de coöperatie (2:53a lid 3) en de vereniging van eigenaars (5:127) hetzelfde regelen. Wie over de vorm beslist,
verschilt en staat bij de rechtsvorm zelf. Hier staat ook welk recht voor welke vergadering geldt (art. IV van die wet, <https://zoek.officielebekendmakingen.nl/stb-2026-161.html>); de regels van vóór 2027 staan in `Boek2/Vergadering2026.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Welk recht geldt (art. IV Stb. 2026, 161) -/

/-- Stb. 2026, 259: de eerste dag van het nieuwe recht. -/
def digitaleVergaderingVanaf : Dag := Datum.nr ⟨2027, 1, 1⟩

/-- Het recht van vóór of van na 1 januari 2027. -/
inductive Vergaderversie where
  | tot2027
  | vanaf2027
  deriving DecidableEq, Repr

/-- Art. IV lid 4: de rechtspersoon kan "tot een jaar na inwerkingtreding van deze wet een algemene vergadering houden overeenkomstig de wet en de statuten zoals deze luidden voor de inwerkingtreding": tot en met 31 december 2027. -/
def art_IV_lid4_kanOud (vergadering : Dag) : Bool := decide (vergadering < Kalender.jarenLater digitaleVergaderingVanaf 1)

/-- Art. IV lid 1 en 4: volgens welk recht de wijze van oproeping wordt beoordeeld. Een oproeping van vóór 2027 blijft onder het oude recht, ook als de vergadering later is. Lezing: "de wijze van oproeping" omvat ook wat de oproeping
moet vermelden, want de onderdelen A, E en K die lid 1 noemt, gaan alleen daarover. `kiestOud`: de rechtspersoon houdt de vergadering
volgens het oude recht. Lid 1 noemt de e-mail bij de vereniging (art. 2:41 lid 5, onderdeel B) en de bv (art. 2:223 lid 2, onderdeel I) niet. Lezing: ook die oproeping wordt beoordeeld naar het recht van de dag waarop zij is gedaan. -/
def oproepingsversie (opgeroepen vergadering : Dag) (kiestOud : Bool) : Vergaderversie :=
  if opgeroepen < digitaleVergaderingVanaf || (kiestOud && art_IV_lid4_kanOud vergadering) then .tot2027 else .vanaf2027

/-- Art. IV lid 4: volgens welk recht de vergadering zelf toegankelijk moet zijn. De dag van de oproeping maakt hier niet uit: lid 1 gaat alleen over "de wijze van oproeping". -/
def toegangsversie (vergadering : Dag) (kiestOud : Bool) : Vergaderversie :=
  if vergadering < digitaleVergaderingVanaf || (kiestOud && art_IV_lid4_kanOud vergadering) then .tot2027 else .vanaf2027

/-- De uitkomst volgens deze versie. -/
def Vergaderversie.kies {α : Type} (v : Vergaderversie) (oud nieuw : α) : α := match v with
  | .tot2027 => oud
  | .vanaf2027 => nieuw

/-- **Het nieuwe recht is in 2027 nog een keuze, in 2028 niet meer.** Een oproeping van 31 december 2026 houdt het oude recht, ook voor een vergadering in 2028. -/
theorem art_IV_overgang : let d (j m dag : Nat) := Datum.nr ⟨j, m, dag⟩
    oproepingsversie (d 2026 12 31) (d 2027 1 20) false = .tot2027 ∧ oproepingsversie (d 2026 12 31) (d 2028 1 20) false = .tot2027 ∧ oproepingsversie (d 2027 1 1) (d 2027 1 20) false = .vanaf2027 ∧
    oproepingsversie (d 2027 1 1) (d 2027 12 31) true = .tot2027 ∧ oproepingsversie (d 2027 12 1) (d 2028 1 1) true = .vanaf2027 ∧
    toegangsversie (d 2026 12 31) false = .tot2027 ∧ toegangsversie (d 2027 1 1) false = .vanaf2027 ∧ toegangsversie (d 2027 12 31) true = .tot2027 ∧ toegangsversie (d 2028 1 1) true = .vanaf2027 := by decide +kernel

/-! ## De vorm en het middel -/

/-- Hoe een vergadering toegankelijk is. -/
@[artikel "2:38" 6, artikel "2:117a" 1, artikel "2:117aa" 2, artikel "2:227a" 1, artikel "5:127" 4]
inductive Toegangsvorm where
  /-- Alleen op een plaats. -/
  | fysiek
  /-- "Tevens … toegankelijk … langs elektronische weg". -/
  | hybride
  /-- "Uitsluitend toegankelijk … langs elektronische weg". -/
  | digitaal
  deriving DecidableEq, Repr

/-- Art. 2:38 lid 10, 2:227a lid 1 en 5:127 lid 11: de vergadering is "tevens of uitsluitend" elektronisch toegankelijk. -/
@[artikel "2:38" 10, artikel "2:227a" 1, artikel "5:127" 11]
def Toegangsvorm.elektronisch (v : Toegangsvorm) : Bool := v != .fysiek

/-- Wat iemand met het elektronische communicatiemiddel kan. -/
@[artikel "2:38" 7, artikel "2:117a" 2, artikel "2:117aa" 4, artikel "2:227a" 2, artikel "5:127" 8]
structure Vergadermiddel where
  /-- Hij kan "worden geïdentificeerd". -/
  identificeert : Bool := true
  /-- Hij kan "rechtstreeks het stemrecht uitoefenen". -/
  stemt : Bool := true
  /-- Het is een "tweezijdig audiovisueel communicatiemiddel": beeld en geluid, heen en terug. -/
  tweezijdigBeeldEnGeluid : Bool := true
  /-- Hij kan "rechtstreeks … kennisnemen van de verhandelingen ter vergadering". -/
  volgt : Bool := true
  /-- Hij kan "rechtstreeks … deelnemen aan de beraadslaging". -/
  beraadslaagt : Bool := true
  deriving DecidableEq, Repr

/-- Art. 2:38 lid 7, 2:117a lid 2, 2:117aa lid 4, 2:227a lid 2 en 5:127 lid 8: het middel voldoet, met alle vijf de eisen. Wie geen stem heeft, zoals een certificaathouder (art. 2:117a lid 4, 2:117aa lid 6 en
2:227a lid 4) of een bestuurder die geen lid is, hoeft er niet mee te kunnen stemmen (lezing). -/
@[artikel "2:38" 7, artikel "2:117a" 2, artikel "2:117a" 4, artikel "2:117aa" 4, artikel "2:117aa" 6, artikel "2:227a" 2, artikel "2:227a" 4, artikel "5:127" 8]
def Vergadermiddel.voldoet (m : Vergadermiddel) (metStemrecht : Bool) : Bool :=
  m.identificeert && (m.stemt || !metStemrecht) && m.tweezijdigBeeldEnGeluid && m.volgt && m.beraadslaagt

/-- **Een livestream met stemknop is sinds 2027 niet meer genoeg: wie op afstand meedoet, moet kunnen meepraten, met beeld en geluid.** Alleen de stemknop kan ontbreken, en alleen voor wie geen stem heeft. -/
theorem Vergadermiddel.voldoet_alleenMetAlles (m : Vergadermiddel) :
    (m.voldoet true = true ↔ m = {}) ∧ (m.voldoet false = true ↔ { m with stemt := true } = ({} : Vergadermiddel)) := by
  rcases m with ⟨_ | _, _ | _, _ | _, _ | _, _ | _⟩ <;> decide

/-- Het bestuur van een nv of bv wil in een noodgeval een vergadering die alleen digitaal is (art. 2:117a lid 5, 2:117aa lid 7 en 2:227a lid 5). De wet geeft dit niet aan de vereniging, de
coöperatie en de vereniging van eigenaars. -/
@[artikel "2:117a" 5, artikel "2:117aa" 7, artikel "2:227a" 5]
structure Noodvergadering where
  /-- "Kan het bestuur bepalen": het bestuur besloot dit. -/
  doorBestuur : Bool := true
  /-- Er doet zich "een uitzonderlijke omstandigheid" voor. -/
  uitzonderlijk : Bool
  /-- Daardoor komt "de continuïteit van de besluitvorming door de algemene vergadering … ernstig in gevaar". -/
  continuiteitInGevaar : Bool := false
  /-- Daardoor komt "de veiligheid en gezondheid van de vergadergerechtigden ernstig in gevaar". -/
  veiligheidEnGezondheidInGevaar : Bool := false
  /-- "Dit wordt bij de oproeping … vermeld." -/
  inOproeping : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2:117a lid 5, 2:117aa lid 7 en 2:227a lid 5: het bestuur kan zonder regel in de statuten digitaal laten vergaderen. Een van de twee gevaren is genoeg. Lezing: staat het niet in de oproeping, dan kan het niet. -/
@[artikel "2:117a" 5, artikel "2:117aa" 7, artikel "2:227a" 5]
def Noodvergadering.geldt (v : Noodvergadering) : Bool :=
  v.doorBestuur && v.uitzonderlijk && (v.continuiteitInGevaar || v.veiligheidEnGezondheidInGevaar) && v.inOproeping

/-- **Bij een epidemie kan het bestuur de zaal dichthouden, bij een treinstaking die niemand echt hindert niet**, en niet zonder het in de oproeping te zetten. -/
theorem Noodvergadering.epidemie : let e : Noodvergadering := { uitzonderlijk := true, veiligheidEnGezondheidInGevaar := true, inOproeping := true }
    e.geldt = true ∧ ({ e with veiligheidEnGezondheidInGevaar := false, continuiteitInGevaar := true } : Noodvergadering).geldt = true ∧ ({ e with veiligheidEnGezondheidInGevaar := false } : Noodvergadering).geldt = false ∧
    ({ e with uitzonderlijk := false } : Noodvergadering).geldt = false ∧ ({ e with inOproeping := false } : Noodvergadering).geldt = false ∧ ({ e with doorBestuur := false } : Noodvergadering).geldt = false := by decide

end Wetgeving.BurgerlijkWetboek
