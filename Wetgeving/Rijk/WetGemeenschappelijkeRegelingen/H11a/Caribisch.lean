import Basis.VerkeerdeVerwijzing
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Bekendmaking
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Commissies
import Wetgeving.Rijk.WetGemeenschappelijkeRegelingen.H01.Financien

/-!
# Wet gemeenschappelijke regelingen, hoofdstuk XIa (art. 124–135): Bonaire, Sint Eustatius en Saba

Bron: BWBR0003740, toestand van 12 februari 2025.
<https://wetten.overheid.nl/BWBR0003740/2025-02-12>

Wat gelijk is aan de andere hoofdstukken, staat in `H01` met `Hoofdstuk.caribisch`. Hier staat wat alleen in dit hoofdstuk geldt.
-/

namespace Wetgeving.WetGemeenschappelijkeRegelingen

/-! ## Wat van hoofdstuk I geldt (art. 126) -/

/-- Art. 126, aanhef: geldt dit artikel van hoofdstuk I in Caribisch Nederland? "De artikelen 9 tot en met 28 [...] met uitzondering van de artikelen 20, 22, 24, 24a, 25 en 28". -/
@[artikel "126"]
def art126_geldt (artikel : String) : Bool :=
  ["9", "10", "10a", "11", "11a", "12", "13", "14", "14a", "15", "16", "17", "18", "19", "19a", "19b", "21", "23", "26"].contains artikel

/-- **De eigen regels van dit hoofdstuk vullen precies de gaten**, behalve voor commissies: die zijn er niet. -/
theorem art126_gaten : ["20", "22", "24", "24a", "25", "28"].map art126_geldt = [false, false, false, false, false, false] ∧ ["9", "16", "19b", "21", "23", "26"].all art126_geldt = true ∧
    Commissie.bestuurscommissie.bestaatIn .caribisch = false ∧ Hoofdstuk.caribisch.eigenGeschillenregeling = true := by decide

/-- Een leeswijzer uit art. 126 onder d tot en met h: in welk lid van hoofdstuk I de woorden moeten staan die worden vervangen, en in welk lid zij nu staan (`none`: nergens). -/
@[artikel "126"]
structure Leeswijzer where
  onderdeel : Char
  artikel : String
  genoemdLid : Nat
  werkelijkLid : Option Nat
  deriving DecidableEq, Repr

/-- Art. 126 onder d (ontslag), e (geheimhouding), f (bezoldiging van wethouders), g (voordelen) en h (belangen uit de Woo). -/
@[artikel "126"]
def art126_leeswijzers : List Leeswijzer := [⟨'d', "16", 5, some 4⟩, ⟨'e', "16", 6, some 5⟩, ⟨'f', "21", 2, none⟩, ⟨'g', "21", 5, some 4⟩, ⟨'h', "23", 1, some 1⟩]

vereist WetAdministratieveRechtspraakBES art "7" lid 1 voor art126_leeswijzers omdat "onder d: geldt niet bij een ontslagbesluit"
vereist WetOpenbareLichamenBES art "56" lid 5 voor art126_leeswijzers omdat "onder f: vergoedingen van eilandgedeputeerden"

/-- **Vier van de vijf leeswijzers in art. 126 wijzen het verkeerde lid aan.** Art. 16 en 21 zijn vernummerd zonder dat dit artikel is aangepast. -/
@[verkeerdeVerwijzing in "126" onder "d", staat "16" lid 5, bedoeld "16" lid 4,
  verkeerdeVerwijzing in "126" onder "e", staat "16" lid 6, bedoeld "16" lid 5,
  verkeerdeVerwijzing in "126" onder "g", staat "21" lid 5, bedoeld "21" lid 4,
  verkeerdeVerwijzing in "126" onder "f", staat "21" lid 2, bedoeld onbekend]
theorem art126_verkeerd : (art126_leeswijzers.filter fun l => l.werkelijkLid != some l.genoemdLid).map (·.onderdeel) = ['d', 'e', 'f', 'g'] := by decide

/-! ## Verboden handelingen en vergaderen (art. 127 en 128) -/

/-- De onderdelen van art. 16 lid 1 Wet openbare lichamen BES. -/
@[artikel "127" 1, artikel "127" 2]
inductive Eilandverbod where
  /-- a: advocaat, procureur of adviseur in geschillen. -/
  | advocaat
  /-- b: gemachtigde van de wederpartij. -/
  | gemachtigde
  /-- c: voor derden bemiddelen bij een overeenkomst. -/
  | bemiddelen
  /-- d: zelf een overeenkomst aangaan. -/
  | overeenkomst
  deriving DecidableEq, Repr

/-- Art. 127 lid 1 en 2: welke verboden gelden: alle vier voor het bestuur van een samenwerkingslichaam, a en b voor een lid van een gemeenschappelijk orgaan. -/
@[artikel "127" 1, artikel "127" 2]
def Eilandverbod.geldt (x : Eilandverbod) (v : Vorm) : Bool :=
  match v with
  | .openbaarLichaam => true
  | .gemeenschappelijkOrgaan => x == .advocaat || x == .gemachtigde
  | _ => false

vereist WetOpenbareLichamenBES art "16" lid 1 voor Eilandverbod omdat "de verboden handelingen"

/-- Dezelfde tweedeling als in art. 20 lid 1 en 3: wie in een gemeenschappelijk orgaan zit, mag er wel zaken mee doen. -/
theorem eilandverbod_alsArt20 (x : Eilandverbod) : x.geldt .openbaarLichaam = true ∧ (x.geldt .gemeenschappelijkOrgaan = true ↔ x = .advocaat ∨ x = .gemachtigde) ∧ x.geldt .centrum = false ∧
    verbodenVoorLid .gemeenschappelijkOrgaan (.gaatAan .aannemenVanWerk) false = Eilandverbod.overeenkomst.geldt .gemeenschappelijkOrgaan := by cases x <;> decide

/-- Art. 128 lid 1 en 8: welke vergaderregels van de Wet openbare lichamen BES gelden: die van de eilandsraad voor een samenwerkingslichaam (lid 1) en voor een gemeenschappelijk orgaan dat door eilandsraden is
getroffen (lid 7), die van het bestuurscollege voor een orgaan van colleges of gezaghebbers (lid 8). -/
@[artikel "128" 1, artikel "128" 7, artikel "128" 8]
def eilandvergaderregels (v : Vorm) (g : Getroffen) : List Nat :=
  if v == .openbaarLichaam || (v == .gemeenschappelijkOrgaan && (g == .alleenRaden || g == .medeRaden)) then [17, 18, 20, 21, 23, 27, 29, 30, 31, 32, 33, 34, 35]
  else if v == .gemeenschappelijkOrgaan && (g == .alleenColleges || g == .alleenBurgemeesters) then [62, 63, 64, 65, 67, 68, 69, 70, 71, 72] else []

vereist WetOpenbareLichamenBES art "21" voor eilandvergaderregels omdat "de vergaderregels van de eilandsraad"
vereist WetOpenbareLichamenBES art "65" voor eilandvergaderregels omdat "het bestuurscollege vergadert met gesloten deuren"

/-- **Treffen colleges en gezaghebbers samen de regeling, dan zijn er geen vergaderregels**: lid 8 geldt voor colleges "of" gezaghebbers, letterlijk dus niet voor beide. -/
theorem eilandvergaderregels_gat (g : Getroffen) : (eilandvergaderregels .gemeenschappelijkOrgaan g = [] ↔ g = .collegesEnBurgemeesters) ∧ eilandvergaderregels .openbaarLichaam g = [17, 18, 20, 21, 23, 27, 29, 30, 31, 32, 33, 34, 35] ∧
    eilandvergaderregels .gemeenschappelijkOrgaan .alleenColleges = [62, 63, 64, 65, 67, 68, 69, 70, 71, 72] ∧ eilandvergaderregels .gemeenschappelijkOrgaan .medeRaden = eilandvergaderregels .openbaarLichaam g := by cases g <;> decide

/-- Art. 128 lid 3–5: is de vergadering besloten? Zoals in art. 22, maar de voorzitter kan daarna nog beslissen dat zij toch openbaar is. -/
@[artikel "128" 3, artikel "128" 4, artikel "128" 5]
def eilandvergaderingBesloten (aanwezig verzoekers : Nat) (voorzitterNodig bestuurBeslist voorzitterTochOpenbaar : Bool) : Bool := besloten aanwezig verzoekers voorzitterNodig bestuurBeslist && !voorzitterTochOpenbaar

/-- **Op de eilanden heeft de voorzitter het laatste woord vóór openbaarheid.** In Europees Nederland beslist het algemeen bestuur. -/
theorem voorzitter_laatsteWoord (n v : Nat) (w b : Bool) : eilandvergaderingBesloten n v w b true = false ∧ eilandvergaderingBesloten n v w b false = besloten n v w b := by simp [eilandvergaderingBesloten]

/-- Art. 128 lid 2 en 6: vaak genoeg vergaderd, en er is een regeling voor ambtelijke bijstand aan de leden. -/
@[artikel "128" 2, artikel "128" 6]
def eilandbestuurOpOrde (v : Vorm) (ditJaar : Nat) (bijstandGeregeld : Bool) : Bool := vaakGenoegVergaderd v ditJaar && bijstandGeregeld

/-- Beide eisen tellen. -/
theorem eilandbestuur_eisen : [(1, true), (2, true), (2, false)].map (fun (n, b) => eilandbestuurOpOrde .openbaarLichaam n b) = [false, true, false] := by decide

/-! ## Geschillen (art. 129) -/

/-- Art. 129 lid 1: wie volgens de twee zinnen beslist. De eerste zegt de Rijksvertegenwoordiger; de tweede legt het geschil "in eerste en enige aanleg" voor aan het Gemeenschappelijk Hof van Justitie. -/
@[artikel "129" 1]
inductive Eilandbeslechter where
  | rijksvertegenwoordiger | gemeenschappelijkHof
  deriving DecidableEq, Repr

/-- De beslechter per zin van lid 1. -/
@[artikel "129" 1]
def art129_volgensZin : Nat → Option Eilandbeslechter
  | 1 => some .rijksvertegenwoordiger
  | 2 => some .gemeenschappelijkHof
  | _ => none

/-- **Art. 129 wijst voor hetzelfde geschil twee beslissers aan.** Elders geldt alleen de eerste zin. -/
theorem art129_tweeBeslechters : art129_volgensZin 1 ≠ art129_volgensZin 2 ∧ art129_volgensZin 1 = some .rijksvertegenwoordiger ∧ art129_volgensZin 2 = some .gemeenschappelijkHof ∧
    (Geschil.beslechter {} .caribisch) = .toezichtsorgaan .rijksvertegenwoordiger := by decide

/-! ## Bevoegdheden (art. 133) -/

/-- Een regel over bevoegdheden van eilandsbesturen, voor een samenwerkingslichaam (art. 133). -/
@[artikel "133" 1, artikel "133" 2, artikel "133" 3]
structure Eilandregel where
  /-- Lid 1: bij of krachtens deze wet is ervan afgeweken. -/
  afgeweken : Bool := false
  /-- Lid 2: de deelnemers hebben haar bij de regeling beperkt. -/
  beperktInRegeling : Bool := false
  /-- Lid 2: zij geeft een bevoegdheid; alleen die kan de regeling beperken. -/
  geeftBevoegdheid : Bool := true
  /-- Lid 3: een algemene maatregel van bestuur regelt voor deze gevallen iets anders, omdat de regel onevenredig belastend is. -/
  anderBijAmvb : Bool := false
  deriving DecidableEq, Repr

/-- Art. 133 lid 1–3: geldt de regel ook voor het samenwerkingslichaam? -/
@[artikel "133" 1, artikel "133" 2, artikel "133" 3]
def Eilandregel.geldt (r : Eilandregel) : Bool := !r.afgeweken && !(r.beperktInRegeling && r.geeftBevoegdheid) && !r.anderBijAmvb

/-- **De deelnemers kunnen bevoegdheden inperken, maar regels over toezicht niet.** Elke uitzondering telt. -/
theorem eilandregel_elkeEis (a b c : Bool) : (Eilandregel.mk a b true c).geldt = (!a && !b && !c) ∧ (Eilandregel.mk a b false c).geldt = (!a && !c) := by cases a <;> cases b <;> cases c <;> decide

/-! ## De begroting (art. 135 lid 2) -/

/-- Art. 135 lid 2, tweede zin, met art. 18 lid 1 Wet financiën BES: het algemeen bestuur beraadslaagt niet eerder dan twee weken na de openbare kennisgeving, zoals een raad (art. 190 lid 3 Gemeentewet). -/
@[artikel "135" 2]
def eilandbegrotingBehandelen (kennisgeving beraadslaging : Dag) : Bool := Gemeentewet.beraadslagingToegestaan kennisgeving beraadslaging

vereist WetFinancienOpenbareLichamenBES art "18" lid 1 voor eilandbegrotingBehandelen omdat "de termijn van twee weken"

/-- Dertien dagen is te kort, veertien genoeg. -/
theorem eilandbegroting_tweeWeken : [13, 14].map (eilandbegrotingBehandelen 0) = [false, true] := by decide

end Wetgeving.WetGemeenschappelijkeRegelingen
