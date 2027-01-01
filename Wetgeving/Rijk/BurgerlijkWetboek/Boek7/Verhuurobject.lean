import Wetgeving.Rijk.BurgerlijkWetboek.Boek3.Zaken

/-!
# Burgerlijk Wetboek Boek 7: woonruimte, zelfstandige woning en bedrijfsruimte (art. 7:233, 7:234 en 7:290)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

`Verhuurobject` is de hoofdzaak. Wat haar volgt, staat elders: de aanhorigheden van woonruimte (art. 7:233, slot) in `Woonruimte.lean`, en de aanhorigheden, de grond en de afhankelijke woning bij bedrijfsruimte (art. 7:290 lid 3) als `Meeverhuurd` in `HuurBedrijfsruimte.lean`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Een woning, met wat art. 7:234 erover vraagt. -/
@[artikel "7:234"]
structure Woning where
  eigenToegang : Bool
  /-- Wezenlijke voorzieningen, zoals keuken en toilet, liggen buiten de woning. -/
  voorzieningenBuiten : Bool
  deriving DecidableEq, Repr

/-- Art. 7:234: een zelfstandige woning heeft "een eigen toegang" en de bewoner is niet afhankelijk "van wezenlijke voorzieningen buiten de woning". -/
@[artikel "7:234"]
def Woning.zelfstandig (w : Woning) : Bool := w.eigenToegang && !w.voorzieningenBuiten

/-- Waarvoor de verhuurde ruimte volgens de overeenkomst is bestemd (art. 7:233 en 7:290 lid 2). -/
@[artikel "7:233", artikel "7:290" 2]
inductive Bestemming where
  | wonen (w : Woning)
  /-- Art. 7:290 lid 2 onder a. -/
  | kleinhandel | restaurantOfCafe | afhaalOfBesteldienst | ambacht
  /-- Onder b. -/
  | hotel
  /-- Onder c. -/
  | kampeerbedrijf
  /-- Bijvoorbeeld een kantoor, praktijk of opslag. -/
  | anders
  deriving DecidableEq, Repr

/-- Wat er wordt verhuurd. -/
@[artikel "7:233", artikel "7:290" 2]
inductive Verhuurobject where
  /-- Een zaak. `lokaal`: er is "een voor het publiek toegankelijk lokaal voor rechtstreekse levering van roerende zaken of voor dienstverlening". -/
  | zaak (o : Object) (b : Bestemming) (lokaal : Bool)
  | woonwagen | standplaats | ligplaats
  deriving DecidableEq, Repr

/-- Art. 7:233: woonruimte: een gebouwde onroerende zaak die als woning is verhuurd, zelfstandig of niet, of een woonwagen, standplaats of ligplaats. -/
@[artikel "7:233"]
def Verhuurobject.woonruimte : Verhuurobject → Bool
  | .zaak o (.wonen _) _ => art3_3_onroerend o && o.gebouwOfWerk
  | .zaak .. => false
  | _ => true

/-- Art. 7:290 lid 2: bedrijfsruimte. Bij winkel, café, afhaal en ambacht hoort een publiek lokaal; een kampeerterrein hoeft niet bebouwd te zijn. -/
@[artikel "7:290" 2]
def Verhuurobject.bedrijfsruimte : Verhuurobject → Bool
  | .zaak o b lokaal => art3_3_onroerend o && match b with
    | .kleinhandel | .restaurantOfCafe | .afhaalOfBesteldienst | .ambacht => o.gebouwOfWerk && lokaal
    | .hotel => o.gebouwOfWerk
    | .kampeerbedrijf => true
    | .wonen _ | .anders => false
  | _ => false

/-- **Een studentenkamer is woonruimte, maar geen zelfstandige woning.** -/
theorem art7_234_studentenkamer : let kamer : Woning := ⟨false, true⟩
    kamer.zelfstandig = false ∧ (Verhuurobject.zaak voorbeeldWoning (.wonen kamer) false).woonruimte = true ∧ (Woning.mk true false).zelfstandig = true ∧
    (Woning.mk true true).zelfstandig = false := by decide

/-- **Een winkel is bedrijfsruimte, een kantoor en een webwinkel zonder toonbank niet.** Een camping is het ook zonder gebouw, een marktkraam die niet vast staat nooit. -/
theorem art7_290_winkel : (Verhuurobject.zaak voorbeeldWoning .kleinhandel true).bedrijfsruimte = true ∧
    (Verhuurobject.zaak voorbeeldWoning .kleinhandel false).bedrijfsruimte = false ∧ (Verhuurobject.zaak voorbeeldWoning .anders true).bedrijfsruimte = false ∧
    (Verhuurobject.zaak voorbeeldPerceel .kampeerbedrijf false).bedrijfsruimte = true ∧ (Verhuurobject.zaak voorbeeldPerceel .hotel false).bedrijfsruimte = false ∧
    (Verhuurobject.zaak voorbeeldKraam .kleinhandel true).bedrijfsruimte = false := by decide

/-- **Een hoofdzaak is nooit woonruimte van art. 7:233 en bedrijfsruimte van art. 7:290 lid 2 tegelijk.** De bestemming in de overeenkomst beslist. De afhankelijke woning van lid 3 is geen hoofdzaak: zij volgt de winkel (`art7_290_winkelwoning`). -/
theorem woonruimte_geenBedrijfsruimte (v : Verhuurobject) (h : v.woonruimte = true) : v.bedrijfsruimte = false := by
  cases v with
  | zaak o b l => cases b <;> simp_all [Verhuurobject.woonruimte, Verhuurobject.bedrijfsruimte]
  | _ => rfl

end Wetgeving.BurgerlijkWetboek
