import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H03.Bekendmaking
import Wetgeving.Rijk.AlgemeneWetBestuursrecht.H03.OpenbareVoorbereiding

/-!
# Awb, art. 3:43–3:45: mededeling van besluiten en de rechtsmiddelverwijzing

Bron: BWBR0005537, toestand 2024-01-01_0, geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0005537/2024-02-09>

De bekendmaking zelf (art. 3:40–3:42) staat in `Bekendmaking.lean`.
-/

namespace Wetgeving.Awb

/-! ## Art. 3:43: mededeling -/

/-- Wie bij de voorbereiding betrokken was (art. 3:43 lid 1). -/
@[artikel "3:43" 1]
inductive Art3_43_Betrokkene where
  /-- Iemand die zijn zienswijze naar voren heeft gebracht. -/
  | gafZienswijze
  /-- Een adviseur als bedoeld in art. 3:5. `afgeweken`: het besluit wijkt van het advies af. -/
  | adviseur (afgeweken : Bool)
  | ander
  deriving DecidableEq, Repr

/-- Art. 3:43 lid 1: aan wie mededeling moet worden gedaan. Volgt het besluit het advies, dan is mededeling aan de
adviseur niet verplicht ("in ieder geval" bij afwijking). -/
@[artikel "3:43" 1]
def Art3_43_Betrokkene.krijgtMededeling : Art3_43_Betrokkene → Bool
  | .gafZienswijze => true
  | .adviseur afgeweken => afgeweken
  | .ander => false

/-- Art. 3:43 lid 1 en 2: de mededeling is in orde. Zij komt tegelijk met of zo spoedig mogelijk na de bekendmaking
(`spoedig`, een oordeel) en vermeldt wanneer en hoe die plaatsvond. -/
@[artikel "3:43" 1, artikel "3:43" 2]
def art3_43_mededelingInOrde (bekendgemaakt medegedeeld : Dag) (spoedig vermeldtWanneer vermeldtHoe : Bool) : Bool :=
  decide (bekendgemaakt ≤ medegedeeld) && (medegedeeld == bekendgemaakt || spoedig) && vermeldtWanneer && vermeldtHoe

/-! ## Art. 3:44: na afdeling 3.4 -/

/-- Art. 3:44 lid 1: het besluit en de stukken zijn na afdeling 3.4 ter inzage gelegd, met kennisgeving. -/
@[artikel "3:44" 1, artikel "3:44" 2]
structure Art3_44_Terinzagelegging where
  /-- Onderdeel a: de stukken voldoen aan art. 3:11, overeenkomstig toegepast. -/
  stukken : List Art3_11_Stuk
  dag : Dag
  /-- Onderdeel a: de kennisgeving volgens art. 3:12 lid 1. -/
  kennisgeving : Bekendmakingswet.Kennisgeving
  /-- Onderdeel a: de laatste dag waarop de stukken ter inzage liggen. -/
  totEnMet : Dag
  deriving DecidableEq, Repr

/-- Art. 3:44 lid 1 onder a en lid 2: kennisgeving en terinzagelegging zijn in orde. De stukken liggen er tot de
beroepstermijn is verstreken. Is het besluit niet tot belanghebbenden gericht, dan komt de kennisgeving gelijktijdig met
de bekendmaking (lid 2; hier: op dezelfde dag).

Lid 1 onder a noemt van art. 3:12 alleen lid 1. De kennisgeving hoeft dus niet te vermelden wie zienswijzen kan geven.
-/
@[artikel "3:44" 1, artikel "3:44" 2]
def Art3_44_Terinzagelegging.inOrde (t : Art3_44_Terinzagelegging) (lichaam : Bekendmakingswet.Lichaam)
    (a : Adressering) (bekendgemaakt eindeBeroepstermijn : Dag) : Bool :=
  t.stukken.all (·.inOrde) && Bekendmakingswet.art12_kennisgegeven lichaam t.kennisgeving &&
    decide (t.kennisgeving.plaatsing.datum ≤ t.dag) && decide (eindeBeroepstermijn ≤ t.totEnMet) &&
    match a with
    | .belanghebbenden => true
    | .nietGericht _ => t.kennisgeving.plaatsing.datum == bekendgemaakt

/-- Het aantal personen bij wie toezending achterwege kan blijven: "meer dan 250" (art. 3:44 lid 3 onder d). -/
@[artikel "3:44" 3]
def art3_44_lid3_grens : Nat := 250

/-- Hoe degenen die een zienswijze gaven, hun exemplaar krijgen (art. 3:44 lid 1 onder b en lid 3). -/
@[artikel "3:44" 3]
inductive Art3_44_Wijze where
  /-- Lid 1 onder b: een exemplaar van het besluit aan ieder. -/
  | exemplaarAanIeder
  /-- Lid 3 onder a: de strekking aan ieder. -/
  | strekkingAanIeder
  /-- Lid 3 onder b: een exemplaar aan de eerste vijf ondertekenaars van één geschrift. -/
  | exemplaarAanVijf
  /-- Lid 3 onder c: de strekking aan de eerste vijf ondertekenaars van één geschrift. -/
  | strekkingAanVijf
  /-- Lid 3 onder d: niets. -/
  | achterwege
  deriving DecidableEq, Repr

/-- Art. 3:44 lid 3: welke wijze mag. `omvangGeeftAanleiding` is een oordeel; `ondertekenaars` is het aantal personen
bij hetzelfde geschrift; `aantal` is het totaal aan wie zou moeten worden toegezonden. -/
@[artikel "3:44" 1, artikel "3:44" 3]
def Art3_44_Wijze.toegestaan (omvangGeeftAanleiding : Bool) (ondertekenaars aantal : Nat) : Art3_44_Wijze → Bool
  | .exemplaarAanIeder => true
  | .strekkingAanIeder => omvangGeeftAanleiding
  | .exemplaarAanVijf => decide (5 < ondertekenaars)
  | .strekkingAanVijf => decide (5 < ondertekenaars) && omvangGeeftAanleiding
  | .achterwege => decide (art3_44_lid3_grens < aantal)

/-- Een petitie van zes personen mag met vijf exemplaren worden afgedaan; een van vijf niet. -/
example : Art3_44_Wijze.toegestaan false 6 6 .exemplaarAanVijf = true ∧
    Art3_44_Wijze.toegestaan false 5 5 .exemplaarAanVijf = false := by decide

/-! ## Art. 3:45: de rechtsmiddelverwijzing -/

/-- De vermelding van bezwaar of beroep bij een besluit of een beslissing (art. 3:45 lid 2, 6:23 lid 2 en 8:77 lid 1
onder f). -/
@[artikel "3:45" 2]
structure Rechtsmiddelverwijzing where
  doorWie : Bool
  binnenWelkeTermijn : Bool
  bijWelkOrgaan : Bool
  deriving DecidableEq, Repr

@[artikel "3:45" 2]
def Rechtsmiddelverwijzing.volledig (r : Rechtsmiddelverwijzing) : Bool :=
  r.doorWie && r.binnenWelkeTermijn && r.bijWelkOrgaan

/-- Art. 3:45: staat bezwaar of beroep open, dan staat een volledige verwijzing bij de bekendmaking en bij de
mededeling. `bijMededeling` is `none` als er geen mededeling is gedaan. -/
@[artikel "3:45" 1, artikel "3:45" 2]
def art3_45_voldaan (bezwaarOfBeroepOpen : Bool) (bijBekendmaking : Option Rechtsmiddelverwijzing)
    (bijMededeling : Option (Option Rechtsmiddelverwijzing)) : Bool :=
  !bezwaarOfBeroepOpen ||
    (bijBekendmaking.any (·.volledig) && bijMededeling.all (·.any (·.volledig)))

/-- Zonder open rechtsmiddel is er geen vermeldingsplicht. -/
theorem art3_45_geenRechtsmiddel (b : Option Rechtsmiddelverwijzing) (m : Option (Option Rechtsmiddelverwijzing)) :
    art3_45_voldaan false b m = true := rfl

end Wetgeving.Awb
