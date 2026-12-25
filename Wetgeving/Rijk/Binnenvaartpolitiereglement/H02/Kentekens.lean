import Basis.Verwijzing
import Wetgeving.Rijk.Binnenvaartpolitiereglement.H01.Begrippen

/-!
# Binnenvaartpolitiereglement, hoofdstuk 2 en bijlage 1: kentekens

Bron en keuzes: zie `H01/Begrippen`. Art. 2.03–2.05 zijn "niet overgenomen".
-/

namespace Wetgeving.Binnenvaartpolitiereglement

/-! ## Bijlage 1: landenletters -/

/-- Bijlage 1: de landen met een eigen letter of lettercombinatie. -/
inductive Land where
  | oostenrijk | belgie | bulgarije | witRusland | zwitserland | tsjechie | duitsland
  | frankrijk | finland | kroatie | hongarije | italie | luxemburg | moldavie | nederland
  | noorwegen | portugal | polen | roemenie | rusland | zweden | slowakije | oekraine
  | servieEnMontenegro
  deriving DecidableEq, Repr

/-- Alle landen van bijlage 1. -/
def Land.alle : List Land :=
  [.oostenrijk, .belgie, .bulgarije, .witRusland, .zwitserland, .tsjechie, .duitsland, .frankrijk,
   .finland, .kroatie, .hongarije, .italie, .luxemburg, .moldavie, .nederland, .noorwegen,
   .portugal, .polen, .roemenie, .rusland, .zweden, .slowakije, .oekraine, .servieEnMontenegro]

/-- Bijlage 1: de letter of lettercombinatie. -/
def bijlage1_letters : Land → String
  | .oostenrijk => "A" | .belgie => "B" | .bulgarije => "BG" | .witRusland => "BY"
  | .zwitserland => "CH" | .tsjechie => "CZ" | .duitsland => "D" | .frankrijk => "F"
  | .finland => "FI" | .kroatie => "HR" | .hongarije => "HU" | .italie => "I"
  | .luxemburg => "L" | .moldavie => "MD" | .nederland => "N" | .noorwegen => "NO"
  | .portugal => "P" | .polen => "PL" | .roemenie => "R" | .rusland => "RUS"
  | .zweden => "SE" | .slowakije => "SK" | .oekraine => "UA" | .servieEnMontenegro => "YU"

/-- Geen twee landen delen een lettercombinatie. -/
theorem bijlage1_uniek :
    (Land.alle.map bijlage1_letters).eraseDups.length = Land.alle.length := by decide

/-- Nederland heeft de letter N. -/
theorem bijlage1_nederland : bijlage1_letters .nederland = "N" := rfl

/-- Bevinding: bijlage 1 noemt nog "Servië en Montenegro" (YU), een staat die sinds 2006 niet
meer bestaat. Servië en Montenegro afzonderlijk staan er niet in. -/
theorem bijlage1_servieEnMontenegro : bijlage1_letters .servieEnMontenegro = "YU" := rfl

/-! ## Art. 2.01: kentekens van grote schepen -/

/-- De kentekens die een schip draagt. -/
structure Kentekens where
  /-- Naam (eventueel een kenspreuk) of naam of afkorting van de instelling, eventueel met
  nummer. -/
  naamAanBeideZijden : Bool
  /-- Lid 1 onder a: ook van achteren zichtbaar (niet nodig bij een duwbak). -/
  naamVanAchterenZichtbaar : Bool
  /-- Lid 1 onder b: thuishaven met landenletters van bijlage 1, aan beide zijden of achter. -/
  thuishavenEnLand : Option Land
  /-- Lid 2: lichte kleur op donkere grond of omgekeerd, leesbaar en onuitwisbaar, Latijnse
  letters en Arabische cijfers, in goede verhouding. -/
  contrastLeesbaarOnuitwisbaar : Bool
  /-- Lid 2: letterhoogte van de naam in cm. -/
  hoogteNaamCm : Nat
  /-- Lid 2: letterhoogte van de overige aanduidingen in cm. -/
  hoogteOverigCm : Nat
  /-- Art. 2.02 lid 1 onder b: naam en woonplaats van de eigenaar op een in het oog vallende
  plaats. -/
  eigenaarVermeld : Bool := false
  /-- Art. 2.02 lid 2: voor een bijboot, een kenteken waaruit de eigenaar blijkt. -/
  eigenaarHerleidbaar : Bool := false
  deriving DecidableEq, Repr

/-- Art. 2.01: een groot schip mag deelnemen aan de scheepvaart. -/
@[artikel "2.01"]
def art2_01_voldoet (v : Vaartuig) (k : Kentekens) : Bool :=
  k.naamAanBeideZijden && (art1_01_A10_duwbak v || k.naamVanAchterenZichtbaar) &&
    k.thuishavenEnLand.isSome && k.contrastLeesbaarOnuitwisbaar &&
    decide (20 ≤ k.hoogteNaamCm) && decide (15 ≤ k.hoogteOverigCm)

/-! ## Art. 2.02: kentekens van kleine schepen -/

/-- Art. 2.02 lid 3: geen kentekenplicht van lid 1 voor een snelle motorboot met het
registratieteken van art. 8.02, een door spierkracht voortbewogen schip en een zeilschip korter
dan 7 m. -/
@[artikel "2.02" 3]
def art2_02_lid3_vrijgesteld (v : Vaartuig) (registratieteken : Bool) : Bool :=
  (art1_01_A17_snelleMotorboot v && registratieteken) || spierkrachtschip v ||
    (art1_01_A15_zeilschip v && decide (v.lengte < 700))

/-- Art. 2.02 lid 1 en 2: een klein schip mag deelnemen aan de scheepvaart. -/
@[artikel "2.02"]
def art2_02_voldoet (v : Vaartuig) (k : Kentekens) (bijboot registratieteken : Bool) : Bool :=
  art2_02_lid3_vrijgesteld v registratieteken ||
    (if bijboot then k.eigenaarHerleidbaar
     else k.naamAanBeideZijden && k.contrastLeesbaarOnuitwisbaar && k.eigenaarVermeld)

/-- Art. 2.01 en 2.02: de kentekenplicht van een schip. -/
@[artikel "2.01", artikel "2.02"]
def art2_kentekensInOrde (v : Vaartuig) (k : Kentekens) (bijboot registratieteken : Bool) :
    Bool :=
  if art1_01_A3_grootSchip v then art2_01_voldoet v k
  else art2_02_voldoet v k bijboot registratieteken

/-- **Een klein schip zonder naam mag alleen varen met spierkracht, of als zeilschip korter dan 7 m**, zolang het geen bijboot is en geen
registratieteken heeft. Een kano heeft dus geen kentekens nodig. -/
theorem art2_02_zonderNaam (v : Vaartuig) (k : Kentekens) (hv : art1_01_A3_grootSchip v = false)
    (hk : k.naamAanBeideZijden = false) : art2_kentekensInOrde v k false false =
      (spierkrachtschip v || (art1_01_A15_zeilschip v && decide (v.lengte < 700))) := by
  simp [art2_kentekensInOrde, hv, art2_02_voldoet, art2_02_lid3_vrijgesteld, hk]

/-- Bevinding: een kleine motorboot die niet snel is (geen snelle motorboot) valt nooit onder
de vrijstelling van lid 3, hoe klein hij ook is: een opblaasbootje van 2,5 m met een
buitenboordmotortje moet naam én naam en woonplaats van de eigenaar dragen. -/
example : art2_02_lid3_vrijgesteld
    { lengte := 250, voortbeweging := .motor, maximumSnelheid := kmPerUur 8 } false = false :=
  rfl

end Wetgeving.Binnenvaartpolitiereglement
