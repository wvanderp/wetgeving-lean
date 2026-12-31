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
  /-- Art. 2.02 lid 1 onder a: de naam staat aan de buitenzijde, op ten minste één plaats. -/
  naamAanBuitenzijde : Bool := naamAanBeideZijden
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
     else k.naamAanBuitenzijde && k.contrastLeesbaarOnuitwisbaar && k.eigenaarVermeld)

/-- Art. 2.01 en 2.02: de kentekenplicht van een schip. -/
@[artikel "2.01", artikel "2.02"]
def art2_kentekensInOrde (v : Vaartuig) (k : Kentekens) (bijboot registratieteken : Bool) :
    Bool :=
  if art1_01_A3_grootSchip v then art2_01_voldoet v k
  else art2_02_voldoet v k bijboot registratieteken

/-- **Een klein schip zonder naam mag alleen varen met spierkracht, of als zeilschip korter dan 7 m**, zolang het geen bijboot is en geen
registratieteken heeft. Een kano heeft dus geen kentekens nodig. -/
theorem art2_02_zonderNaam (v : Vaartuig) (k : Kentekens) (hv : art1_01_A3_grootSchip v = false)
    (hk : k.naamAanBuitenzijde = false) : art2_kentekensInOrde v k false false =
      (spierkrachtschip v || (art1_01_A15_zeilschip v && decide (v.lengte < 700))) := by
  simp [art2_kentekensInOrde, hv, art2_02_voldoet, art2_02_lid3_vrijgesteld, hk]

/-- **Bij een klein schip is de naam op één plaats genoeg**, bijvoorbeeld op de spiegel; een groot schip draagt hem aan beide zijden en achter (2.01 lid 1 onder a). Wel moet op
een klein schip staan wie de eigenaar is. -/
theorem art2_01_02_naamOpEenPlaats :
    let k : Kentekens := { naamAanBeideZijden := false, naamAanBuitenzijde := true, naamVanAchterenZichtbaar := true, thuishavenEnLand := some .nederland,
                           contrastLeesbaarOnuitwisbaar := true, hoogteNaamCm := 20, hoogteOverigCm := 15, eigenaarVermeld := true }
    let schip (l : Cm) : Vaartuig := { lengte := l, voortbeweging := .motor }
    art2_kentekensInOrde (schip 1999) k false false = true ∧ art2_kentekensInOrde (schip 2000) k false false = false ∧
      art2_kentekensInOrde (schip 2000) { k with naamAanBeideZijden := true } false false = true ∧
      art2_kentekensInOrde (schip 1999) { k with eigenaarVermeld := false } false false = false := by decide

/-- Bevinding: een kleine motorboot die niet snel is (geen snelle motorboot) valt nooit onder
de vrijstelling van lid 3, hoe klein hij ook is: een opblaasbootje van 2,5 m met een
buitenboordmotortje moet naam én naam en woonplaats van de eigenaar dragen. -/
example : art2_02_lid3_vrijgesteld
    { lengte := 250, voortbeweging := .motor, maximumSnelheid := kmPerUur 8 } false = false :=
  rfl

/-! ## Art. 2.06: kenteken van schepen op LNG -/

/-- Art. 2.06 lid 2–4 en bijlage 3, schets 64a: het bord "LNG", met de maten in cm. -/
@[artikel "2.06" 2]
structure LngKenteken where
  /-- Rechthoekig, met "LNG" in witte letters op rood en een witte rand, in goede verhouding. -/
  opschriftEnKleuren : Bool
  randBreedte : Cm
  langsteZijde : Cm
  letterhoogte : Cm
  /-- Lid 3: op een geschikte en goed zichtbare plaats. -/
  goedZichtbaar : Bool
  /-- Lid 4: zo nodig verlicht om 's nachts duidelijk zichtbaar te zijn. -/
  snachtsZichtbaar : Bool
  deriving DecidableEq, Repr

/-- Art. 2.06 lid 2–4: het bord voldoet. -/
@[artikel "2.06" 2, artikel "2.06" 3, artikel "2.06" 4]
def art2_06_bordVoldoet (k : LngKenteken) : Bool :=
  k.opschriftEnKleuren && decide (5 ≤ k.randBreedte) && decide (60 ≤ k.langsteZijde) && decide (20 ≤ k.letterhoogte) && k.goedZichtbaar &&
    k.snachtsZichtbaar

/-- Art. 2.06 lid 1: een schip dat LNG als brandstof gebruikt, voert het kenteken. -/
@[artikel "2.06" 1]
def art2_06_nageleefd (v : Vaartuig) (k : Option LngKenteken) : Bool := !v.vaartOpLng || k.any art2_06_bordVoldoet

/-- **Ook een klein schip op LNG voert het bord.** Voor de gewone kentekens (art. 2.02 lid 3) is een snelle motorboot met registratieteken vrijgesteld,
voor het LNG-bord niet. -/
theorem art2_06_ookKlein :
    let boot : Vaartuig := { lengte := 1000, voortbeweging := .motor, maximumSnelheid := kmPerUur 30, vaartOpLng := true }
    art2_02_lid3_vrijgesteld boot true = true ∧ art2_06_nageleefd boot none = false := by decide

/-- De kleinste maten die mogen: een rand van 5 cm, een zijde van 60 cm en letters van 20 cm. Een centimeter minder en het bord voldoet niet. -/
theorem art2_06_maten :
    let k : LngKenteken := ⟨true, 5, 60, 20, true, true⟩
    art2_06_bordVoldoet k = true ∧ art2_06_bordVoldoet { k with randBreedte := 4 } = false ∧
      art2_06_bordVoldoet { k with langsteZijde := 59 } = false ∧ art2_06_bordVoldoet { k with letterhoogte := 19 } = false := by decide

end Wetgeving.Binnenvaartpolitiereglement
