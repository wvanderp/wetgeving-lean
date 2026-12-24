import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Maatregelen
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Strafuitsluiting

/-!
# Wetboek van Strafrecht, Boek 1, titel VI: samenloop (art. 55–63)

Bron: BWBR0001854, toestand 1 januari 2024, geldend op de peildatum 9 februari 2024.
<https://wetten.overheid.nl/BWBR0001854/2024-02-09>

Welke straf zwaarder is (art. 61) staat in `Boek1/Strafmaat.lean`.
-/

namespace Wetgeving.WetboekVanStrafrecht

/-! ## Art. 55 en 56: één feit of één voortgezette handeling -/

/-- De bepaling met de zwaarste hoofdstraf (art. 61); bij gelijke zwaarte de eerste. -/
def zwaarsteBepaling (soort : Feitsoort) : List Strafbedreiging → Option Strafbedreiging
  | [] => none
  | s :: l => match zwaarsteBepaling soort l with
    | none => some s
    | some t => if zwaarderOfGelijk (s.zwaarste soort) (t.zwaarste soort) then some s else some t

/-- Art. 55: eendaadse samenloop. Is er een bijzondere strafbepaling (lid 2), dan geldt alleen die, ook als zij lichter is.
Anders geldt de zwaarste. -/
@[artikel "55" 1, artikel "55" 2]
def art55_toegepast (soort : Feitsoort) (bepalingen : List Strafbedreiging) (bijzondere : Option Strafbedreiging := none) :
    Option Strafbedreiging :=
  match bijzondere with
  | some b => some b
  | none => zwaarsteBepaling soort bepalingen

/-- Art. 56: voortgezette handeling (lid 1), of vervalsen en daarna zelf gebruiken (lid 2): ook maar één bepaling, de
zwaarste. -/
@[artikel "56" 1, artikel "56" 2]
def art56_toegepast (soort : Feitsoort) (bepalingen : List Strafbedreiging) (voortgezet vervalstEnGebruikt : Bool) :
    Option Strafbedreiging :=
  if voortgezet || vervalstEnGebruikt then zwaarsteBepaling soort bepalingen else none

/-- Een lichtere bijzondere bepaling verdringt de algemene: kinderdoodslag door de moeder (zes jaar) en niet doodslag
(vijfentwintig jaar). -/
example : art55_toegepast .misdrijf [gevangenisOfBoete (jaar 25) .vijfde] (some (gevangenisOfBoete (jaar 6) .vierde)) =
      some (gevangenisOfBoete (jaar 6) .vierde) ∧
    art55_toegepast .misdrijf [gevangenisOfBoete (jaar 6) .vierde, gevangenisOfBoete (jaar 25) .vijfde] =
      some (gevangenisOfBoete (jaar 25) .vijfde) := by decide

/-! ## Art. 57 en 58: meer feiten -/

/-- Het hoogste maximum uit een lijst. -/
def hoogste (l : List Nat) : Nat := l.foldl max 0

/-- "Het totaal van de hoogste straffen …, doch niet meer dan een derde boven het hoogste maximum", in dagen. -/
@[artikel "57" 2]
def cumulatie (l : List Nat) : Nat := min l.sum (metDerde (hoogste l))

/-- Art. 57: meer misdrijven met gelijksoortige hoofdstraffen: één gevangenisstraf. Art. 10 lid 3 en 4 leggen de grens op
dertig jaar. -/
@[artikel "57" 1, artikel "57" 2]
def art57_gevangenisstraf (maxima : List Nat) : Nat := min (cumulatie maxima) (art10_maximum (some .samenloopMisdrijven))

/-- Art. 57 voor hechtenis: hoogstens een jaar en vier maanden (art. 18 lid 2 en 3). -/
@[artikel "57" 1, artikel "57" 2]
def art57_hechtenis (maxima : List Nat) : Nat := min (cumulatie maxima) (maand (art18_maximumMaanden true))

/-- Art. 57 lid 2 voor geldboeten: gewoon opgeteld. De grens van een derde geldt alleen voor gevangenisstraf en hechtenis. -/
@[artikel "57" 2]
def art57_geldboete (maxima : List Nat) : Nat := maxima.sum

/-- **Een derde feit van dezelfde zwaarte voegt niets toe.** Bij twee feiten van negen jaar is het maximum twaalf jaar, en
bij tien van zulke feiten ook. Alleen geldboeten blijven oplopen. -/
theorem art57_verzadigd : art57_gevangenisstraf [jaar 9, jaar 9] = jaar 12 ∧
    art57_gevangenisstraf (List.replicate 10 (jaar 9)) = jaar 12 ∧
    art57_geldboete (List.replicate 10 103000) = 1030000 := by decide

/-- Bij samenloop komt er nooit meer dan een derde bij. -/
theorem art57_grens (l : List Nat) : art57_gevangenisstraf l ≤ metDerde (hoogste l) := by
  simp only [art57_gevangenisstraf, cumulatie]
  omega

/-- Een lichter feit van minder dan een derde van het hoogste maximum telt nog volledig mee. -/
example : art57_gevangenisstraf [jaar 9, jaar 1] = jaar 10 := by decide

/-- Art. 58: ongelijksoortige hoofdstraffen, zoals gevangenisstraf voor het ene en hechtenis voor het andere misdrijf. Elk kan
worden opgelegd, als zij samen de langste niet met meer dan een derde overtreffen. `opgelegd` zijn de duren die de rechter
wil opleggen, `maxima` de langste duur per soort. -/
@[artikel "58", artikel "61" 4]
def art58_toegestaan (gevangenisstraf hechtenis : Nat) (maxGevangenisstraf maxHechtenis : Nat) : Bool :=
  decide (gevangenisstraf ≤ maxGevangenisstraf) && decide (hechtenis ≤ maxHechtenis) &&
    decide (gevangenisstraf + hechtenis ≤ metDerde (max maxGevangenisstraf maxHechtenis))

/-- Art. 59: wat naast levenslang nog kan. Van de verbeurdverklaring alleen die van voorwerpen die al in beslag zijn
genomen. -/
@[artikel "59"]
def art59_naastLevenslang (s : Straf) (reedsInBeslag : Bool := false) : Bool :=
  match s with
  | .hoofd _ => false
  | .bijkomend .ontzettingVanRechten | .bijkomend .openbaarmakingUitspraak => true
  | .bijkomend .verbeurdverklaring => reedsInBeslag

/-! ## Art. 60–60a: bijkomende straffen en vervangende hechtenis -/

/-- Art. 60 onder 1°: ontzetting van dezelfde rechten wordt bij samenloop één straf. De kortste en langste duur in dagen, bij
de totale vrijheidsstraf (0 bij alleen geldboete). -/
@[artikel "60"]
def art60_ontzetting (vrijheidsstraffen : List Nat) : Nat × Nat :=
  (vrijheidsstraffen.sum + jaar 2, vrijheidsstraffen.sum + jaar 5)

/-- Art. 60 onder 2° en 3°: ontzetting van verschillende rechten, en verbeurdverklaring, worden per misdrijf opgelegd. -/
@[artikel "60"]
def art60_perMisdrijf (s : BijkomendeStraf) (zelfdeRechten : Bool) : Bool :=
  match s with
  | .ontzettingVanRechten => !zelfdeRechten
  | .verbeurdverklaring => true
  | .openbaarmakingUitspraak => false

/-- Bij een enkele hoofdstraf valt de duur van art. 60 samen met die van art. 31. -/
theorem art60_alsArt31 (d : Nat) :
    art31_lid1_duur (some (.gevangenisstraf d)) = some (.tussen (art60_ontzetting [d]).1 (art60_ontzetting [d]).2) := by
  simp [art31_lid1_duur, art60_ontzetting]

/-- Art. 60 onder 3° en 62 lid 2: alle vervangende vrijheidsstraffen samen: hoogstens een jaar (art. 24c lid 3). Bij de
schadevergoedingsmaatregel legt art. 60a hetzelfde maximum op. -/
@[artikel "60", artikel "60a", artikel "62" 2]
def vervangendTotaal (duren : List Nat) : Nat := min duren.sum (jaar 1)

/-- **Art. 60a noemt een straf die niet meer bestaat.** Het artikel begrenst "vervangende vrijheidsstraffen" bij de
schadevergoedingsmaatregel. Sinds art. 36f lid 5 heet dat gijzeling, en de grens van een jaar geldt daar per maatregel. Lees
je art. 60a letterlijk, dan kunnen twee maatregelen van € 9.000 samen twee jaar gijzeling geven; hier telt gijzeling als
vervangende vrijheidsstraf. -/
theorem art60a_verschil :
    [art36f_lid5_gijzeling 9000, art36f_lid5_gijzeling 9000].sum = jaar 2 ∧
    vervangendTotaal [art36f_lid5_gijzeling 9000, art36f_lid5_gijzeling 9000] = jaar 1 := by decide

/-! ## Art. 62 en 63: overtredingen en eerdere straffen -/

/-- Art. 62 lid 1: voor elke overtreding een eigen straf, zonder vermindering. `misdrijven` en `overtredingen` zijn de maxima
in dagen; de uitkomst is wat er samen kan worden opgelegd. -/
@[artikel "62" 1]
def art62_totaal (misdrijven overtredingen : List Nat) : Nat := art57_gevangenisstraf misdrijven + overtredingen.sum

/-- **Veel overtredingen kunnen langer duren dan veel misdrijven.** Zes overtredingen van zes maanden geven samen drie jaar;
zes misdrijven van zes maanden hoogstens acht maanden. Bij overtredingen ontbreekt een plafond. -/
theorem art62_geenPlafond :
    art62_totaal [] (List.replicate 6 (maand 6)) = jaar 3 ∧
    art62_totaal (List.replicate 6 (maand 6)) [] = maand 8 := by decide

/-- Art. 63: iemand krijgt straf voor een feit van vóór een eerdere veroordeling. De rechter doet alsof alles tegelijk werd
berecht: het maximum van samenloop, min wat al is opgelegd. -/
@[artikel "63"]
def art63_resterend (maxima : List Nat) (eerderOpgelegd : Nat) : Nat := art57_gevangenisstraf maxima - eerderOpgelegd

/-- Was het maximum al bereikt, dan is er geen gevangenisstraf meer mogelijk. -/
example : art63_resterend [jaar 9, jaar 9] (jaar 12) = 0 := by decide

end Wetgeving.WetboekVanStrafrecht
