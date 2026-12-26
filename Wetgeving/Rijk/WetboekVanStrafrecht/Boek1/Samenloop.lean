import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Maatregelen
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Strafuitsluiting

/-!
# Wetboek van Strafrecht, Boek 1, titel VI: samenloop (art. 55–63)

Bron: BWBR0001854, toestand 17 december 2026.
<https://wetten.overheid.nl/BWBR0001854/2026-12-17>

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

/-- "Niet hoger dan het totaal van de hoogste straffen …, en niet meer dan de helft boven het hoogste maximum", in dagen. Tot 1 juli 2026 was
het een derde; zie `SamenloopTot2026.lean`. -/
@[artikel "57" 2]
def cumulatie (l : List Nat) : Nat := min l.sum (metHelft (hoogste l))

/-- Art. 57: meer misdrijven met gelijksoortige hoofdstraffen: één gevangenisstraf. Art. 10 lid 3 en 4 leggen de grens op
dertig jaar. -/
@[artikel "57" 1, artikel "57" 2]
def art57_gevangenisstraf (maxima : List Nat) : Nat := min (cumulatie maxima) (art10_maximum (some .samenloopMisdrijven))

/-- Art. 57 voor hechtenis: hoogstens een jaar en vier maanden (art. 18 lid 2 en 3), want art. 18 lid 3 zegt "in geen geval". -/
@[artikel "57" 1, artikel "57" 2]
def art57_hechtenis (maxima : List Nat) : Nat := min (cumulatie maxima) (maand (art18_maximumMaanden true))

/-- Art. 57 lid 2 voor geldboeten: gewoon opgeteld. De grens van de helft geldt alleen voor gevangenisstraf en hechtenis. -/
@[artikel "57" 2]
def art57_geldboete (maxima : List Nat) : Nat := maxima.sum

/-- **Een derde feit van dezelfde zwaarte voegt niets toe.** Bij twee feiten van negen jaar is het maximum dertien en een
half jaar, en bij tien van zulke feiten ook. Alleen geldboeten blijven oplopen. -/
theorem art57_verzadigd : art57_gevangenisstraf [jaar 9, jaar 9] = jaar 13 + maand 6 ∧
    art57_gevangenisstraf (List.replicate 10 (jaar 9)) = jaar 13 + maand 6 ∧
    art57_geldboete (List.replicate 10 103000) = 1030000 := by decide

/-- Bij samenloop komt er nooit meer dan de helft bij. -/
theorem art57_grens (l : List Nat) : art57_gevangenisstraf l ≤ metHelft (hoogste l) := by
  simp only [art57_gevangenisstraf, cumulatie]
  omega

/-- **Bij hechtenis van een jaar haalt de rechter de helft niet.** Art. 57 laat achttien maanden toe, maar art. 18 lid 3 stopt "in geen geval"
later dan bij een jaar en vier maanden: precies de derde die art. 57 vroeger toestond. Art. 18 is niet mee veranderd. -/
theorem art57_hechtenisAfgetopt : cumulatie [maand 12, maand 12] = maand 18 ∧ art57_hechtenis [maand 12, maand 12] = maand 16 ∧
    maand 16 = metDerde (maand 12) := by decide

/-- Een lichter feit van minder dan de helft van het hoogste maximum telt nog volledig mee. -/
example : art57_gevangenisstraf [jaar 9, jaar 1] = jaar 10 := by decide

/-- Art. 58: ongelijksoortige hoofdstraffen, zoals gevangenisstraf voor het ene en hechtenis voor het andere misdrijf. Elk kan
worden opgelegd, als zij samen de langste niet met meer dan de helft overtreffen. `opgelegd` zijn de duren die de rechter
wil opleggen, `maxima` de langste duur per soort. -/
@[artikel "58", artikel "61" 4]
def art58_toegestaan (gevangenisstraf hechtenis : Nat) (maxGevangenisstraf maxHechtenis : Nat) : Bool :=
  decide (gevangenisstraf ≤ maxGevangenisstraf) && decide (hechtenis ≤ maxHechtenis) &&
    decide (gevangenisstraf + hechtenis ≤ metHelft (max maxGevangenisstraf maxHechtenis))

/-- Art. 59: wat naast levenslang nog kan. Van de verbeurdverklaring alleen die van voorwerpen die al in beslag zijn
genomen. -/
@[artikel "59"]
def art59_naastLevenslang (s : Straf) (reedsInBeslag : Bool := false) : Bool :=
  match s with
  | .hoofd _ => false
  | .bijkomend .ontzettingVanRechten | .bijkomend .openbaarmakingUitspraak => true
  | .bijkomend .verbeurdverklaring => reedsInBeslag

/-! ## Art. 60: bijkomende straffen en vervangende hechtenis -/

/-- Een vrijheidsstraf in dagen; 0 voor een andere straf. -/
def OpgelegdeStraf.vrijheidsdagen : OpgelegdeStraf → Nat
  | .gevangenisstraf d | .hechtenis d => d
  | _ => 0

/-- Art. 60 onder a: ontzetting van dezelfde rechten wordt bij samenloop één straf "met inachtneming van het bepaalde in artikel 31". Bij meer
hoofdstraffen (art. 58) zegt art. 31 niet welke telt. Interpretatiekeuze: de vrijheidsstraffen samen, zoals art. 60 tot 1 juli 2026 zelf bepaalde
("de opgelegde hoofdstraf of hoofdstraffen"); de andere lezing neemt alleen de langste. -/
@[artikel "60"]
def art60_ontzetting (hoofdstraffen : List OpgelegdeStraf) : Option Ontzettingsduur :=
  if hoofdstraffen.contains .levenslang then art31_lid1_duur (some .levenslang)
  else match (hoofdstraffen.map (·.vrijheidsdagen)).sum with
    | 0 => art31_lid1_duur hoofdstraffen.head?
    | d => art31_lid1_duur (some (.gevangenisstraf d))

/-- Art. 60 onder b: ontzetting van verschillende rechten, en verbeurdverklaring, worden per misdrijf opgelegd. -/
@[artikel "60"]
def art60_perMisdrijf (s : BijkomendeStraf) (zelfdeRechten : Bool) : Bool :=
  match s with
  | .ontzettingVanRechten => !zelfdeRechten
  | .verbeurdverklaring => true
  | .openbaarmakingUitspraak => false

/-- Bij een enkele hoofdstraf, welke ook, valt de duur van art. 60 samen met die van art. 31. -/
theorem art60_alsArt31 (s : OpgelegdeStraf) : art60_ontzetting [s] = art31_lid1_duur (some s) := by
  cases s with
  | gevangenisstraf d => cases d <;> simp [art60_ontzetting, OpgelegdeStraf.vrijheidsdagen, art31_lid1_duur]
  | hechtenis d => cases d <;> simp [art60_ontzetting, OpgelegdeStraf.vrijheidsdagen, art31_lid1_duur]
  | _ => simp [art60_ontzetting, OpgelegdeStraf.vrijheidsdagen, art31_lid1_duur]

/-- Vier jaar gevangenisstraf en een jaar hechtenis: de ontzetting duurt zeven tot tien jaar. -/
example : art60_ontzetting [.gevangenisstraf (jaar 4), .hechtenis (jaar 1)] = some (.tussen (jaar 7) (jaar 10)) := by decide

/-- Art. 60 onder c en 62 lid 2: alle vervangende vrijheidsstraffen samen: hoogstens een jaar (art. 24c lid 3). Onder c telt die bij
verbeurdverklaring en bij de schadevergoedingsmaatregel (art. 36f) samen. -/
@[artikel "60", artikel "62" 2]
def vervangendTotaal (duren : List Nat) : Nat := min duren.sum (jaar 1)

/-- **Art. 60 noemt een straf die niet meer bestaat.** Onder c begrenst het "de vervangende vrijheidsstraffen" bij de
schadevergoedingsmaatregel. Sinds art. 36f lid 5 heet dat gijzeling, en de grens van een jaar geldt daar per maatregel. De wetgever nam de fout
op 1 juli 2026 over uit het vervallen art. 60a. Letterlijk gelezen kunnen twee maatregelen van € 9.000 samen twee jaar gijzeling geven; hier telt
gijzeling als vervangende vrijheidsstraf. -/
theorem art60_onderC_gijzeling :
    [art36f_lid5_gijzeling 9000, art36f_lid5_gijzeling 9000].sum = jaar 2 ∧
    vervangendTotaal [art36f_lid5_gijzeling 9000, art36f_lid5_gijzeling 9000] = jaar 1 := by decide

/-! ## Art. 62 en 63: overtredingen en eerdere straffen -/

/-- Art. 62 lid 1: voor elke overtreding een eigen straf, zonder vermindering. `misdrijven` en `overtredingen` zijn de maxima
in dagen; de uitkomst is wat er samen kan worden opgelegd. -/
@[artikel "62" 1]
def art62_totaal (misdrijven overtredingen : List Nat) : Nat := art57_gevangenisstraf misdrijven + overtredingen.sum

/-- **Veel overtredingen kunnen langer duren dan veel misdrijven.** Zes overtredingen van zes maanden geven samen drie jaar;
zes misdrijven van zes maanden hoogstens negen maanden. Bij overtredingen ontbreekt een plafond. -/
theorem art62_geenPlafond :
    art62_totaal [] (List.replicate 6 (maand 6)) = jaar 3 ∧
    art62_totaal (List.replicate 6 (maand 6)) [] = maand 9 := by decide

/-- Een eerdere veroordeling (art. 63). -/
@[artikel "63" 1, artikel "63" 2]
structure EerdereVeroordeling where
  /-- De opgelegde gevangenisstraf in dagen. -/
  opgelegd : Nat
  onherroepelijk : Bool := true
  /-- Het nieuwe feit is vóór deze strafoplegging gepleegd. -/
  feitErvoor : Bool := true
  deriving DecidableEq, Repr

/-- Art. 63 lid 1 en 2: de straf waarmee de rechter rekening houdt. Alleen een onherroepelijke veroordeling van na het feit telt, en van meer
veroordelingen alleen die met de hoogste straf. -/
@[artikel "63" 1, artikel "63" 2]
def art63_meetellend (eerder : List EerdereVeroordeling) : Nat :=
  hoogste ((eerder.filter fun v => v.onherroepelijk && v.feitErvoor).map (·.opgelegd))

/-- Art. 63 lid 1: de rechter doet alsof het nieuwe feit en dat van de meetellende veroordeling tegelijk werden berecht: het maximum van
samenloop, min wat al is opgelegd. `maxima`: van het nieuwe feit en van de feiten van die veroordeling. -/
@[artikel "63" 1]
def art63_resterend (maxima : List Nat) (eerder : List EerdereVeroordeling) : Nat :=
  art57_gevangenisstraf maxima - art63_meetellend eerder

/-- Art. 63 lid 3: hoeveel de rechter gemotiveerd extra kan opleggen: een derde van het maximum op het nieuwe feit, als daar twaalf jaar of meer
op staat. `nieuwGegeven`: officier en rechter kenden tijdens onderzoek en vervolging een gegeven niet dat, was het bekend geweest, ernstig deed
vermoeden dat er vrijheidsstraf was gevolgd. -/
@[artikel "63" 3]
def art63_lid3_aanvullend (straf : Strafbedreiging) (nieuwGegeven : Bool) : Nat :=
  if nieuwGegeven && straf.jarenOfMeer 12 then (straf.gevangenisstraf.map (·.maximum)).getD 0 / 3 else 0

/-- Art. 63: de langste gevangenisstraf voor het later berechte feit. -/
@[artikel "63" 1, artikel "63" 2, artikel "63" 3]
def art63_maximum (straf : Strafbedreiging) (overigeMaxima : List Nat) (eerder : List EerdereVeroordeling) (nieuwGegeven : Bool) : Nat :=
  art63_resterend ((straf.gevangenisstraf.map (·.maximum)).getD 0 :: overigeMaxima) eerder + art63_lid3_aanvullend straf nieuwGegeven

/-- **Een moord die pas na dertig jaar cel aan het licht komt, kan nu nog bestraft worden.** Lid 1 laat na een eerdere straf van dertig jaar geen
dag over. Lid 3 geeft sinds 1 juli 2026 ruimte voor tien jaar extra, maar alleen als het bewijs eerder echt onbekend was. -/
theorem art63_lid3_coldcase (overig : List Nat) (nieuw : Bool) :
    art63_maximum levenslangOfBoete overig [{ opgelegd := jaar 30 }] nieuw = if nieuw then jaar 10 else 0 := by
  have h : art63_resterend (jaar 30 :: overig) [{ opgelegd := jaar 30 }] = 0 := by
    have : art63_meetellend [{ opgelegd := jaar 30 }] = jaar 30 := by decide
    simp only [art63_resterend, this, art57_gevangenisstraf, art10_maximum, Option.isSome_some, ite_true, art10_lid4_maximum]
    omega
  have hm : (levenslangOfBoete.gevangenisstraf.map (·.maximum)).getD 0 = jaar 30 := by decide
  cases nieuw <;> simp only [art63_maximum, hm, h] <;> decide

/-- **Wie vaker is veroordeeld, krijgt sinds 1 juli 2026 minder korting.** Straffen van zes en vier jaar tellen niet samen als tien, maar als
zes (lid 2). Een veroordeling waartegen nog hoger beroep loopt, telt niet mee (lid 1). -/
theorem art63_lid2_alleenHoogste :
    art63_meetellend [{ opgelegd := jaar 6 }, { opgelegd := jaar 4 }] = jaar 6 ∧
    art63_meetellend [{ opgelegd := jaar 6, onherroepelijk := false }, { opgelegd := jaar 4 }] = jaar 4 := by decide

/-- Was het maximum al bereikt, dan is er op grond van lid 1 geen gevangenisstraf meer mogelijk. -/
example : art63_resterend [jaar 9, jaar 9] [{ opgelegd := jaar 13 + maand 6 }] = 0 := by decide

end Wetgeving.WetboekVanStrafrecht
