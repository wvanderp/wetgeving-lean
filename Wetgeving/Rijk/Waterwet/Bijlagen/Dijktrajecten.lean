import Basis.Verwijzing

/-!
# Waterwet, bijlage II en III: de normen voor dijktrajecten

Bron: BWBR0025458, toestand van 1 januari 2026.
<https://wetten.overheid.nl/BWBR0025458/2026-01-01>

De tabel is met een script uit de officiële XML gehaald, niet overgetypt. Art. 2.2, dat zegt wat de getallen betekenen, is op 1 januari 2024 vervallen; de actuele normen zijn omgevingswaarden op grond van art. 2.15 Omgevingswet. Bijlage III telt nog voor
de subsidie van art. 7.23 en de bijdrage van art. 7.24: de overgang van de oude regels "naar de normen in bijlage III". Elke kans is geschreven als het getal n in 1:n per jaar.
-/

namespace Wetgeving.Waterwet

/-- Waarover de norm van een traject gaat (kolommen van bijlage II en III). -/
@[artikel "7.23" 1]
inductive Normsoort where
  /-- De kans op een overstroming. -/
  | overstroming
  /-- De kans dat de kering faalt en een ander traject zwaarder wordt belast. -/
  | falen
  /-- De kans op een overstroming als het voorliggende traject is doorgebroken. -/
  | voorliggend
  deriving DecidableEq, Repr

/-- Een extra norm in bijlage III. -/
@[artikel "7.23" 1]
inductive ExtraNorm where
  | geen
  /-- Als een maatregel voor meer afvoer of berging de kering zwaarder belast. -/
  | bijMaatregel (n : Nat)
  /-- De kans dat een stormvloedkering niet sluit, per keer. -/
  | nietSluiten (n : Nat)
  deriving DecidableEq, Repr

/-- Eén dijktraject met zijn normen. -/
@[artikel "7.23" 1]
structure Dijktraject where
  nummer : String
  soort : Normsoort
  /-- Bijlage II: de signaleringswaarde. -/
  signalering : Option Nat
  /-- Bijlage III: de ondergrens. -/
  ondergrens : Nat
  extra : ExtraNorm
  deriving DecidableEq, Repr

/-- Bijlage II en III, samengevoegd per traject. -/
@[artikel "7.23" 1]
def dijktrajecten : List Dijktraject :=
  [⟨"1-1", .overstroming, some 1000, 1000, .geen⟩, ⟨"1-2", .overstroming, some 1000, 1000, .geen⟩, ⟨"2-1", .overstroming, some 1000, 300, .geen⟩,
   ⟨"2-2", .overstroming, some 1000, 1000, .geen⟩, ⟨"3-1", .overstroming, some 3000, 3000, .geen⟩, ⟨"3-2", .overstroming, some 1000, 1000, .geen⟩,
   ⟨"4-1", .overstroming, some 300, 300, .geen⟩, ⟨"4-2", .overstroming, some 1000, 300, .geen⟩, ⟨"5-1", .overstroming, some 3000, 1000, .geen⟩,
   ⟨"5-2", .overstroming, some 3000, 3000, .geen⟩, ⟨"6-1", .overstroming, some 3000, 1000, .geen⟩, ⟨"6-2", .overstroming, some 3000, 1000, .geen⟩,
   ⟨"6-3", .overstroming, some 3000, 1000, .geen⟩, ⟨"6-4", .overstroming, some 3000, 1000, .geen⟩, ⟨"6-5", .overstroming, some 3000, 1000, .geen⟩,
   ⟨"6-6", .overstroming, some 3000, 1000, .geen⟩, ⟨"6-7", .overstroming, some 10000, 3000, .geen⟩, ⟨"7-1", .overstroming, some 3000, 1000, .geen⟩,
   ⟨"7-2", .overstroming, some 3000, 1000, .geen⟩, ⟨"8-1", .overstroming, some 30000, 10000, .geen⟩, ⟨"8-2", .overstroming, some 30000, 10000, .geen⟩,
   ⟨"8-3", .overstroming, some 30000, 10000, .geen⟩, ⟨"8-4", .overstroming, some 30000, 10000, .geen⟩, ⟨"8-5", .overstroming, some 3000, 1000, .geen⟩,
   ⟨"8-6", .overstroming, some 3000, 1000, .geen⟩, ⟨"8-7", .overstroming, some 3000, 1000, .geen⟩, ⟨"9-1", .overstroming, some 1000, 300, .geen⟩,
   ⟨"9-2", .overstroming, some 3000, 1000, .geen⟩, ⟨"10-1", .overstroming, some 3000, 1000, .geen⟩, ⟨"10-2", .overstroming, some 3000, 1000, .geen⟩,
   ⟨"10-3", .overstroming, some 10000, 3000, .geen⟩, ⟨"11-1", .overstroming, some 3000, 1000, .geen⟩, ⟨"11-2", .overstroming, some 3000, 1000, .geen⟩,
   ⟨"11-3", .overstroming, some 300, 100, .geen⟩, ⟨"12-1", .overstroming, some 1000, 1000, .geen⟩, ⟨"12-2", .overstroming, some 3000, 1000, .geen⟩,
   ⟨"13-1", .overstroming, some 3000, 1000, .geen⟩, ⟨"13-2", .overstroming, some 3000, 3000, .geen⟩, ⟨"13-3", .overstroming, some 3000, 1000, .geen⟩,
   ⟨"13-4", .overstroming, some 3000, 1000, .geen⟩, ⟨"13-5", .overstroming, some 3000, 1000, .geen⟩, ⟨"13-6", .overstroming, some 3000, 1000, .geen⟩,
   ⟨"13-7", .overstroming, some 3000, 1000, .geen⟩, ⟨"13-8", .overstroming, some 3000, 1000, .geen⟩, ⟨"13-9", .overstroming, some 3000, 1000, .geen⟩,
   ⟨"13a-1", .overstroming, some 300, 100, .geen⟩, ⟨"13b-1", .overstroming, some 300, 100, .geen⟩, ⟨"14-1", .overstroming, some 30000, 10000, .geen⟩,
   ⟨"14-2", .overstroming, some 100000, 30000, .geen⟩, ⟨"14-3", .overstroming, some 10000, 10000, .geen⟩,
   ⟨"14-4", .overstroming, some 10000, 3000, .geen⟩, ⟨"14-5", .overstroming, some 30000, 10000, .geen⟩, ⟨"14-6", .overstroming, some 30000, 10000, .geen⟩,
   ⟨"14-7", .overstroming, some 30000, 10000, .geen⟩, ⟨"14-8", .overstroming, some 30000, 10000, .geen⟩,
   ⟨"14-9", .overstroming, some 30000, 30000, .geen⟩, ⟨"14-10", .overstroming, some 30000, 30000, .geen⟩,
   ⟨"15-1", .overstroming, some 30000, 10000, .geen⟩, ⟨"15-2", .overstroming, some 10000, 3000, .geen⟩, ⟨"15-3", .overstroming, some 10000, 3000, .geen⟩,
   ⟨"16-1", .overstroming, some 100000, 30000, .geen⟩, ⟨"16-2", .overstroming, some 30000, 10000, .geen⟩,
   ⟨"16-3", .overstroming, some 30000, 10000, .geen⟩, ⟨"16-4", .overstroming, some 30000, 10000, .geen⟩, ⟨"16-5", .voorliggend, none, 10, .geen⟩,
   ⟨"17-1", .overstroming, some 3000, 1000, .geen⟩, ⟨"17-2", .overstroming, some 3000, 1000, .geen⟩, ⟨"17-3", .overstroming, some 100000, 30000, .geen⟩,
   ⟨"18-1", .overstroming, some 10000, 3000, .geen⟩, ⟨"19-1", .overstroming, some 100000, 30000, .geen⟩,
   ⟨"20-1", .overstroming, some 30000, 10000, .geen⟩, ⟨"20-2", .overstroming, some 10000, 10000, .geen⟩,
   ⟨"20-3", .overstroming, some 30000, 10000, .geen⟩, ⟨"20-4", .overstroming, some 1000, 300, .geen⟩, ⟨"21-1", .overstroming, some 3000, 1000, .geen⟩,
   ⟨"21-2", .overstroming, some 300, 100, .geen⟩, ⟨"22-1", .overstroming, some 3000, 1000, .geen⟩, ⟨"22-2", .overstroming, some 10000, 3000, .geen⟩,
   ⟨"23-1", .overstroming, some 3000, 1000, .geen⟩, ⟨"24-1", .overstroming, some 10000, 3000, .geen⟩, ⟨"24-2", .overstroming, some 1000, 300, .geen⟩,
   ⟨"24-3", .overstroming, some 10000, 10000, .geen⟩, ⟨"25-1", .overstroming, some 3000, 1000, .geen⟩, ⟨"25-2", .overstroming, some 1000, 300, .geen⟩,
   ⟨"25-3", .overstroming, some 300, 100, .bijMaatregel 10⟩, ⟨"25-4", .overstroming, some 300, 300, .geen⟩,
   ⟨"26-1", .overstroming, some 3000, 1000, .geen⟩, ⟨"26-2", .overstroming, some 3000, 1000, .geen⟩, ⟨"26-3", .overstroming, some 10000, 3000, .geen⟩,
   ⟨"26-4", .overstroming, some 1000, 1000, .geen⟩, ⟨"27-1", .overstroming, some 3000, 3000, .geen⟩, ⟨"27-2", .overstroming, some 10000, 10000, .geen⟩,
   ⟨"27-3", .overstroming, some 3000, 1000, .bijMaatregel 10⟩, ⟨"27-4", .overstroming, some 1000, 300, .bijMaatregel 10⟩,
   ⟨"28-1", .overstroming, some 1000, 300, .geen⟩, ⟨"29-1", .overstroming, some 3000, 1000, .geen⟩, ⟨"29-2", .overstroming, some 10000, 3000, .geen⟩,
   ⟨"29-3", .overstroming, some 100000, 30000, .geen⟩, ⟨"29-4", .overstroming, some 1000, 1000, .geen⟩, ⟨"30-1", .overstroming, some 3000, 1000, .geen⟩,
   ⟨"30-2", .overstroming, some 100000, 100000, .geen⟩, ⟨"30-3", .overstroming, some 3000, 1000, .geen⟩,
   ⟨"30-4", .overstroming, some 1000000, 1000000, .geen⟩, ⟨"31-1", .overstroming, some 30000, 10000, .geen⟩,
   ⟨"31-2", .overstroming, some 10000, 3000, .geen⟩, ⟨"31-3", .overstroming, some 300, 100, .bijMaatregel 10⟩,
   ⟨"32-1", .overstroming, some 1000, 300, .geen⟩, ⟨"32-2", .overstroming, some 1000, 300, .geen⟩, ⟨"32-3", .overstroming, some 3000, 1000, .geen⟩,
   ⟨"32-4", .overstroming, some 3000, 1000, .geen⟩, ⟨"33-1", .overstroming, some 300, 100, .bijMaatregel 10⟩,
   ⟨"34-1", .overstroming, some 1000, 300, .geen⟩, ⟨"34-2", .overstroming, some 1000, 300, .geen⟩,
   ⟨"34-3", .overstroming, some 3000, 1000, .bijMaatregel 10⟩, ⟨"34-4", .overstroming, some 1000, 300, .bijMaatregel 10⟩,
   ⟨"34-5", .overstroming, some 300, 100, .bijMaatregel 10⟩, ⟨"34a-1", .overstroming, some 3000, 1000, .geen⟩,
   ⟨"35-1", .overstroming, some 10000, 3000, .geen⟩, ⟨"35-2", .overstroming, some 3000, 1000, .geen⟩, ⟨"36-1", .overstroming, some 10000, 3000, .geen⟩,
   ⟨"36-2", .overstroming, some 30000, 10000, .geen⟩, ⟨"36-3", .overstroming, some 30000, 10000, .geen⟩, ⟨"36-4", .overstroming, some 10000, 3000, .geen⟩,
   ⟨"36-5", .overstroming, some 10000, 3000, .geen⟩, ⟨"36a-1", .overstroming, some 3000, 1000, .geen⟩, ⟨"37-1", .overstroming, some 10000, 3000, .geen⟩,
   ⟨"38-1", .overstroming, some 30000, 10000, .geen⟩, ⟨"38-2", .overstroming, some 10000, 3000, .geen⟩, ⟨"39-1", .overstroming, some 3000, 3000, .geen⟩,
   ⟨"40-1", .overstroming, some 30000, 30000, .geen⟩, ⟨"40-2", .overstroming, some 10000, 3000, .geen⟩, ⟨"41-1", .overstroming, some 30000, 10000, .geen⟩,
   ⟨"41-2", .overstroming, some 10000, 3000, .geen⟩, ⟨"41-3", .overstroming, some 3000, 3000, .geen⟩, ⟨"41-4", .overstroming, some 10000, 3000, .geen⟩,
   ⟨"42-1", .overstroming, some 10000, 3000, .geen⟩, ⟨"43-1", .overstroming, some 30000, 10000, .geen⟩, ⟨"43-2", .overstroming, some 10000, 3000, .geen⟩,
   ⟨"43-3", .overstroming, some 30000, 10000, .geen⟩, ⟨"43-4", .overstroming, some 30000, 10000, .geen⟩,
   ⟨"43-5", .overstroming, some 30000, 10000, .geen⟩, ⟨"43-6", .overstroming, some 30000, 10000, .geen⟩,
   ⟨"44-1", .overstroming, some 30000, 10000, .geen⟩, ⟨"44-2", .overstroming, some 300, 100, .geen⟩, ⟨"44-3", .overstroming, some 30000, 10000, .geen⟩,
   ⟨"45-1", .overstroming, some 100000, 30000, .geen⟩, ⟨"45-2", .overstroming, some 300, 100, .geen⟩, ⟨"45-3", .overstroming, some 300, 100, .geen⟩,
   ⟨"46-1", .overstroming, some 300, 100, .geen⟩, ⟨"47-1", .overstroming, some 3000, 1000, .geen⟩, ⟨"48-1", .overstroming, some 30000, 10000, .geen⟩,
   ⟨"48-2", .overstroming, some 10000, 3000, .geen⟩, ⟨"48-3", .overstroming, some 10000, 3000, .geen⟩, ⟨"49-1", .overstroming, some 300, 100, .geen⟩,
   ⟨"49-2", .overstroming, some 10000, 3000, .geen⟩, ⟨"50-1", .overstroming, some 30000, 10000, .geen⟩, ⟨"50-2", .overstroming, some 3000, 1000, .geen⟩,
   ⟨"51-1", .overstroming, some 1000, 300, .geen⟩, ⟨"52a-1", .overstroming, some 3000, 1000, .geen⟩, ⟨"52-1", .overstroming, some 3000, 1000, .geen⟩,
   ⟨"52-2", .overstroming, some 3000, 1000, .geen⟩, ⟨"52-3", .overstroming, some 3000, 1000, .geen⟩, ⟨"52-4", .overstroming, some 3000, 1000, .geen⟩,
   ⟨"53-1", .overstroming, some 3000, 1000, .geen⟩, ⟨"53-2", .overstroming, some 10000, 3000, .geen⟩, ⟨"53-3", .overstroming, some 10000, 3000, .geen⟩,
   ⟨"54-1", .overstroming, some 1000, 300, .geen⟩, ⟨"55-1", .overstroming, some 1000, 300, .geen⟩, ⟨"56-1", .overstroming, some 300, 100, .geen⟩,
   ⟨"57-1", .overstroming, some 300, 100, .geen⟩, ⟨"58-1", .overstroming, some 300, 100, .geen⟩, ⟨"59-1", .overstroming, some 300, 100, .geen⟩,
   ⟨"60-1", .overstroming, some 300, 100, .geen⟩, ⟨"61-1", .overstroming, some 300, 100, .geen⟩, ⟨"62-1", .overstroming, some 300, 100, .geen⟩,
   ⟨"63-1", .overstroming, some 300, 100, .geen⟩, ⟨"64-1", .overstroming, some 300, 100, .geen⟩, ⟨"65-1", .overstroming, some 300, 100, .geen⟩,
   ⟨"66-1", .overstroming, some 300, 100, .geen⟩, ⟨"67-1", .overstroming, some 300, 100, .geen⟩, ⟨"68-1", .overstroming, some 1000, 300, .geen⟩,
   ⟨"68-2", .overstroming, some 300, 100, .geen⟩, ⟨"69-1", .overstroming, some 1000, 300, .geen⟩, ⟨"70-1", .overstroming, some 300, 100, .geen⟩,
   ⟨"71-1", .overstroming, some 300, 100, .geen⟩, ⟨"72-1", .overstroming, some 300, 100, .geen⟩, ⟨"73-1", .overstroming, some 300, 100, .geen⟩,
   ⟨"74-1", .overstroming, some 300, 100, .geen⟩, ⟨"75-1", .overstroming, some 300, 100, .geen⟩, ⟨"76-1", .overstroming, some 300, 100, .geen⟩,
   ⟨"76-2", .overstroming, some 300, 100, .geen⟩, ⟨"76a-1", .overstroming, some 300, 100, .geen⟩, ⟨"77-1", .overstroming, some 300, 100, .geen⟩,
   ⟨"78-1", .overstroming, some 300, 100, .geen⟩, ⟨"78a-1", .overstroming, some 300, 100, .geen⟩, ⟨"79-1", .overstroming, some 300, 100, .geen⟩,
   ⟨"80-1", .overstroming, some 300, 100, .geen⟩, ⟨"81-1", .overstroming, some 300, 100, .geen⟩, ⟨"82-1", .overstroming, some 300, 100, .geen⟩,
   ⟨"83-1", .overstroming, some 300, 100, .geen⟩, ⟨"84-1", .overstroming, some 300, 100, .geen⟩, ⟨"85-1", .overstroming, some 300, 100, .geen⟩,
   ⟨"86-1", .overstroming, some 300, 100, .geen⟩, ⟨"87-1", .overstroming, some 1000, 300, .geen⟩, ⟨"88-1", .overstroming, some 300, 100, .geen⟩,
   ⟨"89-1", .overstroming, some 300, 100, .geen⟩, ⟨"90-1", .overstroming, some 3000, 1000, .geen⟩, ⟨"91-1", .overstroming, some 300, 300, .geen⟩,
   ⟨"92-1", .overstroming, some 300, 100, .geen⟩, ⟨"93-1", .overstroming, some 1000, 300, .geen⟩, ⟨"94-1", .overstroming, some 300, 100, .geen⟩,
   ⟨"95-1", .overstroming, some 300, 100, .geen⟩, ⟨"201", .falen, some 10000, 3000, .geen⟩, ⟨"202", .overstroming, some 10000, 3000, .geen⟩,
   ⟨"204a", .falen, some 10000, 3000, .geen⟩, ⟨"204b", .falen, some 1000, 300, .geen⟩, ⟨"205", .falen, some 3000, 1000, .geen⟩,
   ⟨"206", .falen, some 10000, 3000, .geen⟩, ⟨"208", .falen, some 100000, 30000, .nietSluiten 100⟩, ⟨"209", .falen, some 100000, 30000, .nietSluiten 10⟩,
   ⟨"210", .falen, some 100000, 30000, .nietSluiten 200⟩, ⟨"211", .falen, some 3000, 1000, .geen⟩, ⟨"212", .falen, some 10000, 3000, .geen⟩,
   ⟨"213", .overstroming, some 10000, 3000, .geen⟩, ⟨"214", .falen, some 3000, 1000, .geen⟩, ⟨"215", .falen, some 30000, 10000, .geen⟩,
   ⟨"216", .falen, some 3000, 1000, .geen⟩, ⟨"217", .falen, some 30000, 10000, .geen⟩, ⟨"218", .falen, some 30000, 10000, .geen⟩,
   ⟨"219", .falen, some 30000, 10000, .geen⟩, ⟨"221", .overstroming, some 10000, 3000, .geen⟩, ⟨"222", .falen, some 30000, 10000, .geen⟩,
   ⟨"223", .falen, some 30000, 10000, .geen⟩, ⟨"224", .falen, some 30000, 10000, .geen⟩, ⟨"225", .falen, some 30000, 10000, .nietSluiten 100⟩,
   ⟨"226", .falen, some 3000, 1000, .geen⟩, ⟨"227", .falen, some 3000, 1000, .geen⟩, ⟨"228", .overstroming, some 3000, 1000, .geen⟩]

/-- Het traject met dit nummer. -/
def dijktraject (nummer : String) : Option Dijktraject := dijktrajecten.find? (·.nummer == nummer)

set_option maxRecDepth 20000 in
/-- **Een dijk wordt gemeld voordat hij te zwak is.** Voor elk van de 238 trajecten is de signaleringswaarde even streng als de ondergrens, of ongeveer drie keer zo streng (3 of 3⅓). Zwakker is zij nooit. Alleen traject 16-5 heeft er geen. -/
theorem signalering_strenger : dijktrajecten.length = 238 ∧ dijktrajecten.all (fun t => t.signalering.all fun s => s == t.ondergrens || s == 3 * t.ondergrens || 3 * s == 10 * t.ondergrens) = true ∧
    (dijktrajecten.filter (·.signalering.isNone)).map (·.nummer) = ["16-5"] := by decide +kernel

/-- De trajecten waarvoor het vervallen art. 2.2 lid 1 onder b een faalkans noemde. -/
def art2_2_faalkansen : List String := ["201", "204a", "204b", "206", "208", "209", "210", "211", "212", "214", "215", "216", "217", "218", "219", "222", "223", "224", "225"]

set_option maxRecDepth 20000 in
/-- **Drie keringen hadden volgens de tabel een faalkans en volgens de wettekst een overstromingskans**: 205, 226 en 227. Bijlage III zet ze in de kolom voor faalkansen, maar art. 2.2 noemde ze niet. -/
theorem faalkans_verschil : ((dijktrajecten.filter (·.soort == .falen)).map (·.nummer)).filter (!art2_2_faalkansen.contains ·) = ["205", "226", "227"] ∧ art2_2_faalkansen.all (fun n => (dijktraject n).any (·.soort == .falen)) = true := by decide +kernel

/-- Of een traject een kans op niet-sluiten heeft. -/
def Dijktraject.isStormvloedkering (t : Dijktraject) : Bool :=
  match t.extra with
  | .nietSluiten _ => true
  | .geen | .bijMaatregel _ => false

set_option maxRecDepth 20000 in
/-- Vier stormvloedkeringen hebben ook een norm voor het sluiten. Bij 209 mag dat één op de tien keer mislukken, bij 210 één op de tweehonderd. Acht trajecten hebben een aparte norm van 1:10 voor als een maatregel het water opstuwt. -/
theorem extraNormen : (dijktrajecten.filter (·.isStormvloedkering)).map (fun t => (t.nummer, t.extra)) = [("208", .nietSluiten 100), ("209", .nietSluiten 10), ("210", .nietSluiten 200), ("225", .nietSluiten 100)] ∧
    (dijktrajecten.filter (·.extra == .bijMaatregel 10)).map (·.nummer) = ["25-3", "27-3", "27-4", "31-3", "33-1", "34-3", "34-4", "34-5"] ∧ (dijktrajecten.filter (·.extra != .geen)).length = 12 := by decide +kernel

end Wetgeving.Waterwet
