import Basis.Kalender
import Wetgeving.Rijk.WetOpDeRechterlijkeIndeling.H01.Gerechten

/-!
# Wet op de rechterlijke indeling, art. 3–13, 18 en 19: welke gemeente in welk arrondissement ligt

Bron: BWBR0002080, toestand 2027-01-01.
<https://wetten.overheid.nl/BWBR0002080/2027-01-01>

Zeven artikelen sommen gemeenten op, zes noemen (ook) hele provincies. De namen staan hier zoals in de officiële tekst.
-/

namespace Wetgeving.WetOpDeRechterlijkeIndeling

/-- De provincies. -/
inductive Provincie where
  | drenthe | flevoland | fryslan | gelderland | groningen | limburg | noordBrabant | noordHolland | overijssel | utrecht
  | zeeland | zuidHolland
  deriving DecidableEq, Repr

/-- Een gemeente. De provincie hoort erbij: er zijn twee gemeenten Bergen. -/
structure Gemeente where
  naam : String
  provincie : Provincie
  deriving DecidableEq, Repr

/-- Alle rechtbanken, in de volgorde van art. 1. -/
@[artikel "1"]
def Rechtbank.alle : List Rechtbank :=
  [.amsterdam, .denHaag, .gelderland, .limburg, .middenNederland, .noordHolland, .noordNederland, .oostBrabant, .overijssel,
    .rotterdam, .zeelandWestBrabant]

theorem Rechtbank.mem_alle (r : Rechtbank) : r ∈ Rechtbank.alle := by cases r <;> decide

/-- Art. 5a–7, 9, 11 en 13: de provincies die een arrondissement helemaal omvat. -/
@[artikel "5a", artikel "6", artikel "7", artikel "9", artikel "11", artikel "13"]
def Rechtbank.heleProvincies : Rechtbank → List Provincie
  | .gelderland => [.gelderland]
  | .limburg => [.limburg]
  | .middenNederland => [.flevoland, .utrecht]
  | .noordNederland => [.drenthe, .fryslan, .groningen]
  | .overijssel => [.overijssel]
  | .zeelandWestBrabant => [.zeeland]
  | .amsterdam | .denHaag | .noordHolland | .oostBrabant | .rotterdam => []

/-- Art. 4, 5, 7, 8, 10, 12 en 13: de gemeenten die met naam worden genoemd. In art. 8 ontbreekt een komma tussen Castricum en
Den Helder; "Watersland" staat er zo. "Nuenen, Gerwen en Nederwetten" is één gemeente. -/
@[artikel "4", artikel "5", artikel "7", artikel "8", artikel "10", artikel "12", artikel "13"]
def Rechtbank.genoemdeGemeenten : Rechtbank → List String
  | .amsterdam => ["Aalsmeer", "Amstelveen", "Amsterdam", "Diemen", "Ouder-Amstel", "Uithoorn"]
  | .denHaag => ["Alphen aan den Rijn", "Bodegraven-Reeuwijk", "Delft", "Gouda", "'s-Gravenhage", "Hillegom",
      "Kaag en Braassem", "Katwijk", "Krimpenerwaard", "Leiden", "Leiderdorp", "Leidschendam-Voorburg", "Lisse",
      "Midden-Delfland", "Nieuwkoop", "Noordwijk", "Oegstgeest", "Pijnacker-Nootdorp", "Rijswijk", "Teylingen", "Voorschoten",
      "Waddinxveen", "Wassenaar", "Westland", "Zoetermeer", "Zoeterwoude", "Zuidplas"]
  | .middenNederland => ["Blaricum", "Gooise Meren", "Hilversum", "Huizen", "Laren"]
  | .noordHolland => ["Alkmaar", "Bergen", "Beverwijk", "Bloemendaal", "Castricum", "Den Helder", "Dijk en Waard",
      "Drechterland", "Edam-Volendam", "Enkhuizen", "Haarlem", "Haarlemmermeer", "Heemskerk", "Heemstede", "Heiloo",
      "Hollands Kroon", "Hoorn", "Koggenland", "Landsmeer", "Medemblik", "Oostzaan", "Opmeer", "Purmerend", "Schagen",
      "Stede Broec", "Texel", "Uitgeest", "Velsen", "Watersland", "Wormerland", "Zaanstad", "Zandvoort"]
  | .oostBrabant => ["Asten", "Bergeijk", "Bernheze", "Best", "Bladel", "Boekel", "Boxtel", "Cranendonck", "Deurne", "Eersel",
      "Eindhoven", "Geldrop-Mierlo", "Gemert-Bakel", "Heeze-Leende", "Helmond", "'s-Hertogenbosch", "Heusden", "Laarbeek",
      "Land van Cuijk", "Maashorst", "Meierijstad", "Nuenen, Gerwen en Nederwetten", "Oirschot", "Oss", "Reusel-De Mierden",
      "Sint-Michielsgestel", "Someren", "Son en Breugel", "Valkenswaard", "Veldhoven", "Vught", "Waalre"]
  | .rotterdam => ["Alblasserdam", "Albrandswaard", "Barendrecht", "Capelle aan den IJssel", "Dordrecht", "Goeree-Overflakkee",
      "Gorinchem", "Hardinxveld-Giessendam", "Hendrik-Ido-Ambacht", "Hoeksche Waard", "Krimpen aan den IJssel",
      "Lansingerland", "Maassluis", "Molenlanden", "Nissewaard", "Papendrecht", "Ridderkerk", "Rotterdam", "Schiedam",
      "Sliedrecht", "Vlaardingen", "Voorne aan Zee", "Zwijndrecht"]
  | .zeelandWestBrabant => ["Alphen-Chaam", "Altena", "Baarle-Nassau", "Bergen op Zoom", "Breda", "Dongen", "Drimmelen",
      "Etten-Leur", "Geertruidenberg", "Gilze en Rijen", "Goirle", "Halderberge", "Hilvarenbeek", "Loon op Zand", "Moerdijk",
      "Oisterwijk", "Oosterhout", "Roosendaal", "Rucphen", "Steenbergen", "Tilburg", "Waalwijk", "Woensdrecht", "Zundert"]
  | .gelderland | .limburg | .noordNederland | .overijssel => []

/-- De provincie waarin de genoemde gemeenten liggen. De wet zegt dat er niet bij. -/
def Rechtbank.provincieVanGenoemden : Rechtbank → Option Provincie
  | .amsterdam | .middenNederland | .noordHolland => some .noordHolland
  | .denHaag | .rotterdam => some .zuidHolland
  | .oostBrabant | .zeelandWestBrabant => some .noordBrabant
  | .gelderland | .limburg | .noordNederland | .overijssel => none

/-- Naar de letter: de provincie of de naam staat in het artikel. -/
@[artikel "4", artikel "5", artikel "5a", artikel "6", artikel "7", artikel "8", artikel "9", artikel "10", artikel "11",
  artikel "12", artikel "13"]
def Rechtbank.noemt (r : Rechtbank) (g : Gemeente) : Bool :=
  r.heleProvincies.contains g.provincie || r.genoemdeGemeenten.contains g.naam

/-- **Bergen (Limburg) valt naar de letter in twee arrondissementen**: het ligt in Limburg (art. 6), en art. 8 noemt "Bergen" zonder
te zeggen dat Bergen in Noord-Holland is bedoeld. -/
theorem bergen_dubbel : Rechtbank.limburg.noemt ⟨"Bergen", .limburg⟩ = true ∧
    Rechtbank.noordHolland.noemt ⟨"Bergen", .limburg⟩ = true := by decide +kernel

/-- **Waterland valt naar de letter in geen enkel arrondissement**: art. 8 schrijft "Watersland". -/
theorem waterland_nergens : Rechtbank.alle.any (·.noemt ⟨"Waterland", .noordHolland⟩) = false := by decide +kernel

/-- De naam waaronder de wet een gemeente noemt. Alleen Waterland heet er anders. -/
def Gemeente.naamInWet (g : Gemeente) : String := if g.naam = "Waterland" then "Watersland" else g.naam

/-- Art. 3–13: ligt de gemeente in dit arrondissement? Interpretatiekeuze: "Watersland" is Waterland, en "Bergen" is de gemeente in
Noord-Holland. De andere lezing houdt zich aan de letter (`Rechtbank.noemt`). -/
@[artikel "3", artikel "4", artikel "5", artikel "5a", artikel "6", artikel "7", artikel "8", artikel "9", artikel "10",
  artikel "11", artikel "12", artikel "13"]
def Rechtbank.omvat (r : Rechtbank) (g : Gemeente) : Bool :=
  r.heleProvincies.contains g.provincie ||
    (r.provincieVanGenoemden == some g.provincie && r.genoemdeGemeenten.contains g.naamInWet)

/-- Art. 3: het arrondissement waarin een gemeente ligt, en dus welke rechtbank er rechtsgebied heeft. `none`: de naam komt in de
wet niet voor. -/
@[artikel "3"]
def Gemeente.arrondissement (g : Gemeente) : Option Rechtbank := Rechtbank.alle.find? (·.omvat g)

/-- Art. 7 in de toestanden van 2023 en 2027: tot de herindeling viel Wijdemeren als
afzonderlijke gemeente onder Midden-Nederland. Per 1 januari 2027 hoort haar grondgebied bij
Hilversum (Stb. 2026, 208, art. 2 en 5). Geef na de herindeling Hilversum op als gemeente. -/
@[artikel "7"]
def Gemeente.arrondissementOp (g : Gemeente) (op : Dag) : Option Rechtbank :=
  if g = ⟨"Wijdemeren", .noordHolland⟩ ∧ op < Datum.nr ⟨2027, 1, 1⟩ then
    some .middenNederland
  else
    g.arrondissement

/-- De gemeente Wijdemeren verdwijnt uit art. 7 op de dag van de herindeling.
Het grondgebied blijft via Hilversum onder dezelfde rechtbank vallen. -/
theorem art7_wijdemeren :
    let w : Gemeente := ⟨"Wijdemeren", .noordHolland⟩
    let h : Gemeente := ⟨"Hilversum", .noordHolland⟩
    w.arrondissementOp (Datum.nr ⟨2026, 12, 31⟩) = some .middenNederland ∧
    w.arrondissementOp (Datum.nr ⟨2027, 1, 1⟩) = none ∧
    w.arrondissement = none ∧
    h.arrondissementOp (Datum.nr ⟨2027, 1, 1⟩) = some .middenNederland := by decide +kernel

/-- Art. 3 met 14–17: het gerechtshof van het ressort waarin de gemeente ligt. -/
@[artikel "3", artikel "14", artikel "15", artikel "16", artikel "17"]
def Gemeente.ressort (g : Gemeente) : Option Gerechtshof := g.arrondissement.map (·.ressort)

/-- Nissewaard hoort bij de rechtbank Rotterdam en het gerechtshof Den Haag; Bergen in Limburg alleen bij Limburg. -/
theorem rechtsgebiedNissewaard : (⟨"Nissewaard", .zuidHolland⟩ : Gemeente).arrondissement = some .rotterdam ∧
    (⟨"Nissewaard", .zuidHolland⟩ : Gemeente).ressort = some .denHaag ∧
    (⟨"Bergen", .limburg⟩ : Gemeente).arrondissement = some .limburg ∧
    (⟨"Waterland", .noordHolland⟩ : Gemeente).arrondissement = some .noordHolland := by decide +kernel

/-- Twee gemeenten in dezelfde provincie kunnen onder een ander gerechtshof vallen: Hilversum onder Arnhem-Leeuwarden, Haarlem onder
Amsterdam. -/
theorem ressortHilversumEnHaarlem : (⟨"Hilversum", .noordHolland⟩ : Gemeente).ressort = some .arnhemLeeuwarden ∧
    (⟨"Haarlem", .noordHolland⟩ : Gemeente).ressort = some .amsterdam := by decide +kernel

/-- Geen provincie ligt helemaal in twee arrondissementen, of in het ene helemaal en in het andere met genoemde gemeenten. -/
theorem heleProvincies_uniek (r s : Rechtbank) (p : Provincie) (h : r.heleProvincies.contains p = true)
    (k : (s.heleProvincies.contains p || s.provincieVanGenoemden == some p) = true) : r = s := by
  cases p <;> cases r <;> first | (exact absurd h (by decide)) | (cases s <;> first | rfl | exact absurd k (by decide))

/-- Geen naam staat bij twee arrondissementen. -/
theorem genoemd_uniek : ∀ r ∈ Rechtbank.alle, ∀ s ∈ Rechtbank.alle, r ≠ s →
    r.genoemdeGemeenten.all (fun n => !s.genoemdeGemeenten.contains n) = true := by
  decide +kernel

/-- **Elke gemeente ligt in hoogstens één arrondissement**, dus er is nooit meer dan één rechtbank met rechtsgebied. -/
theorem hoogstensEenArrondissement (r s : Rechtbank) (g : Gemeente) (hr : r.omvat g = true) (hs : s.omvat g = true) : r = s := by
  simp only [Rechtbank.omvat, Bool.or_eq_true, Bool.and_eq_true] at hr hs
  rcases hr with hr | ⟨hp, hn⟩
  · exact heleProvincies_uniek r s g.provincie hr (by rcases hs with h | ⟨h, _⟩ <;> rw [h] <;> simp)
  · rcases hs with hs | ⟨_, hm⟩
    · exact (heleProvincies_uniek s r g.provincie hs (by simp [hp])).symm
    · rcases Decidable.em (r = s) with e | e
      · exact e
      · have h := List.all_eq_true.mp (genoemd_uniek r r.mem_alle s s.mem_alle e) g.naamInWet (List.contains_iff_mem.mp hn)
        rw [hm] at h
        exact absurd h (by decide)

/-- De wet noemt vanaf 1 januari 2027 in Noord-Holland 43 gemeenten. In Zuid-Holland en
Noord-Brabant zijn dat er respectievelijk 50 en 56. -/
theorem genoemd_aantal :
    ([Provincie.noordHolland, .zuidHolland, .noordBrabant].map fun p =>
      ((Rechtbank.alle.filter (·.provincieVanGenoemden == some p)).map (·.genoemdeGemeenten.length)).sum) = [43, 50, 56] := by
  decide +kernel

/-- Elke andere provincie ligt in haar geheel in één arrondissement: daar maakt de naam van de gemeente niet uit. -/
theorem andereProvincies (n : String) (p : Provincie) (h : p ≠ .noordHolland) (h' : p ≠ .zuidHolland) (h'' : p ≠ .noordBrabant) :
    (⟨n, p⟩ : Gemeente).arrondissement.isSome = true := by
  have ⟨r, hr⟩ : ∃ r : Rechtbank, r.heleProvincies.contains p = true := by
    cases p
    case noordHolland => exact absurd rfl h
    case zuidHolland => exact absurd rfl h'
    case noordBrabant => exact absurd rfl h''
    case drenthe | fryslan | groningen => exact ⟨.noordNederland, by decide⟩
    case flevoland | utrecht => exact ⟨.middenNederland, by decide⟩
    case gelderland => exact ⟨.gelderland, by decide⟩
    case limburg => exact ⟨.limburg, by decide⟩
    case overijssel => exact ⟨.overijssel, by decide⟩
    case zeeland => exact ⟨.zeelandWestBrabant, by decide⟩
  exact List.find?_isSome.mpr ⟨r, r.mem_alle, by simp only [Rechtbank.omvat, hr, Bool.true_or]⟩

/-! ## Slotbepalingen (art. 18 en 19) -/

/-- Art. 18: verandert een arrondissement door een gemeentelijke herindeling, dan houdt de rechtbank de zaken die op de datum van
herindeling bij haar aanhangig zijn. `aanhangigSinds`: de dag waarop de zaak begon. -/
@[artikel "18"]
def art18_rechtbank (aanhangigSinds herindeling : Dag) (voor na : Rechtbank) : Rechtbank :=
  if aanhangigSinds ≤ herindeling then voor else na

vereist WetAlgemeneRegelsHerindeling art "1" lid 1 voor art18_rechtbank omdat "onder f: wat een herindelingsregeling is"

/-- **Een zaak die op de dag van de herindeling zelf begint, blijft bij de oude rechtbank**, hoewel de gemeente die dag al in het andere
arrondissement ligt. De dag erna gaat zij naar de nieuwe. -/
theorem art18_opDeDagZelf (d : Dag) (voor na : Rechtbank) :
    art18_rechtbank d d voor na = voor ∧ art18_rechtbank (d + 1) d voor na = na :=
  ⟨ite_eq_left (Nat.le_refl d), ite_eq_right (Nat.not_succ_le_self d)⟩

/-- Art. 19: de citeertitel. -/
@[artikel "19"]
def art19_citeertitel : String := "Wet op de rechterlijke indeling"

end Wetgeving.WetOpDeRechterlijkeIndeling
