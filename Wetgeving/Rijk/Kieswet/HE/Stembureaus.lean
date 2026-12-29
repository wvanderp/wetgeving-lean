import Wetgeving.Rijk.Kieswet.HB.Kiesrecht

/-!
# Kieswet, hoofdstuk E: kieskringen en stembureaus

Bron: BWBR0004627, toestand 1 oktober 2026 (zie `HA/Begrippen.lean`), met de tabel bij art. E 1 (art. Z 13). Het aantal
leden van een stembureau, briefstembureau en gemeentelijk stembureau staat in een algemene maatregel van bestuur
en ontbreekt. Welk orgaan welk centraal stembureau heeft, staat in `HA/Begrippen.lean`.
-/

namespace Wetgeving.Kieswet

/-! ## Art. E 1: de kieskringen -/

inductive Provincie where
  | groningen | fryslan | drenthe | overijssel | flevoland | gelderland | utrecht | noordHolland | zuidHolland
  | zeeland | noordBrabant | limburg
  deriving DecidableEq, Repr

/-- De Gelderse gemeenten van kieskring 6. -/
@[artikel "E 1" 1]
def kieskring6 : List String :=
  ["Berg en Dal", "Beuningen", "Buren", "Culemborg", "Druten", "Heumen", "Maasdriel", "Neder-Betuwe",
  "Nijmegen", "Tiel", "West Betuwe", "West Maas en Waal", "Wijchen", "Zaltbommel"]

/-- De Noord-Hollandse gemeenten van kieskring 10. -/
@[artikel "E 1" 1]
def kieskring10 : List String :=
  ["Aalsmeer", "Amstelveen", "Beverwijk", "Blaricum", "Bloemendaal", "Diemen", "Gooise Meren", "Haarlem",
  "Haarlemmermeer", "Heemskerk", "Heemstede", "Hilversum", "Huizen", "Laren", "Ouder-Amstel", "Uithoorn",
  "Velsen", "Wijdemeren", "Zandvoort"]

/-- De Zuid-Hollandse gemeenten van kieskring 14. -/
@[artikel "E 1" 1]
def kieskring14 : List String :=
  ["Alblasserdam", "Albrandswaard", "Barendrecht", "Delft", "Dordrecht", "Goeree-Overflakkee",
  "Gorinchem", "Hardinxveld-Giessendam", "Hendrik-Ido-Ambacht", "Hoeksche Waard", "Maassluis",
  "Midden-Delfland", "Molenlanden", "Nissewaard", "Papendrecht", "Ridderkerk", "Rijswijk", "Schiedam",
  "Sliedrecht", "Vlaardingen", "Voorne aan Zee", "Westland", "Zwijndrecht"]

/-- De Noord-Brabantse gemeenten van kieskring 17. -/
@[artikel "E 1" 1]
def kieskring17 : List String :=
  ["Alphen-Chaam", "Altena", "Baarle-Nassau", "Bergen op Zoom", "Breda", "Dongen", "Drimmelen",
  "Etten-Leur", "Geertruidenberg", "Gilze en Rijen", "Goirle", "Halderberge", "Hilvarenbeek", "Loon op
  Zand", "Moerdijk", "Oisterwijk", "Oosterhout", "Roosendaal", "Rucphen", "Steenbergen", "Tilburg",
  "Waalwijk", "Woensdrecht", "Zundert"]

/-- De drie openbare lichamen (art. Ya 2 onder a). Samen zijn zij kieskring 20. -/
@[artikel "Ya 2"]
inductive Eiland where
  | bonaire | sintEustatius | saba
  deriving DecidableEq, Repr

/-- Waar een kiezer woont, voor de tabel. -/
inductive Kiesgebied where
  | gemeente (p : Provincie) (naam : String)
  | openbaarLichaam
  | buitenNederland
  deriving DecidableEq, Repr

/-- Art. E 1 lid 1 en de tabel: de kieskring voor de Tweede Kamer. De naam van de gemeente moet zijn geschreven zoals in
de tabel; een onbekende naam valt in de restkring van de provincie. -/
@[artikel "E 1" 1, artikel "Z 13"]
def art_E1_kieskring : Kiesgebied → Nat
  | .gemeente .groningen _ => 1
  | .gemeente .fryslan _ => 2
  | .gemeente .drenthe _ => 3
  | .gemeente .overijssel _ => 4
  | .gemeente .flevoland _ => 5
  | .gemeente .gelderland g => if kieskring6.contains g then 6 else 7
  | .gemeente .utrecht _ => 8
  | .gemeente .noordHolland g => if g == "Amsterdam" then 9 else if kieskring10.contains g then 10 else 11
  | .gemeente .zuidHolland g =>
    if g == "'s-Gravenhage" then 12 else if g == "Rotterdam" then 13 else if kieskring14.contains g then 14 else 15
  | .gemeente .zeeland _ => 16
  | .gemeente .noordBrabant g => if kieskring17.contains g then 17 else 18
  | .gemeente .limburg _ => 19
  | .openbaarLichaam => 20
  | .buitenNederland => 12

/-- Art. E 10 lid 1 en de tabel: waar het hoofdstembureau zit. -/
@[artikel "E 10" 1]
def art_E10_hoofdstembureaus : List (Nat × Kiesgebied) := [
  (1, .gemeente .groningen "Groningen"), (2, .gemeente .fryslan "Leeuwarden"), (3, .gemeente .drenthe "Assen"),
  (4, .gemeente .overijssel "Zwolle"), (5, .gemeente .flevoland "Lelystad"), (6, .gemeente .gelderland "Nijmegen"),
  (7, .gemeente .gelderland "Arnhem"), (8, .gemeente .utrecht "Utrecht"), (9, .gemeente .noordHolland "Amsterdam"),
  (10, .gemeente .noordHolland "Haarlem"), (11, .gemeente .noordHolland "Den Helder"),
  (12, .gemeente .zuidHolland "'s-Gravenhage"), (13, .gemeente .zuidHolland "Rotterdam"),
  (14, .gemeente .zuidHolland "Dordrecht"), (15, .gemeente .zuidHolland "Leiden"),
  (16, .gemeente .zeeland "Middelburg"), (17, .gemeente .noordBrabant "Tilburg"),
  (18, .gemeente .noordBrabant "'s-Hertogenbosch"), (19, .gemeente .limburg "Maastricht"), (20, .openbaarLichaam)]

/-- Elk hoofdstembureau zit in zijn eigen kieskring. -/
theorem art_E10_inEigenKring :
    art_E10_hoofdstembureaus.all (fun (n, g) => art_E1_kieskring g == n) = true := by decide

-- Nissewaard hoort bij kieskring 14, met het hoofdstembureau in Dordrecht.
example : art_E1_kieskring (.gemeente .zuidHolland "Nissewaard") = 14 := by decide

/-- De provincies waarin de Tweede Kamerkringen meer dan één kieskring maken (art. E 1 lid 2). -/
@[artikel "E 1" 2]
def Provincie.kringen : Provincie → List Nat
  | .groningen => [1] | .fryslan => [2] | .drenthe => [3] | .overijssel => [4] | .flevoland => [5]
  | .gelderland => [6, 7] | .utrecht => [8] | .noordHolland => [9, 10, 11] | .zuidHolland => [12, 13, 14, 15]
  | .zeeland => [16] | .noordBrabant => [17, 18] | .limburg => [19]

/-- Art. E 1 lid 2: de kring van een gemeente is een van de kringen van haar provincie. -/
theorem art_E1_lid2_kringInProvincie (p : Provincie) (g : String) :
    art_E1_kieskring (.gemeente p g) ∈ p.kringen := by
  cases p <;> simp only [art_E1_kieskring, Provincie.kringen] <;> (repeat' split) <;> decide

/-- Art. E 1 lid 3 en 4, Pa 4, Y 12, Ya 13 en Ya 23: de organen met één kieskring. Bij het Europees Parlement geldt dat
voor de lijsten (hoofdstukken H en I); gestemd wordt per kieskring van art. E 1. -/
@[artikel "E 1" 3, artikel "E 1" 4, artikel "Pa 4", artikel "Y 12", artikel "Ya 23"]
def eenKieskring : Vertegenwoordiging → Bool
  | .algemeenBestuur | .gemeenteraad | .kiescollegeNietIngezetenen | .europeesParlement | .eilandsraad
  | .kiescollegeCaribisch => true
  | .tweedeKamer | .provincialeStaten | .eersteKamer => false

/-- Art. E 10 en E 11: een hoofdstembureau is er bij de Tweede Kamer (en via art. Y 2 bij het Europees Parlement) en in
een provincie met meer kieskringen. -/
@[artikel "E 10" 1, artikel "E 11" 1]
def art_E10_E11_hoofdstembureau (orgaan : Vertegenwoordiging) (kieskringen : Nat) : Bool :=
  match orgaan with
  | .tweedeKamer | .europeesParlement => true
  | .provincialeStaten => decide (1 < kieskringen)
  | _ => false

/-- Wie een hoofdstembureau instelt. -/
@[artikel "E 10" 1, artikel "E 11" 1]
inductive InstellerHoofdstembureau where
  /-- Burgemeester en wethouders van de gemeente uit de tabel bij art. E 1. -/
  | collegeUitTabel
  /-- Burgemeester en wethouders van de gemeente die provinciale staten aanwezen (art. E 1 lid 2). -/
  | collegeAangewezenDoorStaten
  deriving DecidableEq, Repr

/-- Art. E 10 lid 1 en E 11 lid 1: wie het hoofdstembureau instelt; `none`: er is er geen. Tot 12 februari 2025 deden gedeputeerde
staten het bij provinciale staten. -/
@[artikel "E 10" 1, artikel "E 11" 1, artikel "E 1" 2]
def art_E10_E11_insteller (orgaan : Vertegenwoordiging) (kieskringen : Nat) : Option InstellerHoofdstembureau :=
  if !art_E10_E11_hoofdstembureau orgaan kieskringen then none
  else if orgaan == .provincialeStaten then some .collegeAangewezenDoorStaten else some .collegeUitTabel

/-- Overal waar een hoofdstembureau hoort te zijn, stelt een college van burgemeester en wethouders het in; bij provinciale staten kiezen
de staten welk. -/
theorem art_E11_welkCollege (orgaan : Vertegenwoordiging) (k : Nat) :
    (art_E10_E11_insteller orgaan k).isSome = art_E10_E11_hoofdstembureau orgaan k ∧
      (1 < k → art_E10_E11_insteller .provincialeStaten k = some .collegeAangewezenDoorStaten) := by
  constructor
  · unfold art_E10_E11_insteller
    cases art_E10_E11_hoofdstembureau orgaan k <;> cases orgaan <;> rfl
  · intro h; simp [art_E10_E11_insteller, art_E10_E11_hoofdstembureau, h]

/-! ## Wie lid van een stembureau kan zijn -/

/-- De soorten bureaus. -/
inductive Bureau where
  | stembureau | briefstembureau | gemeentelijk | hoofd | nationaalBrief | centraal
  deriving DecidableEq, Repr

/-- Het aantal leden, waar de wet dat noemt: art. E 10 lid 2, E 11 lid 2, E 13 lid 2, E 17–E 19 lid 1–2. Bij de gemeenteraad
kiest men tussen drie en vijf. De andere aantallen staan in een algemene maatregel van bestuur. -/
@[artikel "E 10" 2, artikel "E 11" 2, artikel "E 13" 2, artikel "E 17" 2, artikel "E 18" 2, artikel "E 19" 1]
def Bureau.aantallen (orgaan : Vertegenwoordiging) : Bureau → Option (List Nat)
  | .hoofd | .nationaalBrief => some [5]
  | .centraal => match orgaan with
    | .gemeenteraad | .eilandsraad | .kiescollegeCaribisch => some [3, 5]
    | .provincialeStaten | .algemeenBestuur | .kiescollegeNietIngezetenen => some [5]
    | _ => none
  | _ => none

/-- Art. E 12 lid 1, E 13 lid 3, E 17 lid 3, E 18 lid 3 en E 19 lid 2: ten minste drie plaatsvervangende leden. Tot 2026 waren het er
precies drie. De stembureaus, briefstembureaus en gemeentelijk stembureaus hebben er "een voldoend aantal" (art. E 4, E 6 en E 8 lid 1);
dat is een oordeel, en de uitkomst is dan `none`. -/
@[artikel "E 12" 1, artikel "E 13" 3, artikel "E 17" 3, artikel "E 18" 3, artikel "E 19" 2]
def Bureau.plaatsvervangersGenoeg (b : Bureau) (aantal : Nat) : Option Bool :=
  match b with
  | .hoofd | .nationaalBrief | .centraal => some (decide (3 ≤ aantal))
  | _ => none

/-- **Meer dan drie plaatsvervangers mag nu.** Bij een bureau van vijf leden zijn er zo ten minste acht mensen benoemd. -/
theorem Bureau.plaatsvervangers_ondergrens (b : Bureau) (n : Nat) (h : b.plaatsvervangersGenoeg n = some true) :
    b.plaatsvervangersGenoeg (n + 1) = some true ∧ (b.aantallen .provincialeStaten = some [5] → 8 ≤ 5 + n) := by
  cases b <;> simp_all [Bureau.plaatsvervangersGenoeg] <;> omega

/-- Met welke andere bureaus voor dezelfde verkiezing het lidmaatschap niet samengaat: art. E 4 lid 2 onder b, E 6 lid 2, E 8
lid 2, E 12 lid 2 onder b en E 13 lid 4. Art. E 20 lid 1 neemt onderdeel b niet over voor het centraal stembureau. -/
@[artikel "E 4" 2, artikel "E 6" 2, artikel "E 8" 2, artikel "E 12" 2, artikel "E 13" 4, artikel "E 20" 1]
def Bureau.onverenigbaarMet : Bureau → List Bureau
  | .stembureau => [.gemeentelijk, .hoofd, .centraal]
  | .briefstembureau => [.nationaalBrief, .centraal]
  | .gemeentelijk => [.stembureau, .hoofd, .centraal]
  | .hoofd => [.stembureau, .gemeentelijk, .centraal]
  | .nationaalBrief => [.briefstembureau, .centraal]
  | .centraal => []

/-- Onder de bureaus die niet centraal zijn, werkt de onverenigbaarheid naar twee kanten. -/
theorem Bureau.onverenigbaarMet_wederkerig (a b : Bureau) (hb : b ≠ .centraal) :
    a.onverenigbaarMet.contains b = true → b.onverenigbaarMet.contains a = true ∨ a = .centraal := by
  cases a <;> cases b <;> simp_all [Bureau.onverenigbaarMet]

/-- Wat over een beoogd lid moet vaststaan (art. E 4 lid 2 en E 12 lid 2). -/
@[artikel "E 4" 2, artikel "E 12" 2]
structure Bureaukandidaat where
  geboren : Datum
  trainingGevolgdEnKundig : Bool := true
  /-- Onder a: strafvonnissen met een ontzetting (zie `ontzetVanKiesrecht`). -/
  ontzettingen : List WetboekVanStrafrecht.Ontzettingsvonnis := []
  /-- Onder b: andere bureaus voor deze verkiezing waarvan hij lid is. -/
  andereBureaus : List Bureau := []
  /-- Onder c: handelde als lid bij een vorige verkiezing in strijd met de wet. -/
  eerderInStrijdMetWet : Bool := false
  /-- Onder d: kandidaat voor deze verkiezing. -/
  kandidaat : Bool := false
  /-- Onder d bij art. E 4: kandidaat in deze kieskring. -/
  kandidaatInDezeKring : Bool := false
  /-- Onder e: gekozen lid van het orgaan. -/
  lidVanOrgaan : Bool := false
  deriving DecidableEq, Repr

/-- Art. E 4 lid 2, E 6 lid 2, E 8 lid 2, E 12 lid 2, E 13 lid 4 en E 20 lid 1: kan deze persoon worden benoemd? De
trainingseis geldt niet voor het hoofdstembureau en het centraal stembureau. Bij het hoofdstembureau telt elke
kandidatuur, elders alleen die in de betreffende kieskring. -/
@[artikel "E 4" 2, artikel "E 6" 2, artikel "E 8" 2, artikel "E 12" 2, artikel "E 13" 4, artikel "E 20" 1]
def art_E4_benoembaar (b : Bureau) (p : Bureaukandidaat) (d : Peildagen) : Bool :=
  Datum.leeftijdBereikt p.geboren d.stemming 18 &&
    (p.trainingGevolgdEnKundig || b == .hoofd || b == .centraal) &&
    !ontzetVanKiesrecht p.ontzettingen d.kandidaatstelling && !p.andereBureaus.any (b.onverenigbaarMet.contains ·) && !p.eerderInStrijdMetWet &&
    !(if b == .hoofd then p.kandidaat || p.kandidaatInDezeKring else p.kandidaatInDezeKring) && !p.lidVanOrgaan

/-- Een zittend raadslid kan in geen enkel bureau voor de raadsverkiezing zitten. -/
theorem art_E4_lidUitgesloten (b : Bureau) (p : Bureaukandidaat) (d : Peildagen) (h : p.lidVanOrgaan = true) :
    art_E4_benoembaar b p d = false := by simp [art_E4_benoembaar, h]

/-- Art. E 20 lid 2: benoeming voor vier kalenderjaren; een opvolger treedt af met zijn voorganger. -/
@[artikel "E 20" 2]
def art_E20_lid2_laatsteJaar (eersteJaar : Nat) (laatsteJaarVoorganger : Option Nat) : Nat :=
  laatsteJaarVoorganger.getD (eersteJaar + 3)

/-! ## Elke eis telt

Verander één getal of voorwaarde, en een stelling hieronder klopt niet meer. -/

/-- **Vier kalenderjaren, het eerste meegeteld.** Wie voor 2026 is benoemd, blijft tot en met 2029; een opvolger in 2028 maakt alleen de tijd van zijn voorganger af. -/
theorem art_E20_vierJaren : art_E20_lid2_laatsteJaar 2026 none = 2029 ∧ art_E20_lid2_laatsteJaar 2028 (some 2029) = 2029 := by decide

/-- **Een bureau dat over zetels gaat, kan niet staken**: elk aantal leden dat de wet noemt, is oneven. Alleen de gemeente en de eilanden kunnen met drie toe. -/
theorem Bureau.aantallen_oneven (b : Bureau) (o : Vertegenwoordiging) (l : List Nat) (h : b.aantallen o = some l) : l.all (· % 2 == 1) = true ∧ 5 ∈ l ∧
    (3 ∈ l ↔ b = .centraal ∧ (o = .gemeenteraad ∨ o = .eilandsraad ∨ o = .kiescollegeCaribisch)) ∧ l.all (· ≤ 5) = true := by
  cases b <;> cases o <;> simp [Bureau.aantallen] at h <;> subst h <;> decide

/-- Drie plaatsvervangers zijn genoeg, twee niet. -/
theorem Bureau.plaatsvervangers_drie (n : Nat) : Bureau.hoofd.plaatsvervangersGenoeg n = some (decide (3 ≤ n)) ∧ Bureau.centraal.plaatsvervangersGenoeg 2 = some false ∧
    Bureau.nationaalBrief.plaatsvervangersGenoeg 3 = some true := ⟨rfl, by decide, by decide⟩

/-- Alleen de Tweede Kamer, provinciale staten en de Eerste Kamer kennen meer dan één kring. -/
theorem eenKieskring_uitzonderingen (o : Vertegenwoordiging) : eenKieskring o = false ↔ o = .tweedeKamer ∨ o = .provincialeStaten ∨ o = .eersteKamer := by cases o <;> decide

/-- **Een kandidaat uit een andere kieskring kan in een stembureau zitten, maar niet in het hoofdstembureau.** Zonder training kan het juist alleen daar en in het centraal stembureau. -/
theorem art_E4_kandidaatElders (b : Bureau) : let p : Bureaukandidaat := { geboren := ⟨1990, 1, 1⟩, kandidaat := true }
    (art_E4_benoembaar b p peildagen2022 = false ↔ b = .hoofd) ∧
      (art_E4_benoembaar b { geboren := ⟨1990, 1, 1⟩, trainingGevolgdEnKundig := false } peildagen2022 = true ↔ b = .hoofd ∨ b = .centraal) := by cases b <;> decide

/-- **De Tweede Kamer en het Europees Parlement hebben altijd hoofdstembureaus**, een provincie alleen als zij in kieskringen is verdeeld. -/
theorem art_E10_E11_wanneer (k : Nat) : art_E10_E11_hoofdstembureau .tweedeKamer k = true ∧ art_E10_E11_hoofdstembureau .europeesParlement k = true ∧
    art_E10_E11_hoofdstembureau .provincialeStaten 1 = false ∧ art_E10_E11_hoofdstembureau .provincialeStaten 2 = true ∧ art_E10_E11_hoofdstembureau .gemeenteraad 1 = false := ⟨rfl, rfl, rfl, rfl, rfl⟩

end Wetgeving.Kieswet
