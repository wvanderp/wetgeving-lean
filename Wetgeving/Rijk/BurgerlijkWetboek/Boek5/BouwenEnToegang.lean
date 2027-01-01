import Wetgeving.Rijk.BurgerlijkWetboek.Boek5.Burenrecht

/-!
# Burgerlijk Wetboek Boek 5, titel 4: vensters, overbouw, noodweg en andermans grond gebruiken (art. 5:50, 5:51 en 5:54–5:58)

Bron: BWBR0005288, toestand 1 januari 2024. <https://wetten.overheid.nl/BWBR0005288/2024-01-01>

Afstanden in centimeters. Hoe zwaar iemand wordt benadeeld en of redenen gewichtig zijn, beslist de rechter; dat is invoer.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Vensters en balkons (art. 5:50 en 5:51) -/

/-- Art. 5:50 lid 3: de afstand rechthoekig vanaf de buitenkant van de muur, of bij een uitstekend werk vanaf de buitenste rand. -/
@[artikel "5:50" 3]
def art5_50_afstand (muurTotGrens uitstekend : Nat) : Nat := muurTotGrens - uitstekend

/-- Een venster, balkon of soortgelijk werk bij de grens (art. 5:50 en 5:51). -/
@[artikel "5:50" 1, artikel "5:50" 2, artikel "5:51"]
structure Uitzicht where
  muurTotGrens : Nat
  uitstekend : Nat := 0
  /-- Het geeft uitzicht op het naburige erf. -/
  opBuurerf : Bool := true
  toestemming : Bool := false
  /-- Art. 5:51: een vaststaand en ondoorzichtig venster. -/
  vastEnOndoorzichtig : Bool := false
  /-- Lid 2: het buurerf is, of tussen de erven ligt, een openbare weg of openbaar water. -/
  openbareWegOfWater : Bool := false
  /-- Lid 2: de afstand tot een muur die het uitzicht afsluit. -/
  totMuur : Option Nat := none
  /-- Lid 2, tweede zin: het was vroeger op een van die gronden geoorloofd. -/
  vroegerGeoorloofd : Bool := false
  deriving DecidableEq, Repr

/-- Art. 5:50 lid 1 en 5:51: binnen twee meter, met uitzicht en zonder toestemming, en geen vast ondoorzichtig lichtvenster. -/
@[artikel "5:50" 1, artikel "5:50" 3, artikel "5:51"]
def Uitzicht.ongeoorloofd (u : Uitzicht) : Bool := decide (art5_50_afstand u.muurTotGrens u.uitstekend < 200) && u.opBuurerf && !u.toestemming && !u.vastEnOndoorzichtig

/-- Art. 5:50 lid 2: kan de nabuur zich verzetten? Niet bij een openbare weg of water, een muur binnen twee meter, of als het om een van die redenen eerder mocht. -/
@[artikel "5:50" 1, artikel "5:50" 2]
def Uitzicht.nabuurKanVerzetten (u : Uitzicht) : Bool := u.ongeoorloofd && !(u.openbareWegOfWater || u.totMuur.any (· < 200) || u.vroegerGeoorloofd)

/-- **Een balkon telt vanaf de reling, niet vanaf de muur.** Een raam op 2,5 meter mag, een balkon van 80 centimeter aan dezelfde muur niet. Matglas dat niet open kan mag altijd. -/
theorem art5_50_balkon : Uitzicht.nabuurKanVerzetten { muurTotGrens := 250 } = false ∧ Uitzicht.nabuurKanVerzetten { muurTotGrens := 250, uitstekend := 80 } = true ∧
    (∀ m, Uitzicht.nabuurKanVerzetten { muurTotGrens := m, vastEnOndoorzichtig := true } = false) := by
  refine ⟨by decide, by decide, fun m => by simp [Uitzicht.nabuurKanVerzetten, Uitzicht.ongeoorloofd]⟩

/-- **Een raam op precies twee meter mag, een centimeter dichterbij niet** (art. 5:50 lid 1: "binnen twee meter"). Dat geldt ook voor de rand van een balkon. Voor de muur die het uitzicht afsluit, is het net zo: staat die op precies twee meter van het raam, dan helpt zij niet meer (lid 2). -/
theorem art5_50_tweeMeter : let verzet (u : Uitzicht) := u.nabuurKanVerzetten
    verzet { muurTotGrens := 200 } = false ∧ verzet { muurTotGrens := 199 } = true ∧ verzet { muurTotGrens := 280, uitstekend := 80 } = false ∧ verzet { muurTotGrens := 279, uitstekend := 80 } = true ∧
    verzet { muurTotGrens := 100, totMuur := some 199 } = false ∧ verzet { muurTotGrens := 100, totMuur := some 200 } = true := by decide

/-- **Breekt de buurman zijn muur af, dan mag het raam blijven.** Wie het raam daarna pas maakt, is te laat. -/
theorem art5_50_muurGesloopt (m : Nat) : Uitzicht.nabuurKanVerzetten { muurTotGrens := m, totMuur := some 150 } = false ∧ Uitzicht.nabuurKanVerzetten { muurTotGrens := m, vroegerGeoorloofd := true } = false ∧
    Uitzicht.nabuurKanVerzetten { muurTotGrens := 100 } = true := by
  refine ⟨by simp [Uitzicht.nabuurKanVerzetten], by simp [Uitzicht.nabuurKanVerzetten], by decide⟩

/-- Art. 5:50 lid 4: kan de nabuur "als gevolg van verjaring" geen wegneming meer vorderen, dan mag hij binnen twee meter van het venster niets bouwen dat de ander onredelijk hindert, behalve wat er bij de voltooiing van de verjaring al stond. Kon hij wegneming nooit vorderen, bijvoorbeeld omdat hij toestemming gaf, dan is er niets verjaard en geldt dit lid niet. `vensterSinds`: de dag vanaf wanneer hij wegneming kon vorderen. `uitzichtOp`: hoe het venster en zijn omgeving er op elke dag bij staan. De toestand op de laatste dag van de verjaringstermijn telt: een muur die de nabuur daarna neerzet, maakt het venster niet alsnog "geoorloofd" volgens lid 2. -/
@[artikel "5:50" 4]
def art5_50_nabuurMagBouwen (uitzichtOp : Dag → Uitzicht) (vensterSinds op : Dag) (afstandTotVenster : Nat) (onredelijkeHinder stondErAl : Bool) : Bool :=
  !((Vordering.algemeen vensterSinds).laatsteDag.any (fun laatste => (uitzichtOp laatste).nabuurKanVerzetten) && opheffingVerjaard vensterSinds op && decide (afstandTotVenster < 200) && onredelijkeHinder && !stondErAl)

/-- **Na twintig jaar wint het raam niet alleen zijn plek, maar ook licht.** De dag ervoor mag de buurman er nog een muur voor zetten, en die mag dan blijven. -/
theorem art5_50_licht : let mag := art5_50_nabuurMagBouwen (fun _ => { muurTotGrens := 100 }) (Datum.nr ⟨2004, 2, 8⟩)
    mag (Datum.nr ⟨2024, 2, 8⟩) 150 true false = true ∧ mag (Datum.nr ⟨2024, 2, 9⟩) 150 true false = false ∧ mag (Datum.nr ⟨2024, 2, 9⟩) 199 true false = false ∧
    mag (Datum.nr ⟨2024, 2, 9⟩) 150 true true = true ∧ mag (Datum.nr ⟨2024, 2, 9⟩) 200 true false = true ∧ mag (Datum.nr ⟨2024, 2, 9⟩) 150 false false = true := by decide +kernel

/-- **Wie na de verjaring toch een schutting voor het raam zet, kan daar niets aan ontlenen**: in 2025 komt zij te laat, en ook een tweede bouwwerk mag niet. Stond zij er al in 2015, dan sloot zij het uitzicht af voordat er iets was verjaard, zodat het raam geoorloofd was en lid 4 niet geldt. Raam op een meter van de grens sinds 8 februari 2004, schutting op anderhalve meter van het raam. -/
theorem art5_50_latereSchutting : let raam (schutting : Dag) : Dag → Uitzicht := fun d => { muurTotGrens := 100, totMuur := if schutting ≤ d then some 150 else none }; let mag (schutting : Dag) := art5_50_nabuurMagBouwen (raam schutting) (Datum.nr ⟨2004, 2, 8⟩) (Datum.nr ⟨2026, 1, 1⟩) 150 true false
    mag (Datum.nr ⟨2025, 1, 1⟩) = false ∧ mag (Datum.nr ⟨2024, 2, 9⟩) = false ∧ mag (Datum.nr ⟨2024, 2, 8⟩) = true ∧ mag (Datum.nr ⟨2015, 1, 1⟩) = true := by decide +kernel

/-- **Een raam dat er met toestemming kwam, wint na twintig jaar geen licht.** Er was niets te vorderen en dus is er niets verjaard. Hetzelfde geldt voor een raam aan de openbare weg, voor matglas en voor een raam op meer dan twee meter. -/
theorem art5_50_toestemming (u : Dag → Uitzicht) (h : ∀ d, (u d).nabuurKanVerzetten = false) (s op : Dag) (a : Nat) (o al : Bool) : art5_50_nabuurMagBouwen u s op a o al = true ∧
    Uitzicht.nabuurKanVerzetten { muurTotGrens := 100, toestemming := true } = false ∧ Uitzicht.nabuurKanVerzetten { muurTotGrens := 100, openbareWegOfWater := true } = false ∧
    Uitzicht.nabuurKanVerzetten { muurTotGrens := 100, vastEnOndoorzichtig := true } = false ∧ Uitzicht.nabuurKanVerzetten { muurTotGrens := 201 } = false := by
  refine ⟨by simp [art5_50_nabuurMagBouwen, h], by decide, by decide, by decide, by decide⟩

/-- Art. 5:50 lid 5: de vergoeding "ter zake van een volgens dit artikel ongeoorloofde toestand", alleen voor schade van na het tijdstip waartegen is aangemaand. Lid 2 noemt openingen waartegen de nabuur zich niet kan verzetten "geoorloofd"; die geven dus geen vergoeding. -/
@[artikel "5:50" 5, artikel "5:50" 2]
def Uitzicht.vergoeding (u : Uitzicht) (schade : List (Dag × Nat)) (aangemaandTegen : Option Dag) : Nat := if u.nabuurKanVerzetten then schadeNaAanmaning schade aangemaandTegen else 0

/-- **Voor een raam dat mag, hoeft niemand te betalen, ook niet na een aanmaning.** Voor een raam op een meter van de grens wel, maar alleen voor de schade van daarna. -/
theorem art5_50_geenVergoeding (s : List (Dag × Nat)) (a : Option Dag) : Uitzicht.vergoeding { muurTotGrens := 100, openbareWegOfWater := true } s a = 0 ∧ Uitzicht.vergoeding { muurTotGrens := 100, toestemming := true } s a = 0 ∧
    Uitzicht.vergoeding { muurTotGrens := 100 } s a = schadeNaAanmaning s a := ⟨rfl, rfl, rfl⟩

/-! ## Overbouw en instortingsgevaar (art. 5:54 en 5:55) -/

/-- Een gebouw of werk dat over de grens staat (lid 1) of is gaan overhellen (lid 2). -/
@[artikel "5:54" 1, artikel "5:54" 2, artikel "5:54" 3]
structure Overbouw where
  /-- Wegnemen benadeelt de bouwer "onevenredig veel zwaarder" dan handhaven de eigenaar van het erf. -/
  onevenredigZwaarder : Bool
  /-- Lid 3: het moet al worden geduld krachtens de wet of een rechtshandeling. -/
  dulplicht : Bool := false
  /-- Lid 3: kade trouw of grove schuld bij de bouw of de verkrijging. -/
  kwadeTrouwOfGroveSchuld : Bool := false
  deriving DecidableEq, Repr

/-- Wat de eigenaar van het erf kiest als de vordering slaagt (art. 5:54 lid 1). Beide tegen schadeloosstelling (`Overbouw.uitkomst`). -/
@[artikel "5:54" 1]
inductive Overbouwoplossing where
  | erfdienstbaarheidTotHandhaving
  | overdrachtVanGrond
  deriving DecidableEq, Repr

/-- Art. 5:54: de uitkomst van de vordering, met wat de bouwer daarvoor aan de eigenaar van het erf betaalt. De bouwer kan haar altijd instellen, de eigenaar van het erf kiest de vorm. `schadeErfeigenaar`: zijn schade door deze oplossing; "tegen schadeloosstelling" betekent dat hij die helemaal vergoed krijgt. -/
@[artikel "5:54" 1, artikel "5:54" 2, artikel "5:54" 3]
def Overbouw.uitkomst (o : Overbouw) (keuzeErfeigenaar : Overbouwoplossing) (schadeErfeigenaar : Nat) : Option (Overbouwoplossing × Nat) :=
  if o.onevenredigZwaarder && !o.dulplicht && !o.kwadeTrouwOfGroveSchuld then some (keuzeErfeigenaar, schadeErfeigenaar) else none

/-- De levering die daarna nodig is: beide oplossingen gaan via notaris en register (art. 3:89 en 3:98). -/
def Overbouwoplossing.goed : Overbouwoplossing → Goed
  | .erfdienstbaarheidTotHandhaving => .beperktRecht .erfdienstbaarheid voorbeeldGrond
  | .overdrachtVanGrond => voorbeeldGrond

/-- **Wie bewust op de grond van de buren bouwt, kan niet via art. 5:54 afdwingen dat het blijft staan, hoe duur afbreken ook is.** Bij een eerlijke vergissing kan dat wel, maar hij betaalt de schade van de buurman, die ook de vorm kiest, en er moet een notaris aan te pas komen. Is afbreken niet onevenredig veel zwaarder, of moet de buurman het al dulden, dan geldt het artikel niet. -/
theorem art5_54_vergissing (k : Overbouwoplossing) (s : Nat) (z d b : Bool) (o : Leveringsomstandigheden) : Overbouw.uitkomst ⟨z, d, true⟩ k s = none ∧ Overbouw.uitkomst ⟨true, false, false⟩ k s = some (k, s) ∧ Overbouw.uitkomst ⟨false, d, b⟩ k s = none ∧ Overbouw.uitkomst ⟨z, true, b⟩ k s = none ∧
    k.goed.levering o = [.akteEnInschrijving] := by
  refine ⟨by simp [Overbouw.uitkomst], rfl, by simp [Overbouw.uitkomst], by simp [Overbouw.uitkomst], (art3_89_registergoed _ o).1 (by cases k <;> rfl)⟩

/-- Art. 5:55: bij dreigende instorting die een naburig erf in gevaar brengt, kan de eigenaar daarvan altijd maatregelen vorderen. Schuld of schade is niet nodig. -/
@[artikel "5:55"]
def art5_55_maatregelen (instortingDreigt naburigErfInGevaar : Bool) : Bool := instortingDreigt && naburigErfInGevaar

/-- **De buurman hoeft niet te wachten tot de muur valt.** Een vergoeding (art. 6:162) kan hij pas vragen als er schade is, maatregelen al bij het gevaar. -/
theorem art5_55_nietWachten (g : Gedraging) (t : Bool) : art5_55_maatregelen true true = true ∧ art6_162_lid1_schadevergoeding g t false = false ∧ art5_55_maatregelen true false = false := by
  simp [art5_55_maatregelen, art6_162_lid1_schadevergoeding]

/-! ## Tijdelijk op andermans grond (art. 5:56) -/

/-- Werk waarvoor iemand even op een andere onroerende zaak moet zijn (art. 5:56). -/
@[artikel "5:56"]
structure Werkgebruik where
  noodzakelijk : Bool
  behoorlijkeKennisgeving : Bool
  /-- Er wordt schadeloosgesteld. -/
  schadeloosstelling : Bool
  /-- De eigenaar heeft gewichtige redenen om te weigeren of uit te stellen. -/
  gewichtigeRedenen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 5:56: moet de eigenaar het toestaan? -/
@[artikel "5:56"]
def Werkgebruik.moetToestaan (w : Werkgebruik) : Bool := w.noodzakelijk && w.behoorlijkeKennisgeving && w.schadeloosstelling && !w.gewichtigeRedenen

/-- **De buurman moet de ladder van de schilder toestaan als die nodig is, behoorlijk is aangekondigd en de schade wordt vergoed.** Weigert hij toch, dan schendt hij zijn plicht; dat de schilder dan zonder toestemming het erf op mag, staat er niet. Hij hoeft het niet toe te staan als het alleen handiger is, en ook niet als hij gewichtige redenen heeft om te weigeren of uit te stellen. Zonder die plicht blijft een dicht erf dicht (art. 5:22). -/
theorem art5_56_ladder (k s : Bool) : Werkgebruik.moetToestaan ⟨true, true, true, false⟩ = true ∧ Werkgebruik.moetToestaan ⟨true, true, false, false⟩ = false ∧ Werkgebruik.moetToestaan ⟨true, true, true, true⟩ = false ∧ Werkgebruik.moetToestaan ⟨true, false, s, false⟩ = false ∧ Werkgebruik.moetToestaan ⟨false, k, s, false⟩ = false ∧
    Erftoegang.magBetreden { afgesloten := true } = false := by
  simp [Werkgebruik.moetToestaan, Erftoegang.magBetreden]

/-! ## Noodweg en noodleiding (art. 5:57 en 5:58) -/

/-- Waarvoor een ingesloten erf de buren nodig heeft (art. 5:57 lid 1 en 5:58 lid 1). -/
@[artikel "5:57" 1, artikel "5:58" 1]
inductive Noodvoorziening where
  /-- Een weg; `behoorlijkeToegang`: het erf heeft al een behoorlijke toegang tot een openbare weg of vaarwater. -/
  | weg (behoorlijkeToegang : Bool)
  /-- Een leiding voor water, elektriciteit, gas of warmte. `eldersBeschikbaar`: het staat elders te zijner beschikking; `ookZonderLeiding`: het erf heeft het ook zonder deze leiding, bijvoorbeeld door een aansluiting in de straat. -/
  | leiding (eldersBeschikbaar ookZonderLeiding : Bool)
  deriving DecidableEq, Repr

/-- Art. 5:57 lid 5, ook voor leidingen (art. 5:58 lid 2): is de voorziening (nog) nodig? Een leiding is dat niet meer als het erf er zonder kan, en ook niet als er elders niets meer te halen valt. -/
@[artikel "5:57" 1, artikel "5:57" 5, artikel "5:58" 2]
def Noodvoorziening.nodig : Noodvoorziening → Bool
  | .weg toegang => !toegang
  | .leiding elders zonder => elders && !zonder

/-- Art. 5:57 lid 1 en 5:58 lid 1: toewijsbaar "tegen vooraf te betalen of te verzekeren" schadevergoeding. `tegenVergoedingVooraf`: de toewijzing gebeurt onder die voorwaarde; bij de vordering hoeft nog niet te zijn betaald. Leeskeuze: een leiding moet ook nodig zijn. Lid 1 van art. 5:58 vraagt alleen dat de eigenaar "wil aanvoeren", maar een leiding die niet nodig is, zou door lid 2 meteen weer vervallen, en art. 5:57 lid 5 spreekt van "niet meer nodig". Andere lezing, naar de letter: wie van zijn eigen bron elders gebruik wil maken, kan de leiding vorderen, ook als hij een aansluiting in de straat heeft. -/
@[artikel "5:57" 1, artikel "5:58" 1]
def Noodvoorziening.toewijsbaar (n : Noodvoorziening) (tegenVergoedingVooraf : Bool) : Bool := n.nodig && tegenVergoedingVooraf

/-- Art. 5:57 lid 1 en 5:58 lid 1: mag een toegewezen weg of leiding in gebruik worden genomen? Leeskeuze: "vooraf" is voor dat gebruik. Andere lezing: al voor de aanwijzing zelf. -/
@[artikel "5:57" 1, artikel "5:58" 1]
def Noodvoorziening.magInGebruik (n : Noodvoorziening) (toegewezen betaaldOfVerzekerd : Bool) : Bool := n.nodig && toegewezen && betaaldOfVerzekerd

/-- **De rechter kan de noodweg toewijzen voordat er is betaald, maar de eigenaar mag er pas over als de vergoeding is betaald of verzekerd.** -/
theorem art5_57_vooraf (n : Noodvoorziening) (h : n.nodig = true) (t : Bool) : n.toewijsbaar true = true ∧ n.magInGebruik true false = false ∧ n.magInGebruik true true = true ∧ n.magInGebruik false t = false ∧ (Noodvoorziening.weg true).magInGebruik true true = false := by
  simp [Noodvoorziening.toewijsbaar, Noodvoorziening.magInGebruik, h]
  rfl

/-- Art. 5:57 lid 5, ook voor leidingen (art. 5:58 lid 2): de voorziening bestaat zolang zij nodig is, hoelang zij er ook al ligt. -/
@[artikel "5:57" 5, artikel "5:58" 2]
def Noodvoorziening.bestaatNog (nu : Noodvoorziening) (_jaren : Nat) : Bool := nu.nodig

/-- **Een noodweg wordt nooit blijvend**: zolang hij nodig is kan de eigenaar hem afdwingen, maar komt er een nieuwe straat langs het erf, dan is hij na vijftig jaar net zo snel weg als na een dag. Door verjaring ontstaat wel een erfdienstbaarheid, na tien jaar te goeder trouw (art. 3:99). -/
theorem art5_57_nieuweStraat (j : Nat) : (Noodvoorziening.weg true).bestaatNog j = false ∧ (Noodvoorziening.weg false).bestaatNog j = true ∧ (Noodvoorziening.weg false).toewijsbaar false = false ∧
    (Noodvoorziening.weg false).toewijsbaar true = true ∧ art3_99_jaren (.beperktRecht .erfdienstbaarheid voorbeeldGrond) = 10 := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Krijgt het erf een eigen aansluiting in de straat, dan vervalt de leiding door de tuin van de buren**, ook als de oude bron er nog is. Zonder zo'n aansluiting blijft zij, en valt er elders niets te halen, dan is er ook geen leiding nodig. -/
theorem art5_58_eigenAansluiting (j : Nat) (b : Bool) : (Noodvoorziening.leiding true true).bestaatNog j = false ∧ (Noodvoorziening.leiding true false).bestaatNog j = true ∧ (Noodvoorziening.leiding false b).bestaatNog j = false ∧
    (Noodvoorziening.leiding true false).toewijsbaar true = true ∧ (Noodvoorziening.leiding true false).toewijsbaar false = false ∧ (Noodvoorziening.leiding true true).toewijsbaar true = false := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Een naburig erf waarover de noodweg kan lopen (art. 5:57 lid 3). -/
@[artikel "5:57" 3]
structure Noodwegerf where
  naam : String
  /-- Vroeger één geheel met het ingesloten erf, en door een rechtshandeling van een andere eigenaar geworden, terwijl het zelf aan de weg grenst of toegang heeft. -/
  afgescheidenMetToegang : Bool := false
  /-- Overlast van de weg en omweg samen, zoals de rechter die weegt. -/
  last : Nat
  deriving DecidableEq, Repr

/-- Art. 5:57 lid 3, ook voor leidingen (art. 5:58 lid 2): welke erven het eerst in aanmerking komen: het afgescheiden deel als dat er is, en anders de erven met de minste last. -/
@[artikel "5:57" 3, artikel "5:58" 2]
def noodwegkandidaten (erven : List Noodwegerf) : List Noodwegerf :=
  let afgescheiden := erven.filter (·.afgescheidenMetToegang)
  if afgescheiden.isEmpty then erven.filter fun e => erven.all (e.last ≤ ·.last) else afgescheiden

/-- **Wie zijn voorste perceel verkoopt en zichzelf insluit, moet bij de koper zijn en niet bij de andere buren**, ook als de weg daar korter is. -/
theorem art5_57_afgescheiden (koper : Noodwegerf) (buren : List Noodwegerf) (h : koper.afgescheidenMetToegang = true) (hb : ∀ b ∈ buren, b.afgescheidenMetToegang = false) :
    noodwegkandidaten (koper :: buren) = [koper] ∧ (noodwegkandidaten [⟨"west", false, 30⟩, ⟨"oost", false, 20⟩]).map (·.naam) = ["oost"] := by
  have : buren.filter (·.afgescheidenMetToegang) = [] := by simpa [List.filter_eq_nil_iff] using hb
  exact ⟨by simp [noodwegkandidaten, h, this], by decide⟩

/-- Art. 5:57 lid 2 en 4 (en 5:58 lid 2): bij onvoorziene omstandigheden met een grotere last kan de rechter de vergoeding verhogen, tot de werkelijke schade; bij gewijzigde plaatselijke omstandigheden kan hij de weg verleggen, op vordering
van een onmiddellijk belanghebbende eigenaar. Eerst de hoogste vergoeding, dan of verleggen kan. -/
@[artikel "5:57" 2, artikel "5:57" 4, artikel "5:58" 2]
def noodwegAanpassing (vergoeding werkelijkeSchade : Nat) (onvoorzien omstandighedenGewijzigd wenselijk belanghebbendeEigenaar : Bool) : Nat × Bool :=
  (if onvoorzien then max vergoeding werkelijkeSchade else vergoeding, omstandighedenGewijzigd && wenselijk && belanghebbendeEigenaar)

/-- **De vergoeding kan omhoog en nooit omlaag**, ook als de noodweg nauwelijks wordt gebruikt. -/
theorem art5_57_nietOmlaag (v s : Nat) (a b c d : Bool) : v ≤ (noodwegAanpassing v s a b c d).1 ∧ (noodwegAanpassing v (v + 1) false b c d).1 = v ∧ (noodwegAanpassing v (v + 1) true b c d).1 = v + 1 := by
  refine ⟨?_, rfl, by simp [noodwegAanpassing]⟩
  simp only [noodwegAanpassing]; split
  · exact Nat.le_max_left _ _
  · exact Nat.le_refl _

/-- **Een noodweg wordt niet verlegd omdat iemand dat prettiger vindt** (art. 5:57 lid 4): de omgeving moet zijn veranderd, dat moet het verleggen wenselijk maken, en een onmiddellijk belanghebbende eigenaar moet het vorderen. Ontbreekt een van de drie, dan blijft de weg liggen. -/
theorem art5_57_verleggen (v s : Nat) (o : Bool) : let verlegd (gewijzigd wenselijk eigenaar : Bool) := (noodwegAanpassing v s o gewijzigd wenselijk eigenaar).2
    verlegd true true true = true ∧ verlegd false true true = false ∧ verlegd true false true = false ∧ verlegd true true false = false := ⟨rfl, rfl, rfl, rfl⟩

end Wetgeving.BurgerlijkWetboek
