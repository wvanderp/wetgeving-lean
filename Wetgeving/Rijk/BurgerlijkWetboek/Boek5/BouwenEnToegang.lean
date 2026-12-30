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

/-- **Breekt de buurman zijn muur af, dan mag het raam blijven.** Wie het raam daarna pas maakt, is te laat. -/
theorem art5_50_muurGesloopt (m : Nat) : Uitzicht.nabuurKanVerzetten { muurTotGrens := m, totMuur := some 150 } = false ∧ Uitzicht.nabuurKanVerzetten { muurTotGrens := m, vroegerGeoorloofd := true } = false ∧
    Uitzicht.nabuurKanVerzetten { muurTotGrens := 100 } = true := by
  refine ⟨by simp [Uitzicht.nabuurKanVerzetten], by simp [Uitzicht.nabuurKanVerzetten], by decide⟩

/-- Art. 5:50 lid 4: is de vordering tot wegneming verjaard, dan mag de nabuur binnen twee meter van het venster niets bouwen dat de ander onredelijk hindert, behalve wat er bij de voltooiing van de verjaring al stond. -/
@[artikel "5:50" 4]
def art5_50_nabuurMagBouwen (vensterSinds op : Dag) (afstandTotVenster : Nat) (onredelijkeHinder stondErAl : Bool) : Bool :=
  !(opheffingVerjaard vensterSinds op && decide (afstandTotVenster < 200) && onredelijkeHinder && !stondErAl)

/-- **Na twintig jaar wint het raam niet alleen zijn plek, maar ook licht.** De dag ervoor mag de buurman er nog een muur voor zetten, en die mag dan blijven. -/
theorem art5_50_licht : let raam := Datum.nr ⟨2004, 2, 8⟩
    art5_50_nabuurMagBouwen raam (Datum.nr ⟨2024, 2, 8⟩) 50 true false = true ∧ art5_50_nabuurMagBouwen raam (Datum.nr ⟨2024, 2, 9⟩) 50 true false = false ∧
    art5_50_nabuurMagBouwen raam (Datum.nr ⟨2024, 2, 9⟩) 50 true true = true ∧ art5_50_nabuurMagBouwen raam (Datum.nr ⟨2024, 2, 9⟩) 200 true false = true := by decide +kernel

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

/-- Wat de eigenaar van het erf kiest als de vordering slaagt (art. 5:54 lid 1). Beide tegen schadeloosstelling. -/
@[artikel "5:54" 1]
inductive Overbouwoplossing where
  | erfdienstbaarheidTotHandhaving
  | overdrachtVanGrond
  deriving DecidableEq, Repr

/-- Art. 5:54: de uitkomst van de vordering. De bouwer kan haar altijd instellen, de eigenaar van het erf kiest de vorm. -/
@[artikel "5:54" 1, artikel "5:54" 2, artikel "5:54" 3]
def Overbouw.uitkomst (o : Overbouw) (keuzeErfeigenaar : Overbouwoplossing) : Option Overbouwoplossing :=
  if o.onevenredigZwaarder && !o.dulplicht && !o.kwadeTrouwOfGroveSchuld then some keuzeErfeigenaar else none

/-- De levering die daarna nodig is: beide oplossingen gaan via notaris en register (art. 3:89 en 3:98). -/
def Overbouwoplossing.goed : Overbouwoplossing → Goed
  | .erfdienstbaarheidTotHandhaving => .beperktRecht .erfdienstbaarheid voorbeeldGrond
  | .overdrachtVanGrond => voorbeeldGrond

/-- **Wie bewust op de grond van de buren bouwt, moet afbreken, hoe duur ook.** Bij een eerlijke vergissing mag het blijven, maar de keuze is aan de buurman en er moet een notaris aan te pas komen. -/
theorem art5_54_vergissing (k : Overbouwoplossing) (z d : Bool) (o : Leveringsomstandigheden) : Overbouw.uitkomst ⟨z, d, true⟩ k = none ∧ Overbouw.uitkomst ⟨true, false, false⟩ k = some k ∧
    k.goed.levering o = [.akteEnInschrijving] := by
  refine ⟨by simp [Overbouw.uitkomst], rfl, (art3_89_registergoed _ o).1 (by cases k <;> rfl)⟩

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

/-- **De schilder mag zijn ladder bij de buren zetten, maar niet zonder het te vragen**, en ook niet als het alleen handiger is. Zonder die plicht blijft een dicht erf dicht (art. 5:22). -/
theorem art5_56_ladder (k s : Bool) : Werkgebruik.moetToestaan ⟨true, true, true, false⟩ = true ∧ Werkgebruik.moetToestaan ⟨true, false, s, false⟩ = false ∧ Werkgebruik.moetToestaan ⟨false, k, s, false⟩ = false ∧
    Erftoegang.magBetreden { afgesloten := true } = false := by
  simp [Werkgebruik.moetToestaan, Erftoegang.magBetreden]

/-! ## Noodweg en noodleiding (art. 5:57 en 5:58) -/

/-- Waarvoor een ingesloten erf de buren nodig heeft (art. 5:57 lid 1 en 5:58 lid 1). -/
@[artikel "5:57" 1, artikel "5:58" 1]
inductive Noodvoorziening where
  /-- Een weg; `behoorlijkeToegang`: het erf heeft al een behoorlijke toegang tot een openbare weg of vaarwater. -/
  | weg (behoorlijkeToegang : Bool)
  /-- Een leiding voor water, elektriciteit, gas of warmte dat elders te zijner beschikking staat. -/
  | leiding (eldersBeschikbaar : Bool)
  deriving DecidableEq, Repr

/-- Art. 5:57 lid 1, 2 en 5 en 5:58: is de voorziening nodig? -/
@[artikel "5:57" 1, artikel "5:57" 5, artikel "5:58" 1]
def Noodvoorziening.nodig : Noodvoorziening → Bool
  | .weg toegang => !toegang
  | .leiding elders => elders

/-- Art. 5:57 lid 1 en 5:58 lid 1: toewijsbaar tegen schadevergoeding die vooraf is betaald of verzekerd. -/
@[artikel "5:57" 1, artikel "5:58" 1]
def Noodvoorziening.toewijsbaar (n : Noodvoorziening) (vergoedingVoorafBetaaldOfVerzekerd : Bool) : Bool := n.nodig && vergoedingVoorafBetaaldOfVerzekerd

/-- Art. 5:57 lid 5, ook voor leidingen (art. 5:58 lid 2): de voorziening bestaat zolang zij nodig is, hoelang zij er ook al ligt. -/
@[artikel "5:57" 5, artikel "5:58" 2]
def Noodvoorziening.bestaatNog (nu : Noodvoorziening) (_jaren : Nat) : Bool := nu.nodig

/-- **Een noodweg wordt nooit een recht**: komt er een nieuwe straat langs het erf, dan is hij na vijftig jaar net zo snel weg als na een dag. Door verjaring ontstaat wel een erfdienstbaarheid, na tien jaar te goeder trouw (art. 3:99). -/
theorem art5_57_nieuweStraat (j : Nat) : (Noodvoorziening.weg true).bestaatNog j = false ∧ (Noodvoorziening.weg false).bestaatNog j = true ∧ (Noodvoorziening.weg false).toewijsbaar false = false ∧
    (Noodvoorziening.leiding true).toewijsbaar true = true ∧ art3_99_jaren (.beperktRecht .erfdienstbaarheid voorbeeldGrond) = 10 := ⟨rfl, rfl, rfl, rfl, rfl⟩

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

end Wetgeving.BurgerlijkWetboek
