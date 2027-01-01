import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Agentuur
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.ArbeidAlgemeen
import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.Franchise

/-!
# Burgerlijk Wetboek Boek 7, titel 10, afdeling 5: concurrentiebeding en nevenwerk (art. 7:653 en 7:653a)

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

Art. 7:653 gaat over werk na het einde van de overeenkomst, art. 7:653a over werk voor anderen tijdens de overeenkomst. Boete en proeftijd staan in `ArbeidBedingen.lean`.

**Lezingen.**
1. *"slechts geldig indien" (7:653 lid 1).* Ontbreekt een eis, dan is het beding nietig. Andere lezing: het is vernietigbaar, omdat de eisen de werknemer beschermen (art. 3:40 lid 2).
2. *Meerderjarig (7:653 lid 1 onder b).* De leeftijd telt op de dag waarop het beding is overeengekomen; achttien worden herstelt het niet. Andere lezing: wie na zijn achttiende verder werkt, is alsnog gebonden.
3. *Motivering (7:653 lid 2).* De motivering staat bij het beding zelf; een reden die later wordt gegeven, telt niet. Of de belangen er werkelijk zijn, toetst de rechter daarna volgens lid 3 onder a. Andere lezing: ook een latere motivering is genoeg.
4. *Vergoeding (7:653 lid 5).* Alleen over dagen waarop de werknemer nog aan het beding vastzit. Kan de werkgever er geen rechten aan ontlenen of is het vernietigd, dan is er geen beperking om te vergoeden. Andere lezing: de rechter kan ook dan een vergoeding bepalen, omdat de werknemer zich aan het beding hield.
5. *Beiden ernstig verwijtbaar (7:653 lid 4 en 5).* Het einde kan het gevolg zijn van gedrag van allebei. Dan gelden beide leden: geen rechten voor de werkgever en geen vergoeding voor de werknemer. Andere lezing: alleen het zwaarste verwijt telt.
6. *Objectieve reden (7:653a lid 1).* De reden hoeft niet in het beding te staan, want de tekst zegt "kan worden gerechtvaardigd". Door "tenzij" moet de werkgever haar bewijzen. Andere lezing: zij moet bij het aangaan al zijn gegeven.

**Invoer.** Open normen: zwaarwegende bedrijfs- of dienstbelangen, onbillijke benadeling, ernstig verwijtbaar handelen of nalaten, "in belangrijke mate", de objectieve reden, en de hoogte van de vergoeding, die de rechter "naar billijkheid" bepaalt.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Wanneer het concurrentiebeding geldig is (art. 7:653 lid 1 en 2) -/

/-- De motivering bij een concurrentiebeding in een tijdelijke overeenkomst (art. 7:653 lid 2). -/
@[artikel "7:653" 2]
structure Bedingmotivering where
  /-- "bij dat beding opgenomen" -/
  bijBeding : Bool := true
  schriftelijk : Bool := true
  /-- "van de werkgever" -/
  vanWerkgever : Bool := true
  /-- Uit de motivering "blijkt dat het beding noodzakelijk is vanwege zwaarwegende bedrijfs- of dienstbelangen". -/
  noodzaakBlijkt : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:653 lid 2: is de motivering goed genoeg? -/
@[artikel "7:653" 2]
def Bedingmotivering.voldoet (m : Bedingmotivering) : Bool := m.bijBeding && m.schriftelijk && m.vanWerkgever && m.noodzaakBlijkt

/-- Een beding "waarbij deze laatste wordt beperkt in zijn bevoegdheid om na het einde van de overeenkomst op zekere wijze werkzaam te zijn" (art. 7:653 lid 1). Ook een verbod om klanten te benaderen kan zo'n beding zijn. -/
@[artikel "7:653" 1, artikel "7:653" 2]
structure Werknemersconcurrentiebeding where
  /-- Voor welke tijd de arbeidsovereenkomst is aangegaan. -/
  duur : Werkduur
  schriftelijk : Bool := true
  geboren : Datum
  /-- De dag waarop het beding is overeengekomen. -/
  overeengekomen : Datum
  /-- De werknemer was toen meerderjarig verklaard (art. 1:253ha). -/
  meerderjarigVerklaard : Bool := false
  motivering : Option Bedingmotivering := none
  deriving DecidableEq, Repr

/-- Art. 7:653 lid 1 onder b: schriftelijk, en met een werknemer die toen meerderjarig was (art. 1:233). -/
@[artikel "7:653" 1, artikel "1:233"]
def Werknemersconcurrentiebeding.onderdeelB (b : Werknemersconcurrentiebeding) : Bool := b.schriftelijk && !art1_233_minderjarig b.geboren b.overeengekomen b.meerderjarigVerklaard

/-- Art. 7:653 lid 1 onder a en lid 2: een vaste overeenkomst, of een tijdelijke met een goede motivering. Lid 2 wijkt alleen af van onderdeel a; onderdeel b blijft ook bij een tijdelijke overeenkomst nodig. -/
@[artikel "7:653" 1, artikel "7:653" 2]
def Werknemersconcurrentiebeding.onderdeelAOfLid2 (b : Werknemersconcurrentiebeding) : Bool := match b.duur with
  | .onbepaald => true
  | .bepaald => b.motivering.any (·.voldoet)
  | .geen => false

/-- Art. 7:653 lid 1 en 2 met 3:40 lid 2: hoe staat het beding ervoor (lezing 1)? -/
@[artikel "7:653" 1, artikel "7:653" 2]
def Werknemersconcurrentiebeding.geldigheid (b : Werknemersconcurrentiebeding) : Geldigheid := if b.onderdeelB && b.onderdeelAOfLid2 then .geldig else ({} : Wetsstrijd).gevolg .meerzijdig

/-- Een beding in een vast contract met iemand van twintig. -/
def voorbeeldConcurrentie : Werknemersconcurrentiebeding := { duur := .onbepaald, geboren := ⟨2006, 5, 10⟩, overeengekomen := ⟨2026, 6, 1⟩ }

/-- **In een vast contract is papier genoeg, in een tijdelijk contract moet de werkgever er ook bij schrijven waarom het nodig is.** Ontbreekt één deel van die motivering, dan is het beding nietig. Zij vervangt het schriftelijke beding niet. -/
theorem art7_653_lid1_lid2 : let v := voorbeeldConcurrentie; let t := { v with duur := .bepaald }
    v.geldigheid = .geldig ∧ { v with schriftelijk := false }.geldigheid = .nietig ∧ t.geldigheid = .nietig ∧ { t with motivering := some {} }.geldigheid = .geldig ∧ { t with motivering := some {}, schriftelijk := false }.geldigheid = .nietig ∧
    { t with motivering := some {}, geboren := ⟨2010, 5, 10⟩ }.geldigheid = .nietig ∧ { v with duur := .geen, motivering := some {} }.geldigheid = .nietig ∧
    (∀ m ∈ [({ bijBeding := false } : Bedingmotivering), { schriftelijk := false }, { vanWerkgever := false }, { noodzaakBlijkt := false }], { t with motivering := some m }.geldigheid = .nietig) := by decide +kernel

/-- **Een zeventienjarige kan wel een baan aannemen, maar geen concurrentiebeding tekenen.** Voor de arbeidsovereenkomst is zestien genoeg (art. 7:612 lid 1), voor het beding telt de achttiende verjaardag, of de verklaring dat iemand meerderjarig is. -/
theorem art7_653_lid1_minderjarig : let b (op : Datum) : Werknemersconcurrentiebeding := { voorbeeldConcurrentie with geboren := ⟨2008, 6, 1⟩, overeengekomen := op }
    art7_612_bekwaam ⟨2008, 6, 1⟩ ⟨2026, 5, 31⟩ = some true ∧ (b ⟨2026, 5, 31⟩).geldigheid = .nietig ∧ (b ⟨2026, 6, 1⟩).geldigheid = .geldig ∧ { b ⟨2026, 5, 31⟩ with meerderjarigVerklaard := true }.geldigheid = .geldig := by decide +kernel

/-! ## Wat de rechter kan, en wat ervan overblijft (art. 7:653 lid 3 tot en met 5) -/

/-- Wat de rechter met het beding doet (art. 7:653 lid 3). -/
@[artikel "7:653" 3]
inductive Bedingvernietiging where
  | geheel
  /-- Een deel vervalt. `totEnMet`: de laatste dag waarop de rest nog geldt; `none`: de duur blijft, maar bijvoorbeeld het gebied wordt kleiner. -/
  | gedeeltelijk (totEnMet : Option Dag)
  deriving DecidableEq, Repr

/-- Een concurrentiebeding na het einde van de arbeidsovereenkomst. -/
@[artikel "7:653" 3, artikel "7:653" 4, artikel "7:653" 5]
structure Concurrentiegeval where
  beding : Werknemersconcurrentiebeding
  /-- De laatste dag van de arbeidsovereenkomst. -/
  einde : Dag
  /-- De laatste dag waarop het beding volgens de afspraak geldt; `none`: er is geen einde afgesproken. De wet noemt geen langste duur. -/
  geldtTotEnMet : Option Dag := none
  /-- Lid 3 onder a: het beding is werkelijk noodzakelijk "vanwege zwaarwegende bedrijfs- of dienstbelangen". -/
  noodzakelijk : Bool := true
  /-- Lid 3 onder b: de werknemer wordt "in verhouding tot het te beschermen belang van de werkgever … onbillijk … benadeeld". -/
  onbillijkBenadeeld : Bool := false
  /-- Wat de rechter vernietigde. -/
  uitspraak : Option Bedingvernietiging := none
  /-- Lid 4 en 5: van wie het ernstig verwijtbare handelen of nalaten komt waarvan "het eindigen of niet voortzetten van de arbeidsovereenkomst het gevolg is". -/
  eindeDoorVerwijtVan : List Arbeidspartij := []
  /-- Lid 5: het beding belemmert de werknemer "in belangrijke mate" om anders dan in dienst van de werkgever werkzaam te zijn. -/
  belemmertInBelangrijkeMate : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:653 lid 3: kan de rechter het beding zo vernietigen ? Onderdeel a geldt alleen voor het beding van lid 2, in een tijdelijke overeenkomst, en geeft alleen gehele vernietiging; onderdeel b geldt voor elk beding. Een nietig beding valt niet meer te vernietigen. -/
@[artikel "7:653" 3]
def Concurrentiegeval.kanVernietigen (g : Concurrentiegeval) (v : Bedingvernietiging) : Bool := g.beding.geldigheid == .geldig && match v with
  | .geheel => (g.beding.duur == .bepaald && !g.noodzakelijk) || g.onbillijkBenadeeld
  | .gedeeltelijk _ => g.onbillijkBenadeeld

/-- Art. 7:653 lid 4: kan de werkgever aan het beding geen rechten ontlenen? -/
@[artikel "7:653" 4]
def Concurrentiegeval.geenRechten (g : Concurrentiegeval) : Bool := g.eindeDoorVerwijtVan.contains .werkgever

/-- Art. 7:653 lid 1 tot en met 4: zit de werknemer op dag `op` aan het beding vast? -/
@[artikel "7:653" 1, artikel "7:653" 3, artikel "7:653" 4]
def Concurrentiegeval.bindtOp (g : Concurrentiegeval) (op : Dag) : Bool :=
  g.beding.geldigheid == .geldig && !g.geenRechten && decide (g.einde < op) && g.geldtTotEnMet.all (op ≤ ·) && match g.uitspraak.filter g.kanVernietigen with
    | none => true
    | some .geheel => false
    | some (.gedeeltelijk t) => t.all (op ≤ ·)

/-- Art. 7:653 lid 5: de vergoeding over dag `op` (lezing 4 en 5). `naarBillijkheid`: het bedrag per dag dat de rechter bepaalt; hij "kan" dat, en `none` zegt dat hij het niet doet. -/
@[artikel "7:653" 5]
def Concurrentiegeval.vergoeding (g : Concurrentiegeval) (naarBillijkheid : Option Nat) (op : Dag) : Nat :=
  if g.bindtOp op && g.belemmertInBelangrijkeMate && !g.eindeDoorVerwijtVan.contains .werknemer then naarBillijkheid.getD 0 else 0

/-- Een geldig beding van een jaar: de overeenkomst eindigde op dag 1000 en het beding geldt tot en met dag 1365. -/
def voorbeeldNaEinde : Concurrentiegeval := { beding := voorbeeldConcurrentie, einde := 1000, geldtTotEnMet := some 1365 }

/-- **Is een beding in een tijdelijk contract toch niet nodig, dan kan de rechter het alleen helemaal vernietigen; is het onbillijk, dan ook voor een deel.** Bij een vast contract speelt de noodzaak geen rol, alleen de onbillijkheid. Zonder grond kan hij niets, en een nietig beding valt niet te vernietigen. -/
theorem art7_653_lid3_gronden (t : Option Dag) : let v := voorbeeldNaEinde; let b : Concurrentiegeval := { v with beding := { voorbeeldConcurrentie with duur := .bepaald, motivering := some {} } }
    let kan (g : Concurrentiegeval) := (g.kanVernietigen .geheel, g.kanVernietigen (.gedeeltelijk t))
    kan b = (false, false) ∧ kan { b with noodzakelijk := false } = (true, false) ∧ kan { b with onbillijkBenadeeld := true } = (true, true) ∧ kan v = (false, false) ∧ kan { v with noodzakelijk := false } = (false, false) ∧
    kan { v with onbillijkBenadeeld := true } = (true, true) ∧ kan { b with beding := { b.beding with motivering := none }, noodzakelijk := false, onbillijkBenadeeld := true } = (false, false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

/-- **Het beding begint de dag na het einde en duurt zolang als afgesproken, of zolang de rechter het laat staan.** Vernietigt hij het geheel, dan is de werknemer meteen vrij; een uitspraak zonder grond telt niet. -/
theorem art7_653_bindt : let g := voorbeeldNaEinde; let o : Concurrentiegeval := { g with onbillijkBenadeeld := true }
    [1000, 1001, 1365, 1366].map g.bindtOp = [false, true, true, false] ∧ { g with geldtTotEnMet := none }.bindtOp 9000 = true ∧ { o with uitspraak := some .geheel }.bindtOp 1001 = false ∧
    [1180, 1181].map { o with uitspraak := some (.gedeeltelijk (some 1180)) }.bindtOp = [true, false] ∧ { o with uitspraak := some (.gedeeltelijk none) }.bindtOp 1365 = true ∧ { g with uitspraak := some .geheel }.bindtOp 1001 = true ∧
    { g with beding := { g.beding with schriftelijk := false } }.bindtOp 1001 = false := by decide +kernel

/-- **Gaat de werkgever zwaar over de schreef, dan is de werknemer vrij om overal te werken; doet de werknemer dat, dan blijft hij gebonden en krijgt hij geen vergoeding.** Een vergoeding is er alleen als het beding hem in belangrijke mate belemmert, en alleen zolang het geldt. Deden beiden het, dan is er geen verbod en geen vergoeding. -/
theorem art7_653_lid4_lid5 : let g : Concurrentiegeval := { voorbeeldNaEinde with belemmertInBelangrijkeMate := true }; let door (l : List Arbeidspartij) : Concurrentiegeval := { g with eindeDoorVerwijtVan := l }
    [1000, 1001, 1365, 1366].map (g.vergoeding (some 5000)) = [0, 5000, 5000, 0] ∧ g.vergoeding none 1001 = 0 ∧ voorbeeldNaEinde.vergoeding (some 5000) 1001 = 0 ∧
    (door [.werkgever]).bindtOp 1001 = false ∧ (door [.werkgever]).vergoeding (some 5000) 1001 = 0 ∧ (door [.werknemer]).bindtOp 1001 = true ∧ (door [.werknemer]).vergoeding (some 5000) 1001 = 0 ∧
    (door [.werkgever, .werknemer]).bindtOp 1001 = false ∧ (door [.werkgever, .werknemer]).vergoeding (some 5000) 1001 = 0 := by decide +kernel

/-! ## Naast de handelsagent en de franchisenemer (art. 7:443 en 7:920) -/

/-- **Alleen voor een werknemer noemt de wet geen langste duur.** Alle drie de bedingen moeten op papier staan. Een beding van drie jaar na 31 december 2026 is bij een franchisenemer nietig (ten hoogste een jaar), houdt bij een handelsagent na twee jaar op, en bindt een werknemer de volle drie jaar, tenzij de
rechter ingrijpt. -/
theorem art7_653_naast_443_920 : let einde := Datum.nr ⟨2026, 12, 31⟩; let drieJaar := Datum.nr ⟨2029, 12, 31⟩
    let w : Concurrentiegeval := { beding := voorbeeldConcurrentie, einde := einde, geldtTotEnMet := some drieJaar }
    let f : Franchiseconcurrentiebeding := { eindeFranchise := einde, geldtTotEnMet := drieJaar, gebied := ["Delft"], exploitatiegebied := ["Delft"] }
    f.geldigheid {} = .nietig ∧ { f with geldtTotEnMet := Datum.nr ⟨2027, 12, 31⟩ }.geldigheid {} = .geldig ∧ { f with geldtTotEnMet := Datum.nr ⟨2027, 12, 31⟩, opSchrift := false }.geldigheid {} = .nietig ∧
    art7_443_lid2_geldtOp einde drieJaar (Datum.nr ⟨2028, 12, 31⟩) = true ∧ art7_443_lid2_geldtOp einde drieJaar (Datum.nr ⟨2029, 1, 1⟩) = false ∧ art7_443_lid1_geldig false true true = false ∧
    w.bindtOp (Datum.nr ⟨2029, 1, 1⟩) = true ∧ w.bindtOp drieJaar = true ∧ w.bindtOp (drieJaar + 1) = false ∧ { w with beding := { w.beding with schriftelijk := false } }.bindtOp drieJaar = false := by decide +kernel

/-- **Voor onbillijke benadeling geldt bij werknemer en handelsagent dezelfde maat, maar de agent moet er zelf om vragen.** Art. 7:443 lid 4 noemt dat verzoek, art. 7:653 lid 3 niet. -/
theorem art7_653_lid3_naast_443_lid4 (g : Concurrentiegeval) (hg : g.beding.geldigheid = .geldig) (t : Option Dag) : g.kanVernietigen (.gedeeltelijk t) = art7_443_lid4_tenietDoen true g.onbillijkBenadeeld ∧
    art7_443_lid4_tenietDoen false g.onbillijkBenadeeld = false ∧ (g.beding.duur = .onbepaald → g.kanVernietigen .geheel = art7_443_lid4_tenietDoen true g.onbillijkBenadeeld) := by
  refine ⟨by simp [Concurrentiegeval.kanVernietigen, art7_443_lid4_tenietDoen, hg], rfl, fun h => ?_⟩
  have : (Werkduur.onbepaald == Werkduur.bepaald) = false := by decide
  simp [Concurrentiegeval.kanVernietigen, art7_443_lid4_tenietDoen, hg, h, this]

/-- **Een principaal die zonder toestemming, zonder dringende reden en zonder de termijn beëindigt, kan aan het beding geen rechten ontlenen; bij een werkgever telt alleen of het einde het gevolg is van zijn ernstig verwijtbaar handelen of nalaten.** Dat van de werknemer neemt de werkgever niets af. -/
theorem art7_653_lid4_naast_443_lid3 (gemeld : Bool) : (Bedingeinde.doorPrincipaal true false false gemeld).geenRechten = true ∧ voorbeeldNaEinde.geenRechten = false ∧ { voorbeeldNaEinde with eindeDoorVerwijtVan := [.werkgever] }.geenRechten = true ∧
    { voorbeeldNaEinde with eindeDoorVerwijtVan := [.werknemer] }.geenRechten = false := by cases gemeld <;> decide

/-! ## Werken voor een ander naast de baan (art. 7:653a) -/

/-- Een beding over ander werk tijdens de arbeidsovereenkomst (art. 7:653a lid 1). -/
@[artikel "7:653a" 1]
structure Nevenwerkbeding where
  /-- De werkgever "verbiedt" het andere werk. -/
  verbiedt : Bool := false
  /-- "of beperkt" het, bijvoorbeeld door vooraf toestemming te eisen. -/
  beperkt : Bool := false
  /-- Het gaat om arbeid "voor anderen". -/
  voorAnderen : Bool := true
  /-- "buiten de tijdstippen waarop de arbeid moet worden verricht bij die werkgever" -/
  buitenWerktijd : Bool := true
  /-- Het beding kan worden gerechtvaardigd "op grond van een objectieve reden", zoals gezondheid en veiligheid (oordeel). -/
  objectieveReden : Bool := false
  deriving DecidableEq, Repr

/-- Art. 7:653a lid 1: hoe staat het beding ervoor? Een beding over werk onder werktijd of over iets anders dan arbeid voor anderen valt er niet onder. -/
@[artikel "7:653a" 1]
def Nevenwerkbeding.geldigheid (n : Nevenwerkbeding) : Geldigheid := if (n.verbiedt || n.beperkt) && n.voorAnderen && n.buitenWerktijd && !n.objectieveReden then .nietig else .geldig

/-- **Een bijbaan in je eigen tijd mag de werkgever niet zomaar verbieden, en ook niet alleen met zijn toestemming toestaan.** Met een objectieve reden kan het wel. Een verbod om onder werktijd voor een ander te werken valt buiten dit artikel. -/
theorem art7_653a_lid1_bijbaan : ∀ n ∈ [({ verbiedt := true } : Nevenwerkbeding), { beperkt := true }], n.geldigheid = .nietig ∧ { n with objectieveReden := true }.geldigheid = .geldig ∧ { n with buitenWerktijd := false }.geldigheid = .geldig ∧
    { n with voorAnderen := false }.geldigheid = .geldig ∧ { n with verbiedt := false, beperkt := false }.geldigheid = .geldig := by decide

open WetboekVanBurgerlijkeRechtsvordering (Stelling art150_bewijslast art150_wintOpDitPunt) in
/-- **De werkgever moet de objectieve reden bewijzen** ("tenzij", art. 150 Rv, lezing 6). Hij beroept zich op de uitzondering; betwist de werknemer de reden en blijft zij onbewezen, dan is het beding nietig. -/
theorem art7_653a_lid1_bewijs (s : Stelling) : ({ verbiedt := true, objectieveReden := s.staatVast } : Nevenwerkbeding).geldigheid = (if art150_wintOpDitPunt s (art150_bewijslast .gedaagde) .gedaagde then .geldig else .nietig) ∧
    ({ verbiedt := true, objectieveReden := ({ inGeding := true, voldoendeBetwist := true } : Stelling).staatVast } : Nevenwerkbeding).geldigheid = .nietig := by
  refine ⟨?_, by decide⟩
  cases h : s.staatVast <;> simp [Nevenwerkbeding.geldigheid, art150_wintOpDitPunt, art150_bewijslast, h]

/-- **Voor werk na het einde moet de reden in een tijdelijk contract vooraf op papier staan, voor een bijbaan niet.** Dezelfde werkgever met een goede maar niet opgeschreven reden kan de bijbaan dus wel verbieden, en het werk bij een concurrent na afloop niet. -/
theorem art7_653_naast_653a : ({ verbiedt := true, objectieveReden := true } : Nevenwerkbeding).geldigheid = .geldig ∧ { voorbeeldConcurrentie with duur := .bepaald }.geldigheid = .nietig := by decide +kernel

/-- Art. 7:653a lid 2: geen benadeling omdat de werknemer "in of buiten rechte de in dit artikel aan hem toegekende rechten geldend maakt, ter zake bijstand heeft verleend of een klacht hierover heeft ingediend". -/
@[artikel "7:653a" 2]
def art7_653a_lid2 : Benadelingsverbod := ⟨none, [.beroep, .bijstand, .klacht]⟩

/-- **Wie zijn recht op een bijbaan opeist, een collega daarbij helpt of erover klaagt, mag daar geen nadeel van hebben.** Het verbod is ruimer dan dat bij scholing (art. 7:611a lid 5), dat alleen lid 2 en 4 noemt. -/
theorem art7_653a_lid2_bescherming (w : Opkomwijze) (r : Bool) : art7_653a_lid2.overtreden true [⟨w, 1, r⟩] = true ∧ art7_653a_lid2.overtreden false [⟨w, 1, r⟩] = false ∧ art7_653a_lid2.overtreden true [] = false ∧ art7_611a_lid5.overtreden true [⟨w, 1, r⟩] = false := by
  cases w <;> cases r <;> decide

end Wetgeving.BurgerlijkWetboek
